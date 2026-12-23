/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowPhase

/-!
# Bertie's TLS 1.3 handshake as a flow with a server database and a compromise phase

The ProVerif model of the hax analysis of Bertie (`proofs/proverif/extraction/analysis.pv` of
the Bertie repository) runs clients and servers that call the handshake functions of the crate
(`client_init`, `client_set_params`, `client_finish`, `server_init`, `server_finish`,
`encrypt_handshake`, `decrypt_handshake`), a process that fills the server database
`server_dbs` with the certificate signing keys, and a process that leaks a signing key. This
file gives that model, for the suite SHA256, Chacha20Poly1305, EcdsaSecp256r1Sha256, X25519,
without PSK and without 0-RTT, as a flow description with phases (`FlowDescP`).

The handshake functions are abstract function symbols (`BFn`), interpreted by an arbitrary
function `I` on messages; the flow is parametric in `I` and in the datum `algs` of the suite.
The names are the signing keys `sk[i]` of the servers `i < n`, the client randomness `rc[j]` of
the client sessions `j < m`, and the server randomness `rs[i, j]`. The server name of the server
`i` is `server_name_of(sk[i])`, its certificate `certificate(name, vk_from_sk(sk[i]))` and its
database entry `(name, (certificate, sk[i]))`.

* `CreateServer` (one block, session `i`) inserts the entry of server `i` into the table
  `server_dbs` under its name and outputs the name.
* `Server` (session `(i, j)`) gets the entry of its input name from `server_dbs` and checks that
  the name is its own; on the client hello it runs `server_init`, logs
  `ServerFinishedHandshake(name, c2s, s2c)` and outputs the server hello and the encrypted
  flight; on the encrypted client finished message it checks `server_finish`.
* `Client` (session `j`) sends the client hello of `client_init` on the input name, reads the
  server hello, decrypts the flight with the handshake keys of `client_set_params`, runs
  `client_finish`, checks the certificate against the name (`validate_cert`), logs
  `ClientFinishedHandshake(name, c2s, s2c)` and outputs the encrypted client finished message.
* `Compromise` (session `i`) has a switch block, which starts phase 1, and a block of phase 1
  that gets the entry of server `i`, logs `CompromisedServerCertSK(name)` and outputs `sk[i]`.

Server authentication is the correspondence `serverAuth`: every
`ClientFinishedHandshake(name, c2s, s2c)` is preceded by `ServerFinishedHandshake` with the
same arguments. The server's event lists its cipher state in the client's orientation, which is
the swap of the server's record in the query of the Bertie model. The compromise occurs only in
phase 1, where no client runs, so the disjunct `CompromisedServerCertSK(name)` of that query is
not needed.

The ProVerif file `bertiePv` is the print of the flow by `FlowDescP.toPvP`, in which the
identity table of the layout plays the part of `server_dbs`, with the equational theory
`bertieTheory` of the abstract symbols after the header.

## Main results

* `BFn`, `bFun` — the abstract handshake symbols and their function signature.
* `bertieFlow` — the handshake as a flow description with the table `server_dbs` and phases.
* `serverAuth` — the server-authentication correspondence.
* `bertieFlow_leak_switched` — the leak of a signing key executes only after the switch.
* `bertieCtx`, `bertieTheory`, `bertiePv` — the ProVerif layout, the equational theory of the
  abstract symbols and the printed file.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.BertieFlow

/-! ## Names and function symbols -/

/-- Name symbols: the certificate signing keys, the client randomness, the server randomness. -/
inductive BSym
  | sk
  | rc
  | rs
  deriving DecidableEq

/-- The three name symbols. -/
instance BSym.fintype : Fintype BSym :=
  ⟨{.sk, .rc, .rs}, fun x => by cases x <;> simp⟩

/-- Index types: a signing key per server, a client randomness per client session, a server
randomness per server and session. -/
abbrev bIdx (n m : ℕ) : BSym → Type
  | .sk => Fin n
  | .rc => Fin m
  | .rs => Fin n × Fin m

/-- The index types are finite. -/
instance bIdx.fintype (n m : ℕ) (s : BSym) : Fintype (bIdx n m s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance bIdx.decEq (n m : ℕ) (s : BSym) : DecidableEq (bIdx n m s) := by
  cases s <;> infer_instance

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V]

/-- The names of `n` servers and `m` sessions, with values in `V`. -/
abbrev bNames : NameSig where
  Sym := BSym
  Idx := bIdx n m
  Val _ := V

/-- The abstract function symbols: the handshake functions of Bertie, the certificate
validation, the certificate constructor, the verification key of a signing key and the server
name of a signing key. -/
inductive BFn
  | clientInit
  | clientSetParams
  | clientFinish
  | serverInit
  | serverFinish
  | encryptHandshake
  | decryptHandshake
  | validateCert
  | certificate
  | vkFromSk
  | serverNameOf

/-- **The function signature of the abstract symbols**: data `D`, the symbols `BFn` interpreted
by `I`, no hash symbol. -/
abbrev bFun (D : Type) (I : BFn → Msg (bNames n m V) D → Msg (bNames n m V) D) :
    FunSig (bNames n m V) where
  D := D
  Fn := BFn
  Hs := Empty
  fn := I
  hash h _ _ := h.elim

/-! ## Terms of the blocks -/

variable {n m V} {D : Type} {I : BFn → Msg (bNames n m V) D → Msg (bNames n m V) D} {W : Type}

/-- The signing key `sk[i]`. -/
def skT (i : Fin n) : STm (bNames n m V) (bFun n m V D I) W := .name BSym.sk i

/-- The server name `server_name_of(sk[i])`. -/
def snT (i : Fin n) : STm (bNames n m V) (bFun n m V D I) W := .fn BFn.serverNameOf (skT i)

/-- The certificate `certificate(name, vk_from_sk(sk[i]))` of server `i`. -/
def certT (i : Fin n) : STm (bNames n m V) (bFun n m V D I) W :=
  .fn BFn.certificate (.pair (snT i) (.fn BFn.vkFromSk (skT i)))

/-- The database entry `(name, (certificate, sk[i]))` of server `i`. -/
def dbT (i : Fin n) : STm (bNames n m V) (bFun n m V D I) W :=
  .pair (snT i) (.pair (certT i) (skT i))

/-- The result of `client_init(algs, name, rc[j])`: the client hello and the client state. -/
def ciT (a : D) (j : Fin m) (x : STm (bNames n m V) (bFun n m V D I) W) :
    STm (bNames n m V) (bFun n m V D I) W :=
  .fn BFn.clientInit (.pair (.cst a) (.pair x (.name BSym.rc j)))

/-- The result of `client_set_params(server_hello, state)`: the handshake cipher state and the
client state. -/
def spT (a : D) (j : Fin m) (x sh : STm (bNames n m V) (bFun n m V D I) W) :
    STm (bNames n m V) (bFun n m V D I) W :=
  .fn BFn.clientSetParams (.pair sh (.snd (ciT a j x)))

/-- The result of `client_finish(decrypt_handshake(flight, cipher_h), state)`: the client
finished message, the cipher state `(c2s, s2c)` and the client state `(name, certificate)`. -/
def cfT (a : D) (j : Fin m) (x sh fl : STm (bNames n m V) (bFun n m V D I) W) :
    STm (bNames n m V) (bFun n m V D I) W :=
  .fn BFn.clientFinish
    (.pair (.fn BFn.decryptHandshake (.pair fl (.fst (spT a j x sh)))) (.snd (spT a j x sh)))

/-- The result of `server_init(algs, client_hello, db, rs[i, j])` of server `i`: the server
hello, the flight, the handshake cipher state, the cipher state `(s2c, c2s)` and the server
state. -/
def siT (a : D) (i : Fin n) (j : Fin m) (ch : STm (bNames n m V) (bFun n m V D I) W) :
    STm (bNames n m V) (bFun n m V D I) W :=
  .fn BFn.serverInit (.pair (.cst a) (.pair ch (.pair (dbT i) (.name BSym.rs (i, j)))))

/-! ## The flow -/

/-- Roles: the creation of a server entry, the server, the compromise and the client. -/
inductive BRole
  | create
  | server
  | compromise
  | client
  deriving DecidableEq

/-- The four roles. -/
instance BRole.fintype : Fintype BRole :=
  ⟨{.create, .server, .compromise, .client}, fun x => by cases x <;> simp⟩

variable (n m) in
/-- Sessions: a server for the creation and the compromise, a server and a session for the
server, a session for the client. -/
abbrev bSess : BRole → Type
  | .create => Fin n
  | .server => Fin n × Fin m
  | .compromise => Fin n
  | .client => Fin m

/-- The number of blocks of a role. -/
def bLen : BRole → ℕ
  | .create => 1
  | .server => 3
  | .compromise => 2
  | .client => 3

/-- Events: the client and the server finish the handshake, a signing key is leaked. -/
inductive BEvt
  | clientFinished
  | serverFinished
  | compromised

/-- Actions: one per block. -/
inductive BAct
  | create
  | s0
  | s1
  | s2
  | sw
  | leak
  | c0
  | c1
  | c2
  deriving DecidableEq

/-- The nine actions. -/
instance BAct.fintype : Fintype BAct :=
  ⟨{.create, .s0, .s1, .s2, .sw, .leak, .c0, .c1, .c2}, fun x => by cases x <;> simp⟩

/-- The role of an action. -/
def bRole : BAct → BRole
  | .create => .create
  | .s0 | .s1 | .s2 => .server
  | .sw | .leak => .compromise
  | .c0 | .c1 | .c2 => .client

/-- The block of an action. -/
def bPos : (a : BAct) → Fin (bLen (bRole a))
  | .create => ⟨0, by decide⟩
  | .s0 => ⟨0, by decide⟩
  | .s1 => ⟨1, by decide⟩
  | .s2 => ⟨2, by decide⟩
  | .sw => ⟨0, by decide⟩
  | .leak => ⟨1, by decide⟩
  | .c0 => ⟨0, by decide⟩
  | .c1 => ⟨1, by decide⟩
  | .c2 => ⟨2, by decide⟩

variable (n m) in
/-- The action signature: an action has the sessions of its role. -/
abbrev bActs : ActSig where
  Act := BAct
  Ix a := bSess n m (bRole a)
  ixFin a := by generalize bRole a = r; cases r <;> infer_instance
  ixDec a := by generalize bRole a = r; cases r <;> infer_instance

variable (a : D)

/-- The block of `CreateServer` for server `i`: it outputs the name; its `insert` is in
`bertieFlow`. -/
def crBlk (i : Fin n) : (b : Fin 1) → Block (bNames n m V) (bFun n m V D I) BEvt (Fin b.val)
  | ⟨0, _⟩ => { checks := [], event := none, out := snT i, onFail := none }

/-- The blocks of server `i`, session `j`. Block 0 reads the name, gets its entry and checks the
name; block 1 reads the client hello, logs `ServerFinishedHandshake(name, c2s, s2c)` and outputs
the server hello with the flight encrypted under the handshake keys; block 2 reads the encrypted
client finished message and checks `server_finish` on it. -/
def srvBlk (i : Fin n) (j : Fin m) :
    (b : Fin 3) → Block (bNames n m V) (bFun n m V D I) BEvt (Fin b.val)
  | ⟨0, _⟩ =>
    { checks := [.test (.eq .input (snT i))], event := none, out := .bool true, onFail := none }
  | ⟨1, _⟩ =>
    { checks := []
      event := some (.serverFinished,
        [snT i, .snd (.fst (.snd (.snd (.snd (siT a i j .input))))),
          .fst (.fst (.snd (.snd (.snd (siT a i j .input)))))])
      out := .pair (.fst (siT a i j .input))
        (.fn BFn.encryptHandshake (.pair (.fst (.snd (siT a i j .input)))
          (.fst (.snd (.snd (siT a i j .input))))))
      onFail := none }
  | ⟨2, _⟩ =>
    { checks := [.test (.eq (.fn BFn.serverFinish (.pair
        (.fn BFn.decryptHandshake (.pair .input
          (.fst (.snd (.snd (siT a i j (.var ⟨1, Nat.one_lt_two⟩)))))))
        (.snd (.snd (.snd (.snd (siT a i j (.var ⟨1, Nat.one_lt_two⟩))))))))
        (.bool true))]
      event := none, out := .bool true, onFail := none }

/-- The blocks of the compromise of server `i`: the switch block outputs `true`; the block of
phase 1 reads a name, gets its entry, checks the name, logs `CompromisedServerCertSK(name)` and
outputs `sk[i]`. -/
def cmpBlk (i : Fin n) : (b : Fin 2) → Block (bNames n m V) (bFun n m V D I) BEvt (Fin b.val)
  | ⟨0, _⟩ => { checks := [], event := none, out := .bool true, onFail := none }
  | ⟨1, _⟩ =>
    { checks := [.test (.eq .input (snT i))], event := some (.compromised, [snT i])
      out := skT i, onFail := none }

/-- The blocks of client session `j`. Block 0 reads the server name and outputs the client
hello of `client_init`; block 1 reads the server hello; block 2 reads the encrypted flight, runs
`client_set_params`, `decrypt_handshake` and `client_finish`, checks the certificate of the
client state against its name, logs `ClientFinishedHandshake(name, c2s, s2c)` and outputs the
client finished message encrypted under the handshake keys. -/
def cliBlk (j : Fin m) : (b : Fin 3) → Block (bNames n m V) (bFun n m V D I) BEvt (Fin b.val)
  | ⟨0, _⟩ => { checks := [], event := none, out := .fst (ciT a j .input), onFail := none }
  | ⟨1, _⟩ => { checks := [], event := none, out := .bool true, onFail := none }
  | ⟨2, _⟩ =>
    let x : STm (bNames n m V) (bFun n m V D I) (Fin 2) := .var ⟨0, by decide⟩
    let sh : STm (bNames n m V) (bFun n m V D I) (Fin 2) := .var ⟨1, by decide⟩
    let cf := cfT a j x sh .input
    { checks := [.test (.eq (.fn BFn.validateCert (.pair (.fst (.snd (.snd cf)))
        (.snd (.snd (.snd cf))))) (.bool true))]
      event := some (.clientFinished, [x, .fst (.fst (.snd cf)), .snd (.fst (.snd cf))])
      out := .fn BFn.encryptHandshake (.pair (.fst cf) (.fst (spT a j x sh)))
      onFail := none }

variable (n m V D I) in
/-- The flow description of the handshake: the roles, blocks and actions above; every action is
the success action of its block. -/
abbrev bDesc : FlowDesc (bNames n m V) (bFun n m V D I) (bActs n m) where
  Role := BRole
  Sess := bSess n m
  len := bLen
  Evt := BEvt
  blk r := match r with
    | .create => crBlk
    | .server => fun s => srvBlk a s.1 s.2
    | .compromise => cmpBlk
    | .client => cliBlk a
  role := bRole
  pos := bPos
  ok _ := true
  sess a i := match a with
    | .create => i
    | .s0 | .s1 | .s2 => i
    | .sw | .leak => i
    | .c0 | .c1 | .c2 => i

variable (n m V D I) in
/-- **The handshake as a flow with the server database and phases.** The table `server_dbs`
(`Unit`, searched up to its `n` entries): the block of `CreateServer` for server `i` inserts its
entry under its name, block 0 of the server and the block of phase 1 of the compromise get the
entry of their input. The blocks of the compromise are of phase 1 from block 1 on, and its block
0 is the switch block. -/
abbrev bertieFlow : FlowDescP (bNames n m V) (bFun n m V D I) (bActs n m) where
  T :=
    { D := bDesc n m V D I a
      Tbl := Unit
      cap := n
      ins r := match r with
        | .create => fun i _ => some ((), snT i, dbT i)
        | _ => fun _ _ => none
      get r := match r with
        | .server => fun _ b => if b.val = 0 then some ((), .input) else none
        | .compromise => fun _ b => if b.val = 1 then some ((), .input) else none
        | _ => fun _ _ => none }
  phase r _ b := match r with
    | .compromise => b.val == 1
    | _ => false
  switch r _ b := match r with
    | .compromise => b.val == 0
    | _ => false

/-- The roles of the flow are finite. -/
instance : Fintype (bertieFlow n m V D I a).T.D.Role := BRole.fintype

/-- The roles of the flow have decidable equality. -/
instance : DecidableEq (bertieFlow n m V D I a).T.D.Role := inferInstanceAs (DecidableEq BRole)

/-- The sessions of a role are finite. -/
instance (r : (bertieFlow n m V D I a).T.D.Role) :
    Fintype ((bertieFlow n m V D I a).T.D.Sess r) :=
  match r with
  | .create => inferInstanceAs (Fintype (Fin n))
  | .server => inferInstanceAs (Fintype (Fin n × Fin m))
  | .compromise => inferInstanceAs (Fintype (Fin n))
  | .client => inferInstanceAs (Fintype (Fin m))

/-- The sessions of a role have decidable equality. -/
instance (r : (bertieFlow n m V D I a).T.D.Role) :
    DecidableEq ((bertieFlow n m V D I a).T.D.Sess r) :=
  match r with
  | .create => inferInstanceAs (DecidableEq (Fin n))
  | .server => inferInstanceAs (DecidableEq (Fin n × Fin m))
  | .compromise => inferInstanceAs (DecidableEq (Fin n))
  | .client => inferInstanceAs (DecidableEq (Fin m))

/-! ## Server authentication and the compromise phase -/

/-- **Server authentication.** Every `ClientFinishedHandshake(name, c2s, s2c)` is preceded by a
`ServerFinishedHandshake(name, c2s, s2c)` with the same name and cipher state. -/
def serverAuth : Corr (bertieFlow n m V D I a).T.D :=
  ⟨.clientFinished, .serverFinished, fun u v => u = v⟩

/-- **The leak executes only after the switch.** If the step of the protocol with cells of the
flow from a history executes an instance of the leak of a signing key, the history has executed
a switch block. -/
theorem bertieFlow_leak_switched (ν : NameVal (bNames n m V))
    (h : SqHist (bFun n m V D I) (bActs n m)) (e : SqEv (bFun n m V D I) (bActs n m))
    (he : e.act = BAct.leak)
    (hx : ((bertieFlow n m V D I a).toSqSP.stepKS ν
      (h, (bertieFlow n m V D I a).toSqSP.storeOf ν h) e).2.1 = true) :
    (bertieFlow n m V D I a).switched h = true := by
  rw [← (bertieFlow n m V D I a).exec_phase ν h e hx]
  cases e
  cases he
  rfl

/-! ## The ProVerif file -/

variable [NeZero n] [NeZero m]

variable (n m V D I) in
/-- The ProVerif layout: the abstract symbols under the names of Bertie's functions, the suite
as the constant `algs`, the roles `CreateServer`, `Server` and `Compromise` inside the identity
of the signing key `k` with the table `server_dbs`, the client outside, and the correspondences
of server authentication and of its converse. -/
def bertieCtx : SapicCtx (bertieFlow n m V D I a).T.D where
  theory := "Bertie TLS 1.3 handshake, SHA256 Chacha20Poly1305 EcdsaSecp256r1Sha256 X25519"
  functions := []
  syms :=
    { name := fun s => match s with
        | .sk => "k"
        | .rc => "rc"
        | .rs => "rs"
      fn := fun f => match f with
        | .clientInit => "client_init"
        | .clientSetParams => "client_set_params"
        | .clientFinish => "client_finish"
        | .serverInit => "server_init"
        | .serverFinish => "server_finish"
        | .encryptHandshake => "encrypt_handshake"
        | .decryptHandshake => "decrypt_handshake"
        | .validateCert => "validate_cert"
        | .certificate => "certificate"
        | .vkFromSk => "vk_from_sk"
        | .serverNameOf => "server_name_of"
      hash := fun h => h.elim
      cst := fun _ => "algs" }
  evt e := match e with
    | .clientFinished => "ClientFinishedHandshake"
    | .serverFinished => "ServerFinishedHandshake"
    | .compromised => "CompromisedServerCertSK"
  roles := [.create, .server, .compromise, .client]
  rep r := match r with
    | .create => 0
    | .server => (0, 0)
    | .compromise => 0
    | .client => 0
  fresh r := match r with
    | .server => ["rs"]
    | .client => ["rc"]
    | _ => []
  table := some ("server_dbs", "k")
  inIdent r := match r with
    | .client => false
    | _ => true
  lemmas := [("server authentication", (serverAuth a).ea, (serverAuth a).eb, 3),
    ("client authentication, not provided", .serverFinished, .clientFinished, 3)]

/-- The equational theory of the abstract symbols, in ProVerif. The key exchange is the KEM of
Bertie's model: `kem_pk(r)`, the encapsulation `kem_enc(pk, z)` and `kem_decap`. The hash `th` of
the transcript, the key derivations `khs`, `kfs`, `kfc`, `kc2s`, `ks2c` and the MAC `hmac` are free
functions; `sign` is a signature, checked by the pattern of `client_finish`. The certificate is
a private constructor, so that only the creation of a server makes one, with the validation
`validate_cert` against a name. `encrypt_handshake` and `decrypt_handshake` are authenticated
encryption, and `client_init`, `client_set_params`, `server_init`, `client_finish` and
`server_finish` are destructors on the tuples of the flow. -/
def bertieTheory : String :=
  let crt := "certificate((sn2, vk_from_sk(sk)))"
  let cV := "crt"
  let tV := "tr0"
  let zV := "z"
  let yV := "y"
  let sg := fun (t c : String) => s!"sign(sk, th({t}, {c}))"
  let fin := fun (z t c : String) => s!"hmac(kfs({z}, {t}), th(th({t}, {c}), {sg t c}))"
  let tr := fun (z t c : String) => s!"th(th(th({t}, {c}), {sg t c}), {fin z t c})"
  let tC := "th((a, (sn, kem_pk(r))), (a, kem_enc(kem_pk(r), z)))"
  let tS := "th((a, (sn, gx)), (a, kem_enc(gx, y)))"
  "const algs: bitstring.\n" ++
  "fun kem_pk(bitstring): bitstring.\n" ++
  "fun kem_enc(bitstring, bitstring): bitstring.\n" ++
  "reduc forall r: bitstring, z: bitstring; kem_decap((r, kem_enc(kem_pk(r), z))) = z.\n" ++
  "fun th(bitstring, bitstring): bitstring.\n" ++
  "fun khs(bitstring, bitstring): bitstring.\n" ++
  "fun kfs(bitstring, bitstring): bitstring.\n" ++
  "fun kfc(bitstring, bitstring): bitstring.\n" ++
  "fun kc2s(bitstring, bitstring): bitstring.\n" ++
  "fun ks2c(bitstring, bitstring): bitstring.\n" ++
  "fun hmac(bitstring, bitstring): bitstring.\n" ++
  "fun aead(bitstring, bitstring): bitstring.\n" ++
  "fun sign(bitstring, bitstring): bitstring.\n" ++
  "fun vk_from_sk(bitstring): bitstring.\n" ++
  "fun server_name_of(bitstring): bitstring.\n" ++
  "fun certificate(bitstring): bitstring [private].\n" ++
  "reduc forall sn: bitstring, v: bitstring; " ++
    "validate_cert((sn, certificate((sn, v)))) = btrue.\n" ++
  "reduc forall m: bitstring, k: bitstring; encrypt_handshake((m, k)) = aead(k, m).\n" ++
  "reduc forall m: bitstring, k: bitstring; decrypt_handshake((aead(k, m), k)) = m.\n" ++
  "reduc forall a: bitstring, sn: bitstring, r: bitstring; " ++
    "client_init((a, (sn, r))) = ((a, (sn, kem_pk(r))), (a, (sn, r))).\n" ++
  "reduc forall a: bitstring, z: bitstring, sn: bitstring, r: bitstring;\n" ++
  "  client_set_params(((a, kem_enc(kem_pk(r), z)), (a, (sn, r)))) =\n" ++
  s!"  (khs(z, {tC}), (sn, (z, {tC}))).\n" ++
  "reduc forall a: bitstring, sn: bitstring, gx: bitstring, crt: bitstring, sk: bitstring, " ++
    "y: bitstring;\n" ++
  "  server_init((a, ((a, (sn, gx)), ((sn, (crt, sk)), y)))) =\n" ++
  s!"  ((a, kem_enc(gx, y)), ((crt, ({sg tS cV}, {fin yV tS cV})), (khs(y, {tS}), " ++
  s!"((ks2c(y, {tr yV tS cV}), kc2s(y, {tr yV tS cV})), " ++
  s!"(kfc(y, {tS}), {tr yV tS cV}))))).\n" ++
  "reduc forall sn2: bitstring, sk: bitstring, tr0: bitstring, z: bitstring, sn: bitstring;\n" ++
  s!"  client_finish((({crt}, ({sg tV crt}, {fin zV tV crt})), (sn, (z, tr0)))) =\n" ++
  s!"  (hmac(kfc(z, tr0), {tr zV tV crt}), ((kc2s(z, {tr zV tV crt}), " ++
  s!"ks2c(z, {tr zV tV crt})), (sn, {crt}))).\n" ++
  "reduc forall k: bitstring, t: bitstring; server_finish((hmac(k, t), (k, t))) = btrue.\n"

variable (n m V D I) in
/-- **The ProVerif file of the handshake**: the print of `bertieFlow` by `FlowDescP.toPvP` in the
layout `bertieCtx`, with `bertieTheory` after the declarations of the header. -/
def bertiePv : String :=
  let hdr := "const bfalse: bitstring.\n"
  ((bertieFlow n m V D I a).toPvP (bertieCtx n m V D I a) fun r s b =>
    ((bertieFlow n m V D I a).T.D.blk r s b).out).replace hdr (hdr ++ bertieTheory)

end CatCrypt.Crypto.SquirrelLogic.Examples.BertieFlow
