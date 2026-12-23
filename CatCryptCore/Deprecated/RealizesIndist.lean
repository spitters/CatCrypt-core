/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCryptCore.CryptoVerif.Ctx
import CatCryptCore.CryptoVerif.Exact
import CatCryptCore.CryptoVerif.UpToBad
import CatCryptCore.GameLang.Bridge
import CatCryptCore.GameLang.BridgeTest
import CatCryptCore.GameLang.ConfRealize
import CatCryptCore.GameLang.CryptoEquiv
import CatCryptCore.GameLang.CryptoPkgRealize
import CatCryptCore.GameLang.CryptoPkgSound
import CatCryptCore.GameLang.DrawToRead
import CatCryptCore.GameLang.DropCells
import CatCryptCore.GameLang.DropCellsTest
import CatCryptCore.GameLang.EagerArray
import CatCryptCore.GameLang.Eagerize
import CatCryptCore.GameLang.Early
import CatCryptCore.GameLang.EventView
import CatCryptCore.GameLang.ITreeSem
import CatCryptCore.GameLang.ITreeSemInline
import CatCryptCore.GameLang.ITreeSemPasses
import CatCryptCore.GameLang.InitMap
import CatCryptCore.GameLang.Lib.AEADKeysCorruptTest
import CatCryptCore.GameLang.Lib.AEADKeysTest
import CatCryptCore.GameLang.Lib.AEADNonceCtxtTest
import CatCryptCore.GameLang.Lib.LibTest
import CatCryptCore.GameLang.Lib.MACTest
import CatCryptCore.GameLang.Lib.ROMTest
import CatCryptCore.GameLang.Lib.SigCorruptTest
import CatCryptCore.GameLang.Lib.SplitTest
import CatCryptCore.GameLang.Link
import CatCryptCore.GameLang.LinkLawsTest
import CatCryptCore.GameLang.LinkStop
import CatCryptCore.GameLang.LinkTest
import CatCryptCore.GameLang.Pass.CollOver
import CatCryptCore.GameLang.Pass.CollOverIdeal
import CatCryptCore.GameLang.Pass.CollOverKeyed
import CatCryptCore.GameLang.Pass.CollOverTest
import CatCryptCore.GameLang.Pass.CollTerm.DrawVal
import CatCryptCore.GameLang.Pass.CollTerm.Law
import CatCryptCore.GameLang.Pass.CollTerm.TestGames
import CatCryptCore.GameLang.Pass.CollTerm.UpToBad
import CatCryptCore.GameLang.Pass.CollTermIdx
import CatCryptCore.GameLang.Pass.DropImplied
import CatCryptCore.GameLang.Pass.Erase
import CatCryptCore.GameLang.Pass.EraseOver
import CatCryptCore.GameLang.Pass.EventOver
import CatCryptCore.GameLang.Pass.Exact
import CatCryptCore.GameLang.Pass.ExpandTable
import CatCryptCore.GameLang.Pass.GameOfOver
import CatCryptCore.GameLang.Pass.Hybrid
import CatCryptCore.GameLang.Pass.LinkOver
import CatCryptCore.GameLang.Pass.MapBody
import CatCryptCore.GameLang.Pass.OverImports
import CatCryptCore.GameLang.Pass.OverImportsConf
import CatCryptCore.GameLang.Pass.RemoveAssignArg
import CatCryptCore.GameLang.Pass.Swap
import CatCryptCore.GameLang.PassSquare
import CatCryptCore.GameLang.PassSquareH
import CatCryptCore.GameLang.PrimExt
import CatCryptCore.GameLang.Reuse
import CatCryptCore.GameLang.ReuseTest
import CatCryptCore.GameLang.SeqHops
import CatCryptCore.GameLang.SeqInv
import CatCryptCore.GameLang.SigMapSem
import CatCryptCore.Squirrel.BadTransfer
import CatCryptCore.Squirrel.CryptoRule.Equiv
import CatCryptCore.Squirrel.CryptoRule.Games.KEMCCAPost
import CatCryptCore.Squirrel.CryptoRule.Layer1
import CatCryptCore.Squirrel.EUFRealizes
import CatCryptCore.Squirrel.EUFRevealed
import CatCryptCore.Squirrel.Examples.KEMCombDualPRF
import CatCryptCore.Squirrel.Examples.KEMCombXorMac
import CatCryptCore.Squirrel.Examples.SignalAuth
import CatCryptCore.Squirrel.Examples.SignalAuthCorr
import CatCryptCore.Squirrel.FlowParty
import CatCryptCore.Squirrel.FlowState
import CatCryptCore.Squirrel.FlowTable
import CatCryptCore.Squirrel.GameLang.Proto
import CatCryptCore.Squirrel.PRFOnce
import CatCryptCore.Squirrel.PRFPairs
import CatCryptCore.Squirrel.Quantum
import CatCryptCore.Squirrel.RFWorld
import CatCryptCore.Squirrel.Semantics
import CatCryptCore.Squirrel.State.Fresh
import CatCryptCore.Squirrel.State.HistTransfer
import CatCryptCore.Squirrel.State.HoldsRel
import CatCryptCore.Squirrel.State.KeyPush
import CatCryptCore.Squirrel.State.PrfS
import CatCryptCore.Squirrel.State.ROReplace
import CatCryptCore.Squirrel.State.ROWithdraw
import CatCryptCore.Squirrel.State.Reach
import CatCryptCore.Squirrel.State.Semantics
import CatCryptCore.Squirrel.Structural
import CatCryptCore.Squirrel.Tactic.Rules
import CatCryptCore.Squirrel.UC.Bridge
import CatCryptCore.Squirrel.UC.BridgeS
import CatCryptCore.Squirrel.UC.Idle

/-!
# Deprecated names of the GameLang, CryptoVerif and Squirrel indistinguishability lemmas

Each GameLang, CryptoVerif or Squirrel declaration whose name carried `realizes` for
indistinguishability of two systems at a bound (`CatCrypt.Crypto.UCTransparent.Indist`) has a
deprecated alias under its former name. No module imports this file; files outside the build
that still use the former names import it.
-/

@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.CryptoVerifLogic.CvCtx.realizes_over :=
  CatCrypt.Crypto.CryptoVerifLogic.CvCtx.indist_over
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.CryptoVerifLogic.CvGame.keepEvents_realizes_hidden :=
  CatCrypt.Crypto.CryptoVerifLogic.CvGame.keepEvents_indist_hidden
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.CryptoVerifLogic.CvGame.realizes_of_map_conf :=
  CatCrypt.Crypto.CryptoVerifLogic.CvGame.indist_of_map_conf
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.CryptoVerifLogic.CvGame.realizes_of_map_on :=
  CatCrypt.Crypto.CryptoVerifLogic.CvGame.indist_of_map_on
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.CryptoVerifLogic.CvGame.sysOf_realizes :=
  CatCrypt.Crypto.CryptoVerifLogic.CvGame.sysOf_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.CryptoVerifLogic.CvLogRealizes :=
  CatCrypt.Crypto.CryptoVerifLogic.CvLogIndist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.CryptoVerifLogic.CvLogRealizes.hidden :=
  CatCrypt.Crypto.CryptoVerifLogic.CvLogIndist.hidden
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.CryptoVerifLogic.CvLogRealizes.of_realizes :=
  CatCrypt.Crypto.CryptoVerifLogic.CvLogIndist.of_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.CryptoVerifLogic.CvLogRealizes.queryLe :=
  CatCrypt.Crypto.CryptoVerifLogic.CvLogIndist.queryLe
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.CryptoVerifLogic.CvLogRealizes.trans :=
  CatCrypt.Crypto.CryptoVerifLogic.CvLogIndist.trans
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.CryptoVerifLogic.CvQueryLe.of_realizes :=
  CatCrypt.Crypto.CryptoVerifLogic.CvQueryLe.of_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombDualPRF.realizes_of_vals :=
  CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombDualPRF.indist_of_vals
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombXorMac.realizes_of_valEquiv :=
  CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombXorMac.indist_of_valEquiv
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombXorMac.realizes_of_vals :=
  CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombXorMac.indist_of_vals
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth.signalCutRO_realizes_repl :=
  CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth.signalCutRO_indist_repl
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth.signalRO_cut_realizes_repl :=
  CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth.signalRO_cut_indist_repl
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.FlowDesc.realizes_partySys :=
  CatCrypt.Crypto.SquirrelLogic.FlowDesc.indist_partySys
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.FlowDesc.realizes_toS_toSqS :=
  CatCrypt.Crypto.SquirrelLogic.FlowDesc.indist_toS_toSqS
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.FlowDesc.realizes_toSqS :=
  CatCrypt.Crypto.SquirrelLogic.FlowDesc.indist_toSqS
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.FlowDescT.realizes_toSqST_toSqS :=
  CatCrypt.Crypto.SquirrelLogic.FlowDescT.indist_toSqST_toSqS
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.QEnvRealizes.ofRealizes :=
  CatCrypt.Crypto.SquirrelLogic.QEnvRealizes.ofIndist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.Realizes.ofEquiv :=
  CatCrypt.Crypto.SquirrelLogic.Indist.ofEquiv
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.Realizes.withMon :=
  CatCrypt.Crypto.SquirrelLogic.Indist.withMon
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizesSimI_of_realizes :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.realizesSimI_of_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizesSim_of_realizes :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.realizesSim_of_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_compose :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_compose
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_deduce :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_deduce
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_enrich :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_enrich
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_fa :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_fa
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_hashToRF_hashToRFC :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_hashToRF_hashToRFC
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_hashToRF_split :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_hashToRF_split
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_induction_rounds :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_induction_rounds
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_mapOut :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_mapOut
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_of_condVal_outVal :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_of_condVal_outVal
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_of_euf :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_of_euf
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_of_euf_repl :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_of_euf_repl
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_of_euf_revealed :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_of_euf_revealed
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_of_holdsH_agree :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_of_holdsH_agree
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_rewrite_cond :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_rewrite_cond
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_sysH :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_sysH
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_sysI :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_sysI
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_sysIH :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_sysIH
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_sys_lazy :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_sys_lazy
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProto.realizes_toS_of_realizes :=
  CatCrypt.Crypto.SquirrelLogic.SqProto.indist_toS_of_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProtoS.keyedS_realizes_stepSys :=
  CatCrypt.Crypto.SquirrelLogic.SqProtoS.keyedS_indist_stepSys
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProtoS.realizesSim_of_realizes :=
  CatCrypt.Crypto.SquirrelLogic.SqProtoS.realizesSim_of_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProtoS.realizes_of_agree_reach :=
  CatCrypt.Crypto.SquirrelLogic.SqProtoS.indist_of_agree_reach
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProtoS.realizes_of_holds_agree :=
  CatCrypt.Crypto.SquirrelLogic.SqProtoS.indist_of_holds_agree
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProtoS.realizes_of_holds_entry_agree :=
  CatCrypt.Crypto.SquirrelLogic.SqProtoS.indist_of_holds_entry_agree
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProtoS.realizes_of_holds_rel :=
  CatCrypt.Crypto.SquirrelLogic.SqProtoS.indist_of_holds_rel
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProtoS.realizes_of_holds_relHist :=
  CatCrypt.Crypto.SquirrelLogic.SqProtoS.indist_of_holds_relHist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProtoS.realizes_pushKey :=
  CatCrypt.Crypto.SquirrelLogic.SqProtoS.indist_pushKey
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProtoS.realizes_rewrite_cond :=
  CatCrypt.Crypto.SquirrelLogic.SqProtoS.indist_rewrite_cond
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProtoS.realizes_stepSysOver :=
  CatCrypt.Crypto.SquirrelLogic.SqProtoS.indist_stepSysOver
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProtoS.realizes_sysH :=
  CatCrypt.Crypto.SquirrelLogic.SqProtoS.indist_sysH
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.SqProtoS.realizes_withRO_cut :=
  CatCrypt.Crypto.SquirrelLogic.SqProtoS.indist_withRO_cut
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.kcpProtoH_realizes_of_eval :=
  CatCrypt.Crypto.SquirrelLogic.kcpProtoH_indist_of_eval
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.prBad_le_of_realizes :=
  CatCrypt.Crypto.SquirrelLogic.prBad_le_of_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.realizes_cellToTm :=
  CatCrypt.Crypto.SquirrelLogic.indist_cellToTm
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.realizes_hashToRF_once :=
  CatCrypt.Crypto.SquirrelLogic.indist_hashToRF_once
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.SquirrelLogic.realizes_simOProt :=
  CatCrypt.Crypto.SquirrelLogic.indist_simOProt
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.UCTransparent.KeyedGame.realizes_sum_left :=
  CatCrypt.Crypto.UCTransparent.KeyedGame.indist_sum_left
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.UCTransparent.OProt.link_ofImpl_realizes :=
  CatCrypt.Crypto.UCTransparent.OProt.link_ofImpl_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.UCTransparent.OProt.link_realizes :=
  CatCrypt.Crypto.UCTransparent.OProt.link_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.UCTransparent.OProt.realizes_link :=
  CatCrypt.Crypto.UCTransparent.OProt.indist_link
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.BridgeTest.tb_realizes :=
  CatCrypt.GameLang.BridgeTest.tb_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.CollOverTest.t_realizes_sum_coll :=
  CatCrypt.GameLang.CollOverTest.t_indist_sum_coll
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.CvEquiv.realizes :=
  CatCrypt.GameLang.CvEquiv.indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.DropCellsTest.t_realizes_dropCells :=
  CatCrypt.GameLang.DropCellsTest.t_indist_dropCells
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.DropCellsTest.t_realizes_dropCells_two :=
  CatCrypt.GameLang.DropCellsTest.t_indist_dropCells_two
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.KeyedGame.realizes_sum :=
  CatCrypt.GameLang.KeyedGame.indist_sum
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.KeyedSys.realizes_lazy_of_stepMap :=
  CatCrypt.GameLang.KeyedSys.indist_lazy_of_stepMap
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.KeyedSys.realizes_lazy_of_stepMap_key :=
  CatCrypt.GameLang.KeyedSys.indist_lazy_of_stepMap_key
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Lib.AEADKeysCorruptTest.t_aeadCtxtCorEquiv_realizes :=
  CatCrypt.GameLang.Lib.AEADKeysCorruptTest.t_aeadCtxtCorEquiv_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Lib.t_aeadCpaEquiv_realizes :=
  CatCrypt.GameLang.Lib.t_aeadCpaEquiv_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Lib.t_aeadCtxtEquiv_realizes :=
  CatCrypt.GameLang.Lib.t_aeadCtxtEquiv_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Lib.t_aeadNonceCtxtLib_realizes :=
  CatCrypt.GameLang.Lib.t_aeadNonceCtxtLib_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Lib.t_macLib_realizes :=
  CatCrypt.GameLang.Lib.t_macLib_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Lib.t_romEquivTyped_realizes :=
  CatCrypt.GameLang.Lib.t_romEquivTyped_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Lib.t_romEquiv_realizes :=
  CatCrypt.GameLang.Lib.t_romEquiv_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.LibTest.t_ddhLib_realizes :=
  CatCrypt.GameLang.LibTest.t_ddhLib_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.LibTest.t_prfLib_realizes :=
  CatCrypt.GameLang.LibTest.t_prfLib_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.LinkLawsTest.t_link_assoc_realizes :=
  CatCrypt.GameLang.LinkLawsTest.t_link_assoc_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.LinkLawsTest.t_realizes_link_oracle :=
  CatCrypt.GameLang.LinkLawsTest.t_indist_link_oracle
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.LinkTest.t_link_realizes :=
  CatCrypt.GameLang.LinkTest.t_link_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.LinkTest.t_realizes_link :=
  CatCrypt.GameLang.LinkTest.t_indist_link
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.OProt.realizes_sys_upToBad :=
  CatCrypt.GameLang.OProt.indist_sys_upToBad
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.link_realizes :=
  CatCrypt.GameLang.Pkg.link_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.mapSig_realizes :=
  CatCrypt.GameLang.Pkg.mapSig_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.plugPkg_realizes :=
  CatCrypt.GameLang.Pkg.plugPkg_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.plugPkg_realizes_sideKeyed :=
  CatCrypt.GameLang.Pkg.plugPkg_indist_sideKeyed
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_actKSys :=
  CatCrypt.GameLang.Pkg.indist_actKSys
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_collCtxOver_ideal :=
  CatCrypt.GameLang.Pkg.indist_collCtxOver_ideal
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_collCtxOver_real :=
  CatCrypt.GameLang.Pkg.indist_collCtxOver_real
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_collTCtx_ideal :=
  CatCrypt.GameLang.Pkg.indist_collTCtx_ideal
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_collTCtx_real :=
  CatCrypt.GameLang.Pkg.indist_collTCtx_real
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_drawToRead :=
  CatCrypt.GameLang.Pkg.indist_drawToRead
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_drawsToRead :=
  CatCrypt.GameLang.Pkg.indist_drawsToRead
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_dropCells :=
  CatCrypt.GameLang.Pkg.indist_dropCells
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_eager :=
  CatCrypt.GameLang.Pkg.indist_eager
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_gameE :=
  CatCrypt.GameLang.Pkg.indist_gameE
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_gameE_conf :=
  CatCrypt.GameLang.Pkg.indist_gameE_conf
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_gameE_same :=
  CatCrypt.GameLang.Pkg.indist_gameE_same
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_game_gameE_nil :=
  CatCrypt.GameLang.Pkg.indist_game_gameE_nil
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_game_of_over :=
  CatCrypt.GameLang.Pkg.indist_game_of_over
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_lawFalse :=
  CatCrypt.GameLang.Pkg.indist_lawFalse
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_lawIdxFalse :=
  CatCrypt.GameLang.Pkg.indist_lawIdxFalse
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_lazy_game :=
  CatCrypt.GameLang.Pkg.indist_lazy_game
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_link :=
  CatCrypt.GameLang.Pkg.indist_link
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_link_assoc_of_over :=
  CatCrypt.GameLang.Pkg.indist_link_assoc_of_over
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_link_left_of_over :=
  CatCrypt.GameLang.Pkg.indist_link_left_of_over
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_link_of_over :=
  CatCrypt.GameLang.Pkg.indist_link_of_over
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_link_right_mapBody :=
  CatCrypt.GameLang.Pkg.indist_link_right_mapBody
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_link_right_of_leqOver :=
  CatCrypt.GameLang.Pkg.indist_link_right_of_leqOver
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_mapBody :=
  CatCrypt.GameLang.Pkg.indist_mapBody
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_mapBody_arrKept :=
  CatCrypt.GameLang.Pkg.indist_mapBody_arrKept
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_mapBody_conf :=
  CatCrypt.GameLang.Pkg.indist_mapBody_conf
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_mapBody_lower :=
  CatCrypt.GameLang.Pkg.indist_mapBody_lower
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_mapBody_of_tree :=
  CatCrypt.GameLang.Pkg.indist_mapBody_of_tree
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_mapBody_withInit :=
  CatCrypt.GameLang.Pkg.indist_mapBody_withInit
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_mapBody_withInitCells :=
  CatCrypt.GameLang.Pkg.indist_mapBody_withInitCells
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_mapSig :=
  CatCrypt.GameLang.Pkg.indist_mapSig
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_of_lazySlots :=
  CatCrypt.GameLang.Pkg.indist_of_lazySlots
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_of_leq :=
  CatCrypt.GameLang.Pkg.indist_of_leq
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_of_leq_tree :=
  CatCrypt.GameLang.Pkg.indist_of_leq_tree
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_of_stateMap :=
  CatCrypt.GameLang.Pkg.indist_of_stateMap
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_of_stateSlots :=
  CatCrypt.GameLang.Pkg.indist_of_stateSlots
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_of_tree_eq :=
  CatCrypt.GameLang.Pkg.indist_of_tree_eq
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_resolve_false :=
  CatCrypt.GameLang.Pkg.indist_resolve_false
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_resolve_false_of_tree :=
  CatCrypt.GameLang.Pkg.indist_resolve_false_of_tree
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_resolve_true :=
  CatCrypt.GameLang.Pkg.indist_resolve_true
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_reuse :=
  CatCrypt.GameLang.Pkg.indist_reuse
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_reuse_sys :=
  CatCrypt.GameLang.Pkg.indist_reuse_sys
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver :=
  CatCrypt.GameLang.Pkg.indist_sysOver
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOverE :=
  CatCrypt.GameLang.Pkg.indist_sysOverE
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOverE_same :=
  CatCrypt.GameLang.Pkg.indist_sysOverE_same
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_dropF :=
  CatCrypt.GameLang.Pkg.indist_sysOver_dropF
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_dropX :=
  CatCrypt.GameLang.Pkg.indist_sysOver_dropX
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_mapBody :=
  CatCrypt.GameLang.Pkg.indist_sysOver_mapBody
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_mapBody_conf :=
  CatCrypt.GameLang.Pkg.indist_sysOver_mapBody_conf
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_mapBody_upToBadAt :=
  CatCrypt.GameLang.Pkg.indist_sysOver_mapBody_upToBadAt
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_mapBody_upToBadMem :=
  CatCrypt.GameLang.Pkg.indist_sysOver_mapBody_upToBadMem
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_mapBody_upToBadMem_off_event :=
  CatCrypt.GameLang.Pkg.indist_sysOver_mapBody_upToBadMem_off_event
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_of_act :=
  CatCrypt.GameLang.Pkg.indist_sysOver_of_act
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_of_leqOver :=
  CatCrypt.GameLang.Pkg.indist_sysOver_of_leqOver
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_raS :=
  CatCrypt.GameLang.Pkg.indist_sysOver_raS
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_repl_sideKeyed :=
  CatCrypt.GameLang.Pkg.indist_sysOver_repl_sideKeyed
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_sum_coll :=
  CatCrypt.GameLang.Pkg.indist_sysOver_sum_coll
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_sum_collT :=
  CatCrypt.GameLang.Pkg.indist_sysOver_sum_collT
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_sysOver_sysOverE_nil :=
  CatCrypt.GameLang.Pkg.indist_sysOver_sysOverE_nil
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_tblB :=
  CatCrypt.GameLang.Pkg.indist_tblB
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_treeSys :=
  CatCrypt.GameLang.Pkg.indist_treeSys
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_treeSysOver :=
  CatCrypt.GameLang.Pkg.indist_treeSysOver
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_treeSysOver_collIdeal :=
  CatCrypt.GameLang.Pkg.indist_treeSysOver_collIdeal
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_treeSysOver_inline :=
  CatCrypt.GameLang.Pkg.indist_treeSysOver_inline
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Pkg.realizes_treeSys_mapBody :=
  CatCrypt.GameLang.Pkg.indist_treeSys_mapBody
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.PrimSig.realizes_ext :=
  CatCrypt.GameLang.PrimSig.indist_ext
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.PrimSig.realizes_extEnc :=
  CatCrypt.GameLang.PrimSig.indist_extEnc
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.ReuseTest.t_realizes_reuse :=
  CatCrypt.GameLang.ReuseTest.t_indist_reuse
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Seq.log_realizes_hops :=
  CatCrypt.GameLang.Seq.log_indist_hops
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Seq.query_realizes_hops :=
  CatCrypt.GameLang.Seq.query_indist_hops
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Seq.realizes_hop_run :=
  CatCrypt.GameLang.Seq.indist_hop_run
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.Seq.realizes_hops :=
  CatCrypt.GameLang.Seq.indist_hops
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.SigCorruptTest.t_sigCorruptLib_realizes :=
  CatCrypt.GameLang.SigCorruptTest.t_sigCorruptLib_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.SigCorruptTest.t_sufcma_realizes :=
  CatCrypt.GameLang.SigCorruptTest.t_sufcma_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.SplitTest.t_splitLib_realizes :=
  CatCrypt.GameLang.SplitTest.t_splitLib_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.gameRealizesLevel :=
  CatCrypt.GameLang.gameIndistLevel
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.linkLevel_realizes_sys :=
  CatCrypt.GameLang.linkLevel_indist_sys
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.realizes_bindSame_inv :=
  CatCrypt.GameLang.indist_bindSame_inv
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.realizes_of_gameE :=
  CatCrypt.GameLang.indist_of_gameE
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.realizes_of_stepOk :=
  CatCrypt.GameLang.indist_of_stepOk
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.realizes_of_sysOverE :=
  CatCrypt.GameLang.indist_of_sysOverE
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.realizes_sized_exactHop :=
  CatCrypt.GameLang.indist_sized_exactHop
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.realizes_sys_of_accept_eq :=
  CatCrypt.GameLang.indist_sys_of_accept_eq
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.realizes_treeSys_of_act :=
  CatCrypt.GameLang.indist_treeSys_of_act
