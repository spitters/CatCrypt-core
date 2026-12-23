/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/

import CatCryptCore.Consensus.UC.ChainEnvTimed
import CatCryptCore.Consensus.UC.ChainTimed
import CatCryptCore.Consensus.UC.FinalityTimed
import CatCryptCore.Crypto.AKE.ChannelSquareTimed
import CatCryptCore.Crypto.AKE.PQXDHHNDLStdTimed
import CatCryptCore.Crypto.AKE.PQXDHHNDLTimed
import CatCryptCore.Crypto.AKE.PQXDHSquareGDHTimed
import CatCryptCore.Crypto.AKE.TLSSquareGDHTimed
import CatCryptCore.Crypto.AKE.TLSSquareSignedTimed
import CatCryptCore.Crypto.AKE.TLSSquareTimed
import CatCryptCore.Crypto.AKE.X3DHSquareJointTimed
import CatCryptCore.Crypto.Assumptions.DDHSampledHopsTimed
import CatCryptCore.Crypto.Assumptions.HardCoreTimed
import CatCryptCore.Crypto.Assumptions.OWFTimed
import CatCryptCore.Crypto.Assumptions.WeakPRFTimed
import CatCryptCore.Crypto.Commitment.PedersenUCSquareTimed
import CatCryptCore.Crypto.FiatShamirROM.HintSimTimed
import CatCryptCore.Crypto.FiatShamirROM.ImplTimed
import CatCryptCore.Crypto.FiatShamirROM.NIZKTimed
import CatCryptCore.Crypto.KEM.FIPS203SecurityTimed
import CatCryptCore.Crypto.KVAC.MacNHelpAGMAssemblyTimed
import CatCryptCore.Crypto.KVAC.MacNHelpAGMTimed
import CatCryptCore.Crypto.KeySchedule.LayerTimed
import CatCryptCore.Crypto.KeySchedule.ModularTimed
import CatCryptCore.Crypto.KeySchedule.NodeTimed
import CatCryptCore.Crypto.KeySchedule.OutputFreshTimed
import CatCryptCore.Crypto.KeySchedule.OutputTLSTimed
import CatCryptCore.Crypto.KeySchedule.OutputTimed
import CatCryptCore.Crypto.KeySchedule.TLSTimed
import CatCryptCore.Crypto.KeySchedule.UCTimed
import CatCryptCore.Crypto.Libcrux.Bridge_X25519GroupTimed
import CatCryptCore.Crypto.MLKEM.PRFMLWETimed
import CatCryptCore.Crypto.Messaging.CKAPrekeyTimed
import CatCryptCore.Crypto.Messaging.ChainHybridTimed
import CatCryptCore.Crypto.Messaging.FSAEADIntTimed
import CatCryptCore.Crypto.Messaging.FSAEADOneTimeTimed
import CatCryptCore.Crypto.Messaging.KEMCKACorruptTimed
import CatCryptCore.Crypto.Messaging.MLKEMBraidHopSimTimed
import CatCryptCore.Crypto.Messaging.MLKEMBraidMLKEMCPATimed
import CatCryptCore.Crypto.Messaging.RootDualPRFTimed
import CatCryptCore.Crypto.Messaging.SCKAKeyScheduleTimed
import CatCryptCore.Crypto.Messaging.SMAuthFSIntTimed
import CatCryptCore.Crypto.Messaging.SMCorruptPrekeyTimed
import CatCryptCore.Crypto.Messaging.SMIDAuthFSTimed
import CatCryptCore.Crypto.Messaging.SMIDAuthHdrTimed
import CatCryptCore.Crypto.Messaging.SMIDAuthTimed
import CatCryptCore.Crypto.Messaging.SMIDGhostTimed
import CatCryptCore.Crypto.Messaging.SMIDHdrSideIntTimed
import CatCryptCore.Crypto.Messaging.SMIDHdrSideTimed
import CatCryptCore.Crypto.Messaging.SMIDSidecarTimed
import CatCryptCore.Crypto.Messaging.SMIDTimed
import CatCryptCore.Crypto.Messaging.SMRetainTimed
import CatCryptCore.Crypto.Messaging.SMSchemeTimed
import CatCryptCore.Crypto.Messaging.SaltedAEADTimed
import CatCryptCore.Crypto.Messaging.SessionPackagesTimed
import CatCryptCore.Crypto.Messaging.SignalStackPQXDHTimed
import CatCryptCore.Crypto.Messaging.SignalStackSMTimed
import CatCryptCore.Crypto.Messaging.TripleRatchetCorruptTimed
import CatCryptCore.Crypto.Messaging.TripleRatchetDeployedPQTimed
import CatCryptCore.Crypto.Messaging.TripleRatchetDeployedTimed
import CatCryptCore.Crypto.OT.DualModeOTSquareTimed
import CatCryptCore.Crypto.OT.PVWHonestTimed
import CatCryptCore.Crypto.OT.PVWOTSquareTimed
import CatCryptCore.Crypto.OTExtension.IKNPReceiverTimed
import CatCryptCore.Crypto.OTExtension.IKNPTimed
import CatCryptCore.Crypto.PAKE.CPaceBadReductionsTimed
import CatCryptCore.Crypto.PAKE.CPaceChanTimed
import CatCryptCore.Crypto.PKE.OracleCCATimed
import CatCryptCore.Crypto.Party.Protocols.IKNPTimed
import CatCryptCore.Crypto.Party.Protocols.PQXDHTimed
import CatCryptCore.Crypto.Party.Protocols.QOTPTimed
import CatCryptCore.Crypto.Party.Protocols.X3DHTimed
import CatCryptCore.Crypto.Signatures.FSigQROMLayerBTimed
import CatCryptCore.Crypto.Signatures.FSigReductionTimed
import CatCryptCore.Crypto.Signatures.FSigSysTimed
import CatCryptCore.Crypto.TLS.Bertie.HandleBytesTimed
import CatCryptCore.Crypto.TLS.Bertie.RecordBoundTimed
import CatCryptCore.Crypto.TLS.Bertie.RecordLinkTimed
import CatCryptCore.Crypto.TLS.Bertie.RecordMultiLinkTimed
import CatCryptCore.Crypto.TLS.Bertie.RecordMultiTimed
import CatCryptCore.Crypto.TreeForkingLemmaTimed
import CatCryptCore.Crypto.UCConcreteOracleTimed
import CatCryptCore.Crypto.UCFuelPadTimed
import CatCryptCore.Crypto.UCGlobalSquareTimed
import CatCryptCore.Crypto.UCPKINITDeferTimed
import CatCryptCore.Crypto.UCPQXDHDeferTimed
import CatCryptCore.Crypto.UCRoundHybridTimed
import CatCryptCore.Crypto.UCSemiHonestTimed
import CatCryptCore.Crypto.UCStandardTimed
import CatCryptCore.Crypto.UCTLSDeferTimed
import CatCryptCore.Crypto.UCTransparentSquareTimed
import CatCryptCore.Crypto.UCX3DHDeferTimed
import CatCryptCore.Crypto.ZK.SigmaUCZKSquareTimed
import CatCryptCore.Examples.CPAFromPRFTimed
import CatCryptCore.Examples.DiffieHellmanTimed
import CatCryptCore.Examples.ElGamalDDHKeyMsgTimed
import CatCryptCore.Examples.ElGamalTimed
import CatCryptCore.Examples.KEMDEMTimed
import CatCryptCore.Examples.OTTimed
import CatCryptCore.Examples.PRFMACTimed
import CatCryptCore.Examples.PRFTimed
import CatCryptCore.Examples.PRGTimed
import CatCryptCore.GameLang.NumberedTimed
import CatCryptCore.Quantum.QOTPReactiveTimed
import CatCryptCore.Quantum.QROM.ClassicalHopQTestTimed
import CatCryptCore.Quantum.QROM.FSAbortsKeyHopTimed
import CatCryptCore.Quantum.QROM.FSAbortsLossyTimed
import CatCryptCore.Quantum.QROM.FSAbortsTimed
import CatCryptCore.Quantum.QROM.FiatShamirSigmaTimed
import CatCryptCore.Quantum.QROM.PolyOracleTimed
import CatCryptCore.Quantum.QROM.ProtocolAdaptiveTimed
import CatCryptCore.Quantum.QROM.QIndcpaAuxTimed
import CatCryptCore.Quantum.QROM.QMLWEAuxTimed
import CatCryptCore.Quantum.QROM.QOwcpaAuxTimed
import CatCryptCore.Quantum.QROM.QuantumOWCPATimed
import CatCryptCore.Quantum.QROM.SaltedHashSignTimed
import CatCryptCore.Quantum.QROM.SaltedPreimageGameTimed
import CatCryptCore.Quantum.QROM.SigAdvNormalFormTimed
import CatCryptCore.Quantum.QROM.SigGameStratNFTimed
import CatCryptCore.Quantum.QROM.SigGameVLossyTimed
import CatCryptCore.Quantum.QROM.StratAbsorbTimed

/-!
# Time-certificate companions below `CatCryptCore`

Generated by `scripts/gen-umbrellas.py`; do not edit. A companion `<File>Timed.lean` holds the
time certificate of its file until that file is next edited, when the certificate moves into
it. No module imports a companion, so this collection is what builds them. It is an aggregator
(`scripts/aggregators.txt`): built in the background lane and in CI, never as a target of a
window or a row.
-/
