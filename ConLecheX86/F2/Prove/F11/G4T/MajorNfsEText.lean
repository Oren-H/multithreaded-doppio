import ConLecheX86.F2.Prove.F11.G4T.MajorNfsE
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.MajorNfs

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.MajorNfs
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs (code code_eq_text)
open ConLecheX86.WordArrays (wordsRO_splitB)
variable [XHost] (T : TierI)

theorem ib_target_major_nfs_meetsE (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_major_nfs k) (nd ndT : Nat) (hnd : 64 + ndT ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (htcm : (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tcmEC T ndT).Meets 0 (Kraken.Labels.label! "ib_target_class_match")) :
    (majorNfsEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_major_nfs") :=
  majorNfs_meets_codeE T (code_eq_text ▸ hk) nd ndT hnd hal htcm

end ConLecheX86.F2.Prove.F11.G4T.MajorNfs
