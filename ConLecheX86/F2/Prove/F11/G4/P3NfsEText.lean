import ConLecheX86.F2.Prove.F11.G4.P3NfsE
import ConLecheX86.F2.Prove.F11.G4.P3NfsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.G4.P3.ClassesNfs
open ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfs
open ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof hiding cn_cons Done G
open ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsProof
variable [XHost] (T : TierI)

theorem ib_classes_nfs_meetsE {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_classes_nfs k) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmn : (majorNfsEnv T nd).Meets 0 (Kraken.Labels.label! "ib_target_major_nfs")) :
    (nfsEC T nd).Meets 0 (Kraken.Labels.label! "ib_classes_nfs") :=
  nfs_meets_codeE T (ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsProof.code_eq_text ▸ hk) nd halloc hmn

theorem ib_classes_nfs_meetsEC {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_classes_nfs k) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmn : (G4T.MajorNfs.majorNfsEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_major_nfs")) :
    (nfsEC T nd).Meets 0 (Kraken.Labels.label! "ib_classes_nfs") :=
  ib_classes_nfs_meetsE T hk nd halloc (by rw [majorNfsEnv_eq]; exact hmn)

end ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE
