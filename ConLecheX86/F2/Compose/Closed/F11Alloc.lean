import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.F11Edges.Alloc
import ConLecheX86.F2.Compose.Bridge.MakerK
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Compose.Bridge.MakerKnotIntern
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.G4MkSort
import ConLecheX86.F2.Compose.Bridge.MakerStr
import ConLecheX86.F2.Compose.Bridge.LeafMakersA
import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.Hand.Prove.Store.GenVarLsProof
import ConLecheX86.Prove.Store.MkLListLemmas
import AsmRead
import ConLecheX86.Compose.Bridge.MentAnyI
import ConLecheX86.F2.Prove.Store.MkLListROC2
import ConLecheX86.F2.Prove.Store.MkLListRO2
import ConLecheX86.F2.Prove.Store.GenMk0Full2

open Kraken.X64

namespace ConLecheX86.F2.Compose.Closed.F11Alloc

open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Compose.F11Edges.Alloc

variable [XHost]

/-! ## The row that closes outright -/

/-! ## The rows that are named contracts short -/

/-- **`ib_class_rules_of`**, short of `ib_param_levels`, `ib_class_gen_rule`, `ib_class_rule_check`. -/
theorem ib_class_rules_of_closed_of
    (f_alloc : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (T : ConLecheX86.F2.Prove.F11.TierI) {k k_al : Nat}
    (mode : ConLeche.CheckMode) (nd : Nat)
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_rules_ok k)
    (h_al : XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k_al)
    (hP : (ConLecheX86.F2.Prove.F11.G4.paramLevelsIC T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hG : (ConLecheX86.F2.Prove.F11.G4.P0b.genRuleC T nd).Meets 0
      (Kraken.Labels.label! "ib_class_gen_rule"))
    (hR : (ConLecheX86.F2.Prove.F11.G4.P7.rcC T mode nd).Meets 0
      (Kraken.Labels.label! "ib_class_rule_check")) :
    (ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_of") :=
  edge_ib_class_rules_of__ib_alloc f_alloc T mode nd hk h_al hP hG hR

end ConLecheX86.F2.Compose.Closed.F11Alloc
