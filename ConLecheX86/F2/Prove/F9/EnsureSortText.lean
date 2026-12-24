import ConLecheX86.F2.Prove.F9.EnsureSort
import ConLecheX86.F2.Prove.F9.EsCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KSig HD KnotWords)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9.ESort (ensureSortH_sort resL LiveL anyFrame anyAbsorb)

namespace ConLecheX86.F2.Prove.F9.ESort

variable (V : KView) (K : EnvV → Nat → Bool → KnotH)

section Machine

variable [XHost]

theorem ensure_sort_meets_f2 {k n : Nat} (hw : (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ensure_sort k) :
    (ensureSortC V K n).Meets 0 (Kraken.Labels.label! "ensure_sort") :=
  ensureSort_meets V K hw (EsCode.code_eq_text ▸ hk)

theorem ensure_sort_meets_text {k n : Nat} (hw : (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ensure_sort k) :
    (ensureSortC V K n).Meets 0 (Kraken.Labels.label! "ensure_sort") :=
  ensure_sort_meets_f2 V K hw hk

end Machine

end ConLecheX86.F2.Prove.F9.ESort
