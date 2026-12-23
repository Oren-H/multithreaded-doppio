import ConLecheX86.Prove.F7.WhnfCoreLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

namespace ConLecheX86.Prove.F7.WhnfCore.LoopAux

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The tag dispatch -/

omit [XHost] in
theorem app_of_tag {e : NodeE} (h : tagOf (.e e) = 5) : ∃ a b, e = .app a b := by
  cases e <;> simp [tagOf] at h ⊢

omit [XHost] in
theorem proj_of_tag {e : NodeE} (h : tagOf (.e e) = 11) : ∃ sn i pe, e = .proj sn i pe := by
  cases e <;> simp [tagOf] at h ⊢

omit [XHost] in
theorem let_of_tag {e : NodeE} (h : tagOf (.e e) = 8) : ∃ ty v b, e = .letE ty v b := by
  cases e <;> simp [tagOf] at h ⊢

omit [XHost] in
theorem easy_of_tag {e : NodeE} (h5 : tagOf (.e e) ≠ 5) (h11 : tagOf (.e e) ≠ 11) (h8 : tagOf (.e e) ≠ 8)
    (h1 : tagOf (.e e) ≠ 1) : easyN e = true := by
  cases e <;> simp [tagOf, easyN] at h5 h11 h8 h1 ⊢

end ConLecheX86.Prove.F7.WhnfCore.LoopAux
