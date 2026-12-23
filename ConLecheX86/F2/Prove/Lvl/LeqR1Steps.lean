import ConLecheX86.Prove.Lvl.LeqR1Facts
import ConLecheX86.F2.Prove.Lvl.LeqModel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.F2.Prove.Lvl.LeqModel (rc taken isParam ir_r3 ir_r4 ir_r5 ir_r6)

namespace ConLecheX86.F2.Prove.Lvl.LeqR1

section steps
variable (f : Nat) (l r : Handle) (d : Int)

theorem step_r3do {σ σ₁ σ₂ : RState} {a b x y : Handle} {vr : NodeL} {tv mv : Handle}
    (h2 : isParam (rc σ vr) = false) (hb : σ.store.viewL? b = some (.imax x y))
    (ht : internLHF2 (.imax a y) σ = .ok (tv, σ₁)) (hm : internLHF2 (.max tv b) σ₁ = .ok (mv, σ₂)) :
    imaxRulesLHF2 f l r (.imax a b) vr d σ = leqCoreLHF2 f mv r d σ₂ := by
  rw [ir_r3 f l r d σ a b x y vr h2 hb]
  simp only [bind, StateT.bind, ht, Except.bind, hm]

theorem step_r4do {σ σ₁ σ₂ σ₃ : RState} {a b x y : Handle} {vr : NodeL} {t₁ t₂ mv : Handle}
    (h2 : isParam (rc σ vr) = false) (hb : σ.store.viewL? b = some (.max x y))
    (ht1 : internLHF2 (.imax a x) σ = .ok (t₁, σ₁)) (ht2 : internLHF2 (.imax a y) σ₁ = .ok (t₂, σ₂))
    (hm : internLHF2 (.max t₁ t₂) σ₂ = .ok (mv, σ₃)) :
    imaxRulesLHF2 f l r (.imax a b) vr d σ =
      (do let ms ← simplifyLHF2 mv; leqCoreLHF2 f ms r d) σ₃ := by
  rw [ir_r4 f l r d σ a b x y vr h2 hb]
  simp only [bind, StateT.bind, ht1, Except.bind, ht2, hm]

theorem step_r4do' {σ σ₁ σ₂ σ₃ σ₄ : RState} {a b x y : Handle} {vr : NodeL} {t₁ t₂ mv sv : Handle}
    (h2 : isParam (rc σ vr) = false) (hb : σ.store.viewL? b = some (.max x y))
    (ht1 : internLHF2 (.imax a x) σ = .ok (t₁, σ₁)) (ht2 : internLHF2 (.imax a y) σ₁ = .ok (t₂, σ₂))
    (hm : internLHF2 (.max t₁ t₂) σ₂ = .ok (mv, σ₃)) (hs : simplifyLHF2 mv σ₃ = .ok (sv, σ₄)) :
    imaxRulesLHF2 f l r (.imax a b) vr d σ = leqCoreLHF2 f sv r d σ₄ := by
  rw [step_r4do f l r d h2 hb ht1 ht2 hm]
  simp only [bind, StateT.bind, hs, Except.bind]

theorem step_r5do {σ σ₁ σ₂ : RState} {vl : NodeL} {x k j kk : Handle} {tv mv : Handle}
    (h1 : taken (rc σ vl) = false) (hk : σ.store.viewL? k = some (.imax j kk))
    (ht : internLHF2 (.imax x kk) σ = .ok (tv, σ₁)) (hm : internLHF2 (.max tv k) σ₁ = .ok (mv, σ₂)) :
    imaxRulesLHF2 f l r vl (.imax x k) d σ = leqCoreLHF2 f l mv d σ₂ := by
  rw [ir_r5 f l r d σ vl x k j kk h1 hk]
  simp only [bind, StateT.bind, ht, Except.bind, hm]

theorem step_r6do {σ σ₁ σ₂ σ₃ : RState} {vl : NodeL} {x k j kk : Handle} {t₁ t₂ mv : Handle}
    (h1 : taken (rc σ vl) = false) (hk : σ.store.viewL? k = some (.max j kk))
    (ht1 : internLHF2 (.imax x j) σ = .ok (t₁, σ₁)) (ht2 : internLHF2 (.imax x kk) σ₁ = .ok (t₂, σ₂))
    (hm : internLHF2 (.max t₁ t₂) σ₂ = .ok (mv, σ₃)) :
    imaxRulesLHF2 f l r vl (.imax x k) d σ =
      (do let ms ← simplifyLHF2 mv; leqCoreLHF2 f l ms d) σ₃ := by
  rw [ir_r6 f l r d σ vl x k j kk h1 hk]
  simp only [bind, StateT.bind, ht1, Except.bind, ht2, hm]

theorem step_r6do' {σ σ₁ σ₂ σ₃ σ₄ : RState} {vl : NodeL} {x k j kk : Handle} {t₁ t₂ mv sv : Handle}
    (h1 : taken (rc σ vl) = false) (hk : σ.store.viewL? k = some (.max j kk))
    (ht1 : internLHF2 (.imax x j) σ = .ok (t₁, σ₁)) (ht2 : internLHF2 (.imax x kk) σ₁ = .ok (t₂, σ₂))
    (hm : internLHF2 (.max t₁ t₂) σ₂ = .ok (mv, σ₃)) (hs : simplifyLHF2 mv σ₃ = .ok (sv, σ₄)) :
    imaxRulesLHF2 f l r vl (.imax x k) d σ = leqCoreLHF2 f l sv d σ₄ := by
  rw [step_r6do f l r d h1 hk ht1 ht2 hm]
  simp only [bind, StateT.bind, hs, Except.bind]

end steps

end ConLecheX86.F2.Prove.Lvl.LeqR1
