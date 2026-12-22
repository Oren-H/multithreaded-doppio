import ConLecheX86Text.Version9
import ConLecheX86.Prove.F9.ClCheckCapTierLaw
import ConLecheX86.Prove.F9.PartFrontOutE
import ConLecheX86.F2.Prove.F9.ClCheckCapTierLaw

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOut FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F0.Layout (cellsAt)
open ConLecheX86.F2.Flush.Tiers (Args reads inWords outWords capTiersC CapTiersMeets outWords_full)
open ConLecheX86.Prove.F9.ClCheckCap (exG exG_meets frontPure FrontOutT)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
variable [XHost] (I : Iface) (TI : TierI I) (Bf lof : CallArgs → BitVec 64) (E : I.G → Prop)

/-- **`cap_tiers` at the capped `cl_check`'s call, with `E` at the front's exit ghost**: `tiersC` with `E q.g0`
conjoined to `exG`'s `Φ`, last. -/
def tiersCE : Contract CallArgs :=
  exG capTiersC (fun a (q : FrontGhost I) => TI.tw (Wof a) (Bf a) q.σ0 q.g0)
    (fun a q => frontPure I a.b a.pb (Wof a) (Bf a) (lof a) q ∧ E q.g0)
    (fun a q t => frontRest I TI (Wof a) (Bf a) (lof a) q t)

/-- The field `ct_pre` of `PartsC` from `FrontOutE` (with `TierIn a = emp`, `CtF a = emp`, `ctx a = a`). -/
theorem tiersE_pre (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a) :
    FrontOutE I E a.b a.pb (Wof a) (Bf a) (lof a) e ∗ emp ⊢ (tiersCE I TI Bf lof E).pre a e ∗ emp := by
  simp only [sepConj_emp, tiersCE, exG]
  unfold FrontOutE
  refine sepExists_elim (fun q => pure_elim (fun hq => ?_))
  simp only [Cells]
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right (TI.t_args _ _ _ _)))) ?_
  rw [sepConj_pure_left_comm, sepConj_assoc, sepConj_assoc]
  refine pure_elim (fun hx => ?_)
  refine entails_trans ?_ (sepExists_intro q)
  refine Entails.pure_right ⟨hq, hx⟩ ?_
  simp only [capTiersC, hS]
  rw [TI.v_tier]
  unfold frontRest
  exact Entails.of_eq (by ac_rfl)

/-- `tiersE_pre` with a frame `X` that `cap_tiers` leaves alone (`TierIn a = CtF a = X`). -/
theorem tiersE_pre_x (X : SepProp) (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a) :
    FrontOutE I E a.b a.pb (Wof a) (Bf a) (lof a) e ∗ X ⊢ (tiersCE I TI Bf lof E).pre a e ∗ X := by
  have h := tiersE_pre I TI Bf lof E a e hS
  rw [sepConj_emp, sepConj_emp] at h
  exact sepConj_mono_left h

/-- The field `ct_args` of `PartsC`. -/
theorem tiersE_args (a : CallArgs) (e : MachineData) : (tiersCE I TI Bf lof E).args a e := trivial

/-- The field `ct_acc` of `PartsC`: the state block is writable. -/
theorem tiersE_acc (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a)
    (hW : WrOK (Wof a) 4096) : (tiersCE I TI Bf lof E).acc a e := by
  intro _ _
  show WrOK e.regs.r14.toBitVec ConLecheX86.Model.Layout.S_SIZE
  rw [hS]; exact hW

/-- The field `ct_ends` of `PartsC`: the jump to `cl_exhausted` is a give-up. -/
theorem tiersE_ends (a : CallArgs) (e : MachineData) (a' : Int64) (s : MachineData)
    (h : (tiersCE I TI Bf lof E).ends a e a' s) : ConLecheX86.Prove.Exit.GiveUpAt e a' s := by
  obtain ⟨_, _, hg, _⟩ := h
  exact hg

theorem tiersE_post {tier : I.P.St → I.P.St} {Ok : I.P.St → Prop} {Lv : I.P.St → I.G → I.P.Rec → Prop}
    {Xt : BitVec 64 → BitVec 64 → SepProp} (TL : TierLaw I TI tier Ok Lv Xt)
    (Tl : I.P.St → I.G → Prop)
    (a : CallArgs)
    (hT : ∀ (q : FrontGhost I), frontPure I a.b a.pb (Wof a) (Bf a) (lof a) q → E q.g0 →
      ∀ g', TL.GtR (Wof a) (Bf a) q.σ0 q.g0 g' →
      I.V (Wof a) (Bf a) (tier q.σ0) g' ⊢ ⌜Tl (tier q.σ0) g'⌝ ∗ I.V (Wof a) (Bf a) (tier q.σ0) g')
    (hFp : ∀ (q : FrontGhost I), frontPure I a.b a.pb (Wof a) (Bf a) (lof a) q → E q.g0 → TL.Fp q.σ0 q.g0)
    (e e' : MachineData) (hS : e.regs.r14.toBitVec = Wof a) :
    (tiersCE I TI Bf lof E).post a e e' ∗ Xt (Wof a) (Bf a) ⊢
      FrontOutT I tier Ok Lv Tl a.b a.pb (Wof a) (Bf a) (lof a) e ∗ anyHeap := by
  simp only [tiersCE, exG]
  rw [sepExists_sepConj]
  refine sepExists_elim (fun q => entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_elim (fun hqr => ?_)))
  obtain ⟨hq, hres⟩ := hqr
  have hq' := hq.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq'
  have hfr : ∃ b pb rs, I.P.front b pb = .ok (q.σ0, rs) := ⟨_, _, _, h1⟩
  have hout := TL.v_out (Wof a) (Bf a) q.σ0 q.g0 hfr (hFp q hq.1 hq.2) hres
  simp only [capTiersC, hS]
  refine entails_trans ?_ (sepConj_mono_right (entails_anyHeap emp))
  rw [sepConj_emp]
  refine entails_trans (Entails.of_eq (Q := ((DeclCells (Wof a) q.d ∗
    (((reads (Wof a) (TI.tw (Wof a) (Bf a) q.σ0 q.g0) ∗ cellsAt (Wof a) (outWords (TI.tw (Wof a) (Bf a) q.σ0 q.g0))) ∗
      TI.VT (Wof a) (Bf a) q.σ0 q.g0) ∗ Xt (Wof a) (Bf a))) ∗ OrderCells (Wof a) q.ob q.os) ∗ StackCells (lof a) e)
    (by unfold frontRest; ac_rfl)) ?_
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right hout))) ?_
  rw [sepConj_sepExists, sepExists_sepConj, sepExists_sepConj]
  refine sepExists_elim (fun g' => ?_)
  rw [sepConj_pure_left_comm, sepConj_assoc, sepConj_assoc]
  refine pure_elim (fun hg' => ?_)
  rw [← sepConj_assoc]
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right (hT q hq.1 hq.2 g' hg')))) ?_
  rw [sepConj_pure_left_comm, sepConj_assoc, sepConj_assoc]
  refine pure_elim (fun htl => ?_)
  unfold FrontOutT
  refine entails_trans ?_ (sepExists_intro
    ({ q with σ0 := tier q.σ0, g0 := g' } : FrontGhost I))
  refine Entails.pure_right ⟨⟨q.σ0, h1, TL.ok (Wof a) (Bf a) q.σ0 q.g0 g' hg', rfl⟩, h2, h3, h4,
    fun r hr => TL.live (Wof a) (Bf a) q.σ0 q.g0 g' q.rs r hg' ⟨_, _, h1⟩ hres hr (h5 r hr),
    TL.lo (Wof a) (Bf a) q.σ0 q.g0 g' (lof a) hg' h6, h7, h8, htl⟩ ?_
  simp only [Cells]
  exact Entails.of_eq (by ac_rfl)

end ConLecheX86.F2.Prove.F9.ClCheckCap
