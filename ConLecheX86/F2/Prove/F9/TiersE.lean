import ConLecheX86.F2.Prove.F9.ArenaUnits
import ConLecheX86.Prove.F9.PartFrontOutE
import ConLecheX86.F2.Prove.F9.ClCheckCapTierLaw

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOut FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F0.Layout (cellsAt)
open ConLecheX86.F2.Flush.Tiers (Args reads inWords outWords capTiersZC CapTiersZMeets outUnits)
open ConLecheX86.Prove.F9.ClCheckCap (exG frontPure FrontOutT)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
variable [ConLecheX86.F2.Flush.Tiers.SecondRun]
variable [XHost] (I : Iface) (TI : TierI I) {Xt : BitVec 64 → BitVec 64 → SepProp}
  {XtO : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp} (AI : ArenaI I TI Xt XtO) (Bf lof : CallArgs → BitVec 64)
  (E : I.G → Prop)

/-- The call's cells without the state words and the arena's units. -/
def frontRestZ (S B lo : BitVec 64) (q : FrontGhost I × List (BitVec 32)) (t : MachineData) : SepProp :=
  ((DeclCells S q.1.d ∗ AI.Xr S B q.1.σ0 q.1.g0 q.2) ∗ OrderCells S q.1.ob q.1.os) ∗ StackCells lo t

/-- **`cap_tiers` at the capped `cl_check`'s call, with `E` at the front's exit ghost**: `capTiersZC` with its ghost
read off `FrontOutE`'s witness and the room's units. -/
def tiersCE : Contract CallArgs :=
  exG capTiersZC (fun a (q : FrontGhost I × List (BitVec 32)) => argsZ TI AI.us (Wof a) (Bf a) q.1.σ0 q.1.g0 q.2)
    (fun a q => (frontPure I a.b a.pb (Wof a) (Bf a) (lof a) q.1 ∧ E q.1.g0) ∧ (AI.us q.1.g0 ++ q.2).length = AI.n ∧ (TI.tw (Wof a) (Bf a) q.1.σ0 q.1.g0).P = TI.topOf q.1.σ0 ∧
      ((TI.tw (Wof a) (Bf a) q.1.σ0 q.1.g0).small ≠ 0 → ConLecheX86.F2.Flush.Tiers.scrBase (TI.tw (Wof a) (Bf a) q.1.σ0 q.1.g0).P ≤ (TI.tw (Wof a) (Bf a) q.1.σ0 q.1.g0).A → (TI.tw (Wof a) (Bf a) q.1.σ0 q.1.g0).P + 1 < AI.n))
    (fun a q t => frontRestZ I TI AI (Wof a) (Bf a) (lof a) q t)

theorem tiersE_pre (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a)
    (hB : e.regs.r15.toBitVec = Bf a) :
    FrontOutE I E a.b a.pb (Wof a) (Bf a) (lof a) e ∗ Xt (Wof a) (Bf a) ⊢ (tiersCE I TI AI Bf lof E).pre a e ∗ emp := by
  simp only [sepConj_emp, tiersCE, exG]
  unfold FrontOutE
  rw [sepExists_sepConj]
  refine sepExists_elim (fun q => entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_elim (fun hq => ?_)))
  simp only [Cells]
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right (TI.t_args _ _ _ _))))) ?_
  rw [sepConj_pure_left_comm, sepConj_assoc, sepConj_assoc, sepConj_assoc]
  refine pure_elim (fun hx => ?_)
  rw [TI.v_tier]
  refine entails_trans (Entails.of_eq (Q := (((reads (Wof a) (TI.tw (Wof a) (Bf a) q.σ0 q.g0) ∗
    cellsAt (Wof a) (inWords (TI.tw (Wof a) (Bf a) q.σ0 q.g0))) ∗ DeclCells (Wof a) q.d) ∗
      (OrderCells (Wof a) q.ob q.os ∗ StackCells (lof a) e)) ∗ (TI.VT (Wof a) (Bf a) q.σ0 q.g0 ∗ Xt (Wof a) (Bf a)))
    (by ac_rfl)) ?_
  refine entails_trans (sepConj_mono_right (AI.v_in (Wof a) (Bf a) q.σ0 q.g0 ⟨_, _, _, hq.1.1⟩)) ?_
  rw [sepConj_sepExists]
  refine sepExists_elim (fun wt => ?_)
  rw [sepConj_pure_left_comm]
  refine pure_elim (fun hw => ?_)
  refine entails_trans ?_ (sepExists_intro (q, wt))
  refine Entails.pure_right ⟨⟨hq, hw.1, hx.2.2.2, hw.2⟩, ⟨hx.1, hx.2.1, hx.2.2.1⟩, fun h1 h2 => ?_⟩ ?_
  · show (TI.tw (Wof a) (Bf a) q.σ0 q.g0).P + 1 < (AI.us q.g0 ++ wt).length
    rw [hw.1]; exact hw.2 h1 h2
  · simp only [capTiersZC, hS, hB, argsZ]
    unfold frontRestZ
    exact Entails.of_eq (by ac_rfl)

theorem tiersE_args (a : CallArgs) (e : MachineData) : (tiersCE I TI AI Bf lof E).args a e := trivial

theorem tiersE_acc (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a)
    (hB : e.regs.r15.toBitVec = Bf a) (hW : WrOK (Wof a) 4096) (hA : WrOK (Bf a) (4 * AI.n)) :
    (tiersCE I TI AI Bf lof E).acc a e := by
  intro q hq
  refine ⟨?_, ?_⟩
  · show WrOK e.regs.r14.toBitVec ConLecheX86.Model.Layout.S_SIZE
    rw [hS]; exact hW
  · intro h1 h2
    show WrOK (e.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (TI.tw (Wof a) (Bf a) q.1.σ0 q.1.g0).P)) 8
    have h3 := hq.2.2.2 h1 h2
    rw [hB]
    refine hA.within ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) _) (by omega)

theorem tiersE_ends (a : CallArgs) (e : MachineData) (a' : Int64) (s : MachineData)
    (h : (tiersCE I TI AI Bf lof E).ends a e a' s) : ConLecheX86.Prove.Exit.GiveUpAt e a' s := by
  obtain ⟨_, _, hg, _⟩ := h
  exact hg

theorem tiersE_post {tier : I.P.St → I.P.St} {Ok : I.P.St → Prop} {Lv : I.P.St → I.G → I.P.Rec → Prop}
    (TL : TierLaw I TI tier Ok Lv XtO)
    (Tl : I.P.St → I.G → Prop)
    (a : CallArgs)
    (hE : ∀ σ g g1 rs, I.P.front a.b a.pb = .ok (σ, rs) → AI.Same σ g g1 → E g → E g1)
    (hT : ∀ (q : FrontGhost I), frontPure I a.b a.pb (Wof a) (Bf a) (lof a) q → E q.g0 →
      ∀ g', TL.GtR (Wof a) (Bf a) q.σ0 q.g0 g' →
      I.V (Wof a) (Bf a) (tier q.σ0) g' ⊢ ⌜Tl (tier q.σ0) g'⌝ ∗ I.V (Wof a) (Bf a) (tier q.σ0) g')
    (hFp : ∀ (q : FrontGhost I), frontPure I a.b a.pb (Wof a) (Bf a) (lof a) q → E q.g0 → TL.Fp q.σ0 q.g0)
    (e e' : MachineData) (hS : e.regs.r14.toBitVec = Wof a) (hB : e.regs.r15.toBitVec = Bf a) :
    (tiersCE I TI AI Bf lof E).post a e e' ∗ emp ⊢
      FrontOutT I tier Ok Lv Tl a.b a.pb (Wof a) (Bf a) (lof a) e ∗ anyHeap := by
  simp only [tiersCE, exG, sepConj_emp]
  refine sepExists_elim (fun qw => pure_elim (fun hqr => ?_))
  obtain ⟨q0, wt⟩ := qw
  obtain ⟨⟨hq0, hn, -⟩, hres⟩ := hqr
  have hfr0 : ∃ b pb rs, I.P.front b pb = .ok (q0.σ0, rs) := ⟨_, _, _, hq0.1.1⟩
  simp only [capTiersZC, hS, hB]
  refine entails_trans (Entails.of_eq (Q := (((reads (Wof a) (TI.tw (Wof a) (Bf a) q0.σ0 q0.g0) ∗
    cellsAt (Wof a) (outWords (TI.tw (Wof a) (Bf a) q0.σ0 q0.g0))) ∗ DeclCells (Wof a) q0.d) ∗
      (OrderCells (Wof a) q0.ob q0.os ∗ StackCells (lof a) e)) ∗
      (X86WP.Heap.pointsToWords32 (Bf a) (outUnits (argsZ TI AI.us (Wof a) (Bf a) q0.σ0 q0.g0 wt)) ∗
        AI.Xr (Wof a) (Bf a) q0.σ0 q0.g0 wt))
    (by unfold frontRestZ; simp only [argsZ]; ac_rfl)) ?_
  refine entails_trans (sepConj_mono_right (AI.v_back (Wof a) (Bf a) q0.σ0 q0.g0 wt hfr0 hn hres)) ?_
  rw [sepConj_sepExists]
  refine sepExists_elim (fun g1 => ?_)
  rw [sepConj_pure_left_comm]
  refine pure_elim (fun hg1 => ?_)
  obtain ⟨hsame, htw, hlo⟩ := hg1
  rw [← htw]
  obtain ⟨q, hqd⟩ : ∃ q : FrontGhost I, q = { q0 with g0 := g1 } := ⟨_, rfl⟩
  have eσ : q0.σ0 = q.σ0 := by rw [hqd]
  have eg : g1 = q.g0 := by rw [hqd]
  have ed : q0.d = q.d := by rw [hqd]
  have eob : q0.ob = q.ob := by rw [hqd]
  have eos : q0.os = q.os := by rw [hqd]
  have ers : q0.rs = q.rs := by rw [hqd]
  have hq : frontPure I a.b a.pb (Wof a) (Bf a) (lof a) q ∧ E q.g0 := by
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hEg⟩ := hq0
    rw [hqd]
    exact ⟨⟨h1, h2, h3, h4, fun r hr => AI.same_live hsame (h5 r hr), hlo _ h6, h7, h8⟩, hE _ _ _ _ h1 hsame hEg⟩
  have hres : (TI.tw (Wof a) (Bf a) q.σ0 q.g0).small = 0 ∨
      ConLecheX86.F2.Flush.Tiers.scrBase (TI.tw (Wof a) (Bf a) q.σ0 q.g0).P ≤ (TI.tw (Wof a) (Bf a) q.σ0 q.g0).A := by
    rw [← eσ, ← eg, htw]; exact hres
  rw [eσ, eg, ed, eob, eos]
  clear hsame htw hlo hq0 hn hfr0 hqd eσ eg ed eob eos ers
  have hq' := hq.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq'
  have hfr : ∃ b pb rs, I.P.front b pb = .ok (q.σ0, rs) := ⟨_, _, _, h1⟩
  have hout := TL.v_out (Wof a) (Bf a) q.σ0 q.g0 hfr (hFp q hq.1 hq.2) hres
  refine entails_trans ?_ (sepConj_mono_right (entails_anyHeap emp))
  rw [sepConj_emp]
  refine entails_trans (Entails.of_eq (Q := ((DeclCells (Wof a) q.d ∗
    (((reads (Wof a) (TI.tw (Wof a) (Bf a) q.σ0 q.g0) ∗ cellsAt (Wof a) (outWords (TI.tw (Wof a) (Bf a) q.σ0 q.g0))) ∗
      TI.VT (Wof a) (Bf a) q.σ0 q.g0) ∗ XtO (Wof a) (Bf a) q.σ0 q.g0)) ∗ OrderCells (Wof a) q.ob q.os) ∗ StackCells (lof a) e)
    (by ac_rfl)) ?_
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
  refine Entails.pure_right ⟨⟨q.σ0, h1, TL.ok (Wof a) (Bf a) q.σ0 q.g0 g' hg', rfl⟩, h2, h3,
    ⟨h4.1, h4.2.1, fun i hi hk hb => TL.own (Wof a) (Bf a) q.σ0 q.g0 g' q.rs _ hg' ⟨_, _, h1⟩ (List.getElem_mem hi) (h5 _ (List.getElem_mem hi)) (h4.2.2 i hi hk hb)⟩,
    fun r hr => TL.live (Wof a) (Bf a) q.σ0 q.g0 g' q.rs r hg' ⟨_, _, h1⟩ hres hr (h5 r hr),
    TL.lo (Wof a) (Bf a) q.σ0 q.g0 g' (lof a) hg' h6, h7, h8, htl⟩ ?_
  simp only [Cells]
  exact Entails.of_eq (by ac_rfl)

end ConLecheX86.F2.Prove.F9.ClCheckCap
