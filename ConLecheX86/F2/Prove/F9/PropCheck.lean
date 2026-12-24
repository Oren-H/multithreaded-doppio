import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsCode2
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsBase2R
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)

namespace ConLecheX86.F2.Prove.F9.Arms.PropCheck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

/-- `prop_check`'s two blocks. -/
def code : Program := ConLecheX86.F2.Prove.F9.Arms.Code.b_prop_check ++ ConLecheX86.F2.Prove.F9.Arms.Code.b_prop_check__ok

/-! ## The model side: the four calls compose to `propMF2` -/

theorem propMF2_of {C : CoreI} {cv : CValH} {σ σ1 σ2 σ3 σ4 : DS C} {v u z : Handle}
    (h1 : liftC C (C.infer (view σ) 0 cv.type) σ = .ok (v, σ1))
    (h2 : liftC C (C.ensureSort (view σ1) 0 v) σ1 = .ok (u, σ2))
    (h3 : (match (C.store σ2.core).mkLZero2 with
      | none => (.error .exhausted : Except Exit (Handle × DS C))
      | some (z, st') => .ok (z, { σ2 with core := C.withStore σ2.core st' })) = .ok (z, σ3))
    (h4 : liftC C (C.isEquivL u z) σ3 = .ok (some true, σ4)) :
    propMF2 C cv σ = .ok ((), σ4) := by
  obtain ⟨e1, hs1⟩ := liftC_ok h1
  obtain ⟨e2, hs2⟩ := liftC_ok h2
  obtain ⟨e4, hs4⟩ := liftC_ok h4
  have hv1 : view σ1 = view σ := by rw [hs1]
  rw [hv1] at e2
  split at h3
  · exact absurd h3 (by simp)
  · rename_i z' st' hz
    simp only [Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    delta propMF2
    simp only []
    rw [e1]
    simp only
    rw [e2]
    simp only
    rw [hz]
    simp only
    rw [e4]
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and]
    rw [hs4, hs2, hs1]

/-! ## The machine side -/

variable [XHost] (A : ArmsIR)

inductive Cut | entry

def cuts (x : AArgsR A CValH) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "prop_check"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (pcCR A).args x s ∧ (pcCR A).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((pcCR A).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- The stack bound at a call of the body (`rsp - 16`) from the entry's `lo + n + 16 ≤ rsp`. -/
theorem need16 {lo r : BitVec 64} {n : Nat} (h : lo.toNat + (16 + n) ≤ r.toNat) :
    lo.toNat + n ≤ (r - 16#64).toNat := by
  have := r.isLt; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia

/-- A handle below `2^32` survives `movl`. -/
theorem zext32 {w : BitVec 64} {h : Nat} (hw : w.toNat = h) (hh : h < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = h := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hw]
  have h1 : h % 2 ^ 32 = h := Nat.mod_eq_of_lt hh
  rw [h1]; exact Nat.mod_eq_of_lt (by lia)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A)
    (hI : (inferCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : (ensureSortCR A).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hZ : (mkLZeroCR A).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hL : (lvlEquivCR A).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (x : AArgsR A CValH) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts A x R ra t).Region ((pcCR A).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hlv⟩, hlo, hneed⟩, ⟨⟨hacc, hdacc⟩, hsa⟩⟩ := hpre
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  simp only [pcCR, amCR, MachineData.noMem] at hneed ⊢
  simp only [pcNeed, calleeNeed] at hneed
  rw [← hsp]
  rw [stack_split x.lo s.regs.rsp.toBitVec 16 (by lia), region16]
  have hst : StackAt 16 s.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd16, hwr16⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr16.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr16.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hty := A.live_lt hlv.1
  have h16 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa16 : StackArea x.lo (s.regs.rsp.toBitVec - 16#64) := hsa.below (n := 16) (by lia)
  have hn16 := need16 hneed
  have hstk16 : StackAt 0 (s.regs.rsp.toBitVec - 16#64) := hsa16.guard (by lia)
  xrun hk
  xcallHe hI with (⟨x.S, x.B, x.d, x.σ, x.g, x.lo, x.a.type⟩ : AArgsR A Handle) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [inferCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h16, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [inferCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h16]
    exact ⟨h14, h15, ⟨zext32 hdi hty, trivial, trivial, hlv⟩, hlo, by lia⟩
  case hacc =>
    simp only [inferCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h16]
    exact ⟨⟨hacc, hdacc⟩, hsa16⟩
  case hstk => simp only [Reg64s.get64, h16]; exact hstk16
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 _
  simp only [inferCR, amCR]
  refine wpS_open2 (fun v p1 hp => ?_)
  obtain ⟨hm1, ⟨hrax1, hlv1⟩, hg1⟩ := hp
  have hv := A.live_lt hlv1.1
  have hlo1 := A.lo_grows _ _ _ _ _ hg1 hlo
  xrun hk
  xcallHe hE with (⟨x.S, x.B, x.d, p1.1, p1.2, x.lo, v⟩ : AArgsR A Handle) (frame := F2)
  case hd => decide
  case hmem =>
    simp only [ensureSortCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h16, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [ensureSortCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h16]
    exact ⟨h14, h15, ⟨zext32 hrax1 hv, trivial, hlv1⟩, hlo1, by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [ensureSortCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h16]
    exact ⟨⟨hacc, hdacc⟩, hsa16⟩
  case hstk => simp only [Reg64s.get64, h16]; exact hstk16
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 _
  simp only [ensureSortCR, amCR]
  refine wpS_open2 (fun u p2 hp => ?_)
  obtain ⟨hm2, ⟨hrax2, hlv2⟩, hg2⟩ := hp
  have hu := A.live_lt hlv2.1
  have hlo2 := A.lo_grows _ _ _ _ _ hg2 hlo1
  xrun hk
  xcallHe hZ with (⟨x.S, x.B, x.d, p2.1, p2.2, x.lo, ()⟩ : AArgsR A Unit) (frame := F3)
  case hd => decide
  case hmem =>
    simp only [mkLZeroCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h16, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [mkLZeroCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h16]
    exact ⟨h14, h15, trivial, hlo2, by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [mkLZeroCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h16]
    exact ⟨⟨hacc, hdacc⟩, hsa16⟩
  case hstk => simp only [Reg64s.get64, h16]; exact hstk16
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s3 _
  simp only [mkLZeroCR, amCR]
  refine wpS_open2 (fun z p3 hp => ?_)
  obtain ⟨hm3, ⟨hrax3, hlv3⟩, hg3⟩ := hp
  have hz := A.live_lt hlv3.1
  have hlo3 := A.lo_grows _ _ _ _ _ hg3 hlo2
  have hlu3 := ConLecheX86.F2.Prove.F9.Arms.LiveLR.grows A hg3 hlv2
  xrun hk
  xcallHe hL with (⟨x.S, x.B, x.d, p3.1, p3.2, x.lo, (u, z)⟩ : AArgsR A (Handle × Handle)) (frame := F4)
  case hd => decide
  case hmem =>
    simp only [lvlEquivCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h16, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [lvlEquivCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h16, afterCall]
      at hrax2 hrax3 ⊢
    exact ⟨h14, h15, ⟨zext32 hrax2 hu, zext32 hrax3 hz, hlu3, hlv3⟩, hlo3,
      by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [lvlEquivCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h16]
    exact ⟨⟨hacc, hdacc⟩, hsa16⟩
  case hstk => simp only [Reg64s.get64, h16]; exact hstk16
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s4 hres4
  simp only [lvlEquivCR, amCR]
  refine wpS_open2 (fun e p4 hp => ?_)
  obtain ⟨hm4, hr4, hg4⟩ := hp
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' rfl hkept, by xdrop hm⟩
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
  ·
    xend
    simp only [afterCall, MachineData.noMem] at hr4
    have he : e = some true := hr4.1 (by assumption)
    subst he
    simp only [fvxR] at hm1 hm2
    rw [hfv] at hm1 hm2
    have hprop : propMF2 A.C x.a x.σ = .ok ((), p4.1) := propMF2_of hm1 hm2 hm3 hm4
    refine amC_retR A (x := x)
      (sig := { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.type ∧ A.LiveH x.σ x.a.type
                res := resU, need := pcNeed })
      (m := fun x => propMF2 A.C x.a x.σ) (v := ()) (σ' := p4.1) (g' := p4.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · rfl
    · exact hsaved
    · exact hkept
    · exact hprop
    · trivial
    · exact A.grows_trans hg1 (A.grows_trans hg2 (A.grows_trans hg3 hg4))
    rw [← hsp, stack_split x.lo s.regs.rsp.toBitVec 16 (by lia), region16]
    have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (pointsTo64_memRegion _ _)))) hm
    xsep hm'

/-- **`prop_check` meets `pcC A`** (models' `propMF2 cv`) on every host that holds its code, at every placement, at the
declaration level (`AtDecl A`): RELATIVE to the contracts of `infer`, `ensure_sort`, `st_mk_lzero`, `lvl_equiv`. -/
theorem propCheck_meets_code {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A)
    (hI : (inferCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : (ensureSortCR A).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hZ : (mkLZeroCR A).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hL : (lvlEquivCR A).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (pcCR A).Meets 0 (Kraken.Labels.label! "prop_check") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts A x R ra t).runs_label (fun | .entry => r_entry A hk hfv hI hE hZ hL x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem prop_check_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A)
    (hI : (inferCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : (ensureSortCR A).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hZ : (mkLZeroCR A).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hL : (lvlEquivCR A).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (pcCR A).Meets 0 (Kraken.Labels.label! "prop_check") :=
  let ⟨_, hk'⟩ := ConLecheX86.F2.Prove.F9.Arms.Code.fnProp_infix hk
  propCheck_meets_code A hk' hfv hI hE hZ hL

end ConLecheX86.F2.Prove.F9.Arms.PropCheck
