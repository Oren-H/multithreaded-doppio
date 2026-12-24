import ConLecheX86.Prove.Kept.XGetC
import ConLecheX86.Prove.Kept.XGetL
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.Kept.KrFarX
import ConLecheX86.F2.Prove.Kept.SecondXC
import ConLecheX86.F2.Prove.Kept.SecondXCode
import ConLecheX86.F2.Prove.Kept.SecondUse
import ConLecheX86.Prove.Kept.LmGetC
import ConLecheX86.Prove.Kept.Tail
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Kept.KrFarX
open ConLecheX86.F2.Prove.Kept.SecondX (X2HeldIs X2Is X2Cells X2Img x2LookC heldIs_intro wpS_heldIs wpS_rd codeMore)

namespace ConLecheX86.Prove.Kept.XGet

variable [XHost]

def MissRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  XOK x.t ∧ LOK x.l ∧ s.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ x.n < 2 ^ 32 ∧
  (∃ k, x.sl = some k ∧ s.regs.r9.toBitVec.toNat = k ∧ x.t.one k x.h = 0) ∧
  xGetNC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s

def PhaseRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  XOK x.t ∧ LOK x.l ∧ s.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ x.n < 2 ^ 32 ∧
  (∃ k, x.sl = some k ∧ s.regs.r9.toBitVec.toNat = k ∧ x.t.both x.e k x.h = 0) ∧
  xGetNC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s

omit [XHost] in
def missF (r S : BitVec 64) (ra : Int64) (x : Args) (R : SepProp) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ memRegion (r - 72#64) 72 ∗ ((S + 552#64) ↦₆₄ BitVec.ofNat 64 x.t.top) ∗ ((S + 560#64) ↦₆₄ BitVec.ofNat 64 ((x.t.n - 1) * 8)) ∗
    ((S + 568#64) ↦₆₄ x.t.mark) ∗ ((S + 576#64) ↦₆₄ BitVec.ofNat 64 x.t.count) ∗ ((S + 584#64) ↦₆₄ BitVec.ofNat 64 x.t.limit) ∗ ((S + 880#64) ↦₆₄ x.t.mbase) ∗
    ((S + 888#64) ↦₆₄ x.t.rbase) ∗ ((S + 2152#64) ↦₆₄ BitVec.ofNat 64 x.t.rlim) ∗ (x.t.mbase ↦₆₄* x.t.slots) ∗ (x.t.rbase ↦₆₄* x.t.recs) ∗
    LCells S x.l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen) ∗ TowerCell S x.e ∗ OvlNCell S x.n ∗ R

omit [XHost] in
theorem miss_cells (r S : BitVec 64) (ra : Int64) (x : Args) (R : SepProp) :
    ((r ↦₆₄ ra.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 72) 72 ∗ (cells S x ∗ R)) = (X2HeldIs S x.t.base2 x.t.off2 x.t.m2 ∗ missF r S ra x R) := by
  unfold cells XCells missF
  ac_rfl

omit [XHost] in
theorem held_out {r S : BitVec 64} {ra : Int64} {x : Args} {R : SepProp} {m : DataMem} (h : m ⊨ (r ↦₆₄ ra.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 72) 72 ∗ (cells S x ∗ R)) :
    m ⊨ X2HeldIs S x.t.base2 x.t.off2 x.t.m2 ∗ missF r S ra x R := by rw [← miss_cells]; exact h

omit [XHost] in
theorem held_in {r S : BitVec 64} {ra : Int64} {x : Args} {R : SepProp} {m : DataMem} {i : X2Img} (hi : X2Is x.t.off2 i x.t.m2) (hb : i.base = x.t.base2) (h : m ⊨ X2Cells S i ∗ missF r S ra x R) :
    m ⊨ (r ↦₆₄ ra.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 72) 72 ∗ (cells S x ∗ R) := by
  rw [miss_cells]
  exact SepProp.Satisfies.mono (sepConj_mono_left (heldIs_intro hi hb)) h

omit [XHost] in
theorem two_none {t : XImg} {e : Bool} {k h : Nat} (hn : FormSets.look t.m2 h = none) : t.two e k h = 0 := by
  unfold XImg.two
  rw [hn]
  cases e
  · by_cases hk : k = 0
    · subst hk; rfl
    · simp [hk]
  · rfl

omit [XHost] in
theorem two_slot {t : XImg} {e : Bool} {k h : Nat} (hk : k ≠ 0) : t.two e k h = 0 := by
  unfold XImg.two
  cases e <;> simp [hk]

omit [XHost] in
theorem look_lt {i : X2Img} {m : FormSets.Sets} (hr : ConLecheX86.F2.Prove.Kept.SecondX.X2Core i m) (h : Nat) : (FormSets.look m h).getD 0 < 2 ^ 32 := by
  rw [hr.answer h]
  have h1 : ∀ w : BitVec 64, hi32 w < 2 ^ 32 := fun w => Nat.mod_lt _ (by decide)
  repeat' split
  all_goals first | exact h1 _ | decide

omit [XHost] in
theorem two_look {t : XImg} {h : Nat} : t.two false 0 h = (FormSets.look t.m2 h).getD 0 := rfl

def xMoreC : Contract Args where
  pre x t := cells t.regs.r14.toBitVec x
  args x t := XOK x.t ∧ LOK x.l ∧ t.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ x.n < 2 ^ 32 ∧ ∃ k, x.sl = some k ∧ t.regs.r9.toBitVec.toNat = k ∧ x.t.one k x.h = 0
  post x t s := ⌜s.regs.rax.toBitVec.toNat = ansN x⌝ ∗ cells t.regs.r14.toBitVec x
  acc := xGetNC.acc

inductive MCut | entry | phase

def mcuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts MCut where
  lab | .entry => "kr_x_get_more" | .phase => "kr_x_get_more__phase"
  pre | .entry => MissRegs x t | .phase => PhaseRegs x t
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗ (cells s.regs.r14.toBitVec x ∗ R))
  meas | .entry => fun _ => 2 | .phase => fun _ => 1

/-- A return. -/
theorem xm_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : st.regs.rax.toBitVec.toNat = ansN x)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 72#64) 72 ∗ (cells t.regs.r14.toBitVec x ∗ R)) : xMoreC.Outcome 72 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  simp only [xMoreC]
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  exact SepProp.pure_intro hres

set_option maxHeartbeats 1000000 in
theorem r_more {k : Nat} (hk : XInfixAt codeMore k) (hlook : x2LookC.Meets 56 (Kraken.Labels.label! "kr_x2_look")) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (mcuts x R ra t).Region (xMoreC.Outcome 72 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hok, hlok, hdi, hh, hnb, ⟨kk, hxs, hr9, hz⟩, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩ := hpre
  refine wpS_conseq (M' := SepProp.Satisfies (X2HeldIs s.regs.r14.toBitVec x.t.base2 x.t.off2 x.t.m2 ∗ missF s.regs.rsp.toBitVec s.regs.r14.toBitVec ra x R)) (fun m hm => held_out hm) ?_
  refine wpS_heldIs fun i hi hib => ?_
  have hk8 : kk < 8 := XL.slotN_lt hxs
  obtain ⟨hsr, hsw⟩ := id hstk
  unfold missF TowerCell
  rw [room_far]
  refine wpS_rd (MemRd.of_pts32 (a := s.regs.r14.toBitVec + 3892#64) (v := i.on) (by unfold X2Cells; xent)) fun hron => ?_
  xrun hk
  ·
    rename_i h0
    xcut .phase
    · refine ⟨hsp, hsaved, hdf, hkept, hok, hlok, hdi, hh, hnb, ⟨kk, hxs, hr9, ?_⟩, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩
      rw [XL.both_two hz]
      exact two_none (hi.off h0 x.h)
    · refine held_in hi hib ?_
      unfold missF TowerCell
      rw [room_far]
      xsep hm
  ·
    rename_i he
    xcut .phase
    · refine ⟨hsp, hsaved, hdf, hkept, hok, hlok, hdi, hh, hnb, ⟨kk, hxs, hr9, ?_⟩, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩
      rw [XL.both_two hz]
      unfold XImg.two; rw [XB.e_true he]; rfl
    · refine held_in hi hib ?_
      unfold missF TowerCell
      rw [room_far]
      xsep hm
  ·
    rename_i h0
    xcut .phase
    · refine ⟨hsp, hsaved, hdf, hkept, hok, hlok, hdi, hh, hnb, ⟨kk, hxs, hr9, ?_⟩, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩
      rw [XL.both_two hz]
      refine two_slot fun hk0 => ?_
      rw [hk0] at hr9
      have h9 : s.regs.r9.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hr9
      rw [h9] at h0
      exact absurd h0 (by decide)
    · refine held_in hi hib ?_
      unfold missF TowerCell
      rw [room_far]
      xsep hm
  rename_i hon he b0 h9
  have he0 := XB.e_false he
  obtain rfl : kk = 0 := by
    have h1 : BitVec.setWidth 32 s.regs.r9.toBitVec = 0#32 := by simpa using h9
    have h2 := congrArg BitVec.toNat h1
    rw [BitVec.toNat_setWidth, hr9] at h2
    simp only [BitVec.toNat_ofNat] at h2
    lia
  have hia := hi.awake (fun h => by rw [h] at hon; exact absurd hon (by decide))
  xcallHe hlook with ⟨i, x.t.m2, x.h⟩ (frame := F)
  case hd => lia
  case hmem =>
    simp only [x2LookC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    have := hal; simp only [Kraken.X64.Stack.EntryAligned] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨hdi, hh, hia.2.toX2Core⟩
  case hend => intro _ _ _ h _; exact h.elim
  case hacc => exact ⟨hS, by rw [hib]; exact fun j hj => h2 j (by lia)⟩
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hret =>
  intro s' _
  refine wpS_far (fun hφ => ?_)
  obtain ⟨hans, hkr⟩ := hφ
  have hdi' : s'.regs.rdi.toBitVec.toNat = x.h := (congrArg (fun r => r.toBitVec.toNat) hkr.rdi).trans hdi
  have h9' : s'.regs.r9.toBitVec.toNat = 0 := (congrArg (fun r => r.toBitVec.toNat) hkr.r9).trans hr9
  have htwo : x.t.two x.e 0 x.h = s'.regs.rax.toBitVec.toNat := by rw [he0, two_look]; exact hans.symm
  have hlt : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by rw [show s'.regs.rax.toBitVec.toNat = _ from hans]; exact look_lt hia.2.toX2Core x.h
  xrun hk
  ·
    rename_i h0
    xcut .phase
    · refine ⟨hsp, hsaved, rfl, hkept, hok, hlok, hdi', hh, hnb, ⟨0, hxs, h9', ?_⟩, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk, hal⟩
      rw [XL.both_two hz, htwo]
      have h1 : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by simpa using h0
      have h2 := congrArg BitVec.toNat h1
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt] at h2
      exact h2
    · refine held_in hi hib ?_
      unfold missF TowerCell
      rw [room_far]
      xsep hm
  ·
    rename_i h0
    have hb : x.t.both x.e 0 x.h = s'.regs.rax.toBitVec.toNat := by rw [XL.both_two hz, htwo]
    have hne : s'.regs.rax.toBitVec.toNat ≠ 0 := fun h1 => by
      have h2 : s'.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq h1
      rw [h2] at h0; exact absurd h0 (by decide)
    xend
    obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
    refine xm_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · rw [XL.ansN_hit hxs (by rw [hb]; exact hne), hb]
    · rw [← hsp, ← h14]
      refine held_in hi hib ?_
      unfold missF TowerCell
      rw [room_far]
      xsep hm

set_option maxHeartbeats 1000000 in
theorem r_phase {k : Nat} (hk : XInfixAt codeMore k)
    (hl : LmGet.lmGetC.Meets 72 (Kraken.Labels.label! "lm_get")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (mcuts x R ra t).Region (xMoreC.Outcome 72 x R ra t) .phase := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hok, hlok, hdi, hh, hnb, ⟨kk, hxs, hr9, hz⟩, ⟨hS, hM, hB, hL, h2⟩, hrs, hstk,
    hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hk4 : kk < 8 := XL.slotN_lt hxs
  simp only [cells, TowerCell, XCells, OvlNCell, LCells]
  xrun hk
  ·
    have hn : x.n ≠ 0 := XB.ovl_ne (by assumption)
    refine exit_runs (fun m hm => ?_)
    refine hl.use (x := ⟨x.l, x.h, kk⟩)
      (R := (XCells s.regs.r14.toBitVec x.t ∗ TowerCell s.regs.r14.toBitVec x.e ∗
        OvlNCell s.regs.r14.toBitVec x.n) ∗ R) (ra := ra) ?_ ?_ ?_ ?_
      (fun st hst => Eventually.done _ (Or.inl ?_))
    · refine Tail.call_of_heap hal hdf (by decide) ?_
      simp only [LmGet.lmGetC_pre, TowerCell, XCells, OvlNCell, LCells]
      xsep hm
    · exact ⟨hlok, by rw [hdi]; exact Nat.mod_eq_of_lt hh,
        by rw [hr9]; exact Nat.mod_eq_of_lt (by show kk < 2 ^ 32; lia),
        by show kk < 8; lia⟩
    · exact ⟨hS, hL⟩
    · exact hstk
    · refine Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (fun _ _ => trivial)
        (fun _ _ h => False.elim h)
      intro s''
      simp only [LmGet.lmGetC, xMoreC, cells, TowerCell, XCells, OvlNCell, LCells]
      rw [← h14, SepProp.sepConj_assoc]
      refine SepProp.pure_elim fun hr => ?_
      exact SepProp.pure_intro (by rw [XL.ansN_phase hxs hz hn]; exact hr)
  ·
    have hn0 : x.n = 0 := XB.ovl_zero (Nat.lt_trans hnb (by decide)) (by assumption)
    xend
    refine xm_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [XL.ansN_out hxs hz hn0]; rfl
    · rw [hsp, h14] at hm
      simp only [cells, TowerCell, XCells, OvlNCell, LCells]
      xsep hm

theorem more_meets_code {k : Nat} (hk : XInfixAt codeMore k) (hl : LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get")) (hlook : x2LookC.Meets 0 (Kraken.Labels.label! "kr_x2_look")) :
    xMoreC.Meets 72 (Kraken.Labels.label! "kr_x_get_more") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hargs
  exact (mcuts x R ra t).runs_label
    (fun | .entry => r_more hk (hlook.mono_room (by decide) (by decide)) x R ra t | .phase => r_phase hk (hl.mono_room (by decide) (by decide)) x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, h1, h2, h3, h4, h5, h6, hacc, hstk.ret (by decide), hstk, hal⟩ hmem

end ConLecheX86.Prove.Kept.XGet
