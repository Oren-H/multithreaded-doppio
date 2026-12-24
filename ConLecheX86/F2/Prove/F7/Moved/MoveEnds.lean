import ConLecheX86.F2.Prove.F7.Moved.MoveCuts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KSig KnotWords)

namespace ConLecheX86.F2.Prove.F7.Moved
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable [XHost] {W : KView} {hs : W.Stk} (hc : W.CtxR hs) {k : Nat} (hk : XInfixAt moveCode k) (nm : Nat) (y : KArgs (KView.withEnv W) MA) (R : SepProp) (ra : Int64) (t : MachineData)

/-- The outcome of `mq_move`. -/
abbrev Out (nm : Nat) (y : KArgs (KView.withEnv W) MA) (R : SepProp) (ra : Int64) (t : MachineData) : MachineState → Prop :=
  (moveC (KView.withEnv W) nm).Outcome 0 y R ra t

omit [XHost] in
/-- The pushed words by the stack pointer of a try. -/
theorem saved_at {r : BitVec 64} (h : r = t.regs.rsp.toBitVec - 24#64) : SavedM ra t =
    ((r ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 24#64) ↦₆₄ ra.toBitVec)) := by
  subst h
  unfold SavedM
  rw [show t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show t.regs.rsp.toBitVec - 24#64 + 16#64 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The stack's bytes of a try. -/
theorem try_rd (he : Ent y t nm) (hnm : 32 ≤ nm) : WrOK (t.regs.rsp.toBitVec - 24#64) 32 ∧ y.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by
  obtain ⟨⟨-, -, -, -, -, -, -, hneed⟩, ⟨-, -, harea⟩, -⟩ := he
  have hneed' : y.lo.toNat + nm ≤ t.regs.rsp.toBitVec.toNat := hneed
  exact ⟨(StackArea.guard (slack := 24) harea (show y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat by lia)).2, by lia⟩

/-- **The question is asked as it is**: the answer 0, the state with the question's words. -/
theorem plain_ret {p : BitVec 32} {g c : BitVec 64} (he : Ent y t nm) (hp : Plain y p g c) {s : MachineData} (h0 : s.regs.rax.toBitVec = 0#64) :
    mqRun y.a y.σ = .ok (none, setW y.σ (mqw y.σ.hm.w p g c)) ∧ resM none (setW y.σ (mqw y.σ.hm.w p g c)) s.noMem ∧
      KRep (KView.withEnv W) y.fe (hs.setSws y.x (mqw (hs.sws y.x) p g c)) (setW y.σ (mqw y.σ.hm.w p g c)) ∧ KGeom (KView.withEnv W) y.x (hs.setSws y.x (mqw (hs.sws y.x) p g c)) ∧
      y.σ.store.Ext (setW y.σ (mqw y.σ.hm.w p g c)).store ∧ y.φ ≤ y.φ ∧ KPadsKept y.σ.store (setW y.σ (mqw y.σ.hm.w p g c)).store y.x.img (hs.setSws y.x (mqw (hs.sws y.x) p g c)).img := by
  obtain ⟨⟨-, -, -, hrep, -⟩, -, -⟩ := he
  refine ⟨?_, h0, ?_, hs.kgeom_setSws _ (KGeom.refl _), Store.Ext.refl _, Nat.le_refl _, KPadsKept.refl _ _⟩
  · unfold mqRun
    rw [RM.bind_ok hp]; rfl
  · rw [hs.krep_sw hrep]
    exact hs.krep_setSws _ hrep

include hk

/-- No room for a try behind so many units. -/
theorem r_shut (c : BitVec 64) : (moveCuts hc y R ra t nm).Region (Out nm y R ra t) (.shut c) := by
  xenter hk
  obtain ⟨hr, he, hp⟩ := hpre
  obtain ⟨⟨h14, h15, -, hrep, -⟩, ⟨hacc, -⟩, -⟩ := id he
  have hS : s.regs.r14.toBitVec = y.S := by rw [hr.r14]; exact h14
  have hw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS]; exact hacc.1.1
  have htop : BitVec.ofNat 64 y.x.img.top + 524288#64 = BitVec.ofNat 64 (y.σ.store.top + mqAgain) := by
    rw [hrep.1.top, ← BitVec.ofNat_add_ofNat, show mqAgain = 524288 from rfl]
  simp only [TryM, cellsM]
  rw [← hS]
  xrun hk
  rw [htop]
  generalize BitVec.ofNat 64 (y.σ.store.top + mqAgain) = G at hp ⊢
  generalize Flags.add _ _ = fl
  xcut (.out y.σ.hm.w.mqPlace G c)
  case pre => exact ⟨⟨hr.rsp, hr.rbx, hr.rbp, hr.r13, hr.r14, hr.r15, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, hp⟩
  case mem =>
    simp only [TryM, cellsM]
    rw [← hS]
    xsep hm

/-- What was left of the walk is given back. -/
theorem r_left (n l : Nat) : (moveCuts hc y R ra t nm).Region (Out nm y R ra t) (.left n l) := by
  xenter hk
  obtain ⟨hr, he, h9, h12, hln, hn, hp⟩ := hpre
  obtain ⟨⟨h14, h15, -, hrep, -⟩, ⟨hacc, -⟩, -⟩ := id he
  have hS : s.regs.r14.toBitVec = y.S := by rw [hr.r14]; exact h14
  have hw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS]; exact hacc.1.1
  have hsub : s.regs.r12.toBitVec - s.regs.r9.toBitVec = BitVec.ofNat 64 (n - l) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by show s.regs.r9.toBitVec.toNat ≤ s.regs.r12.toBitVec.toNat; lia), BitVec.toNat_ofNat, h9, h12]
    lia
  simp only [TryM, cellsM]
  rw [← hS]
  xrun hk
  xcut (.shut (cred y.σ - BitVec.ofNat 64 (n - l)))
  case pre => exact ⟨⟨hr.rsp, hr.rbx, hr.rbp, hr.r13, hr.r14, hr.r15, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, hp⟩
  case mem =>
    simp only [TryM, cellsM]
    rw [← hS]
    rw [hsub] at hm
    xsep hm

theorem r_stop (n l : Nat) : (moveCuts hc y R ra t nm).Region (Out nm y R ra t) (.ended n l) := by
  xenter hk
  obtain ⟨hr, he, h9, h12, hln, hn, hp⟩ := hpre
  xrun hk
  · rename_i h1
    rw [h1] at h9
    xcut (.left n l)
    case pre => exact ⟨⟨hr.rsp, hr.rbx, hr.rbp, hr.r13, hr.r14, hr.r15, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, h9, h12, hln, hn, hp⟩
    case mem => exact hm
  · rename_i h1 _
    rw [h1] at h9
    xcut (.left n l)
    case pre => exact ⟨⟨hr.rsp, hr.rbx, hr.rbp, hr.r13, hr.r14, hr.r15, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, h9, h12, hln, hn, hp⟩
    case mem => exact hm

theorem r_none : (moveCuts hc y R ra t nm).Region (Out nm y R ra t) .none := by
  xenter hk
  obtain ⟨hr, he, hp⟩ := hpre
  obtain ⟨⟨h14, h15, -, hrep, -⟩, ⟨hacc, -⟩, -⟩ := id he
  have hS : s.regs.r14.toBitVec = y.S := by rw [hr.saved.2.2.2.2.1]; exact h14
  have hw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS]; exact hacc.1.1
  simp only [TopM, cellsM]
  rw [← hS]
  xrun hk
  xcut (.no (-1) y.σ.hm.w.mqGate y.σ.hm.w.mqCred)
  case pre => exact ⟨⟨hr.rsp, hr.saved, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, hp⟩
  case mem =>
    simp only [TopM, cellsM]
    rw [← hS]
    xsep hm

theorem r_no (hnm : 32 ≤ nm) (p : BitVec 32) (g c : BitVec 64) : (moveCuts hc y R ra t nm).Region (Out nm y R ra t) (.no p g c) := by
  xenter hk
  obtain ⟨hr, he, hp⟩ := hpre
  obtain ⟨hw, -⟩ := try_rd nm y t he hnm
  have hrd : RdOK s.regs.rsp.toBitVec 8 := by rw [hr.rsp]; exact RdOK.of_wr (hw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
  simp only [TopM]
  rw [← hr.rsp]
  xrun hk
  xend
  refine rmC.out_ret (KView.withEnv W) none _ _ y.φ ?_ hr.df hr.saved hr.kept (plain_ret (hs := hs) nm y t he hp rfl) ?_
  · show s.regs.rsp.toBitVec + 8#64 = _; rw [hr.rsp]
  · rw [mcells hc, ← hr.rsp]
    refine SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
    simp only [emp_sepConj]
    xsep hm

theorem r_out (p : BitVec 32) (g c : BitVec 64) : (moveCuts hc y R ra t nm).Region (Out nm y R ra t) (.out p g c) := by
  xenter hk
  obtain ⟨hr, he, hp⟩ := hpre
  xrun hk
  xcut (.ret none (setW y.σ (mqw y.σ.hm.w p g c)) (hs.setSws y.x (mqw (hs.sws y.x) p g c)) y.φ)
  case pre => exact ⟨⟨hr.rsp, hr.r13, hr.r14, hr.r15, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, plain_ret nm y t he hp rfl⟩
  case mem => rw [mcells hc]; exact hm

/-- The return: three pops. -/
theorem r_ret (hnm : 32 ≤ nm) (v : Option (Handle × Handle)) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat) :
    (moveCuts hc y R ra t nm).Region (Out nm y R ra t) (.ret v σ' x' φ') := by
  xenter hk
  obtain ⟨⟨hrsp, h13, h14, h15, hdf, hkept⟩, he, hrun, hres, hrep, hgeo, hext, hφ, hpads⟩ := hpre
  obtain ⟨hw, hlo⟩ := try_rd nm y t he hnm
  have hrl := t.regs.rsp.toBitVec.isLt
  rw [← hrsp] at hw
  have hrd := RdOK.of_wr hw
  rw [saved_at ra t hrsp]
  xrun hk
  xend
  refine rmC.out_ret (KView.withEnv W) v σ' x' φ' ?_ hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept ⟨hrun, (by cases v <;> exact hres), hrep, hgeo, hext, hφ, hpads⟩ ?_
  · show s.regs.rsp.toBitVec + 32#64 = _; rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · have e24 : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [memRegion_split_below (lo := y.lo) (r := t.regs.rsp.toBitVec) (n := 24) (by lia), show BitVec.ofNat 64 24 = 24#64 from rfl, ← hrsp,
      memRegion_split s.regs.rsp.toBitVec 16 8 (by decide), memRegion_split s.regs.rsp.toBitVec 8 8 (by decide)]
    rw [e24] at hm
    simp only [emp_sepConj]
    have e : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [show memRegion t.regs.rsp.toBitVec 8 = memRegion (s.regs.rsp.toBitVec + 24#64) 8 by rw [← e]]
    have h1 := SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))))))) hm
    xsep h1

end ConLecheX86.F2.Prove.F7.Moved
