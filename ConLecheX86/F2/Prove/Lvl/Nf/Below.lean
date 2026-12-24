import ConLecheX86.F2.Prove.Lvl.Nf.Load
import ConLecheX86.F2.Prove.Lvl.Nf.Code
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Level.Nf

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-- The answer. -/
def BelowA.ans (x : BelowA) : Option (Bool × Nat) := belowL (pcs x.W x.g x.m) (pcs x.W x.f x.n) x.b

namespace Below

inductive Cut
  | entry
  | p (i b : Nat)
  | q (i j b : Nat)
  | n (i j b : Nat)

variable [XHost]

/-- The registers that no step changes. -/
structure Regs (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64
  rsi : s.regs.rsi = t.regs.rsi
  rdx : s.regs.rdx = t.regs.rdx
  rcx : s.regs.rcx = t.regs.rcx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false

/-- The answer from a comparison with the second list's rest, the first list's rest behind it. -/
def go (x : BelowA) (i j b : Nat) : Option (Bool × Nat) :=
  match belowOne (pcAt x.W (x.f + i)) (pcs x.W (x.g + j) (x.m - j)) b with
  | none => none
  | some (false, b') => some (false, b')
  | some (true, b') => belowL (pcs x.W x.g x.m) (pcs x.W (x.f + (i + 1)) (x.n - (i + 1))) b'

/-- The piece whose turn it is, its set turned round in the registers. -/
structure Turn (x : BelowA) (i b : Nat) (s : MachineData) : Prop where
  lt : i < x.n
  rdi : s.regs.rdi.toBitVec = At x.P (x.f + i)
  r8 : s.regs.r8.toBitVec = ~~~(pcAt x.W (x.f + i)).g0
  r9 : s.regs.r9.toBitVec = ~~~(pcAt x.W (x.f + i)).g1
  r10 : s.regs.r10.toBitVec = ~~~(pcAt x.W (x.f + i)).g2
  r11 : s.regs.r11.toBitVec = ~~~(pcAt x.W (x.f + i)).g3
  r13 : s.regs.r13.toBitVec.toNat = b

/-- What stands beside the words. -/
def Side (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - 8 - lo.toNat) ∗ R))

def cuts (x : BelowA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lvl_nf_below" | .p .. => "lvl_nf_below__p" | .q .. => "lvl_nf_below__q" | .n .. => "lvl_nf_below__n"
  pre
    | .entry => fun s => s = t
    | .p i b => fun s => Regs t s ∧ i ≤ x.n ∧ s.regs.rdi.toBitVec = At x.P (x.f + i) ∧ s.regs.r13.toBitVec.toNat = b ∧
        belowL (pcs x.W x.g x.m) (pcs x.W (x.f + i) (x.n - i)) b = x.ans
    | .q i j b => fun s => Regs t s ∧ Turn x i b s ∧ j ≤ x.m ∧ s.regs.rax.toBitVec = At x.P (x.g + j) ∧ go x i j b = x.ans
    | .n i j b => fun s => Regs t s ∧ Turn x i b s ∧ j < x.m ∧ s.regs.rax.toBitVec = At x.P (x.g + j) ∧ go x i (j + 1) b = x.ans
  mem
    | .entry => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((x.P ↦₆₄* x.W) ∗ R)))
    | _ => fun _ => Satisfies ((x.P ↦₆₄* x.W) ∗ Side lo R ra t)
  meas
    | .entry => fun _ => (x.n + 1) * (2 * x.m + 4)
    | .p i _ => fun _ => (x.n - i) * (2 * x.m + 4)
    | .q i j _ => fun _ => (x.n - (i + 1)) * (2 * x.m + 4) + (2 * (x.m - j) + 2)
    | .n i j _ => fun _ => (x.n - (i + 1)) * (2 * x.m + 4) + (2 * (x.m - j) + 1)

/-- What a call gives. -/
structure Env (x : BelowA) (lo : BitVec 64) (t : MachineData) : Prop where
  args : belowC.args x t.noMem
  df : t.df = false
  area : StackArea lo t.regs.rsp.toBitVec
  room : lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat
  top : t.regs.rsp.toBitVec.toNat + 8 < 2 ^ 64

theorem Env.cell {x : BelowA} {lo : BitVec 64} {t : MachineData} (h : Env x lo t) : WrOK (t.regs.rsp.toBitVec - 8#64) 16 := by
  have h1 := h.room
  have h2 := h.top
  refine h.area.2.2.within ?_
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- The area with its highest cell apart. -/
theorem area_cell {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) : memRegion lo (r.toNat - lo.toNat) = memRegion lo (r.toNat - 8 - lo.toNat) ∗ memRegion (r - 8#64) 8 := by
  have hr := r.isLt
  rw [show r.toNat - lo.toNat = (r.toNat - 8 - lo.toNat) + 8 by lia, memRegion_split lo _ _ (by lia)]
  congr 2
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem side_eq {lo : BitVec 64} {R : SepProp} {ra : Int64} {t s : MachineData} (h : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) :
    Side lo R ra t = ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - 8 - lo.toNat) ∗ R)) := by
  unfold Side; rw [h, show t.regs.rsp.toBitVec - 8#64 + 8#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-! The answer's steps. -/

section steps
variable {x : BelowA} {i j b : Nat}

omit [XHost]

theorem go_end : go x i x.m b = some (false, b) := by unfold go; rw [Nat.sub_self, pcs_zero]; rfl

theorem go_out (hj : j < x.m) : go x i j 0 = none := by
  unfold go; rw [show x.m - j = (x.m - (j + 1)) + 1 by lia, pcs_succ]; rfl

theorem go_no (hj : j < x.m) (hb : 0 < b) (h : (pcAt x.W (x.f + i)).below (pcAt x.W (x.g + j)) = false) : go x i j b = go x i (j + 1) (b - 1) := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by lia⟩
  unfold go; rw [show x.m - j = (x.m - (j + 1)) + 1 by lia, pcs_succ, belowOne, h]
  rfl

theorem go_yes (hj : j < x.m) (hb : 0 < b) (h : (pcAt x.W (x.f + i)).below (pcAt x.W (x.g + j)) = true) :
    go x i j b = belowL (pcs x.W x.g x.m) (pcs x.W (x.f + (i + 1)) (x.n - (i + 1))) (b - 1) := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by lia⟩
  unfold go; rw [show x.m - j = (x.m - (j + 1)) + 1 by lia, pcs_succ, belowOne, h]
  rfl

end steps

section regions

variable {k : Nat} (hk : XInfixAt code k) (x : BelowA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (hE : Env x lo t)
include hk hE

omit hk in
/-- The return. -/
theorem ret (s : MachineData) (hr : Regs t s) (st : MachineData) (h1 : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (h2 : st.df = false)
    (h3 : st.regs.rbx = t.regs.rbx) (h4 : st.regs.rbp = s.regs.rbp) (h5 : st.regs.r12 = s.regs.r12) (h6 : st.regs.r14 = s.regs.r14) (h7 : st.regs.r15 = s.regs.r15)
    (h : match x.ans with
      | none => st.regs.rax.toBitVec = 0#64
      | some (r, b') => st.regs.rax.toBitVec = BitVec.ofNat 64 (1 + r.toNat) ∧ st.regs.r13.toBitVec.toNat = b')
    (hm : st.dmem ⊨ (x.P ↦₆₄* x.W) ∗ Side lo R ra t) : belowC.Out x lo R ra t ⟨st, ra⟩ := by
  have := hE.room
  refine Proc.out_ret () (by lia) hE.top h1 h2 ⟨h3, h4.trans hr.rbp, h6.trans hr.r14, h7.trans hr.r15⟩ ⟨h5.trans hr.r12, h⟩ (Satisfies.mono ?_ hm)
  unfold Side
  rw [area_cell hE.room]
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (pointsTo64_memRegion (t.regs.rsp.toBitVec - 8#64) t.regs.rbx.toBitVec))))
  show _ = _ ∗ ((_ ∗ _) ∗ ((x.P ↦₆₄* x.W) ∗ R))
  ac_rfl

theorem r_entry : (cuts x lo R ra t).Region (belowC.Out x lo R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨a0, a1, a2, a3, a4, a6, a7, a5⟩ := id hE.args
  have hc := hE.cell
  rw [area_cell hE.room]
  xrun hk
  xcut (.p 0 x.b)
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hE.df⟩, Nat.zero_le _, a1, a5, rfl⟩
  · unfold Side
    xsep hm
  · show (x.n - 0) * (2 * x.m + 4) < (x.n + 1) * (2 * x.m + 4)
    exact Nat.mul_lt_mul_of_pos_right (by lia) (by lia)

omit hk hE in
/-- One round's bound. -/
theorem round {n i c : Nat} (h : i < n) : (n - i) * c = (n - (i + 1)) * c + c := by
  rw [show n - i = (n - (i + 1)) + 1 by lia, Nat.succ_mul]

/-- The next piece of the first list, or its end. -/
theorem r_p (i b : Nat) : (cuts x lo R ra t).Region (belowC.Out x lo R ra t) (.p i b) := by
  xenter hk
  obtain ⟨hr, hi, hdi, h13, hrun⟩ := hpre
  obtain ⟨hP, a1, a2, a3, a4, a6, a7, a5⟩ := id hE.args
  have hsi : s.regs.rsi.toBitVec = At x.P (x.f + x.n) := by rw [hr.rsi]; exact a2
  have hdx : s.regs.rdx.toBitVec = At x.P x.g := by rw [hr.rdx]; exact a3
  have hc := hE.cell
  rw [← hr.rsp] at hc
  have hrd : i < x.n → RdOK s.regs.rdi.toBitVec 40 := fun h => piece_rd (n := 5200) (RdOK.of_wr hP.wr) hdi (by lia)
  have heq : s.regs.rdi.toBitVec = s.regs.rsi.toBitVec ↔ i = x.n := by
    rw [hdi, hsi, At_inj hP.top (by lia) (by lia)]; lia
  rcases Nat.lt_or_ge i x.n with hlt | hge
  · have hne : s.regs.rdi.toBitVec ≠ s.regs.rsi.toBitVec := fun h => by have := heq.mp h; lia
    have hrd := hrd hlt
    have hl := hP.len
    obtain ⟨r0, r1, r2, r3, -, -, -⟩ := pcAt_rd (F := Side lo R ra t) (W := x.W) hdi (by lia) (by lia)
    xrun hk
    xcut (.q i 0 b)
    · refine ⟨⟨hr.rsp, hr.rsi, hr.rdx, hr.rcx, hr.rbp, hr.r12, hr.r14, hr.r15, hr.df⟩, ⟨hlt, hdi, rfl, rfl, rfl, rfl, h13⟩, Nat.zero_le _, hdx, ?_⟩
      rw [← hrun, show x.n - i = (x.n - (i + 1)) + 1 by lia, pcs_succ]
      rfl
    · exact hm
    · show (x.n - (i + 1)) * (2 * x.m + 4) + (2 * (x.m - 0) + 2) < (x.n - i) * (2 * x.m + 4)
      rw [round hlt]; lia
  · have he : s.regs.rdi.toBitVec = s.regs.rsi.toBitVec := heq.mpr (by lia)
    rw [side_eq hr.rsp]
    xrun hk
    xend
    refine ret x lo R ra t hE s hr _ ?_ hr.df rfl rfl rfl rfl rfl ?_ ?_
    · show s.regs.rsp.toBitVec + 16#64 = _
      rw [hr.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [← hrun, show x.n - i = 0 by lia, pcs_zero]
      exact ⟨rfl, h13⟩
    · rw [side_eq hr.rsp]; exact hm

set_option maxHeartbeats 1000000 in
/-- The comparison with a piece of the second list. -/
theorem r_q (i j b : Nat) : (cuts x lo R ra t).Region (belowC.Out x lo R ra t) (.q i j b) := by
  xenter hk
  obtain ⟨hr, hT, hj, hax, hrun⟩ := hpre
  obtain ⟨hP, a1, a2, a3, a4, a6, a7, a5⟩ := id hE.args
  have hcx : s.regs.rcx.toBitVec = At x.P (x.g + x.m) := by rw [hr.rcx]; exact a4
  have hc := hE.cell
  rw [← hr.rsp] at hc
  have hl := hP.len
  have heq : s.regs.rax.toBitVec = s.regs.rcx.toBitVec ↔ j = x.m := by
    rw [hax, hcx, At_inj hP.top (by lia) (by lia)]; lia
  have hlt := hT.lt
  have h13 := hT.r13
  have hend : ∀ (st : MachineData), st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 → st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 := fun st h => by
    rw [h, hr.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [side_eq hr.rsp]
  rcases Nat.lt_or_ge j x.m with hjm | hge
  · have hne : s.regs.rax.toBitVec ≠ s.regs.rcx.toBitVec := fun h => by have := heq.mp h; lia
    have hrd := piece_rd (n := 5200) (RdOK.of_wr hP.wr) hax (by lia)
    have hrd1 := piece_rd (n := 5200) (RdOK.of_wr hP.wr) hT.rdi (by lia)
    obtain ⟨r0, r1, r2, r3, r4, r5, -⟩ := pcAt_rd (F := ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗
      (memRegion lo (t.regs.rsp.toBitVec.toNat - 8 - lo.toNat) ∗ R))) (W := x.W) hax (by lia) (by lia)
    obtain ⟨-, -, -, -, q4, q5, -⟩ := pcAt_rd (F := ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗
      (memRegion lo (t.regs.rsp.toBitVec.toNat - 8 - lo.toNat) ∗ R))) (W := x.W) hT.rdi (by lia) (by lia)
    have bx := pcAt_x x.W (x.f + i); have bk := pcAt_k x.W (x.f + i); have cx := pcAt_x x.W (x.g + j); have ck := pcAt_k x.W (x.g + j)
    have hn : ∀ c : s.regs.r13.toBitVec.ult 1#64 = false, 0 < b ∧ (s.regs.r13.toBitVec - 1#64).toNat = b - 1 := fun c => by
      have : ¬ s.regs.r13.toBitVec.toNat < 1 := by simpa [BitVec.ult] using c
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 1 ≤ _; lia), h13]
      exact ⟨by lia, rfl⟩
    have mn : (x.n - (i + 1)) * (2 * x.m + 4) + (2 * (x.m - j) + 1) < (x.n - (i + 1)) * (2 * x.m + 4) + (2 * (x.m - j) + 2) := by lia
    have mp : (x.n - (i + 1)) * (2 * x.m + 4) < (x.n - (i + 1)) * (2 * x.m + 4) + (2 * (x.m - j) + 2) := by lia
    have hr' : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.regs.rsi = s.regs.rsi → s'.regs.rdx = s.regs.rdx → s'.regs.rcx = s.regs.rcx → s'.regs.rbp = s.regs.rbp →
        s'.regs.r12 = s.regs.r12 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df → Regs t s' := fun s' c1 c2 c3 c4 c5 c6 c7 c8 c9 =>
      ⟨by rw [c1]; exact hr.rsp, c2.trans hr.rsi, c3.trans hr.rdx, c4.trans hr.rcx, c5.trans hr.rbp, c6.trans hr.r12, c7.trans hr.r14, c8.trans hr.r15, c9.trans hr.df⟩
    have ha40 : At x.P (x.f + i) + 40#64 = At x.P (x.f + (i + 1)) := At_succ _ _
    xrun hk
    ·
      obtain ⟨hb, hb1⟩ := hn (by assumption)
      xcut (.n i j (b - 1))
      · exact ⟨hr' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hlt, hT.rdi, hT.r8, hT.r9, hT.r10, hT.r11, hb1⟩, hjm, hax, (go_no hjm hb (below_no0 hT.r8 (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain ⟨hb, hb1⟩ := hn (by assumption)
      xcut (.n i j (b - 1))
      · exact ⟨hr' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hlt, hT.rdi, hT.r8, hT.r9, hT.r10, hT.r11, hb1⟩, hjm, hax, (go_no hjm hb (below_no1 hT.r9 (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain ⟨hb, hb1⟩ := hn (by assumption)
      xcut (.n i j (b - 1))
      · exact ⟨hr' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hlt, hT.rdi, hT.r8, hT.r9, hT.r10, hT.r11, hb1⟩, hjm, hax, (go_no hjm hb (below_no2 hT.r10 (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain ⟨hb, hb1⟩ := hn (by assumption)
      xcut (.n i j (b - 1))
      · exact ⟨hr' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hlt, hT.rdi, hT.r8, hT.r9, hT.r10, hT.r11, hb1⟩, hjm, hax, (go_no hjm hb (below_no3 hT.r11 (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain ⟨hb, hb1⟩ := hn (by assumption)
      xcut (.n i j (b - 1))
      · exact ⟨hr' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hlt, hT.rdi, hT.r8, hT.r9, hT.r10, hT.r11, hb1⟩, hjm, hax, (go_no hjm hb (below_nox bx cx (by assumption) (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain ⟨hb, hb1⟩ := hn (by assumption)
      xcut (.n i j (b - 1))
      · exact ⟨hr' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hlt, hT.rdi, hT.r8, hT.r9, hT.r10, hT.r11, hb1⟩, hjm, hax, (go_no hjm hb (below_nok' bx cx bk ck (by assumption) (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      have h0 : b = 0 := by
        have hb0 : s.regs.r13.toBitVec.ult 1#64 = true := by assumption
        have : s.regs.r13.toBitVec.toNat < 1 := by simpa [BitVec.ult] using hb0
        lia
      subst h0
      xrun hk
      xend
      refine ret x lo R ra t hE s hr _ (hend _ rfl) hr.df rfl rfl rfl rfl rfl ?_ ?_
      · rw [← hrun, go_out hjm]
      · rw [side_eq hr.rsp]; exact hm
    ·
      obtain ⟨hb, hb1⟩ := hn (by assumption)
      xcut (.n i j (b - 1))
      · exact ⟨hr' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hlt, hT.rdi, hT.r8, hT.r9, hT.r10, hT.r11, hb1⟩, hjm, hax, (go_no hjm hb (below_nok bx cx bk ck (by assumption) (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain ⟨hb, hb1⟩ := hn (by assumption)
      xcut (.p (i + 1) (b - 1))
      · refine ⟨hr' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hlt, ?_, hb1, (go_yes hjm hb (below_yes hT.r8 hT.r9 hT.r10 hT.r11 bx cx bk ck (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))).symm.trans hrun⟩
        show s.regs.rdi.toBitVec + 40#64 = _
        rw [hT.rdi]; exact ha40
      · rw [side_eq hr.rsp]; exact hm
      · exact mp
    ·
      obtain ⟨hb, hb1⟩ := hn (by assumption)
      xcut (.p (i + 1) (b - 1))
      · refine ⟨hr' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hlt, ?_, hb1, (go_yes hjm hb (below_yes' hT.r8 hT.r9 hT.r10 hT.r11 bx cx bk ck (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))).symm.trans hrun⟩
        show s.regs.rdi.toBitVec + 40#64 = _
        rw [hT.rdi]; exact ha40
      · rw [side_eq hr.rsp]; exact hm
      · exact mp
  ·
    have hjm : j = x.m := by lia
    have he : s.regs.rax.toBitVec = s.regs.rcx.toBitVec := heq.mpr hjm
    subst hjm
    xrun hk
    xend
    refine ret x lo R ra t hE s hr _ (hend _ rfl) hr.df rfl rfl rfl rfl rfl ?_ ?_
    · rw [← hrun, go_end]
      exact ⟨rfl, h13⟩
    · rw [side_eq hr.rsp]; exact hm

/-- On to the next piece of the second list. -/
theorem r_n (i j b : Nat) : (cuts x lo R ra t).Region (belowC.Out x lo R ra t) (.n i j b) := by
  xenter hk
  obtain ⟨hr, hT, hj, hax, hrun⟩ := hpre
  xrun hk
  xcut (.q i (j + 1) b)
  · refine ⟨⟨hr.rsp, hr.rsi, hr.rdx, hr.rcx, hr.rbp, hr.r12, hr.r14, hr.r15, hr.df⟩, ⟨hT.lt, hT.rdi, hT.r8, hT.r9, hT.r10, hT.r11, hT.r13⟩, hj, ?_, hrun⟩
    show s.regs.rax.toBitVec + 40#64 = _
    rw [hax]; exact At_succ _ _
  · exact hm
  · show (x.n - (i + 1)) * (2 * x.m + 4) + (2 * (x.m - (j + 1)) + 2) < (x.n - (i + 1)) * (2 * x.m + 4) + (2 * (x.m - j) + 1)
    lia

end regions

/-- **`lvl_nf_below` meets its contract.** -/
theorem below_meets {k : Nat} (hk : XInfixAt code k) : belowC.Meets (Kraken.Labels.label! "lvl_nf_below") := by
  intro x lo R ra t hdf har hroom htop hargs hm
  have hE : Env x lo t := ⟨hargs, hdf, har, hroom, htop⟩
  exact (cuts x lo R ra t).runs_label (fun c => match c with
    | .entry => r_entry hk x lo R ra t hE
    | .p i b => r_p hk x lo R ra t hE i b
    | .q i j b => r_q hk x lo R ra t hE i j b
    | .n i j b => r_n hk x lo R ra t hE i j b) .entry rfl rfl hm

end Below

end ConLecheX86.F2.Prove.Lvl.Nf
