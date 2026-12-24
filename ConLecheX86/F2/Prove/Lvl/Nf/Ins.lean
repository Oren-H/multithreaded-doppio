import ConLecheX86.F2.Prove.Lvl.Nf.Below
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Level.Nf

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-- The piece that is put in. -/
def InsA.e (x : InsA) : Piece := pcAt x.W (x.s + x.n)

/-- The answer. -/
def InsA.ans (x : InsA) : Option (List Piece × Nat) := ins (pcs x.W x.s x.n) x.e x.b

namespace Ins
open Below (Side side_eq area_cell)

inductive Cut
  | entry
  | one (i b : Nat)
  | oneN (i b : Nat)
  | old (i j b : Nat) (V : List (BitVec 64))
  | stay (i j b : Nat) (V : List (BitVec 64))

/-- The answer from the comparison of `e` with the pieces from `i` on. -/
def go1 (x : InsA) (i b : Nat) : Option (List Piece × Nat) :=
  match insOne x.e (pcs x.W (x.s + i) (x.n - i)) b with
  | none => none
  | some (true, b') => some (pcs x.W x.s x.n, b')
  | some (false, b') => insTwo x.e (pcs x.W x.s x.n) b'

/-- The answer where `K` is kept and the pieces from `i` on are still to be compared with `e`. -/
def go2 (x : InsA) (K : List Piece) (i b : Nat) : Option (List Piece × Nat) :=
  (insTwo x.e (pcs x.W (x.s + i) (x.n - i)) b).map fun r => (K ++ r.1, r.2)

section steps
variable {x : InsA} {i b : Nat} {K : List Piece}

theorem go1_end : go1 x x.n b = go2 x [] 0 b := by
  unfold go1 go2
  rw [Nat.sub_self, pcs_zero, Nat.sub_zero, Nat.add_zero]
  show insTwo x.e (pcs x.W x.s x.n) b = _
  cases insTwo x.e (pcs x.W x.s x.n) b <;> rfl

theorem go1_out (hi : i < x.n) : go1 x i 0 = none := by
  unfold go1; rw [show x.n - i = (x.n - (i + 1)) + 1 by omega, pcs_succ]; rfl

theorem go1_no (hi : i < x.n) (hb : 0 < b) (h : x.e.below (pcAt x.W (x.s + i)) = false) : go1 x i b = go1 x (i + 1) (b - 1) := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  unfold go1; rw [show x.n - i = (x.n - (i + 1)) + 1 by omega, pcs_succ, insOne, h]
  rfl

theorem go1_yes (hi : i < x.n) (hb : 0 < b) (h : x.e.below (pcAt x.W (x.s + i)) = true) : go1 x i b = some (pcs x.W x.s x.n, b - 1) := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  unfold go1; rw [show x.n - i = (x.n - (i + 1)) + 1 by omega, pcs_succ, insOne, h]
  rfl

theorem go2_end : go2 x K x.n b = some (K ++ [x.e], b) := by unfold go2; rw [Nat.sub_self, pcs_zero]; rfl

theorem go2_out (hi : i < x.n) : go2 x K i 0 = none := by
  unfold go2; rw [show x.n - i = (x.n - (i + 1)) + 1 by omega, pcs_succ]; rfl

theorem go2_gone (hi : i < x.n) (hb : 0 < b) (h : (pcAt x.W (x.s + i)).below x.e = true) : go2 x K i b = go2 x K (i + 1) (b - 1) := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  unfold go2; rw [show x.n - i = (x.n - (i + 1)) + 1 by omega, pcs_succ, insTwo, Nat.add_sub_cancel, Nat.add_assoc]
  cases insTwo x.e (pcs x.W (x.s + (i + 1)) (x.n - (i + 1))) b with
  | none => rfl
  | some r => simp only [Option.map_some, h, ite_true]

theorem go2_stay (hi : i < x.n) (hb : 0 < b) (h : (pcAt x.W (x.s + i)).below x.e = false) : go2 x K i b = go2 x (K ++ [pcAt x.W (x.s + i)]) (i + 1) (b - 1) := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  unfold go2; rw [show x.n - i = (x.n - (i + 1)) + 1 by omega, pcs_succ, insTwo, Nat.add_sub_cancel, Nat.add_assoc]
  cases insTwo x.e (pcs x.W (x.s + (i + 1)) (x.n - (i + 1))) b with
  | none => rfl
  | some r => simp only [Option.map_some, h, Bool.false_eq_true, ite_false, List.append_assoc, List.singleton_append]

end steps

variable [XHost]

/-- The registers that no step changes. -/
structure Regs (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64
  rdi : s.regs.rdi = t.regs.rdi
  rsi : s.regs.rsi = t.regs.rsi
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false

/-- `e` in the registers, its set turned round. -/
structure Turn (x : InsA) (b : Nat) (s : MachineData) : Prop where
  r8 : s.regs.r8.toBitVec = ~~~x.e.g0
  r9 : s.regs.r9.toBitVec = ~~~x.e.g1
  r10 : s.regs.r10.toBitVec = ~~~x.e.g2
  r11 : s.regs.r11.toBitVec = ~~~x.e.g3
  rbx : BitVec.setWidth 32 s.regs.rbx.toBitVec = BitVec.ofNat 32 x.e.x
  r13 : s.regs.r13.toBitVec.toNat = b

/-- `e` in the registers, and the memory of the second pass: `V` stands for `W`, whose first `j` places are filled anew. -/
structure Pass (x : InsA) (i j b : Nat) (V : List (BitVec 64)) (s : MachineData) : Prop where
  ji : j ≤ i
  rax : s.regs.rax.toBitVec = At x.P (x.s + i)
  rcx : s.regs.rcx.toBitVec = At x.P (x.s + j)
  r8 : s.regs.r8.toBitVec = x.e.g0
  r9 : s.regs.r9.toBitVec = x.e.g1
  r10 : s.regs.r10.toBitVec = x.e.g2
  r11 : s.regs.r11.toBitVec = x.e.g3
  rbx : BitVec.setWidth 32 s.regs.rbx.toBitVec = BitVec.ofNat 32 x.e.x
  r13 : s.regs.r13.toBitVec.toNat = b
  low : SameBelow (5 * x.s) x.W V
  high : ∀ m, i ≤ m → m ≤ x.n → pcAt V (x.s + m) = pcAt x.W (x.s + m)

def cuts (x : InsA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lvl_nf_ins" | .one .. => "lvl_nf_ins__one" | .oneN .. => "lvl_nf_ins__one_n" | .old .. => "lvl_nf_ins__old" | .stay .. => "lvl_nf_ins__stay"
  pre
    | .entry => fun s => s = t
    | .one i b => fun s => Regs t s ∧ Turn x b s ∧ i ≤ x.n ∧ s.regs.rax.toBitVec = At x.P (x.s + i) ∧ go1 x i b = x.ans
    | .oneN i b => fun s => Regs t s ∧ Turn x b s ∧ i < x.n ∧ s.regs.rax.toBitVec = At x.P (x.s + i) ∧ go1 x (i + 1) b = x.ans
    | .old i j b V => fun s => Regs t s ∧ Pass x i j b V s ∧ i ≤ x.n ∧ go2 x (pcs V x.s j) i b = x.ans
    | .stay i j b V => fun s => Regs t s ∧ Pass x i j b V s ∧ i < x.n ∧ go2 x (pcs V x.s j ++ [pcAt x.W (x.s + i)]) (i + 1) b = x.ans
  mem
    | .entry => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((x.P ↦₆₄* x.W) ∗ R)))
    | .one .. | .oneN .. => fun _ => Satisfies ((x.P ↦₆₄* x.W) ∗ Side lo R ra t)
    | .old _ _ _ V | .stay _ _ _ V => fun _ => Satisfies ((x.P ↦₆₄* V) ∗ Side lo R ra t)
  meas
    | .entry => fun _ => 4 * x.n + 10
    | .one i _ => fun _ => 2 * x.n + 4 + (2 * (x.n - i) + 2)
    | .oneN i _ => fun _ => 2 * x.n + 4 + (2 * (x.n - i) + 1)
    | .old i _ _ _ => fun _ => 2 * (x.n - i) + 2
    | .stay i _ _ _ => fun _ => 2 * (x.n - i) + 1

/-- What a call gives. -/
structure Env (x : InsA) (lo : BitVec 64) (t : MachineData) : Prop where
  args : insC.args x t.noMem
  df : t.df = false
  area : StackArea lo t.regs.rsp.toBitVec
  room : lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat
  top : t.regs.rsp.toBitVec.toNat + 8 < 2 ^ 64

theorem Env.cell {x : InsA} {lo : BitVec 64} {t : MachineData} (h : Env x lo t) : WrOK (t.regs.rsp.toBitVec - 8#64) 16 := by
  have h1 := h.room
  have h2 := h.top
  refine h.area.2.2.within ?_
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega), BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem Regs.of {t s s' : MachineData} (hr : Regs t s) (c1 : s'.regs.rsp = s.regs.rsp) (c2 : s'.regs.rdi = s.regs.rdi) (c3 : s'.regs.rsi = s.regs.rsi) (c5 : s'.regs.rbp = s.regs.rbp)
    (c6 : s'.regs.r12 = s.regs.r12) (c7 : s'.regs.r14 = s.regs.r14) (c8 : s'.regs.r15 = s.regs.r15) (c9 : s'.df = s.df) : Regs t s' :=
  ⟨by rw [c1]; exact hr.rsp, c2.trans hr.rdi, c3.trans hr.rsi, c5.trans hr.rbp, c6.trans hr.r12, c7.trans hr.r14, c8.trans hr.r15, c9.trans hr.df⟩

/-- The counter one less. -/
theorem less {r : BitVec 64} {b : Nat} (h13 : r.toNat = b) (c : r.ult 1#64 = false) : 0 < b ∧ (r - 1#64).toNat = b - 1 := by
  have : ¬ r.toNat < 1 := by simpa [BitVec.ult] using c
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 1 ≤ _; omega), h13]
  exact ⟨by omega, rfl⟩

theorem none_left {r : BitVec 64} {b : Nat} (h13 : r.toNat = b) (c : r.ult 1#64 = true) : b = 0 := by
  have : r.toNat < 1 := by simpa [BitVec.ult] using c
  omega

section regions

variable {k : Nat} (hk : XInfixAt code k) (x : InsA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (hE : Env x lo t)
include hk hE

omit hk in
/-- The return. -/
theorem ret (s : MachineData) (hr : Regs t s) (V : List (BitVec 64)) (hV : SameBelow (5 * x.s) x.W V) (st : MachineData) (h1 : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64)
    (h2 : st.df = false) (h3 : st.regs.rbx = t.regs.rbx) (h4 : st.regs.rbp = s.regs.rbp) (h5 : st.regs.r12 = s.regs.r12) (h6 : st.regs.r14 = s.regs.r14) (h7 : st.regs.r15 = s.regs.r15)
    (h : match x.ans with
      | none => st.regs.rax.toBitVec = 0#64
      | some (M, b') => st.regs.rax.toBitVec = At x.P (x.s + M.length) ∧ st.regs.r13.toBitVec.toNat = b' ∧ M.length ≤ x.n + 1 ∧ pcs V x.s M.length = M)
    (hm : st.dmem ⊨ (x.P ↦₆₄* V) ∗ Side lo R ra t) : insC.Out x lo R ra t ⟨st, ra⟩ := by
  have := hE.room
  refine Proc.out_ret V (by omega) hE.top (by rw [h1, hr.rsp]; bv_omega) h2 ⟨h3, h4.trans hr.rbp, h6.trans hr.r14, h7.trans hr.r15⟩ ⟨h5.trans hr.r12, hV, h⟩ (Satisfies.mono ?_ hm)
  unfold Side
  rw [area_cell hE.room]
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (pointsTo64_memRegion (t.regs.rsp.toBitVec - 8#64) t.regs.rbx.toBitVec))))
  show _ = _ ∗ ((_ ∗ _) ∗ ((x.P ↦₆₄* V) ∗ R))
  ac_rfl

theorem r_entry : (cuts x lo R ra t).Region (insC.Out x lo R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hP, a1, a2, a3, a4⟩ := id hE.args
  have hc := hE.cell
  have hl := hP.len
  have hrd := piece_rd (n := 5200) (RdOK.of_wr hP.wr) a2 a3
  rw [area_cell hE.room]
  obtain ⟨r0, r1, r2, r3, r4, -, -⟩ := pcAt_rd (F := Side lo R ra s) (W := x.W) a2 (by omega) (by omega)
  refine wpS_conseq (M' := Satisfies ((memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (memRegion lo (s.regs.rsp.toBitVec.toNat - 8 - lo.toNat) ∗ ((x.P ↦₆₄* x.W) ∗ R))))) ) (fun m hm => Satisfies.mono (Entails.of_eq (by ac_rfl)) hm) ?_
  xstep 2
  refine wpS_conseq (M' := Satisfies ((x.P ↦₆₄* x.W) ∗ Side lo R ra s)) (fun m hm => ?_) ?_
  · unfold Side; xsep hm
  xrun hk
  xcut (.one 0 x.b)
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hE.df⟩, ⟨rfl, rfl, rfl, rfl, by simp; rfl, a4⟩, Nat.zero_le _, a1, rfl⟩
  · exact hm
  · show 2 * x.n + 4 + (2 * (x.n - 0) + 2) < 4 * x.n + 10
    omega

set_option maxHeartbeats 1000000 in
/-- The comparison of `e` with a piece of the list. -/
theorem r_one (i b : Nat) : (cuts x lo R ra t).Region (insC.Out x lo R ra t) (.one i b) := by
  xenter hk
  obtain ⟨hr, hT, hi, hax, hrun⟩ := hpre
  obtain ⟨hP, a1, a2, a3, a4⟩ := id hE.args
  have hsi : s.regs.rsi.toBitVec = At x.P (x.s + x.n) := by rw [hr.rsi]; exact a2
  have hdi : s.regs.rdi.toBitVec = At x.P x.s := by rw [hr.rdi]; exact a1
  have hc := hE.cell
  rw [← hr.rsp] at hc
  have hl := hP.len
  have h13 := hT.r13
  have hbx := hT.rbx
  have heq : s.regs.rax.toBitVec = s.regs.rsi.toBitVec ↔ i = x.n := by
    rw [hax, hsi, At_inj hP.top (by omega) (by omega)]; omega
  have hrd1 := piece_rd (n := 5200) (RdOK.of_wr hP.wr) hsi (by omega)
  have q := pcAt_rd (F := ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗
      (memRegion lo (t.regs.rsp.toBitVec.toNat - 8 - lo.toNat) ∗ R))) (W := x.W) hsi (by omega) (by omega)
  rw [side_eq hr.rsp]
  rcases Nat.lt_or_ge i x.n with hin | hge
  · have hne : s.regs.rax.toBitVec ≠ s.regs.rsi.toBitVec := fun h => by have := heq.mp h; omega
    have hrd := piece_rd (n := 5200) (RdOK.of_wr hP.wr) hax (by omega)
    obtain ⟨r0, r1, r2, r3, r4, r5, -⟩ := pcAt_rd (F := ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗
      (memRegion lo (t.regs.rsp.toBitVec.toNat - 8 - lo.toNat) ∗ R))) (W := x.W) hax (by omega) (by omega)
    obtain ⟨-, -, -, -, -, q5, -⟩ := q
    have bx : x.e.x < 2 ^ 32 := pcAt_x x.W (x.s + x.n)
    have bk : x.e.k < 2 ^ 32 := pcAt_k x.W (x.s + x.n)
    have cx := pcAt_x x.W (x.s + i); have ck := pcAt_k x.W (x.s + i)
    have mn : 2 * x.n + 4 + (2 * (x.n - i) + 1) < 2 * x.n + 4 + (2 * (x.n - i) + 2) := by omega
    xstep 3
    · exact absurd (by assumption) hne
    xrun hk
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.oneN i (b - 1))
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hT.r8, hT.r9, hT.r10, hT.r11, hbx, hb1⟩, hin, hax, (go1_no hin hb (below_no0 hT.r8 (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.oneN i (b - 1))
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hT.r8, hT.r9, hT.r10, hT.r11, hbx, hb1⟩, hin, hax, (go1_no hin hb (below_no1 hT.r9 (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.oneN i (b - 1))
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hT.r8, hT.r9, hT.r10, hT.r11, hbx, hb1⟩, hin, hax, (go1_no hin hb (below_no2 hT.r10 (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.oneN i (b - 1))
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hT.r8, hT.r9, hT.r10, hT.r11, hbx, hb1⟩, hin, hax, (go1_no hin hb (below_no3 hT.r11 (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.oneN i (b - 1))
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hT.r8, hT.r9, hT.r10, hT.r11, hbx, hb1⟩, hin, hax, (go1_no hin hb (below_nox bx cx (by rw [← hbx]; assumption) (by rw [← hbx]; assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain rfl := none_left h13 (by assumption)
      xend
      refine ret x lo R ra t hE s hr x.W ⟨rfl, fun _ _ => rfl⟩ _ rfl hr.df rfl rfl rfl rfl rfl ?_ (by rw [side_eq hr.rsp]; exact hm)
      rw [← hrun, go1_out hin]
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.oneN i (b - 1))
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hT.r8, hT.r9, hT.r10, hT.r11, hbx, hb1⟩, hin, hax, (go1_no hin hb (below_nok bx cx bk ck (by rw [← hbx]; assumption) (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xend
      refine ret x lo R ra t hE s hr x.W ⟨rfl, fun _ _ => rfl⟩ _ rfl hr.df rfl rfl rfl rfl rfl ?_ (by rw [side_eq hr.rsp]; exact hm)
      rw [← hrun, go1_yes hin hb (below_yes hT.r8 hT.r9 hT.r10 hT.r11 bx cx bk ck (by assumption) (by assumption) (by assumption) (by assumption) (by rw [← hbx]; assumption) (by assumption))]
      exact ⟨by rw [pcs_length]; exact hsi, hb1, by rw [pcs_length]; omega, by rw [pcs_length]⟩
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.oneN i (b - 1))
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hT.r8, hT.r9, hT.r10, hT.r11, hbx, hb1⟩, hin, hax, (go1_no hin hb (below_nok' bx cx bk ck (by rw [← hbx]; assumption) (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact mn
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xend
      refine ret x lo R ra t hE s hr x.W ⟨rfl, fun _ _ => rfl⟩ _ rfl hr.df rfl rfl rfl rfl rfl ?_ (by rw [side_eq hr.rsp]; exact hm)
      rw [← hrun, go1_yes hin hb (below_yes' hT.r8 hT.r9 hT.r10 hT.r11 bx cx bk ck (by assumption) (by assumption) (by assumption) (by assumption) (by rw [← hbx]; assumption) (by rw [← hbx]; assumption) (by assumption))]
      exact ⟨by rw [pcs_length]; exact hsi, hb1, by rw [pcs_length]; omega, by rw [pcs_length]⟩
  ·
    have hin : i = x.n := by omega
    have he : s.regs.rax.toBitVec = s.regs.rsi.toBitVec := heq.mpr hin
    obtain ⟨q0, q1, q2, q3, -, -, -⟩ := q
    subst hin
    xstep 3
    rotate_left
    · rename_i h; rw [he, beq_self_eq_true] at h; cases h
    xrun hk
    xcut (.old 0 0 b x.W)
    · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨Nat.le_refl _, hdi, hdi, rfl, rfl, rfl, rfl, hbx, h13, ⟨rfl, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩, Nat.zero_le _, go1_end.symm.trans hrun⟩
    · rw [side_eq hr.rsp]; exact hm
    · show 2 * (x.n - 0) + 2 < 2 * x.n + 4 + _
      omega

/-- On to the next piece. -/
theorem r_oneN (i b : Nat) : (cuts x lo R ra t).Region (insC.Out x lo R ra t) (.oneN i b) := by
  xenter hk
  obtain ⟨hr, hT, hi, hax, hrun⟩ := hpre
  xrun hk
  xcut (.one (i + 1) b)
  · refine ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hT.r8, hT.r9, hT.r10, hT.r11, hT.rbx, hT.r13⟩, hi, ?_, hrun⟩
    show s.regs.rax.toBitVec + 40#64 = _
    rw [hax]; exact At_succ _ _
  · exact hm
  · show 2 * x.n + 4 + (2 * (x.n - (i + 1)) + 2) < 2 * x.n + 4 + (2 * (x.n - i) + 1)
    omega

/-- What the second pass is given of its memory. -/
theorem poolV {V : List (BitVec 64)} (hV : SameBelow (5 * x.s) x.W V) : V.length = 26000 := by
  obtain ⟨hP, -⟩ := id hE.args
  rw [hV.1]; exact hP.len

set_option maxHeartbeats 1000000 in
/-- The comparison of a piece of the list with `e`; at the list's end `e` is put behind what is kept. -/
theorem r_old (i j b : Nat) (V : List (BitVec 64)) : (cuts x lo R ra t).Region (insC.Out x lo R ra t) (.old i j b V) := by
  xenter hk
  obtain ⟨hr, hA, hi, hrun⟩ := hpre
  obtain ⟨hP, a1, a2, a3, a4⟩ := id hE.args
  have hsi : s.regs.rsi.toBitVec = At x.P (x.s + x.n) := by rw [hr.rsi]; exact a2
  have hc := hE.cell
  rw [← hr.rsp] at hc
  have hl := poolV hk x lo t hE hA.low
  have h13 := hA.r13
  have hbx := hA.rbx
  have hax := hA.rax
  have hji := hA.ji
  have heq : s.regs.rax.toBitVec = s.regs.rsi.toBitVec ↔ i = x.n := by
    rw [hax, hsi, At_inj hP.top (by omega) (by omega)]; omega
  have hrd1 := piece_rd (n := 5200) (RdOK.of_wr hP.wr) hsi (by omega)
  have q := pcAt_rd (F := ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗
      (memRegion lo (t.regs.rsp.toBitVec.toNat - 8 - lo.toNat) ∗ R))) (W := V) hsi (by omega) (by omega)
  rw [hA.high x.n hi (Nat.le_refl _)] at q
  rw [side_eq hr.rsp]
  rcases Nat.lt_or_ge i x.n with hin | hge
  · have hne : s.regs.rax.toBitVec ≠ s.regs.rsi.toBitVec := fun h => by have := heq.mp h; omega
    have hrd := piece_rd (n := 5200) (RdOK.of_wr hP.wr) hax (by omega)
    have r := pcAt_rd (F := ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗
      (memRegion lo (t.regs.rsp.toBitVec.toNat - 8 - lo.toNat) ∗ R))) (W := V) hax (by omega) (by omega)
    rw [hA.high i (Nat.le_refl _) hi] at r
    obtain ⟨r0, r1, r2, r3, r4, r5, -⟩ := r
    obtain ⟨-, -, -, -, -, q5, -⟩ := q
    have bx : x.e.x < 2 ^ 32 := pcAt_x x.W (x.s + x.n)
    have bk : x.e.k < 2 ^ 32 := pcAt_k x.W (x.s + x.n)
    have cx := pcAt_x x.W (x.s + i); have ck := pcAt_k x.W (x.s + i)
    have ms : 2 * (x.n - i) + 1 < 2 * (x.n - i) + 2 := by omega
    have mo : 2 * (x.n - (i + 1)) + 2 < 2 * (x.n - i) + 2 := by omega
    xstep 3
    · exact absurd (by assumption) hne
    xrun hk
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.stay i j (b - 1) V)
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hA.ji, hax, hA.rcx, hA.r8, hA.r9, hA.r10, hA.r11, hbx, hb1, hA.low, hA.high⟩, hin, (go2_stay hin hb (below_no0 rfl (by rw [BitVec.and_comm, ← hA.r8]; assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact ms
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.stay i j (b - 1) V)
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hA.ji, hax, hA.rcx, hA.r8, hA.r9, hA.r10, hA.r11, hbx, hb1, hA.low, hA.high⟩, hin, (go2_stay hin hb (below_no1 rfl (by rw [BitVec.and_comm, ← hA.r9]; assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact ms
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.stay i j (b - 1) V)
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hA.ji, hax, hA.rcx, hA.r8, hA.r9, hA.r10, hA.r11, hbx, hb1, hA.low, hA.high⟩, hin, (go2_stay hin hb (below_no2 rfl (by rw [BitVec.and_comm, ← hA.r10]; assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact ms
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.stay i j (b - 1) V)
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hA.ji, hax, hA.rcx, hA.r8, hA.r9, hA.r10, hA.r11, hbx, hb1, hA.low, hA.high⟩, hin, (go2_stay hin hb (below_no3 rfl (by rw [BitVec.and_comm, ← hA.r11]; assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact ms
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.stay i j (b - 1) V)
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hA.ji, hax, hA.rcx, hA.r8, hA.r9, hA.r10, hA.r11, hbx, hb1, hA.low, hA.high⟩, hin, (go2_stay hin hb (below_nox cx bx (by rw [← hbx, BEq.comm]; assumption) (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact ms
    ·
      obtain rfl := none_left h13 (by assumption)
      xend
      refine ret x lo R ra t hE s hr V hA.low _ rfl hr.df rfl rfl rfl rfl rfl ?_ (by rw [side_eq hr.rsp]; exact hm)
      rw [← hrun, go2_out hin]
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.stay i j (b - 1) V)
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hA.ji, hax, hA.rcx, hA.r8, hA.r9, hA.r10, hA.r11, hbx, hb1, hA.low, hA.high⟩, hin, (go2_stay hin hb (below_nok cx bx ck bk (by rw [← hbx]; exact Eq.symm (by assumption)) (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact ms
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.old (i + 1) j (b - 1) V)
      · refine ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨Nat.le_succ_of_le hA.ji, ?_, hA.rcx, hA.r8, hA.r9, hA.r10, hA.r11, hbx, hb1, hA.low, fun m h1 h2 => hA.high m (by omega) h2⟩, hin,
          (go2_gone hin hb (below_yes rfl rfl rfl rfl cx bx ck bk (by rw [BitVec.and_comm, ← hA.r8]; assumption) (by rw [BitVec.and_comm, ← hA.r9]; assumption) (by rw [BitVec.and_comm, ← hA.r10]; assumption) (by rw [BitVec.and_comm, ← hA.r11]; assumption) (by rw [← hbx]; exact Eq.symm (by assumption)) (by assumption))).symm.trans hrun⟩
        show s.regs.rax.toBitVec + 40#64 = _
        rw [hax]; exact At_succ _ _
      · rw [side_eq hr.rsp]; exact hm
      · exact mo
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.stay i j (b - 1) V)
      · exact ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hA.ji, hax, hA.rcx, hA.r8, hA.r9, hA.r10, hA.r11, hbx, hb1, hA.low, hA.high⟩, hin, (go2_stay hin hb (below_nok' cx bx ck bk (by rw [← hbx, BEq.comm]; assumption) (by assumption))).symm.trans hrun⟩
      · rw [side_eq hr.rsp]; exact hm
      · exact ms
    ·
      obtain ⟨hb, hb1⟩ := less h13 (by assumption)
      xcut (.old (i + 1) j (b - 1) V)
      · refine ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨Nat.le_succ_of_le hA.ji, ?_, hA.rcx, hA.r8, hA.r9, hA.r10, hA.r11, hbx, hb1, hA.low, fun m h1 h2 => hA.high m (by omega) h2⟩, hin,
          (go2_gone hin hb (below_yes' rfl rfl rfl rfl cx bx ck bk (by rw [BitVec.and_comm, ← hA.r8]; assumption) (by rw [BitVec.and_comm, ← hA.r9]; assumption) (by rw [BitVec.and_comm, ← hA.r10]; assumption) (by rw [BitVec.and_comm, ← hA.r11]; assumption) (by rw [← hbx, BEq.comm]; assumption) (by assumption) (by assumption))).symm.trans hrun⟩
        show s.regs.rax.toBitVec + 40#64 = _
        rw [hax]; exact At_succ _ _
      · rw [side_eq hr.rsp]; exact hm
      · exact mo
  ·
    have hin : i = x.n := by omega
    have he : s.regs.rax.toBitVec = s.regs.rsi.toBitVec := heq.mpr hin
    subst hin
    have hcx := hA.rcx
    have hke : ∀ V' : List (BitVec 64), pcs V' x.s j = pcs V x.s j → pcAt V' (x.s + j) = x.e → SameBelow (5 * x.s) x.W V' → ∀ (st : MachineData),
        st.regs.rax.toBitVec = s.regs.rcx.toBitVec + 40#64 → st.regs.r13 = s.regs.r13 → match x.ans with
        | none => st.regs.rax.toBitVec = 0#64
        | some (M, b') => st.regs.rax.toBitVec = At x.P (x.s + M.length) ∧ st.regs.r13.toBitVec.toNat = b' ∧ M.length ≤ x.n + 1 ∧ pcs V' x.s M.length = M := by
      intro V' h1 h2 _ st h3 h4
      rw [← hrun, go2_end]
      have hlen : (pcs V x.s j ++ [x.e]).length = j + 1 := by rw [List.length_append, pcs_length]; rfl
      refine ⟨?_, by rw [h4]; exact h13, by rw [hlen]; omega, ?_⟩
      · rw [h3, hcx, hlen]; exact At_succ _ _
      · rw [hlen, pcs_last, h1, h2]
    rcases Nat.lt_or_ge j x.n with hjn | hjn
    · have hne : s.regs.rsi.toBitVec ≠ s.regs.rcx.toBitVec := fun h => by
        rw [hsi, hcx, At_inj hP.top (by omega) (by omega)] at h; omega
      have hwr := piece_wr (n := 5200) hP.wr hcx (by omega)
      obtain ⟨V1, V2, V3, V4, ⟨g0, w0⟩, ⟨g1, w1⟩, ⟨g2, w2⟩, ⟨g3, w3⟩, ⟨g4, w4⟩⟩ := mv_steps (F := ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗
      (memRegion lo (t.regs.rsp.toBitVec.toNat - 8 - lo.toNat) ∗ R))) (W := V) hsi hcx (by omega) (by omega) (by omega)
      xstep 3
      rotate_left
      · rename_i h; rw [he, beq_self_eq_true] at h; cases h
      intro m0 hm0
      xgoto hk hm0
      xstep 3
      · exact absurd (by assumption) hne
      xrun hk
      xend
      have hlow : SameBelow (5 * x.s) x.W (mv V (x.s + j) (x.s + x.n)) := ⟨(length_mv _ _ _).trans hA.low.1, fun w hw => (getD_mv (Or.inl (by omega))).trans (hA.low.2 w hw)⟩
      refine ret x lo R ra t hE s hr _ hlow _ rfl hr.df rfl rfl rfl rfl rfl (hke _ ?_ ?_ hlow _ rfl rfl) (by rw [side_eq hr.rsp]; exact hm)
      · exact pcs_congr fun w _ h2 => getD_mv (Or.inl (by omega))
      · rw [pcAt_mv (by omega)]; exact hA.high x.n (Nat.le_refl _) (Nat.le_refl _)
    · have hjn : j = x.n := by omega
      have he2 : s.regs.rsi.toBitVec = s.regs.rcx.toBitVec := by rw [hsi, hcx, hjn]
      xstep 3
      rotate_left
      · rename_i h; rw [he, beq_self_eq_true] at h; cases h
      intro m0 hm0
      xgoto hk hm0
      xstep 3
      rotate_left
      · rename_i h; rw [he2, beq_self_eq_true] at h; cases h
      xrun hk
      xend
      refine ret x lo R ra t hE s hr V hA.low _ rfl hr.df rfl rfl rfl rfl rfl (hke V rfl ?_ hA.low _ rfl rfl) (by rw [side_eq hr.rsp]; exact hm)
      rw [hjn]; exact hA.high x.n (Nat.le_refl _) (Nat.le_refl _)

set_option maxHeartbeats 1000000 in
theorem r_stay (i j b : Nat) (V : List (BitVec 64)) : (cuts x lo R ra t).Region (insC.Out x lo R ra t) (.stay i j b V) := by
  xenter hk
  obtain ⟨hr, hA, hin, hrun⟩ := hpre
  obtain ⟨hP, a1, a2, a3, a4⟩ := id hE.args
  have hl := poolV hk x lo t hE hA.low
  have hax := hA.rax
  have hcx := hA.rcx
  have hji := hA.ji
  have ms : 2 * (x.n - (i + 1)) + 2 < 2 * (x.n - i) + 1 := by omega
  have hi1 : s.regs.rax.toBitVec + 40#64 = At x.P (x.s + (i + 1)) := by rw [hax]; exact At_succ _ _
  have hj1 : s.regs.rcx.toBitVec + 40#64 = At x.P (x.s + (j + 1)) := by rw [hcx]; exact At_succ _ _
  rcases Nat.lt_or_ge j i with hlt | hge
  · have hne : s.regs.rax.toBitVec ≠ s.regs.rcx.toBitVec := fun h => by
      rw [hax, hcx, At_inj hP.top (by omega) (by omega)] at h; omega
    have hrd := piece_rd (n := 5200) (RdOK.of_wr hP.wr) hax (by omega)
    have hwr := piece_wr (n := 5200) hP.wr hcx (by omega)
    obtain ⟨V1, V2, V3, V4, ⟨g0, w0⟩, ⟨g1, w1⟩, ⟨g2, w2⟩, ⟨g3, w3⟩, ⟨g4, w4⟩⟩ := mv_steps (F := Side lo R ra t) (W := V) hax hcx (by omega) (by omega) (by omega)
    xstep 3
    · exact absurd (by assumption) hne
    xrun hk
    xcut (.old (i + 1) (j + 1) b (mv V (x.s + j) (x.s + i)))
    · refine ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨by omega, hi1, hj1, hA.r8, hA.r9, hA.r10, hA.r11, hA.rbx, hA.r13,
        ⟨(length_mv _ _ _).trans hA.low.1, fun w hw => (getD_mv (Or.inl (by omega))).trans (hA.low.2 w hw)⟩, fun m h1 h2 => ?_⟩, hin, ?_⟩
      · rw [pcAt_mv_ne (by omega)]; exact hA.high m (by omega) h2
      · rw [← hrun, pcs_last, pcAt_mv (by omega), hA.high i (Nat.le_refl _) (by omega), pcs_congr (W' := mv V (x.s + j) (x.s + i)) (W := V) fun w _ h2 => getD_mv (Or.inl (by omega))]
    · exact hm
    · exact ms
  · have hij : j = i := by omega
    have he : s.regs.rax.toBitVec = s.regs.rcx.toBitVec := by rw [hax, hcx, hij]
    xstep 3
    rotate_left
    · rename_i h; rw [he, beq_self_eq_true] at h; cases h
    xrun hk
    xcut (.old (i + 1) (j + 1) b V)
    · refine ⟨hr.of rfl rfl rfl rfl rfl rfl rfl rfl, ⟨by omega, hi1, hj1, hA.r8, hA.r9, hA.r10, hA.r11, hA.rbx, hA.r13, hA.low, fun m h1 h2 => hA.high m (by omega) h2⟩, hin, ?_⟩
      rw [← hrun, pcs_last, hij, hA.high i (Nat.le_refl _) (by omega)]
    · exact hm
    · exact ms

end regions

/-- **`lvl_nf_ins` meets its contract.** -/
theorem ins_meets {k : Nat} (hk : XInfixAt code k) : insC.Meets (Kraken.Labels.label! "lvl_nf_ins") := by
  intro x lo R ra t hdf har hroom htop hargs hm
  have hE : Env x lo t := ⟨hargs, hdf, har, hroom, htop⟩
  exact (cuts x lo R ra t).runs_label (fun c => match c with
    | .entry => r_entry hk x lo R ra t hE
    | .one i b => r_one hk x lo R ra t hE i b
    | .oneN i b => r_oneN hk x lo R ra t hE i b
    | .old i j b V => r_old hk x lo R ra t hE i j b V
    | .stay i j b V => r_stay hk x lo R ra t hE i j b V) .entry rfl rfl hm

end Ins

end ConLecheX86.F2.Prove.Lvl.Nf
