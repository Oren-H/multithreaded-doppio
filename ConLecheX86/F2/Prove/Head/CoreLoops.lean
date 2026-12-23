import ConLecheX86.F2.Prove.Head.CoreStart
import ConLecheX86.F2.Prove.Head.ArmCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open WmCode (code_wm_core)

namespace CoreL

/-- The registers that the loops do not change. -/
structure Rl (s0 s : MachineData) : Prop where
  rbx : s.regs.rbx = s0.regs.rbx
  rbp : s.regs.rbp = s0.regs.rbp
  rsp : s.regs.rsp = s0.regs.rsp
  rsi : s.regs.rsi = s0.regs.rsi
  r10 : s.regs.r10 = s0.regs.r10
  r12 : s.regs.r12 = s0.regs.r12
  r14 : s.regs.r14 = s0.regs.r14
  r15 : s.regs.r15 = s0.regs.r15
  df : s.df = false

/-- What the loops are given: the area, its words and header, the arguments and their place, how many are the environment. -/
structure A0 where
  b : BitVec 64
  A : Area
  w : HW
  p : BitVec 64
  args : List Handle
  i : Nat
  L : Handle

/-- The arguments' words. -/
def A0.ws (a : A0) : List (BitVec 32) := a.args.map (BitVec.ofNat 32)

/-- What holds of them. -/
structure A0.OK [XHost] (a : A0) (s0 : MachineData) : Prop where
  wf : a.A.Wf
  acc : AreaAcc a.b
  i1 : 1 ≤ a.i
  ik : a.i ≤ a.args.length
  k : a.args.length ≤ 512
  rd : RdOK a.p (4 * a.args.length)
  rbp : s0.regs.rbp.toBitVec = a.b
  rsi : s0.regs.rsi.toBitVec = a.p
  r10 : s0.regs.r10.toBitVec = a.p + BitVec.ofNat 64 (4 * a.i)
  l : a.w.l = BitVec.ofNat 64 a.L
  l32 : a.L < 2 ^ 32

/-- The environment's slots after `j` turns; all of them and `j` of the others. -/
def A0.env (a : A0) (j : Nat) : Area := a.A.fillDown Area.nSlots ((a.args.take a.i).reverse.take j)
def A0.st (a : A0) (j : Nat) : Area := (a.env a.i).fillDown (Area.nSlots - a.i) ((a.args.drop a.i).reverse.take j)

inductive Cut
  | env (j : Nat)
  | st (j : Nat)
  | go

section
variable [XHost]

def cuts (a : A0) (F : SepProp) (s0 : MachineData) : Cuts Cut where
  lab | .env _ => "wm_core__env" | .st _ => "wm_core__st" | .go => "wm_core__go"
  pre
    | .env j => fun s => Rl s0 s ∧ j < a.i ∧ PtrAt s.regs.r13.toBitVec a.b (Area.nSlots - j) ∧ s.regs.rcx.toBitVec = a.p + BitVec.ofNat 64 (4 * (a.i - j)) ∧
        s.regs.r11.toBitVec = a.p + BitVec.ofNat 64 (4 * a.args.length)
    | .st j => fun s => Rl s0 s ∧ j < a.args.length - a.i ∧ PtrAt s.regs.r13.toBitVec a.b (Area.nSlots - a.i - j) ∧
        s.regs.r11.toBitVec = a.p + BitVec.ofNat 64 (4 * (a.args.length - j))
    | .go => fun s => Rl s0 s ∧ s.regs.r13.toBitVec = slotAt a.b (Area.nSlots - a.args.length)
  mem
    | .env j => fun _ => Satisfies ((HwC a.b a.w ∗ AreaC a.b (a.env j)) ∗ (X86WP.Heap.pointsToWords32 a.p a.ws ∗ F))
    | .st j => fun _ => Satisfies ((HwC a.b { a.w with sb := slotAt a.b (Area.nSlots - a.i) } ∗ AreaC a.b (a.st j)) ∗ (X86WP.Heap.pointsToWords32 a.p a.ws ∗ F))
    | .go => fun _ => Satisfies ((HwC a.b { a.w with sb := slotAt a.b (Area.nSlots - a.i) } ∗ AreaC a.b (coreFill a.A a.args a.i)) ∗
        (X86WP.Heap.pointsToWords32 a.p a.ws ∗ F))
  meas
    | .env j => fun _ => 2000 - j | .st j => fun _ => 1000 - j | .go => fun _ => 0

end

/-- One turn more. -/
theorem fill_snoc (A : Area) (n : Nat) (xs : List Handle) (j : Nat) (hj : j < xs.length) :
    A.fillDown n (xs.take (j + 1)) = (A.fillDown n (xs.take j)).setH (n - j - 1) (xs.getD j 0) := by
  have e : xs.take (j + 1) = xs.take j ++ [xs.getD j 0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [e, fillDown_app, List.length_take, Nat.min_eq_left (by omega)]; rfl

theorem A0.st_all (a : A0) (h : a.i ≤ a.args.length) : a.st (a.args.length - a.i) = coreFill a.A a.args a.i := by
  have e1 : (a.args.take a.i).reverse.take a.i = (a.args.take a.i).reverse :=
    List.take_of_length_le (by simp only [List.length_reverse, List.length_take]; omega)
  have e2 : (a.args.drop a.i).reverse.take (a.args.length - a.i) = (a.args.drop a.i).reverse :=
    List.take_of_length_le (by simp only [List.length_reverse, List.length_drop]; omega)
  unfold A0.st A0.env coreFill
  rw [e1, e2, fillDown_app, List.length_reverse, List.length_take, Nat.min_eq_left h]

theorem A0.st_zero (a : A0) : a.st 0 = a.env a.i := by simp [A0.st, Area.fillDown]

theorem A0.env_zero (a : A0) : a.env 0 = a.A := by simp [A0.env, Area.fillDown]

/-- The argument that the environment's loop reads. -/
theorem arg_env {a : A0} (h : a.i ≤ a.args.length) {j : Nat} (hj : j < a.i) :
    a.ws.getD (a.i - j - 1) 0#32 = BitVec.ofNat 32 ((a.args.take a.i).reverse.getD j 0) := by
  have h1 : a.i - j - 1 < a.args.length := by omega
  have hl : (a.args.take a.i).length = a.i := by rw [List.length_take]; omega
  unfold A0.ws
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by rw [hl]; exact hj), hl, List.getElem?_take_of_lt (by omega), show a.i - 1 - j = a.i - j - 1 by omega, List.getElem?_eq_getElem h1]
  rfl

theorem arg_st {a : A0} {j : Nat} (hj : j < a.args.length - a.i) :
    a.ws.getD (a.args.length - j - 1) 0#32 = BitVec.ofNat 32 ((a.args.drop a.i).reverse.getD j 0) := by
  have h1 : a.args.length - j - 1 < a.args.length := by omega
  have hl : (a.args.drop a.i).length = a.args.length - a.i := List.length_drop
  unfold A0.ws
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by rw [hl]; exact hj), hl, List.getElem?_drop, show a.i + (a.args.length - a.i - 1 - j) = a.args.length - j - 1 by omega,
    List.getElem?_eq_getElem h1]
  rfl

theorem setH_ofNat (A : Area) (i v : Nat) : A.setH i (BitVec.ofNat 32 v).toNat = A.setH i v := by
  simp only [Area.setH, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Pointers into the arguments are equal at one place only. -/
theorem ptr_inj {p : BitVec 64} {m n : Nat} (hm : m ≤ 512) (hn : n ≤ 512) (h : p + BitVec.ofNat 64 (4 * m) = p + BitVec.ofNat 64 (4 * n)) : m = n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

/-- The word before a pointer into the arguments. -/
theorem ptr_pred (p : BitVec 64) {n : Nat} (h : 1 ≤ n) : p + BitVec.ofNat 64 (4 * n) - 4#64 = p + BitVec.ofNat 64 (4 * (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, show 4 * (m + 1) = 4 * m + 4 by omega, ← BitVec.ofNat_add_ofNat]
  bv_omega

variable [XHost] {post : MachineState → Prop} {a : A0} {F : SepProp} {s0 : MachineData}

set_option maxHeartbeats 4000000 in
theorem r_env {k : Nat} (hk : XInfixAt code_wm_core k) (h : a.OK s0) (j : Nat) : (cuts a F s0).Region post (.env j) := by
  xenter hk
  obtain ⟨hr, hj, h13, hcx, h11⟩ := hpre
  have h1 := h.i1; have h2 := h.ik; have h3 := h.k
  have hn : Area.nSlots = 1024 := rfl
  have hW := h.acc.1
  have hrd := h.rd
  have hAw : (a.env j).Wf := fillDown_wf h.wf _ _
  have hsl : IsSlot (s.regs.r13.toBitVec - 4#64) a.b (Area.nSlots - j - 1) := IsSlot.pred h13 (by omega)
  have hswr := slot_wr h.acc (i := Area.nSlots - j - 1) (by omega) hsl
  have hcx' : s.regs.rcx.toBitVec - 4#64 = a.p + BitVec.ofNat 64 (4 * (a.i - j - 1)) := by rw [hcx, ptr_pred _ (by omega)]
  have hwl : a.ws.length = a.args.length := by simp [A0.ws]
  have hj1 : a.i - j - 1 < a.ws.length := by omega
  simp only [HwC]
  xstep 3
  rw [hcx']
  xstep 1
  have hrbp : s.regs.rbp.toBitVec = a.b := by rw [hr.rbp]; exact h.rbp
  have hW' : WrOK s.regs.rbp.toBitVec 24880 := hrbp ▸ hW
  have hv : BitVec.setWidth 32 (BitVec.setWidth 64 (a.ws.getD ((BitVec.ofNat 64 (4 * (a.i - j - 1))).toNat / 4) 0#32)) =
      BitVec.ofNat 32 ((a.args.take a.i).reverse.getD j 0) := by
    rw [show (BitVec.ofNat 64 (4 * (a.i - j - 1))).toNat / 4 = a.i - j - 1 by rw [BitVec.toNat_ofNat]; omega, arg_env h2 hj]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hA1 : (a.env j).setH (Area.nSlots - j - 1) (BitVec.ofNat 32 ((a.args.take a.i).reverse.getD j 0)).toNat = a.env (j + 1) := by
    rw [setH_ofNat]; unfold A0.env
    rw [fill_snoc _ _ _ _ (by simp only [List.length_reverse, List.length_take]; omega)]
  generalize BitVec.setWidth 64 (a.ws.getD ((BitVec.ofNat 64 (4 * (a.i - j - 1))).toNat / 4) 0#32) = x at hv
  xstep 1
  rw [hv, hA1]
  rw [← hrbp]
  xrun hk
  ·
    rename_i hne
    have hj' : j + 1 < a.i := by
      rcases Nat.lt_or_ge (j + 1) a.i with h' | h'
      · exact h'
      · exfalso
        rw [hr.rsi, h.rsi, show a.i - j - 1 = 0 by omega] at hne
        simp at hne
    xcut (.env (j + 1))
    · exact ⟨⟨hr.rbx, hr.rbp, hr.rsp, hr.rsi, hr.r10, hr.r12, hr.r14, hr.r15, hr.df⟩, hj', ⟨hsl.eq.trans (by rw [Nat.sub_sub])⟩, by rw [Nat.sub_sub], h11⟩
    · rw [hrbp] at hm
      simp only [HwC]
      first | exact hm | xsep hm
    all_goals omega
  ·
    rename_i heq hkk
    have hj' : j + 1 = a.i := by
      rw [hr.rsi, h.rsi] at heq
      have := congrArg BitVec.toNat (BitVec.add_right_eq_self.mp heq)
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hkk' : a.args.length = a.i := by
      rw [h11, hr.r10, h.r10] at hkk
      exact ptr_inj (by omega) (by omega) hkk
    xcut .go
    · refine ⟨⟨hr.rbx, hr.rbp, hr.rsp, hr.rsi, hr.r10, hr.r12, hr.r14, hr.r15, hr.df⟩, ?_⟩
      rw [hsl.eq, hkk', ← hj', Nat.sub_sub]
    · rw [hrbp] at hm
      rw [← a.st_all h2, hkk', Nat.sub_self, a.st_zero, ← hj', Nat.sub_add_eq, ← hsl.eq]
      simp only [HwC]
      first | exact hm | xsep hm
    all_goals omega
  ·
    rename_i heq hkk
    have hj' : j + 1 = a.i := by
      rw [hr.rsi, h.rsi] at heq
      have := congrArg BitVec.toNat (BitVec.add_right_eq_self.mp heq)
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hkk' : a.i < a.args.length := by
      rcases Nat.lt_or_ge a.i a.args.length with h' | h'
      · exact h'
      · exfalso
        rw [h11, hr.r10, h.r10, show a.args.length = a.i by omega] at hkk
        simp at hkk
    xcut (.st 0)
    · refine ⟨⟨hr.rbx, hr.rbp, hr.rsp, hr.rsi, hr.r10, hr.r12, hr.r14, hr.r15, hr.df⟩, by omega, ⟨?_⟩, h11⟩
      rw [hsl.eq, ← hj', Nat.sub_zero, Nat.sub_sub]
    · rw [hrbp] at hm
      rw [a.st_zero, ← hj', Nat.sub_add_eq, ← hsl.eq]
      simp only [HwC]
      first | exact hm | xsep hm
    all_goals omega

set_option maxHeartbeats 4000000 in
theorem r_st {k : Nat} (hk : XInfixAt code_wm_core k) (h : a.OK s0) (j : Nat) : (cuts a F s0).Region post (.st j) := by
  xenter hk
  obtain ⟨hr, hj, h13, h11⟩ := hpre
  have h1 := h.i1; have h2 := h.ik; have h3 := h.k
  have hn : Area.nSlots = 1024 := rfl
  have hW := h.acc.1
  have hrd := h.rd
  have hAw : (a.st j).Wf := fillDown_wf (fillDown_wf h.wf _ _) _ _
  have hsl : IsSlot (s.regs.r13.toBitVec - 4#64) a.b (Area.nSlots - a.i - j - 1) := IsSlot.pred h13 (by omega)
  have hswr := slot_wr h.acc (i := Area.nSlots - a.i - j - 1) (by omega) hsl
  have h11' : s.regs.r11.toBitVec - 4#64 = a.p + BitVec.ofNat 64 (4 * (a.args.length - j - 1)) := by rw [h11, ptr_pred _ (by omega)]
  have hwl : a.ws.length = a.args.length := by simp [A0.ws]
  have hj1 : a.args.length - j - 1 < a.ws.length := by omega
  simp only [HwC]
  xstep 3
  rw [h11']
  xstep 1
  have hv : BitVec.setWidth 32 (BitVec.setWidth 64 (a.ws.getD ((BitVec.ofNat 64 (4 * (a.args.length - j - 1))).toNat / 4) 0#32)) =
      BitVec.ofNat 32 ((a.args.drop a.i).reverse.getD j 0) := by
    rw [show (BitVec.ofNat 64 (4 * (a.args.length - j - 1))).toNat / 4 = a.args.length - j - 1 by rw [BitVec.toNat_ofNat]; omega, arg_st hj]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hA1 : (a.st j).setH (Area.nSlots - a.i - j - 1) (BitVec.ofNat 32 ((a.args.drop a.i).reverse.getD j 0)).toNat = a.st (j + 1) := by
    rw [setH_ofNat]; unfold A0.st
    rw [fill_snoc _ _ _ _ (by simp only [List.length_reverse, List.length_drop]; omega)]
  generalize BitVec.setWidth 64 (a.ws.getD ((BitVec.ofNat 64 (4 * (a.args.length - j - 1))).toNat / 4) 0#32) = x at hv
  xstep 1
  rw [hv, hA1]
  xrun hk
  ·
    rename_i hne
    have hj' : j + 1 < a.args.length - a.i := by
      rcases Nat.lt_or_ge (j + 1) (a.args.length - a.i) with h' | h'
      · exact h'
      · exfalso
        rw [hr.r10, h.r10, show a.args.length - j - 1 = a.i by omega] at hne
        simp at hne
    xcut (.st (j + 1))
    · exact ⟨⟨hr.rbx, hr.rbp, hr.rsp, hr.rsi, hr.r10, hr.r12, hr.r14, hr.r15, hr.df⟩, hj', ⟨hsl.eq.trans (by rw [Nat.sub_add_eq])⟩, by rw [Nat.sub_sub]⟩
    · simp only [HwC]
      first | exact hm | xsep hm
    all_goals omega
  ·
    rename_i heq
    have hj' : j + 1 = a.args.length - a.i := by
      rw [hr.r10, h.r10] at heq
      have := ptr_inj (by omega) (by omega) heq
      omega
    xcut .go
    · refine ⟨⟨hr.rbx, hr.rbp, hr.rsp, hr.rsi, hr.r10, hr.r12, hr.r14, hr.r15, hr.df⟩, ?_⟩
      rw [hsl.eq]; congr 1; omega
    · rw [← a.st_all h2, ← hj']
      simp only [HwC]
      first | exact hm | xsep hm
    all_goals omega

/-- The machine is entered. -/
theorem r_go {k : Nat} (hk : XInfixAt code_wm_core k) (h : a.OK s0)
    (hgo : ∀ s', Rl s0 s' → s'.regs.r13.toBitVec = slotAt a.b (Area.nSlots - a.args.length) →
      (s'.dmem ⊨ (HwC a.b { a.w with sb := slotAt a.b (Area.nSlots - a.i) } ∗ AreaC a.b (coreFill a.A a.args a.i)) ∗
        (X86WP.Heap.pointsToWords32 a.p a.ws ∗ F)) → Runs (Kraken.Labels.label! (labS (coreLab a.L))) s' post) :
    (cuts a F s0).Region post .go := by
  xenter hk
  obtain ⟨hr, h13⟩ := hpre
  have hW := h.acc.1
  have hrbp : s.regs.rbp.toBitVec = a.b := by rw [hr.rbp]; exact h.rbp
  have hW' : WrOK s.regs.rbp.toBitVec 24880 := hrbp ▸ hW
  have hl := h.l
  have hl32 := h.l32
  simp only [HwC]
  rw [← hrbp]
  xrun hk
  ·
    rename_i hne
    have h0 : a.L ≠ 0 := by
      rintro h0
      rw [hl, h0] at hne
      simp at hne
    refine exit_out (fun m hm => ?_)
    have := hgo { regs := s.regs, zmms := s.zmms, status := Flags.sub a.w.l 0#64, df := s.df, dmem := m } ⟨hr.rbx, hr.rbp, hr.rsp, hr.rsi, hr.r10, hr.r12, hr.r14, hr.r15, hr.df⟩ h13 (by
      rw [hrbp] at hm
      simp only [HwC]
      exact hm)
    rw [show coreLab a.L = .ldisp from ite_eq_right h0] at this
    exact this
  · rename_i he
    have h0 : a.L = 0 := by
      rw [hl] at he
      have h2 := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl32 (by decide))] at h2
      exact h2
    refine exit_out (fun m hm => ?_)
    have := hgo { regs := s.regs, zmms := s.zmms, status := Flags.sub a.w.l 0#64, df := s.df, dmem := m } ⟨hr.rbx, hr.rbp, hr.rsp, hr.rsi, hr.r10, hr.r12, hr.r14, hr.r15, hr.df⟩ h13 (by
      rw [hrbp] at hm
      simp only [HwC]
      exact hm)
    rw [show coreLab a.L = .disp from ite_eq_left h0] at this
    exact this

/-- **Every run from the loops' start ends as the machine does.** -/
theorem core_runs {k : Nat} (hk : XInfixAt code_wm_core k) (h : a.OK s0) (hdf : s0.df = false)
    (hgo : ∀ s', Rl s0 s' → s'.regs.r13.toBitVec = slotAt a.b (Area.nSlots - a.args.length) →
      (s'.dmem ⊨ (HwC a.b { a.w with sb := slotAt a.b (Area.nSlots - a.i) } ∗ AreaC a.b (coreFill a.A a.args a.i)) ∗
        (X86WP.Heap.pointsToWords32 a.p a.ws ∗ F)) → Runs (Kraken.Labels.label! (labS (coreLab a.L))) s' post)
    (h13 : s0.regs.r13.toBitVec = slotAt a.b Area.nSlots) (hcx : s0.regs.rcx.toBitVec = a.p + BitVec.ofNat 64 (4 * a.i))
    (h11 : s0.regs.r11.toBitVec = a.p + BitVec.ofNat 64 (4 * a.args.length))
    (hm : s0.dmem ⊨ (HwC a.b a.w ∗ AreaC a.b a.A) ∗ (X86WP.Heap.pointsToWords32 a.p a.ws ∗ F)) :
    Runs (Kraken.Labels.label! "wm_core__env") s0 post := by
  refine (cuts a F s0).runs_label (fun c => ?_) (.env 0) rfl
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf⟩, h.i1, ⟨h13⟩, hcx, h11⟩ (by rw [← a.env_zero] at hm; exact hm)
  cases c with
  | env j => exact r_env hk h j
  | st j => exact r_st hk h j
  | go => exact r_go hk h hgo

end CoreL

end ConLecheX86.F2.Prove.Head
