import ConLecheX86.F2.Prove.Head.ArmCuts
import ConLecheX86.F2.Prove.Head.AskCode
import ConLecheX86.Hand.Kept.FrAskTab
import ConLecheX86.F2.Models.Head.AskState
import ConLecheX86.F2.Prove.Kept.NresBit

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.Hand.Kept.FrAsk (SlotAt PLACES PLACES_eq)

namespace ConLecheX86.F2.Prove.Head.Ask

/-! ## The table's words -/

/-- The address `e` is the word `j` of the table at `B`. -/
structure AtT (B e : BitVec 64) (j : Nat) : Prop where
  eq : e = B + BitVec.ofNat 64 (4 * j)

theorem rdT {P F : SepProp} {ea e B : BitVec 64} {us : List (BitVec 32)} {j : Nat} (hk : ea = e) (ht : AtT B e j) (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F)
    (hb : j < us.length) : X86WP.MemRd (Satisfies P) ea .W32 (us.getD j 0#32) := by
  subst hk; exact rd32 h hb ht.eq

theorem wrT {P F : SepProp} {ea e B : BitVec 64} {us : List (BitVec 32)} {j : Nat} {v : BitVec 32} (hk : ea = e) (ht : AtT B e j)
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hb : j < us.length) : X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (X86WP.Heap.pointsToWords32 B (us.set j v) ∗ F)) := by
  subst hk; exact wr32 h hb ht.eq

attribute [local xside] rdT wrT

theorem AtT.wr [XHost] {B e : BitVec 64} {j n : Nat} (h : AtT B e j) (hw : WrOK B (4 * n)) (hj : j < n) (hn : 4 * n ≤ 2 ^ 64) : WrOK e 4 := by
  refine hw.within ?_
  rw [h.eq, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  lia

theorem AtT.rd [XHost] {B e : BitVec 64} {j n : Nat} (h : AtT B e j) (hw : WrOK B (4 * n)) (hj : j < n) (hn : 4 * n ≤ 2 ^ 64) : RdOK e 4 := RdOK.of_wr (h.wr hw hj hn)

/-- An address of the place `p`, `o` bytes from its start. -/
theorem AtT.place {B r e : BitVec 64} {p i : Nat} (h : r = B + BitVec.ofNat 64 (64 * p)) (he : e = r + BitVec.ofNat 64 (4 * i)) : AtT B e (16 * p + i) := by
  constructor
  rw [he, h, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2; lia

theorem getD_set32 {us : List (BitVec 32)} {i : Nat} (v : BitVec 32) (hi : i < us.length) (j : Nat) : (us.set i v).getD j 0#32 = if i = j then v else us.getD j 0#32 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hi]; rfl
  · rw [ite_eq_right h, ite_eq_right h, ← List.getD_eq_getElem?_getD]

theorem nodesUp_length (A : Area) (a k : Nat) : (A.nodesUp a k).length = k := by unfold Area.nodesUp; rw [List.length_map, List.length_range]

theorem nodesUp_get {A : Area} {a k i : Nat} {h : Handle} (hi : (A.nodesUp a k)[i]? = some h) : i < k ∧ h = A.h (a + i) := by
  have h1 := List.getElem?_eq_some_iff.mp hi
  obtain ⟨h2, h3⟩ := h1
  rw [nodesUp_length] at h2
  refine ⟨h2, ?_⟩
  rw [← h3]
  simp only [Area.nodesUp, List.getElem_map, List.getElem_range]

/-- What the two loops keep of the registers: all but `rdi`, `r8`. -/
structure Kp (s q : MachineData) : Prop where
  rax : q.regs.rax = s.regs.rax
  rbx : q.regs.rbx = s.regs.rbx
  rcx : q.regs.rcx = s.regs.rcx
  rdx : q.regs.rdx = s.regs.rdx
  rsi : q.regs.rsi = s.regs.rsi
  rbp : q.regs.rbp = s.regs.rbp
  rsp : q.regs.rsp = s.regs.rsp
  r10 : q.regs.r10 = s.regs.r10
  r11 : q.regs.r11 = s.regs.r11
  r12 : q.regs.r12 = s.regs.r12
  r13 : q.regs.r13 = s.regs.r13
  r14 : q.regs.r14 = s.regs.r14
  r15 : q.regs.r15 = s.regs.r15
  df : q.df = s.df
  zmms : q.zmms = s.zmms

/-- What stands before both loops: the place, the slots, the count. -/
structure Ready [XHost] (B b : BitVec 64) (A : Area) (us : List (BitVec 32)) (a k p : Nat) (t : MachineData) : Prop where
  wf : A.Wf
  acc : AreaAcc b
  tw : WrOK B (4 * us.length)
  len : us.length = 8388608
  hp : p < PLACES
  k1 : 1 ≤ k
  k14 : k ≤ 14
  top : a + k ≤ 1024
  r13 : t.regs.r13.toBitVec = slotAt b a
  rdx : t.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * k)
  rcx : t.regs.rcx.toBitVec = B + BitVec.ofNat 64 (64 * p)

/-- The state's place as the text finds it. -/
def TabMem (B b : BitVec 64) (A : Area) (us : List (BitVec 32)) (F : SepProp) : SepProp := X86WP.Heap.pointsToWords32 B us ∗ AreaC b A ∗ F

section Write
variable [XHost] {B b : BitVec 64} {A : Area} {us : List (BitVec 32)} {a k p : Nat} {F : SepProp} {t : MachineData} {post : MachineState → Prop}

/-- The words while the arguments are written from the last one on: those from `m` on are in. -/
structure Part (us us' : List (BitVec 32)) (A : Area) (a k p : Nat) (c e : BitVec 32) (m : Nat) : Prop where
  len : us'.length = us.length
  c : us'.getD (16 * p) 0#32 = c
  e : us'.getD (16 * p + 1) 0#32 = e
  args : ∀ i, m ≤ i → i < k → us'.getD (16 * p + 2 + i) 0#32 = BitVec.ofNat 32 (A.h (a + i))
  out : ∀ j, j / 16 ≠ p → us'.getD j 0#32 = us.getD j 0#32

omit [XHost] in
/-- One argument more. -/
theorem Part.step {us' : List (BitVec 32)} {c e : BitVec 32} {m : Nat} (h : Part us us' A a k p c e (m + 1)) (hk : m + 1 ≤ k) (hk14 : k ≤ 14) (hj : 16 * p + 16 ≤ us.length)
    {v : BitVec 32} (hv : v = BitVec.ofNat 32 (A.h (a + m))) : Part us (us'.set (16 * p + 2 + m) v) A a k p c e m := by
  have hl : 16 * p + 2 + m < us'.length := by rw [h.len]; lia
  refine ⟨by rw [List.length_set]; exact h.len, ?_, ?_, fun i h1 h2 => ?_, fun j hj => ?_⟩
  · rw [getD_set32 v hl, ite_eq_right (by lia)]; exact h.c
  · rw [getD_set32 v hl, ite_eq_right (by lia)]; exact h.e
  · rw [getD_set32 v hl]
    by_cases he : m = i
    · subst he; rw [ite_eq_left rfl]; exact hv
    · rw [ite_eq_right (by lia)]; exact h.args i (by lia) h2
  · rw [getD_set32 v hl, ite_eq_right (fun h => hj (by lia))]; exact h.out j hj

omit [XHost] in
/-- **All in**: the place says the state. -/
theorem Part.slot {us' us'' : List (BitVec 32)} {c e : BitVec 32} (h : Part us us' A a k p c e 0) (hc : c.toNat ≠ 0) (hk14 : k ≤ 14) (hnz : ∀ i, i < k → A.h (a + i) ≠ 0)
    (hz : k < 14 → us''.getD (16 * p + 2 + k) 0#32 = 0#32) (ho : ∀ j, j ≠ 16 * p + 2 + k ∨ k = 14 → us''.getD j 0#32 = us'.getD j 0#32) :
    SlotAt us'' p (some ⟨c.toNat, e.toNat, A.nodesUp a k⟩) ∧ (∀ j, j / 16 ≠ p → us''.getD j 0#32 = us.getD j 0#32) := by
  refine ⟨⟨hc, ?_, ?_, by show (A.nodesUp a k).length ≤ 14; rw [nodesUp_length]; exact hk14, fun i h' hi => ?_, fun hlt => ?_⟩, fun j hj => ?_⟩
  · rw [ho _ (by lia), h.c]
  · rw [ho _ (by lia), h.e]
  · obtain ⟨h1, rfl⟩ := nodesUp_get hi
    refine ⟨hnz i h1, ?_⟩
    rw [ho _ (by lia), h.args i (Nat.zero_le _) h1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Area.h_lt _ _)
  · show (us''.getD (16 * p + 2 + (A.nodesUp a k).length) 0#32).toNat = 0
    have hlt' : (A.nodesUp a k).length < 14 := hlt
    rw [nodesUp_length] at hlt' ⊢
    rw [hz hlt']; rfl
  · by_cases h14 : k = 14
    · rw [ho j (.inr h14)]; exact h.out j hj
    · rw [ho j (.inl (fun h => hj (by lia)))]; exact h.out j hj

inductive WCut where
  | new
  | w (us' : List (BitVec 32)) (m : Nat)

def wcuts (B b : BitVec 64) (A : Area) (us : List (BitVec 32)) (a k p : Nat) (F : SepProp) (t : MachineData) : Cuts WCut where
  lab | .new => "wm_run__ask_new" | .w .. => "wm_run__ask_w"
  pre
    | .new => fun q => Kp t q
    | .w us' m => fun q => Kp t q ∧ 1 ≤ m ∧ m ≤ k ∧ q.regs.r8.toBitVec = BitVec.ofNat 64 (4 * m) ∧
        Part us us' A a k p (BitVec.setWidth 32 t.regs.rbx.toBitVec) (BitVec.setWidth 32 t.regs.r10.toBitVec) m
  mem
    | .new => fun _ => Satisfies (TabMem B b A us F)
    | .w us' _ => fun _ => Satisfies (TabMem B b A us' F)
  meas | .new => fun _ => 100 | .w _ m => fun _ => m

set_option maxHeartbeats 4000000 in
theorem r_new {i : Nat} (hk : XInfixAt code i) (hR : Ready B b A us a k p t) : (wcuts B b A us a k p F t).Region post .new := by
  xenter hk
  have hK := hpre
  have hp := hR.hp
  rw [PLACES_eq] at hp
  have hl := hR.len
  have hcx : s.regs.rcx.toBitVec = B + BitVec.ofNat 64 (64 * p) := by rw [hK.rcx]; exact hR.rcx
  have t0 : AtT B s.regs.rcx.toBitVec (16 * p) := AtT.place (i := 0) hcx (BitVec.add_zero _).symm
  have t1 : AtT B (s.regs.rcx.toBitVec + 4#64) (16 * p + 1) := AtT.place (i := 1) hcx rfl
  have a0 := t0.wr hR.tw (by lia) (by lia)
  have a1 := t1.wr hR.tw (by lia) (by lia)
  have b0 : 16 * p < us.length := by lia
  have b1 : 16 * p + 1 < (us.set (16 * p) (BitVec.setWidth 32 s.regs.rbx.toBitVec)).length := by rw [List.length_set]; lia
  simp only [TabMem]
  xrun hk
  xcut (.w ((us.set (16 * p) (BitVec.setWidth 32 s.regs.rbx.toBitVec)).set (16 * p + 1) (BitVec.setWidth 32 s.regs.r10.toBitVec)) k)
  · refine ⟨⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩, hR.k1, Nat.le_refl _,
      by show s.regs.rdx.toBitVec = _; rw [hK.rdx]; exact hR.rdx, ⟨by simp only [List.length_set], ?_, ?_, fun i h1 h2 => absurd h2 (by lia), fun j hj => ?_⟩⟩
    · rw [getD_set32 _ b1, ite_eq_right (by lia), getD_set32 _ b0, ite_eq_left rfl, hK.rbx]
    · rw [getD_set32 _ b1, ite_eq_left rfl, hK.r10]
    · rw [getD_set32 _ b1, ite_eq_right (fun h => hj (by lia)), getD_set32 _ b0, ite_eq_right (fun h => hj (by lia))]
  · show m ⊨ TabMem B b A _ F
    simp only [TabMem]; xsep hm
  · show k < 100
    have := hR.k14; lia

/-- The slot of an argument, as the loops say its address. -/
theorem slot_at {b r q : BitVec 64} {a m : Nat} (hr : r = slotAt b a) (hq : q = BitVec.ofNat 64 (4 * (m + 1))) : IsSlot (r + q - 4#64) b (a + m) := by
  constructor
  rw [hr, hq]
  simp only [slotAt, Area.off]
  rw [show 128 + 4 * (a + m) = (128 + 4 * a) + 4 * m by lia, ← BitVec.ofNat_add_ofNat, show 4 * (m + 1) = 4 * m + 4 by lia, ← BitVec.ofNat_add_ofNat]
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxHeartbeats 4000000 in
theorem r_w {i : Nat} (hk : XInfixAt code i) (hR : Ready B b A us a k p t) (hc : (BitVec.setWidth 32 t.regs.rbx.toBitVec).toNat ≠ 0) (hnz : ∀ i, i < k → A.h (a + i) ≠ 0)
    (hgo : ∀ (q : MachineData) (us' : List (BitVec 32)), Kp t q → us'.length = us.length →
      SlotAt us' p (some ⟨(BitVec.setWidth 32 t.regs.rbx.toBitVec).toNat, (BitVec.setWidth 32 t.regs.r10.toBitVec).toNat, A.nodesUp a k⟩) →
      (∀ j, j / 16 ≠ p → us'.getD j 0#32 = us.getD j 0#32) → (q.dmem ⊨ TabMem B b A us' F) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (us' : List (BitVec 32)) (m₀ : Nat) : (wcuts B b A us a k p F t).Region post (.w us' m₀) := by
  xenter hk
  obtain ⟨hK, h1, h2, h8, hP⟩ := hpre
  obtain ⟨m', rfl⟩ : ∃ m', m₀ = m' + 1 := ⟨m₀ - 1, by lia⟩
  have hp := hR.hp
  rw [PLACES_eq] at hp
  have hl := hR.len
  have hl' := hP.len
  have hk14 := hR.k14
  have htop := hR.top
  have hw := hR.wf
  have hcx : s.regs.rcx.toBitVec = B + BitVec.ofNat 64 (64 * p) := by rw [hK.rcx]; exact hR.rcx
  have h13 : s.regs.r13.toBitVec = slotAt b a := by rw [hK.r13]; exact hR.r13
  have hdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * k) := by rw [hK.rdx]; exact hR.rdx
  have t0 : IsSlot (s.regs.r13.toBitVec + s.regs.r8.toBitVec - 4#64) b (a + m') := slot_at h13 h8
  have t1 : AtT B (s.regs.rcx.toBitVec + s.regs.r8.toBitVec + 4#64) (16 * p + (2 + m')) :=
    AtT.place hcx (by rw [h8, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 2; lia)
  have t2 : AtT B (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + 8#64) (16 * p + (2 + k)) :=
    AtT.place hcx (by rw [hdx, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]; congr 2; lia)
  have hi0 : a + m' < 1024 := by lia
  have a0 := RdOK.of_wr (slot_wr hR.acc hi0 t0)
  have b1 : 16 * p + (2 + m') < us'.length := by lia
  have a1 := t1.wr (n := us.length) hR.tw (by lia) (by lia)
  have hv : ∀ x, x = BitVec.ofNat 32 (A.h (a + m')) → Part us (us'.set (16 * p + (2 + m')) x) A a k p (BitVec.setWidth 32 t.regs.rbx.toBitVec)
      (BitVec.setWidth 32 t.regs.r10.toBitVec) m' := fun x hx => by
    rw [← Nat.add_assoc]; exact hP.step h2 hk14 (by lia) hx
  simp only [TabMem]
  xrun hk
  ·
    rename_i hz
    have hm1 : m' ≠ 0 := fun h0 => by
      subst h0; rw [h8] at hz; exact absurd hz (by decide)
    xcut (.w (us'.set (16 * p + (2 + m')) (BitVec.ofNat 32 (A.h (a + m')))) m')
    · refine ⟨⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩, by lia, by lia, ?_, hv _ rfl⟩
      show s.regs.r8.toBitVec - 4#64 = _
      rw [h8]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show m ⊨ TabMem B b A _ F
      simp only [TabMem]; xsep hm
    · show m' < m' + 1
      lia
  all_goals
    have hz := ‹s.regs.r8.toBitVec = 4#64›
    have hm0 : m' = 0 := by
      have h3 := congrArg BitVec.toNat (h8.symm.trans hz)
      simp only [BitVec.toNat_ofNat] at h3; lia
    subst hm0
    have hP0 := hv _ rfl
    have hc0 : (BitVec.setWidth 32 t.regs.rbx.toBitVec).toNat ≠ 0 := hc
  ·
    rename_i hz1
    have h14 : k = 14 := by
      have h3 := congrArg BitVec.toNat (hdx.symm.trans hz1)
      simp only [BitVec.toNat_ofNat] at h3; lia
    obtain ⟨g1, g2⟩ := hP0.slot hc0 hk14 hnz (us'' := us'.set (16 * p + (2 + 0)) (BitVec.ofNat 32 (A.h (a + 0)))) (fun h => absurd h (by lia)) (fun _ _ => rfl)
    refine exit_runs fun m hm => runs_trans (hgo _ _ ⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩
      hP0.len g1 g2 ?_) (fun st hst => Runs.done (Or.inl hst))
    show m ⊨ TabMem B b A _ F
    simp only [TabMem]; xsep hm
  ·
    rename_i hz1
    have h14 : k ≠ 14 := fun h => by subst h; rw [hdx] at hz1; exact absurd hz1 (by decide)
    have b2 : 16 * p + (2 + k) < (us'.set (16 * p + (2 + 0)) (BitVec.ofNat 32 (A.h (a + 0)))).length := by rw [List.length_set]; lia
    have a2 := t2.wr (n := us.length) hR.tw (by lia) (by lia)
    xrun hk
    obtain ⟨g1, g2⟩ := hP0.slot hc0 hk14 hnz (us'' := (us'.set (16 * p + (2 + 0)) (BitVec.ofNat 32 (A.h (a + 0)))).set (16 * p + (2 + k)) 0#32)
      (fun _ => by rw [getD_set32 _ b2, ite_eq_left (by lia)]) (fun j hj => by
        rcases hj with h | h
        · rw [getD_set32 _ b2, ite_eq_right (by lia)]
        · exact absurd h h14)
    refine exit_runs fun m hm => runs_trans (hgo _ _ ⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩
      (by rw [List.length_set]; exact hP0.len) g1 g2 ?_) (fun st hst => Runs.done (Or.inl hst))
    show m ⊨ TabMem B b A _ F
    simp only [TabMem]; xsep hm

theorem new_runs {i : Nat} (hk : XInfixAt code i) (hR : Ready B b A us a k p t) (hc : (BitVec.setWidth 32 t.regs.rbx.toBitVec).toNat ≠ 0) (hnz : ∀ i, i < k → A.h (a + i) ≠ 0)
    (hgo : ∀ (q : MachineData) (us' : List (BitVec 32)), Kp t q → us'.length = us.length →
      SlotAt us' p (some ⟨(BitVec.setWidth 32 t.regs.rbx.toBitVec).toNat, (BitVec.setWidth 32 t.regs.r10.toBitVec).toNat, A.nodesUp a k⟩) →
      (∀ j, j / 16 ≠ p → us'.getD j 0#32 = us.getD j 0#32) → (q.dmem ⊨ TabMem B b A us' F) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hm : t.dmem ⊨ TabMem B b A us F) : Runs (Kraken.Labels.label! "wm_run__ask_new") t post :=
  (wcuts B b A us a k p F t).runs_label (fun c => match c with
    | .new => r_new hk hR
    | .w us' m => r_w hk hR hc hnz hgo us' m) .new rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm

end Write

/-! ## The arena, the header -/

/-- `testl $1024`: the bit of a node that may not resolve. -/
theorem bit10 {w : BitVec 32} : w &&& 1024#32 = 0#32 ↔ w.toNat / 1024 % 2 = 0 := by
  rw [show (1024#32 : BitVec 32) = BitVec.twoPow 32 10 by decide, BitVec.and_twoPow, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : w.toNat / 2 ^ 10 % 2 = 1
  · rw [ite_eq_left (decide_eq_true h)]
    exact ⟨fun h1 => absurd h1 (by decide), fun h1 => absurd h (by rw [show (2 ^ 10 : Nat) = 1024 from rfl, h1]; decide)⟩
  · rw [ite_eq_right (by simpa using h)]
    exact ⟨fun _ => by have := Nat.mod_lt (w.toNat / 1024) (show 2 > 0 by decide); rw [show (2 ^ 10 : Nat) = 1024 from rfl] at h; lia, fun _ => rfl⟩

/-- The bit is the model's. -/
theorem bit_res {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) {r : BitVec 64} (hr : r.toNat = h) {c : Bool}
    (hc : (img.us.getD r.toNat 0#32 &&& 1024#32 == 0#32) = c) : st.resBit h = c := by
  have h1 := ConLecheX86.F2.Prove.Kept.nres_eq_resV hok hl
  unfold ConLecheX86.F2.Prove.Kept.nres at h1
  rw [hr] at hc
  cases c with
  | true =>
    rw [bit10.mp (beq_iff_eq.mp hc)] at h1
    cases hb : st.resBit h
    · rw [hb] at h1; exact absurd h1 (by decide)
    · rfl
  | false =>
    have h2 : ¬ (img.us.getD h 0#32).toNat / 1024 % 2 = 0 := fun h3 => by
      rw [beq_eq_false_iff_ne] at hc; exact hc (bit10.mpr h3)
    rw [show (img.us.getD h 0#32).toNat / 1024 % 2 = 1 by lia] at h1
    cases hb : st.resBit h
    · rfl
    · rw [hb] at h1; exact absurd h1 (by decide)

/-- Where the state block, the arena and the area stand. -/
structure Dock [XHost] (S : BitVec 64) (b : BitVec 64) (st : Store) (img : StoreImg2) (t : MachineData) : Prop where
  r14 : t.regs.r14.toBitVec = S
  rbp : t.regs.rbp.toBitVec = b
  ok : StoreImgOK2 st img
  ar : RdOK t.regs.r15.toBitVec (4 * img.us.length)
  sb : RdOK S 4096
  hb : RdOK b 128

theorem Dock.lt [XHost] {S b : BitVec 64} {st : Store} {img : StoreImg2} {t : MachineData} (h : Dock S b st img t) {n : Nat} (hl : LiveE st n) : n < img.us.length := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  have := (nodeTag h.ok hv).2.1
  lia

/-- The other cells that the question reads: the arena, the header, the word of the table's address. -/
def AskF (S r15 b B : BitVec 64) (img : StoreImg2) (w : HW) (F : SepProp) : SepProp :=
  X86WP.Heap.pointsToWords32 r15 img.us ∗ HwC b w ∗ ((S + 3688#64) ↦₆₄ B) ∗ F

section Same
variable [XHost] {S B b : BitVec 64} {A : Area} {us : List (BitVec 32)} {a k p c e : Nat} {st : Store} {img : StoreImg2} {w : HW} {F : SepProp} {t : MachineData}
  {post : MachineState → Prop} {o : Option AskSlot}

inductive CCut where
  | e
  | c (m : Nat)

def ccuts (S B b : BitVec 64) (A : Area) (us : List (BitVec 32)) (a k p c e : Nat) (st : Store) (img : StoreImg2) (w : HW) (F : SepProp) (t : MachineData) : Cuts CCut where
  lab | .e => "wm_run__ask_e" | .c .. => "wm_run__ask_c"
  pre
    | .e => fun q => Kp t q
    | .c m => fun q => Kp t q ∧ 1 ≤ m ∧ m ≤ k ∧ q.regs.r8.toBitVec = BitVec.ofNat 64 (4 * m) ∧
        (us.getD (16 * p) 0#32).toNat = c ∧ e ≠ 0 ∧ st.resBit e = true ∧ ∀ i, m ≤ i → i < k → (us.getD (16 * p + 2 + i) 0#32).toNat = A.h (a + i)
  mem _ := fun _ => Satisfies (TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F))
  meas | .e => fun _ => 100 | .c m => fun _ => m

set_option maxHeartbeats 4000000 in
theorem r_e {i : Nat} (hk : XInfixAt code i) (hR : Ready B b A us a k p t) (hD : Dock S b st img t) (he : t.regs.r10.toBitVec.toNat = e) (hel : e ≠ 0 → LiveE st e)
    (hbx : t.regs.rbx.toBitVec.toNat = c) (hc32 : c < 2 ^ 32)
    (hno : e = 0 ∨ st.resBit e = false → ∀ q, Kp t q → (q.dmem ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hnew : (us.getD (16 * p) 0#32).toNat ≠ c → e ≠ 0 → st.resBit e = true → ∀ q, Kp t q → (q.dmem ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)) →
      Runs (Kraken.Labels.label! "wm_run__ask_new") q post) :
    (ccuts S B b A us a k p c e st img w F t).Region post .e := by
  xenter hk
  have hK := hpre
  have hp := hR.hp
  rw [PLACES_eq] at hp
  have hl := hR.len
  have hcx : s.regs.rcx.toBitVec = B + BitVec.ofNat 64 (64 * p) := by rw [hK.rcx]; exact hR.rcx
  have t0 : AtT B s.regs.rcx.toBitVec (16 * p) := AtT.place (i := 0) hcx (BitVec.add_zero _).symm
  have a0 := t0.rd hR.tw (by lia) (by lia)
  have b0 : 16 * p < us.length := by lia
  have h15 : s.regs.r15.toBitVec = t.regs.r15.toBitVec := by rw [hK.r15]
  have hB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hD.ar
  have he' : s.regs.r10.toBitVec.toNat = e := by rw [hK.r10]; exact he
  have hcp : img.us.length ≤ 2 ^ 32 := by rw [hD.ok.arena.len]; exact hD.ok.wf2.cap_le
  simp only [TabMem, AskF]
  rw [← h15]
  xstep 3
  ·
    rename_i hz
    have h0 : e = 0 := by
      have h3 := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, he'] at h3
      have : e < 2 ^ 32 := by
        by_cases h : e = 0
        · lia
        · exact Nat.lt_of_lt_of_le (hD.lt (hel h)) hcp
      lia
    refine exit_runs fun m hm => runs_trans (hno (.inl h0) _ ⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩ ?_) (fun st hst => Runs.done (Or.inl hst))
    show m ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)
    simp only [TabMem, AskF]; rw [← h15]; xsep hm
  rename_i hz
  have h0 : e ≠ 0 := fun h => by
    have h3 : s.regs.r10.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [he', h]; rfl)
    rw [h3] at hz; exact absurd hz (by decide)
  have hi : s.regs.r10.toBitVec.toNat < img.us.length := by rw [he']; exact hD.lt (hel h0)
  xrun hk stops ["wm_run__ask_new"]
  ·
    rename_i hb
    refine exit_runs fun m hm => runs_trans (hno (.inr (bit_res hD.ok (hel h0) he' hb)) _ ⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩ ?_) (fun st hst => Runs.done (Or.inl hst))
    show m ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)
    simp only [TabMem, AskF]; rw [← h15]; xsep hm
  ·
    rename_i hb hn
    refine exit_runs fun m hm => runs_trans (hnew (fun h => ?_) h0 (bit_res hD.ok (hel h0) he' (beq_iff_eq.mpr hb)) _ ⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩ ?_)
      (fun st hst => Runs.done (Or.inl hst))
    · have h3 : us.getD (16 * p) 0#32 = BitVec.setWidth 32 s.regs.rbx.toBitVec := by
        apply BitVec.eq_of_toNat_eq
        rw [h, BitVec.toNat_setWidth, hK.rbx, hbx]; exact (Nat.mod_eq_of_lt hc32).symm
      rw [h3] at hn
      simp at hn
    · show m ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)
      simp only [TabMem, AskF]; rw [← h15]; xsep hm
  ·
    rename_i hb hn
    xcut (.c k)
    · refine ⟨⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩, hR.k1, Nat.le_refl _, by show s.regs.rdx.toBitVec = _; rw [hK.rdx]; exact hR.rdx, ?_, h0,
        bit_res hD.ok (hel h0) he' (beq_iff_eq.mpr hb), fun i h1 h2 => absurd h2 (by lia)⟩
      rw [hn, BitVec.toNat_setWidth, hK.rbx, hbx]; exact Nat.mod_eq_of_lt hc32
    · show m ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)
      simp only [TabMem, AskF]; rw [← h15]; xsep hm
    · show k < 100
      have := hR.k14; lia

set_option maxHeartbeats 4000000 in
theorem r_c {i : Nat} (hk : XInfixAt code i) (hR : Ready B b A us a k p t)
    (hsame : (us.getD (16 * p) 0#32).toNat = c → e ≠ 0 → st.resBit e = true → (∀ i, i < k → (us.getD (16 * p + 2 + i) 0#32).toNat = A.h (a + i)) → (k < 14 → (us.getD (16 * p + 2 + k) 0#32).toNat = 0) →
      ∀ q, Kp t q → (q.dmem ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__ask_same") q post)
    (hnew : (∃ i, i < k ∧ (us.getD (16 * p + 2 + i) 0#32).toNat ≠ A.h (a + i)) ∨ (k < 14 ∧ (us.getD (16 * p + 2 + k) 0#32).toNat ≠ 0) → e ≠ 0 → st.resBit e = true →
      ∀ q, Kp t q → (q.dmem ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__ask_new") q post) (m₀ : Nat) :
    (ccuts S B b A us a k p c e st img w F t).Region post (.c m₀) := by
  xenter hk
  obtain ⟨hK, h1, h2, h8, hc0, he0, her, hP⟩ := hpre
  obtain ⟨m', rfl⟩ : ∃ m', m₀ = m' + 1 := ⟨m₀ - 1, by lia⟩
  have hp := hR.hp
  rw [PLACES_eq] at hp
  have hl := hR.len
  have hk14 := hR.k14
  have htop := hR.top
  have hw := hR.wf
  have hcx : s.regs.rcx.toBitVec = B + BitVec.ofNat 64 (64 * p) := by rw [hK.rcx]; exact hR.rcx
  have h13 : s.regs.r13.toBitVec = slotAt b a := by rw [hK.r13]; exact hR.r13
  have hdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * k) := by rw [hK.rdx]; exact hR.rdx
  have t0 : IsSlot (s.regs.r13.toBitVec + s.regs.r8.toBitVec - 4#64) b (a + m') := slot_at h13 h8
  have t1 : AtT B (s.regs.rcx.toBitVec + s.regs.r8.toBitVec + 4#64) (16 * p + (2 + m')) :=
    AtT.place hcx (by rw [h8, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 2; lia)
  have t2 : AtT B (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + 8#64) (16 * p + (2 + k)) :=
    AtT.place hcx (by rw [hdx, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]; congr 2; lia)
  have hi0 : a + m' < 1024 := by lia
  have a0 := RdOK.of_wr (slot_wr hR.acc hi0 t0)
  have b1 : 16 * p + (2 + m') < us.length := by lia
  have a1 := t1.rd (n := us.length) hR.tw (by lia) (by lia)
  have hword : (us.getD (16 * p + (2 + m')) 0#32 == BitVec.ofNat 32 (A.h (a + m'))) = true ↔ (us.getD (16 * p + 2 + m') 0#32).toNat = A.h (a + m') := by
    rw [beq_iff_eq, Nat.add_assoc]
    constructor
    · intro h; rw [h, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Area.h_lt _ _)
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (Area.h_lt _ _)).symm
  simp only [TabMem]
  xrun hk stops ["wm_run__ask_same", "wm_run__ask_new"]
  ·
    rename_i hn
    refine exit_runs fun m hm => runs_trans (hnew (.inl ⟨m', by lia, fun h => by rw [hword.mpr h] at hn; cases hn⟩) he0 her _ ⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩ ?_) (fun st hst => Runs.done (Or.inl hst))
    show m ⊨ TabMem B b A us _
    simp only [TabMem]; xsep hm
  ·
    rename_i hy hz
    have hm1 : m' ≠ 0 := fun h0 => by
      subst h0; rw [h8] at hz; exact absurd hz (by decide)
    xcut (.c m')
    · refine ⟨⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩, by lia, by lia, ?_, hc0, he0, her, fun i g1 g2 => ?_⟩
      · show s.regs.r8.toBitVec - 4#64 = _
        rw [h8]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · by_cases hi : i = m'
        · subst hi; exact hword.mp (beq_iff_eq.mpr hy)
        · exact hP i (by lia) g2
    · show m ⊨ TabMem B b A us _
      simp only [TabMem]; xsep hm
    · show m' < m' + 1
      lia
  all_goals
    have hz := ‹s.regs.r8.toBitVec = 4#64›
    have hy := ‹us.getD (16 * p + (2 + m')) 0#32 = BitVec.ofNat 32 (A.h (a + m'))›
    have hm0 : m' = 0 := by
      have h3 := congrArg BitVec.toNat (h8.symm.trans hz)
      simp only [BitVec.toNat_ofNat] at h3; lia
    subst hm0
    have hall : ∀ i, i < k → (us.getD (16 * p + 2 + i) 0#32).toNat = A.h (a + i) := fun i g2 => by
      by_cases hi : i = 0
      · subst hi; exact hword.mp (beq_iff_eq.mpr hy)
      · exact hP i (by lia) g2
  ·
    have hz1 := ‹s.regs.rdx.toBitVec = 56#64›
    have h14 : k = 14 := by
      have h3 := congrArg BitVec.toNat (hdx.symm.trans hz1)
      simp only [BitVec.toNat_ofNat] at h3; lia
    refine exit_runs fun m hm => runs_trans (hsame hc0 he0 her hall (fun h => absurd h (by lia)) _ ⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩ ?_) (fun st hst => Runs.done (Or.inl hst))
    show m ⊨ TabMem B b A us _
    simp only [TabMem]; xsep hm
  have hz1 := ‹(s.regs.rdx.toBitVec == 56#64) = false›
  have h14 : k ≠ 14 := fun h => by subst h; rw [hdx] at hz1; exact absurd hz1 (by decide)
  have b2 : 16 * p + (2 + k) < us.length := by lia
  have a2 := t2.rd (n := us.length) hR.tw (by lia) (by lia)
  xrun hk stops ["wm_run__ask_same", "wm_run__ask_new"]
  ·
    rename_i hn
    refine exit_runs fun m hm => runs_trans (hnew (.inr ⟨by lia, fun h => ?_⟩) he0 her _ ⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩ ?_) (fun st hst => Runs.done (Or.inl hst))
    · rw [Nat.add_assoc] at h
      rw [show us.getD (16 * p + (2 + k)) 0#32 = 0#32 from BitVec.eq_of_toNat_eq h] at hn; exact absurd hn (by decide)
    show m ⊨ TabMem B b A us _
    simp only [TabMem]; xsep hm
  ·
    rename_i hn
    refine exit_runs fun m hm => runs_trans (hsame hc0 he0 her hall (fun _ => by rw [Nat.add_assoc, hn]; rfl) _ ⟨hK.rax, hK.rbx, hK.rcx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r10, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩ ?_) (fun st hst => Runs.done (Or.inl hst))
    show m ⊨ TabMem B b A us _
    simp only [TabMem]; xsep hm

theorem e_runs {i : Nat} (hk : XInfixAt code i) (hR : Ready B b A us a k p t) (hD : Dock S b st img t) (he : t.regs.r10.toBitVec.toNat = e) (hel : e ≠ 0 → LiveE st e)
    (hbx : t.regs.rbx.toBitVec.toNat = c) (hc32 : c < 2 ^ 32) (hc : c ≠ 0) (hnz : ∀ i, i < k → A.h (a + i) ≠ 0) (ho : SlotAt us p o)
    (hno : e = 0 ∨ st.resBit e = false → ∀ q, Kp t q → (q.dmem ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hsame : ∀ e0, o = some ⟨c, e0, A.nodesUp a k⟩ → e ≠ 0 → st.resBit e = true → ∀ q, Kp t q → (q.dmem ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)) →
      Runs (Kraken.Labels.label! "wm_run__ask_same") q post)
    (hnew : (∀ e0, o ≠ some ⟨c, e0, A.nodesUp a k⟩) → e ≠ 0 → st.resBit e = true → ∀ q, Kp t q → (q.dmem ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)) →
      Runs (Kraken.Labels.label! "wm_run__ask_new") q post)
    (hm : t.dmem ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)) : Runs (Kraken.Labels.label! "wm_run__ask_e") t post := by
  have hiff := ho.same_iff (as := A.nodesUp a k) hc (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨g1, g2⟩ := nodesUp_get (List.getElem?_eq_getElem hj)
    rw [g2]; exact hnz j g1) (by rw [nodesUp_length]; exact hR.k14)
  rw [nodesUp_length] at hiff
  have hargs : (∀ j x, (A.nodesUp a k)[j]? = some x → (us.getD (16 * p + 2 + j) 0#32).toNat = x) ↔ ∀ j, j < k → (us.getD (16 * p + 2 + j) 0#32).toNat = A.h (a + j) := by
    constructor
    · intro h j hj
      have hj' : j < (A.nodesUp a k).length := by rw [nodesUp_length]; exact hj
      have h1 := List.getElem?_eq_getElem hj'
      rw [h j _ h1]; exact (nodesUp_get h1).2
    · intro h j x hx
      obtain ⟨g1, rfl⟩ := nodesUp_get hx
      exact h j g1
  rw [hargs] at hiff
  refine (ccuts S B b A us a k p c e st img w F t).runs_label (fun c' => match c' with
    | .e => r_e hk hR hD he hel hbx hc32 hno (fun h1 h2 h3 => hnew (fun e0 h => h1 (hiff.mpr ⟨e0, h⟩).1) h2 h3)
    | .c m => r_c hk hR (fun h1 h2 h3 h4 h5 => by
        obtain ⟨e0, h⟩ := hiff.mp ⟨h1, h4, h5⟩
        exact hsame e0 h h2 h3) (fun h1 h2 h3 => hnew (fun e0 h => by
        obtain ⟨-, g1, g2⟩ := hiff.mpr ⟨e0, h⟩
        rcases h1 with ⟨j, g3, g4⟩ | ⟨g3, g4⟩
        · exact g4 (g1 j g3)
        · exact g4 (g2 g3)) h2 h3) m) .e rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm

end Same

end ConLecheX86.F2.Prove.Head.Ask
