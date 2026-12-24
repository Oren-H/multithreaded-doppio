import ConLecheX86.F2.Prove.Head.ArmAsk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.Hand.Kept.FrAsk (AskTab PLACES PLACES_eq)

namespace ConLecheX86.F2.Prove.Head.Ask

/-! ## The slots while their nodes are filled in -/

structure Slots (st : Store) (A : Area) (a k : Nat) : Prop where
  rcd : ∀ i, i < k → A.h (a + i) = 0 → RecIn (A.p (a + i))
  live : ∀ i, i < k → A.nodeOf (a + i) ≠ 0 → LiveE st (A.nodeOf (a + i))

/-- `A'` is `A` with the nodes of the slots from `a + m` on filled in. -/
structure Filled (A A' : Area) (a k m : Nat) : Prop where
  wf : A'.Wf
  rc : A'.rc = A.rc
  nx : A'.nx = A.nx
  p : ∀ i, i < 1024 → A'.p i = A.p i
  node : ∀ i, i < 1024 → A'.nodeOf i = A.nodeOf i
  done : ∀ i, m ≤ i → i < k → A'.h (a + i) ≠ 0
  out : ∀ i, i < 1024 → A.h i ≠ 0 → A'.h i = A.h i

theorem r_congr {A A' : Area} (h : A'.rc = A.rc) (o j : Nat) : A'.r o j = A.r o j := by simp only [Area.r, h]

theorem Filled.refl {A : Area} (h : A.Wf) (a k : Nat) : Filled A A a k k := ⟨h, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun i h1 h2 => absurd h2 (by lia), fun _ _ _ => rfl⟩

theorem setH_nat (A : Area) (i v : Nat) : A.setH i (BitVec.ofNat 32 v).toNat = A.setH i v := by simp only [Area.setH, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- One slot more. -/
theorem Filled.step {A A' : Area} {a k m : Nat} (h : Filled A A' a k (m + 1)) (hi : a + m < 1024) (hn : A'.nodeOf (a + m) ≠ 0) :
    Filled A (A'.fillNode (a + m)) a k m ∧ (A'.fillNode (a + m)).h (a + m) = A'.nodeOf (a + m) := by
  unfold Area.fillNode
  by_cases h0 : A'.h (a + m) = 0
  · rw [ite_eq_left h0]
    have hv : A'.rh (A'.p (a + m)) < 2 ^ 32 := Area.r_lt _ _ _
    have hh : ∀ j, (A'.setH (a + m) (A'.rh (A'.p (a + m)))).h j = if a + m = j then A'.rh (A'.p (a + m)) else A'.h j := fun j => Area.h_setH h.wf hi hv
    have hp : ∀ j, (A'.setH (a + m) (A'.rh (A'.p (a + m)))).p j = A'.p j := fun j => Area.p_setH hi
    have hnode : A'.nodeOf (a + m) = A'.rh (A'.p (a + m)) := by unfold Area.nodeOf; rw [ite_eq_left h0]
    have hself : (A'.setH (a + m) (A'.rh (A'.p (a + m)))).h (a + m) = A'.nodeOf (a + m) := by rw [hh, ite_eq_left rfl, hnode]
    refine ⟨⟨h.wf.setH _ _, h.rc, h.nx, fun j hj => (hp j).trans (h.p j hj), fun j hj => ?_, fun j h1 h2 => ?_, fun j hj hne => ?_⟩, hself⟩
    · by_cases he : a + m = j
      · subst he
        have : (A'.setH (a + m) (A'.rh (A'.p (a + m)))).nodeOf (a + m) = A'.nodeOf (a + m) := by
          rw [show (A'.setH (a + m) (A'.rh (A'.p (a + m)))).nodeOf (a + m) = _ from ite_eq_right (by rw [hself]; exact hn), hself]
        rw [this]; exact h.node _ hj
      · rw [← h.node j hj]
        unfold Area.nodeOf
        rw [hh, hp, ite_eq_right he]; rfl
    · by_cases he : m = j
      · subst he; rw [hself]; exact hn
      · rw [hh, ite_eq_right (by lia)]; exact h.done j (by lia) h2
    · by_cases he : a + m = j
      · subst he; exact absurd ((h.out _ hj hne).symm.trans h0) hne
      · rw [hh, ite_eq_right he]; exact h.out j hj hne
  · rw [ite_eq_right h0]
    have hself : A'.h (a + m) = A'.nodeOf (a + m) := by unfold Area.nodeOf; rw [ite_eq_right h0]
    refine ⟨⟨h.wf, h.rc, h.nx, h.p, h.node, fun j h1 h2 => ?_, h.out⟩, hself⟩
    by_cases he : m = j
    · subst he; exact h0
    · exact h.done j (by lia) h2

/-! ## The share and the place, as the text computes them -/

theorem far_ult (X : BitVec 64) {c : BitVec 64} {cnt : Nat} (hc : c = BitVec.ofNat 64 cnt) (h1 : cnt ≤ 4096) :
    (2097152#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (X >>> 24))) * (4096#64 - c)) = askFar X cnt := by
  have e1 : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (X >>> 24)))).toNat = X.toNat / 2 ^ 24 % 2 ^ 16 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia
  have e2 : (4096#64 - c).toNat = 4096 - cnt := by
    rw [hc]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e3 : X.toNat / 2 ^ 24 % 2 ^ 16 * (4096 - cnt) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.sub_le _ _)) (by decide)
  unfold askFar
  rw [BitVec.ult_eq_decide, BitVec.toNat_mul, e1, e2, Nat.mod_eq_of_lt e3]
  rfl

theorem mask6 {y : Nat} (hy : y < 2 ^ 25) : y &&& 33554368 = 64 * (y / 64) := by
  have h1 : (33554368 : Nat) = (2 ^ 19 - 1) <<< 6 := by decide
  have h2 : 64 * (y / 64) = (y / 64) <<< 6 := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, show y / 64 = y / 2 ^ 6 from rfl, Nat.testBit_div_two_pow]
  by_cases h : 6 ≤ i
  · rw [decide_eq_true (show i ≥ 6 from h), Bool.true_and, Bool.true_and, show i - 6 + 6 = i by lia]
    by_cases h3 : i - 6 < 19
    · rw [decide_eq_true h3, Bool.and_true]
    · rw [decide_eq_false h3, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by lia)))).symm
  · rw [decide_eq_false (show ¬ i ≥ 6 from h), Bool.false_and, Bool.false_and, Bool.and_false]

theorem place_word (X : BitVec 64) : X >>> 39 &&& 33554368#64 = BitVec.ofNat 64 (64 * askPlace X) := by
  have hX := X.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (33554368#64).toNat = 33554368 from rfl, mask6 (by lia), BitVec.toNat_ofNat]
  unfold askPlace
  lia

/-- What the hash loop keeps of the registers. -/
structure KpH (s q : MachineData) : Prop where
  rax : q.regs.rax = s.regs.rax
  rbx : q.regs.rbx = s.regs.rbx
  rdx : q.regs.rdx = s.regs.rdx
  rsi : q.regs.rsi = s.regs.rsi
  rbp : q.regs.rbp = s.regs.rbp
  rsp : q.regs.rsp = s.regs.rsp
  r11 : q.regs.r11 = s.regs.r11
  r12 : q.regs.r12 = s.regs.r12
  r13 : q.regs.r13 = s.regs.r13
  r14 : q.regs.r14 = s.regs.r14
  r15 : q.regs.r15 = s.regs.r15
  df : q.df = s.df
  zmms : q.zmms = s.zmms

section Hash
variable [XHost] {S B b : BitVec 64} {A : Area} {us : List (BitVec 32)} {a k e cnt : Nat} {st : Store} {img : StoreImg2} {w : HW} {F : SepProp} {t : MachineData}
  {post : MachineState → Prop} {x₀ : BitVec 64}

/-- What stands before the hash loop. -/
structure ReadyH (b : BitVec 64) (A : Area) (st : Store) (a k : Nat) (w : HW) (t : MachineData) (x₀ : BitVec 64) : Prop where
  wf : A.Wf
  acc : AreaAcc b
  k1 : 1 ≤ k
  k14 : k ≤ 14
  top : a + k ≤ 1024
  slots : Slots st A a k
  r13 : t.regs.r13.toBitVec = slotAt b a
  rdx : t.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * k)
  r8 : t.regs.r8.toBitVec = BitVec.ofNat 64 (4 * k)
  rcx : t.regs.rcx.toBitVec = x₀
  r11 : t.regs.r11.toBitVec = askMul
  rsi : t.regs.rsi.toBitVec = w.mode

inductive HCut where
  | h (A' : Area) (m : Nat) (x : BitVec 64)
  /-- the node of the slot `a + m` is in `rdi`, and in the slot -/
  | n (A' : Area) (m : Nat) (x : BitVec 64)

def hcuts (S B b : BitVec 64) (A : Area) (us : List (BitVec 32)) (a k : Nat) (st : Store) (img : StoreImg2) (w : HW) (F : SepProp) (t : MachineData) (x₀ : BitVec 64) : Cuts HCut where
  lab | .h .. => "wm_run__ask_h" | .n .. => "wm_run__ask_n"
  pre
    | .h A' m x => fun q => KpH t q ∧ 1 ≤ m ∧ m ≤ k ∧ q.regs.r8.toBitVec = BitVec.ofNat 64 (4 * m) ∧ q.regs.rcx.toBitVec = x ∧ Filled A A' a k m ∧
        askHash st A a k x₀ = askHash st A' a m x
    | .n A' m x => fun q => KpH t q ∧ m + 1 ≤ k ∧ q.regs.r8.toBitVec = BitVec.ofNat 64 (4 * (m + 1)) ∧ q.regs.rcx.toBitVec = x ∧ Filled A A' a k m ∧
        q.regs.rdi.toBitVec = BitVec.ofNat 64 (A'.h (a + m)) ∧ LiveE st (A'.h (a + m)) ∧
        askHash st A a k x₀ = if st.resBit (A'.h (a + m)) then askHash st A' a m ((x + BitVec.ofNat 64 (A'.h (a + m))) * askMul) else (A', none)
  mem
    | .h A' _ _ | .n A' _ _ => fun _ => Satisfies (TabMem B b A' us (AskF S t.regs.r15.toBitVec b B img w F))
  meas | .h _ m _ => fun _ => 2 * m | .n _ m _ => fun _ => 2 * m + 1

set_option maxHeartbeats 4000000 in
theorem r_h {i : Nat} (hk : XInfixAt code i) (hR : ReadyH b A st a k w t x₀) (hD : Dock S b st img t)
    (hstop : ∀ A', askHash st A a k x₀ = (A', none) → (∃ m, Filled A A' a k m) → ∀ q, KpH t q →
      (q.dmem ⊨ TabMem B b A' us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__asked") q post) (A' : Area) (m₀ : Nat) (x : BitVec 64) :
    (hcuts S B b A us a k st img w F t x₀).Region post (.h A' m₀ x) := by
  xenter hk
  obtain ⟨hK, h1, h2, h8, hcx, hf, heq⟩ := hpre
  obtain ⟨m', rfl⟩ : ∃ m', m₀ = m' + 1 := ⟨m₀ - 1, by lia⟩
  have hk14 := hR.k14
  have htop := hR.top
  have hw := hf.wf
  have hi0 : a + m' < 1024 := by lia
  have h13 : s.regs.r13.toBitVec = slotAt b a := by rw [hK.r13]; exact hR.r13
  have t0 : IsSlot (s.regs.r13.toBitVec + s.regs.r8.toBitVec - 4#64) b (a + m') := slot_at h13 h8
  have t1 : IsSlot2 (s.regs.r13.toBitVec + s.regs.r8.toBitVec + 4092#64) b (a + m') := ⟨by rw [← t0.eq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
  have aw := slot_wr hR.acc hi0 t0
  have a0 := RdOK.of_wr aw
  have a1 := RdOK.of_wr (slot2_wr hR.acc hi0 t1)
  have hbp : s.regs.rbp.toBitVec = b := by rw [hK.rbp]; exact hD.rbp
  simp only [TabMem]
  have hsucc : askHash st A' a (m' + 1) x = if A'.nodeOf (a + m') = 0 then (A', none)
      else if st.resBit (A'.nodeOf (a + m')) then askHash st (A'.fillNode (a + m')) a m' ((x + BitVec.ofNat 64 (A'.nodeOf (a + m'))) * askMul)
      else (A'.fillNode (a + m'), none) := rfl
  xstep 4
  ·
    rename_i hz
    have hne : A'.h (a + m') ≠ 0 := fun h => by rw [h] at hz; exact absurd hz (by decide)
    have hnd : A'.nodeOf (a + m') = A'.h (a + m') := by unfold Area.nodeOf; rw [ite_eq_right hne]
    have hfl : A'.fillNode (a + m') = A' := by unfold Area.fillNode; rw [ite_eq_right hne]
    have hf1 := (hf.step hi0 (by rw [hnd]; exact hne)).1
    rw [hfl] at hf1 hsucc
    rw [hnd, ite_eq_right hne] at hsucc
    have hlv := hR.slots.live m' (by lia)
    rw [← hf.node _ hi0, hnd] at hlv
    xcut (.n A' m' x)
    · exact ⟨⟨hK.rax, hK.rbx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩, h2, h8, hcx, hf1, zext (Area.h_val _ _), hlv hne, heq.trans hsucc⟩
    · show m ⊨ TabMem B b A' us _
      simp only [TabMem]; xsep hm
    · show 2 * m' + 1 < 2 * (m' + 1)
      lia
  rename_i hz
  have h0 : A'.h (a + m') = 0 := by
    have h3 := congrArg BitVec.toNat hz
    rw [Area.h_val] at h3; exact h3
  have h00 : A.h (a + m') = 0 := by
    by_cases h : A.h (a + m') = 0
    · exact h
    · exact absurd ((hf.out _ hi0 h).symm.trans h0) h
  have hin : RecIn (A'.p (a + m')) := by rw [hf.p _ hi0]; exact hR.slots.rcd m' (by lia) h00
  have hnd : A'.nodeOf (a + m') = A'.rh (A'.p (a + m')) := by unfold Area.nodeOf; rw [ite_eq_left h0]
  have hfl : A'.fillNode (a + m') = A'.setH (a + m') (A'.rh (A'.p (a + m'))) := by unfold Area.fillNode; rw [ite_eq_left h0]
  have hlv := hR.slots.live m' (by lia)
  rw [← hf.node _ hi0, hnd] at hlv
  have t2 : IsRec (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (A'.p (a + m'))) + 8#64) b (A'.p (a + m')) 2 :=
    IsRec.w2 ⟨by rw [hbp, zext (Area.p_val _ _)]⟩
  have a2 := RdOK.of_wr (rec_wr (m := 4) hR.acc hin (by lia) t2)
  rw [hnd] at hsucc
  xrun hk
  ·
    rename_i hr
    have hr0 : A'.rh (A'.p (a + m')) = 0 := by
      have h3 := congrArg BitVec.toNat hr
      rw [Area.r_val] at h3; exact h3
    rw [ite_eq_left hr0] at hsucc
    refine exit_runs fun m hm => runs_trans (hstop A' (heq.trans hsucc) ⟨_, hf⟩ _ ⟨hK.rax, hK.rbx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩ ?_) (fun st hst => Runs.done (Or.inl hst))
    show m ⊨ TabMem B b A' us _
    simp only [TabMem]; xsep hm
  ·
    rename_i hr
    have hr0 : A'.rh (A'.p (a + m')) ≠ 0 := fun h => by
      rw [show A'.r (A'.p (a + m')) 2 = 0 from h] at hr; exact absurd hr (by decide)
    obtain ⟨hf1, hself⟩ := hf.step hi0 (by rw [hnd]; exact hr0)
    rw [ite_eq_right hr0] at hsucc
    rw [hnd] at hself
    rw [← hself] at hsucc
    xcut (.n (A'.fillNode (a + m')) m' x)
    · refine ⟨⟨hK.rax, hK.rbx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩, h2, h8, hcx, hf1, ?_, by rw [hself]; exact hlv hr0, heq.trans hsucc⟩
      rw [hself]; exact zext (Area.r_val _ _ _)
    · show m ⊨ TabMem B b (A'.fillNode (a + m')) us _
      rw [hfl, show A'.rh (A'.p (a + m')) = A'.r (A'.p (a + m')) 2 from rfl, ← setH_nat]
      simp only [TabMem]; xsep hm
    · show 2 * m' + 1 < 2 * (m' + 1)
      lia

/-- The term under way, as the header's words and the last frame's record say it. -/
structure TermAt (A : Area) (img : StoreImg2) (w : HW) (e : Nat) : Prop where
  run : w.mode = 0#64 → (BitVec.setWidth 32 w.rk).toNat = e
  frame : w.mode ≠ 0#64 → ∃ o, w.mode = BitVec.ofNat 64 o ∧ RecIn o ∧ A.r o 1 + 3 < img.us.length ∧ (img.us.getD (A.r o 1 + 3) 0#32).toNat = e

set_option maxHeartbeats 8000000 in
theorem r_n {i : Nat} (hk : XInfixAt code i) (hR : ReadyH b A st a k w t x₀) (hD : Dock S b st img t) (hT : TermAt A img w e) (hc : w.c = BitVec.ofNat 64 cnt) (hc1 : cnt ≤ 4096)
    (hstop : ∀ A', askHash st A a k x₀ = (A', none) → (∃ m, Filled A A' a k m) → ∀ q, KpH t q →
      (q.dmem ⊨ TabMem B b A' us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hfar : ∀ A' x, askHash st A a k x₀ = (A', some x) → askFar x cnt = true → Filled A A' a k 0 → ∀ q, KpH t q →
      (q.dmem ⊨ TabMem B b A' us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hgo : ∀ A' x, askHash st A a k x₀ = (A', some x) → askFar x cnt = false → Filled A A' a k 0 → ∀ q, KpH t q → q.regs.rcx.toBitVec = B + BitVec.ofNat 64 (64 * askPlace x) →
      q.regs.r10.toBitVec.toNat = e → (q.dmem ⊨ TabMem B b A' us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__ask_e") q post)
    (A' : Area) (m₀ : Nat) (x : BitVec 64) : (hcuts S B b A us a k st img w F t x₀).Region post (.n A' m₀ x) := by
  xenter hk
  obtain ⟨hK, h2, h8, hcx, hf, hdi, hlv, heq⟩ := hpre
  have hk14 := hR.k14
  have h15 : s.regs.r15.toBitVec = t.regs.r15.toBitVec := by rw [hK.r15]
  have hB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hD.ar
  have hcp : img.us.length ≤ 2 ^ 32 := by rw [hD.ok.arena.len]; exact hD.ok.wf2.cap_le
  have hdn : s.regs.rdi.toBitVec.toNat = A'.h (a + m₀) := by rw [hdi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (Area.h_lt _ _) (by decide))
  have hi : s.regs.rdi.toBitVec.toNat < img.us.length := by rw [hdn]; exact hD.lt hlv
  have h14 : s.regs.r14.toBitVec = S := by rw [hK.r14]; exact hD.r14
  have hbp : s.regs.rbp.toBitVec = b := by rw [hK.rbp]; exact hD.rbp
  have hr11 : s.regs.r11.toBitVec = askMul := by rw [hK.r11]; exact hR.r11
  have hS : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hD.sb
  have hH : RdOK s.regs.rbp.toBitVec 128 := by rw [hbp]; exact hD.hb
  have hmemeq : ∀ A'', TabMem B b A'' us (AskF S t.regs.r15.toBitVec b B img w F) = (X86WP.Heap.pointsToWords32 B us ∗ AreaC b A'' ∗
      X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ HwC s.regs.rbp.toBitVec w ∗ ((s.regs.r14.toBitVec + 3688#64) ↦₆₄ B) ∗ F) := fun A'' => by
    simp only [TabMem, AskF]; rw [h15, h14, hbp]
  rw [hmemeq]
  simp only [HwC]
  xstep 7
  ·
    rename_i hb
    rw [bit_res hD.ok hlv hdn hb, ite_eq_right Bool.false_ne_true] at heq
    refine exit_runs fun m hm => runs_trans (hstop A' heq ⟨_, hf⟩ _ ⟨hK.rax, hK.rbx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩ ?_) (fun st hst => Runs.done (Or.inl hst))
    rw [hmemeq]; simp only [HwC]; xsep hm
  ·
    rename_i hb _ _ _ _ hz
    rw [bit_res hD.ok hlv hdn (beq_iff_eq.mpr hb), ite_eq_left rfl] at heq
    have hm1 : m₀ ≠ 0 := fun h0 => by
      subst h0; rw [h8] at hz; exact absurd hz (by decide)
    xcut (.h A' m₀ ((x + BitVec.ofNat 64 (A'.h (a + m₀))) * askMul))
    · refine ⟨⟨hK.rax, hK.rbx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩, by lia, by lia, ?_, ?_, hf, heq⟩
      · show s.regs.r8.toBitVec - 4#64 = _
        rw [h8]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec) * s.regs.r11.toBitVec = _
        rw [hdi, hcx, hr11, BitVec.add_comm]
    · show m ⊨ TabMem B b A' us _
      rw [hmemeq]; simp only [HwC]; xsep hm
    · show 2 * m₀ < 2 * m₀ + 1
      lia
  have hb := ‹img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32›
  have hz := ‹s.regs.r8.toBitVec = 4#64›
  rw [bit_res hD.ok hlv hdn (beq_iff_eq.mpr hb), ite_eq_left rfl] at heq
  have hm0 : m₀ = 0 := by
    have h3 := congrArg BitVec.toNat (h8.symm.trans hz)
    simp only [BitVec.toNat_ofNat] at h3; lia
  subst hm0
  obtain ⟨X, hX⟩ : ∃ X, X = (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec) * s.regs.r11.toBitVec := ⟨_, rfl⟩
  rw [← hX]
  have heq' : askHash st A a k x₀ = (A', some X) := by
    rw [heq, hX, hdi, hcx, hr11, BitVec.add_comm]; rfl
  clear hX heq hb hz h8
  have hf0 := far_ult X hc hc1
  xstep 8
  ·
    rename_i hu
    refine exit_runs fun m hm => runs_trans (hfar A' X heq' (hf0.symm.trans hu) hf _ ⟨hK.rax, hK.rbx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩ ?_) (fun st hst => Runs.done (Or.inl hst))
    rw [hmemeq]; simp only [HwC]; xsep hm
  rename_i hu
  have hnf := hf0.symm.trans hu
  have hrsi : s.regs.rsi.toBitVec = w.mode := by rw [hK.rsi]; exact hR.rsi
  have hpl : B + (X >>> 39 &&& 33554368#64) = B + BitVec.ofNat 64 (64 * askPlace X) := by rw [place_word]
  clear hf0 hu
  xstep 6
  ·
    rename_i hm0
    refine exit_runs fun m hm => runs_trans (hgo A' X heq' hnf hf _ ⟨hK.rax, hK.rbx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩ hpl ?_ ?_) (fun st hst => Runs.done (Or.inl hst))
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 w.rk)).toNat = e
      rw [BitVec.toNat_setWidth, hT.run (hrsi.symm.trans hm0)]
      have := hT.run (hrsi.symm.trans hm0)
      have h3 := (BitVec.setWidth 32 w.rk).isLt
      lia
    · rw [hmemeq]; simp only [HwC]; xsep hm
  ·
    rename_i hm0
    obtain ⟨o, ho, hin, hlt, hte⟩ := hT.frame (fun h => by rw [hrsi, h] at hm0; exact absurd hm0 (by decide))
    rw [← r_congr hf.rc] at hlt hte
    have hw := hf.wf
    have t2 : IsRec (s.regs.rbp.toBitVec + s.regs.rsi.toBitVec + 4#64) b o 1 := IsRec.w1 ⟨by rw [hbp, hrsi, ho]⟩
    have a2 := RdOK.of_wr (rec_wr (m := 4) hR.acc hin (by lia) t2)
    have hz : (BitVec.setWidth 64 (BitVec.ofNat 32 (A'.r o 1))).toNat = A'.r o 1 := by
      rw [zext (Area.r_val _ _ _), BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (Area.r_lt _ _ _) (by decide))
    have hi3 : (BitVec.setWidth 64 (BitVec.ofNat 32 (A'.r o 1))).toNat + 3 < img.us.length := by rw [hz]; exact hlt
    xrun hk stops ["wm_run__ask_e"]
    refine exit_runs fun m hm => runs_trans (hgo A' X heq' hnf hf _ ⟨hK.rax, hK.rbx, hK.rdx, hK.rsi, hK.rbp, hK.rsp, hK.r11, hK.r12, hK.r13, hK.r14, hK.r15, hK.df, hK.zmms⟩ hpl ?_ ?_) (fun st hst => Runs.done (Or.inl hst))
    · show (BitVec.setWidth 64 (img.us.getD ((BitVec.setWidth 64 (BitVec.ofNat 32 (A'.r o 1))).toNat + 3) 0#32)).toNat = e
      have h3 := (img.us.getD (A'.r o 1 + 3) 0#32).isLt
      rw [hz, BitVec.toNat_setWidth, ← hte]; lia
    · rw [hmemeq]; simp only [HwC]; xsep hm

theorem hash_runs {i : Nat} (hk : XInfixAt code i) (hR : ReadyH b A st a k w t x₀) (hD : Dock S b st img t) (hT : TermAt A img w e) (hc : w.c = BitVec.ofNat 64 cnt) (hc1 : cnt ≤ 4096)
    (hstop : ∀ A', askHash st A a k x₀ = (A', none) → (∃ m, Filled A A' a k m) → ∀ q, KpH t q →
      (q.dmem ⊨ TabMem B b A' us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hfar : ∀ A' x, askHash st A a k x₀ = (A', some x) → askFar x cnt = true → Filled A A' a k 0 → ∀ q, KpH t q →
      (q.dmem ⊨ TabMem B b A' us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hgo : ∀ A' x, askHash st A a k x₀ = (A', some x) → askFar x cnt = false → Filled A A' a k 0 → ∀ q, KpH t q → q.regs.rcx.toBitVec = B + BitVec.ofNat 64 (64 * askPlace x) →
      q.regs.r10.toBitVec.toNat = e → (q.dmem ⊨ TabMem B b A' us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__ask_e") q post)
    (hm : t.dmem ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)) : Runs (Kraken.Labels.label! "wm_run__ask_h") t post :=
  (hcuts S B b A us a k st img w F t x₀).runs_label (fun c => match c with
    | .h A' m x => r_h hk hR hD hstop A' m x
    | .n A' m x => r_n hk hR hD hT hc hc1 hstop hfar hgo A' m x) (.h A k x₀) rfl
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hR.k1, Nat.le_refl _, hR.r8, hR.rcx, Filled.refl hR.wf _ _, rfl⟩ hm

theorem KpH.trans {r q : MachineData} (h1 : KpH t r) (h2 : KpH r q) : KpH t q :=
  ⟨h2.rax.trans h1.rax, h2.rbx.trans h1.rbx, h2.rdx.trans h1.rdx, h2.rsi.trans h1.rsi, h2.rbp.trans h1.rbp, h2.rsp.trans h1.rsp, h2.r11.trans h1.r11, h2.r12.trans h1.r12,
    h2.r13.trans h1.r13, h2.r14.trans h1.r14, h2.r15.trans h1.r15, h2.df.trans h1.df, h2.zmms.trans h1.zmms⟩

/-- **The question's loops, whole.** The table stands for the map `g`; `c` is the constant. -/
theorem ask_loops {i : Nat} {g : Nat → Option AskSlot} {c : Nat} (hk : XInfixAt code i) (hR : ReadyH b A st a k w t (BitVec.ofNat 64 c)) (hD : Dock S b st img t) (hT : TermAt A img w e)
    (hcn : w.c = BitVec.ofNat 64 cnt) (hc1 : cnt ≤ 4096) (hbx : t.regs.rbx.toBitVec.toNat = c) (hc32 : c < 2 ^ 32) (hc : c ≠ 0) (hel : e ≠ 0 → LiveE st e) (htab : AskTab g us)
    (htw : WrOK B (4 * us.length))
    (hno : ∀ A' o, askHash st A a k (BitVec.ofNat 64 c) = (A', o) → (o = none ∨ ∃ x, o = some x ∧ (askFar x cnt = true ∨ e = 0 ∨ st.resBit e = false)) → (∃ m, Filled A A' a k m) →
      ∀ q, KpH t q → (q.dmem ⊨ TabMem B b A' us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hsame : ∀ A' x e₀, askHash st A a k (BitVec.ofNat 64 c) = (A', some x) → askFar x cnt = false → e ≠ 0 → st.resBit e = true → g (askPlace x) = some ⟨c, e₀, A'.nodesUp a k⟩ →
      Filled A A' a k 0 → ∀ q, KpH t q → q.regs.rcx.toBitVec = B + BitVec.ofNat 64 (64 * askPlace x) → q.regs.r10.toBitVec.toNat = e →
      (q.dmem ⊨ TabMem B b A' us (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__ask_same") q post)
    (hnew : ∀ A' x us', askHash st A a k (BitVec.ofNat 64 c) = (A', some x) → askFar x cnt = false → e ≠ 0 → st.resBit e = true →
      (∀ e₀, g (askPlace x) ≠ some ⟨c, e₀, A'.nodesUp a k⟩) → Filled A A' a k 0 → us'.length = us.length →
      AskTab (fun q => if q = askPlace x then some ⟨c, e, A'.nodesUp a k⟩ else g q) us' →
      ∀ q, KpH t q → (q.dmem ⊨ TabMem B b A' us' (AskF S t.regs.r15.toBitVec b B img w F)) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hm : t.dmem ⊨ TabMem B b A us (AskF S t.regs.r15.toBitVec b B img w F)) : Runs (Kraken.Labels.label! "wm_run__ask_h") t post := by
  refine hash_runs hk hR hD hT hcn hc1 (fun A' h1 h2 q h3 h4 => hno A' none h1 (.inl rfl) h2 q h3 h4)
    (fun A' x h1 h2 h3 q h4 h5 => hno A' (some x) h1 (.inr ⟨x, rfl, .inl h2⟩) ⟨0, h3⟩ q h4 h5) (fun A' x h1 h2 h3 r h4 hrcx hr10 hmr => ?_) hm
  have hp : askPlace x < PLACES := by rw [PLACES_eq]; exact askPlace_lt x
  have hnz : ∀ j, j < k → A'.h (a + j) ≠ 0 := fun j hj => h3.done j (Nat.zero_le _) hj
  have hRe : Ready B b A' us a k (askPlace x) r :=
    ⟨h3.wf, hR.acc, htw, htab.len, hp, hR.k1, hR.k14, hR.top, by rw [h4.r13]; exact hR.r13, by rw [h4.rdx]; exact hR.rdx, hrcx⟩
  have hDr : Dock S b st img r := ⟨by rw [h4.r14]; exact hD.r14, by rw [h4.rbp]; exact hD.rbp, hD.ok, by rw [h4.r15]; exact hD.ar, hD.sb, hD.hb⟩
  have hbr : r.regs.rbx.toBitVec.toNat = c := by rw [h4.rbx]; exact hbx
  have h15 : r.regs.r15.toBitVec = t.regs.r15.toBitVec := by rw [h4.r15]
  have hKp : ∀ {q}, Kp r q → KpH t q := fun {q} hq => h4.trans ⟨hq.rax, hq.rbx, hq.rdx, hq.rsi, hq.rbp, hq.rsp, hq.r11, hq.r12, hq.r13, hq.r14, hq.r15, hq.df, hq.zmms⟩
  rw [← h15] at hmr hno hsame hnew
  refine e_runs hk hRe hDr hr10 hel hbr hc32 hc hnz (htab.slot _ hp)
    (fun g1 q g2 g3 => hno A' (some x) h1 (.inr ⟨x, rfl, .inr g1⟩) ⟨0, h3⟩ q (hKp g2) g3)
    (fun e₀ g1 g2 g3 q g4 g5 => hsame A' x e₀ h1 h2 g2 g3 g1 h3 q (hKp g4) (by rw [g4.rcx]; exact hrcx) (by rw [g4.r10]; exact hr10) g5)
    (fun g1 g2 g3 q g4 g5 => ?_) hmr
  have hRq : Ready B b A' us a k (askPlace x) q :=
    ⟨h3.wf, hR.acc, htw, htab.len, hp, hR.k1, hR.k14, hR.top, by rw [g4.r13]; exact hRe.r13, by rw [g4.rdx]; exact hRe.rdx, by rw [g4.rcx]; exact hrcx⟩
  have e1 : (BitVec.setWidth 32 q.regs.rbx.toBitVec).toNat = c := by
    rw [BitVec.toNat_setWidth, g4.rbx, hbr]; exact Nat.mod_eq_of_lt hc32
  have he32 : e < 2 ^ 32 := Nat.lt_of_lt_of_le (hD.lt (hel g2)) (by rw [hD.ok.arena.len]; exact hD.ok.wf2.cap_le)
  have e2 : (BitVec.setWidth 32 q.regs.r10.toBitVec).toNat = e := by
    rw [BitVec.toNat_setWidth, g4.r10, hr10]; exact Nat.mod_eq_of_lt he32
  refine new_runs hk hRq (by rw [e1]; exact hc) hnz (fun q' us' k1 k2 k3 k4 k5 => ?_) g5
  rw [e1, e2] at k3
  have hKq : KpH t q' := (hKp g4).trans ⟨k1.rax, k1.rbx, k1.rdx, k1.rsi, k1.rbp, k1.rsp, k1.r11, k1.r12, k1.r13, k1.r14, k1.r15, k1.df, k1.zmms⟩
  exact hnew A' x us' h1 h2 g2 g3 g1 h3 k2 (htab.put k2 k3 k4) q' hKq k5

end Hash

end ConLecheX86.F2.Prove.Head.Ask
