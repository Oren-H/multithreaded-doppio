import ConLecheX86.F2.Prove.Walk.LrTopCode
import ConLecheX86.Hand.Lx.PoolIntern
import ConLecheX86.Hand.Kept.LrTab

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)
open ConLecheX86.Hand.Lx.PoolIntern (wr32 u32Of_wr32 length_wr32 wrCell off_eq)
open ConLecheX86.Hand.Kept.LrTab (KeyCells IsKey)

namespace ConLecheX86.F2.Prove.Walk.LrTopKey

/-- One entry more. -/
theorem cells_step {L k i : Nat} {v : Nat → Nat} {W : List (BitVec 64)} (h : KeyCells L k v i W) (hk : k ≤ 11) (hi : i < k)
    (x : BitVec 32) (hx : x.toNat = v i) : KeyCells L k v (i + 1) (wr32 W (4 * (12 - k + i)) x) := by
  obtain ⟨hl, hc⟩ := h
  refine ⟨by rw [length_wr32]; exact hl, fun c hc12 => ?_⟩
  rw [u32Of_wr32 _ _ _ _ (by lia), hc c hc12]
  by_cases e : c = 12 - k + i
  · subst e
    rw [ite_eq_left rfl, ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_left (by lia), show 12 - k + i - (12 - k) = i by lia]
    exact hx
  · rw [ite_eq_right e]
    by_cases h0 : c = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h1 : c < 12 - k
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : c - (12 - k) < i
        · rw [ite_eq_left h2, ite_eq_left (by lia)]
        · rw [ite_eq_right h2, ite_eq_right (by lia)]

/-- The address of cell `12 - k + i` of the key, as the text writes it: `rsp + r8 * 4 + 128` with `r8 = i - k`. -/
theorem key_ea (r r8 : BitVec 64) (k i : Nat) (hk : k ≤ 11) (hi : i < k) (h8 : r8 = BitVec.ofNat 64 i - BitVec.ofNat 64 k) :
    (r + r8 * 4#64 + 128#64 - (r + 80#64)).toNat = 4 * (12 - k + i) := by
  subst h8
  have hk' : k < 2 ^ 64 := by lia
  have hi' : i < 2 ^ 64 := by lia
  generalize hK : BitVec.ofNat 64 k = K
  generalize hI : BitVec.ofNat 64 i = I
  have eK : K.toNat = k := by rw [← hK, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk']
  have eI : I.toNat = i := by rw [← hI, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi']
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-! ## The region -/

/-- The ghosts: the state at `inst_lr__cp`, the values' entries, the constant node, the two free words of the frame, the second
memo table (mask, base, words), the rest of the memory. -/
structure KA where
  t : MachineData
  vs : List (BitVec 32)
  L : Nat
  c64 : BitVec 64
  c72 : BitVec 64
  mask : BitVec 64
  base : BitVec 64
  ws : List (BitVec 64)
  R : SepProp

/-- The memory besides the six key words: the place's word, the key word, the table and what picks a slot, the values, the rest. -/
def rest (a : KA) (sp S top : BitVec 64) (pl kw : BitVec 64) : SepProp :=
  ((sp + 64#64) ↦₆₄ pl) ∗ ((sp + 72#64) ↦₆₄ kw) ∗ ((S + 3600#64) ↦₆₄ a.mask) ∗ ((S + 3608#64) ↦₆₄ a.base) ∗ (a.base ↦₆₄* a.ws) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (top - BitVec.ofNat 64 (4 * a.vs.length)) a.vs ∗ a.R

/-- The memory of the region: the key's six words, the others. -/
def mem (a : KA) (sp S top : BitVec 64) (W : List (BitVec 64)) (pl kw : BitVec 64) : SepProp :=
  ((sp + 80#64) ↦₆₄* W) ∗ rest a sp S top pl kw

/-- The registers the region leaves as they were (`rax r8 r12 r13` and the status flags are free). -/
def Kept (t s : MachineData) : Prop :=
  s.regs.rbx = t.regs.rbx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rdi = t.regs.rdi ∧
    s.regs.rsi = t.regs.rsi ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11 ∧
    s.regs.rsp = t.regs.rsp ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.zmms = t.zmms ∧ s.df = t.df

theorem Kept.refl (t : MachineData) : Kept t t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Kept.rdx {t s : MachineData} (h : Kept t s) : s.regs.rdx = t.regs.rdx := h.2.2.1
theorem Kept.rdi {t s : MachineData} (h : Kept t s) : s.regs.rdi = t.regs.rdi := h.2.2.2.1
theorem Kept.rsi {t s : MachineData} (h : Kept t s) : s.regs.rsi = t.regs.rsi := h.2.2.2.2.1
theorem Kept.rsp {t s : MachineData} (h : Kept t s) : s.regs.rsp = t.regs.rsp := h.2.2.2.2.2.2.2.2.1
theorem Kept.r14 {t s : MachineData} (h : Kept t s) : s.regs.r14 = t.regs.r14 := h.2.2.2.2.2.2.2.2.2.2.1

theorem Kept.trans' {t s S : MachineData} (h2 : Kept t s) (h1 : Kept s S) : Kept t S := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := h2
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7, a8.trans b8,
    a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12, a13.trans b13, a14.trans b14⟩

/-- The seven key words, in the order of a slot, from the key word and the six words of the frame. -/
def keyOf (kw : BitVec 64) (W : List (BitVec 64)) : List (BitVec 64) :=
  [kw, W.getD 5 0, W.getD 4 0, W.getD 3 0, W.getD 2 0, W.getD 1 0, W.getD 0 0]

/-- The key words of slot `q` of the table. -/
def slotWords (ws : List (BitVec 64)) (q : Nat) : List (BitVec 64) := [0, 1, 2, 3, 5, 6, 7].map fun c => ws.getD (8 * q + c) 0

variable [XHost]

/-- What holds of the ghosts. -/
structure Facts (a : KA) : Prop where
  k1 : 1 ≤ a.vs.length
  k11 : a.vs.length ≤ 11
  rdx : a.t.regs.rdx.toBitVec.toNat = a.vs.length
  rdi : a.t.regs.rdi.toBitVec.toNat < 2 ^ 32
  frame : WrOK (a.t.regs.rsp.toBitVec + 64#64) 64
  cells : RdOK (a.t.regs.r14.toBitVec + 3600#64) 16
  tab : WrOK a.base (8 * a.ws.length)
  mask : a.mask.toNat % 64 = 0
  room : a.mask.toNat + 64 ≤ 8 * a.ws.length
  wrap : a.base.toNat + 8 * a.ws.length ≤ 2 ^ 64
  vals : RdOK (a.t.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * a.vs.length)) (4 * a.vs.length)
  top : 4 * a.vs.length ≤ a.t.regs.rsi.toBitVec.toNat

/-- The region's ends: at `inst_lr__miss`, or at `inst_lr__out` with the answer word of a slot that holds the key. -/
def post (a : KA) (st : MachineState) : Prop :=
  ∃ (W : List (BitVec 64)) (q : Nat) (kw : BitVec 64), 8 * q + 8 ≤ a.ws.length ∧ W.length = 6 ∧
    IsKey a.t.regs.rdi.toBitVec.toNat a.vs a.L (keyOf kw W) ∧ Kept a.t st.data ∧
    Satisfies (mem a a.t.regs.rsp.toBitVec a.t.regs.r14.toBitVec a.t.regs.rsi.toBitVec W (a.base + BitVec.ofNat 64 (64 * q)) kw) st.data.dmem ∧
    (st.pc = Kraken.Labels.label! "inst_lr__miss" ∨
      (st.pc = Kraken.Labels.label! "inst_lr__out" ∧ slotWords a.ws q = keyOf kw W ∧
        st.data.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (a.ws.getD (8 * q + 4) 0))))

inductive Cut
  | cp (i : Nat) (W : List (BitVec 64))

def cuts (a : KA) : Cuts Cut where
  lab _ := "inst_lr__cp"
  pre | .cp i W => fun s => Kept a.t s ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 i - BitVec.ofNat 64 a.vs.length ∧ i < a.vs.length ∧
        KeyCells a.L a.vs.length (fun j => (a.vs.getD j 0).toNat) i W
  mem | .cp _ W => fun s => Satisfies (mem a s.regs.rsp.toBitVec s.regs.r14.toBitVec s.regs.rsi.toBitVec W a.c64 a.c72)
  meas | .cp i _ => fun _ => a.vs.length - i

omit [XHost] in
/-- The address of entry `i` of the values: `rsi + r8 * 4` with `r8 = i - k`. -/
theorem val_ea (top r8 : BitVec 64) (k i : Nat) (hk : k ≤ 11) (hi : i < k) (h8 : r8 = BitVec.ofNat 64 i - BitVec.ofNat 64 k) :
    (top + r8 * 4#64 - (top - BitVec.ofNat 64 (4 * k))).toNat = 4 * i := by
  subst h8
  have hk' : k < 2 ^ 64 := by lia
  have hi' : i < 2 ^ 64 := by lia
  rw [show BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 k * 4#64 by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]; lia]
  generalize hK : BitVec.ofNat 64 k = K
  generalize hI : BitVec.ofNat 64 i = I
  have eK : K.toNat = k := by rw [← hK, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk']
  have eI : I.toNat = i := by rw [← hI, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi']
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The counter's next value is 0 exactly behind the last entry. -/
theorem next_r8 {r8 : BitVec 64} {k i : Nat} (hk : k ≤ 11) (hi : i < k) (h8 : r8 = BitVec.ofNat 64 i - BitVec.ofNat 64 k) :
    r8 + 1#64 = BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 k ∧ (r8 + 1#64 = 0#64 → i + 1 = k) := by
  subst h8
  have hk' : k < 2 ^ 64 := by lia
  have hi' : i < 2 ^ 64 := by lia
  rw [show BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1#64 by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; lia]
  generalize hK : BitVec.ofNat 64 k = K
  generalize hI : BitVec.ofNat 64 i = I
  have eK : K.toNat = k := by rw [← hK, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk']
  have eI : I.toNat = i := by rw [← hI, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi']
  constructor
  · ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · intro h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The key word's value. -/
theorem key_word {dx di : BitVec 64} {k : Nat} (h : dx.toNat = k) (hk : k ≤ 11) (he : di.toNat < 2 ^ 32) :
    ((dx + 8388608#64) <<< 32 ||| di).toNat = (k + 2 ^ 23) * 2 ^ 32 + di.toNat := by
  have h1 : (dx + 8388608#64).toNat = k + 2 ^ 23 := by
    rw [BitVec.toNat_add, h, BitVec.toNat_ofNat]; lia
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, h1, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; lia),
    ← Nat.shiftLeft_add_eq_or_of_lt he, Nat.shiftLeft_eq]

omit [XHost] in
/-- A masked hash is a slot's byte offset inside the table. -/
theorem slot_of {mask : BitVec 64} {n : Nat} (hm : mask.toNat % 64 = 0) (hr : mask.toNat + 64 ≤ 8 * n) (x : BitVec 64) :
    ∃ q, x &&& mask = BitVec.ofNat 64 (64 * q) ∧ 8 * q + 8 ≤ n := by
  have h1 : (x &&& mask).toNat % 64 = 0 := by
    have := Nat.and_mod_two_pow (n := 6) (a := x.toNat) (b := mask.toNat)
    rw [show mask.toNat % 2 ^ 6 = 0 from hm, Nat.and_zero] at this
    rw [BitVec.toNat_and]; exact this
  have h2 : (x &&& mask).toNat ≤ mask.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  refine ⟨(x &&& mask).toNat / 64, ?_, by lia⟩
  rw [show 64 * ((x &&& mask).toNat / 64) = (x &&& mask).toNat by lia, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A word of a list of words, given to the stepper as a fact. -/
theorem rd64_intro {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {B a : BitVec 64} {ws : List (BitVec 64)} {i : Nat} (h : P ⊢ (B ↦₆₄* ws) ∗ F) (he : (a - B).toNat = 8 * i) (hi : i < ws.length)
    (hk : MemRd (Satisfies P) a .W64 (ws.getD i 0) → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  refine hk ?_
  have := MemRd.of_words64_in (off := 8 * i) h he (by lia) (by lia)
  rwa [Nat.mul_div_cancel_left _ (by decide)] at this

theorem frame_at {sp : BitVec 64} (h : WrOK (sp + 64#64) 64) (o : Nat) (ho : o + 8 ≤ 64) {b : BitVec 64}
    (hb : 64#64 + BitVec.ofNat 64 o = b) : WrOK (sp + b) 8 := by
  have := h.sub o 8 ho
  rwa [BitVec.add_assoc, hb] at this

section regions

variable {kk : Nat} (hk : XInfixAt LrTopCode.code_inst_lr kk) (a : KA) (hf : Facts a)
include hk hf

set_option maxHeartbeats 4000000 in
theorem r_cp (i : Nat) (W : List (BitVec 64)) : (cuts a).Region (post a) (.cp i W) := by
  xenter hk
  obtain ⟨hK, h8, hi, hW⟩ := hpre
  obtain ⟨hk1, hk11, hrdx, hrdi, hfr, hcl, htab, hmk, hroom, hwrap, hvals, htop⟩ := hf
  obtain ⟨hnx, hn0⟩ := next_r8 hk11 hi h8
  have hlW : W.length = 6 := hW.1
  have heaV := val_ea s.regs.rsi.toBitVec s.regs.r8.toBitVec _ i hk11 hi h8
  have hokV : RdOK (s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := by
    rw [← hK.rsi] at hvals
    exact RdOK.within hvals (by rw [heaV]; lia)
  have hrdV : MemRd (Satisfies (mem a s.regs.rsp.toBitVec s.regs.r14.toBitVec s.regs.rsi.toBitVec W a.c64 a.c72))
      (s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64) .W32 (a.vs.getD i 0) := by
    have := ConLecheX86.Prove.Store.MemRd.of_words32_in (P := mem a s.regs.rsp.toBitVec s.regs.r14.toBitVec s.regs.rsi.toBitVec W a.c64 a.c72)
      (a := s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * a.vs.length)) (vs := a.vs) (off := 4 * i)
      (ea := s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64) (by unfold mem rest; xent) heaV (by lia) (by lia)
    rwa [show 4 * i / 4 = i by lia] at this
  have heaK := key_ea s.regs.rsp.toBitVec s.regs.r8.toBitVec _ i hk11 hi h8
  have hokK : WrOK (s.regs.rsp.toBitVec + s.regs.r8.toBitVec * 4#64 + 128#64) 4 := by
    have h := hfr.sub 16 48 (by lia)
    rw [← hK.rsp, BitVec.add_assoc, show (64#64 + BitVec.ofNat 64 16) = 80#64 from rfl] at h
    exact h.within (by rw [heaK]; lia)
  have hwr := wrCell (P := mem a s.regs.rsp.toBitVec s.regs.r14.toBitVec s.regs.rsi.toBitVec W a.c64 a.c72)
    (F := rest a s.regs.rsp.toBitVec s.regs.r14.toBitVec s.regs.rsi.toBitVec a.c64 a.c72)
    (v := BitVec.setWidth 32 (BitVec.setWidth 64 (a.vs.getD i 0))) (entails_refl _) heaK (by lia)
  have hW' := cells_step hW hk11 hi (BitVec.setWidth 32 (BitVec.setWidth 64 (a.vs.getD i 0))) (by simp)
  generalize hWe : wr32 W (4 * (12 - a.vs.length + i)) (BitVec.setWidth 32 (BitVec.setWidth 64 (a.vs.getD i 0))) = W' at hwr hW'
  xnorm_at hwr
  change MemWr _ _ _ _ (Satisfies (mem a s.regs.rsp.toBitVec s.regs.r14.toBitVec s.regs.rsi.toBitVec W' a.c64 a.c72)) at hwr
  xstep 5
  ·
    rename_i hc
    have hi' : i + 1 < a.vs.length := by
      rcases Nat.lt_or_ge (i + 1) a.vs.length with h | h
      · exact h
      · exfalso
        have : i + 1 = a.vs.length := by lia
        rw [hnx, this, BitVec.sub_self] at hc
        exact absurd hc (by decide)
    xcut (.cp (i + 1) W')
    · exact ⟨hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hnx, hi', hW'⟩
    · exact hm
    · show a.vs.length - (i + 1) < a.vs.length - i; lia
  ·
    rename_i hc
    have hik : i + 1 = a.vs.length := hn0 hc
    rw [hik] at hW'
    clear hwr hrdV hokV hokK heaV heaK hWe
    obtain ⟨c0, c1, c2, c3, c4, c5, rfl⟩ : ∃ c0 c1 c2 c3 c4 c5, W' = [c0, c1, c2, c3, c4, c5] := by
      have hl := hW'.1
      match W', hl with
      | [c0, c1, c2, c3, c4, c5], _ => exact ⟨c0, c1, c2, c3, c4, c5, rfl⟩
    have hfr' := hfr
    rw [← hK.rsp] at hfr'
    have o64 : WrOK (s.regs.rsp.toBitVec + 64#64) 8 := fun j hj => hfr' j (by lia)
    have o72 : WrOK (s.regs.rsp.toBitVec + 72#64) 8 := frame_at hfr' 8 (by lia) rfl
    have o80 : RdOK (s.regs.rsp.toBitVec + 80#64) 8 := RdOK.of_wr (frame_at hfr' 16 (by lia) rfl)
    have o88 : RdOK (s.regs.rsp.toBitVec + 88#64) 8 := RdOK.of_wr (frame_at hfr' 24 (by lia) rfl)
    have o96 : RdOK (s.regs.rsp.toBitVec + 96#64) 8 := RdOK.of_wr (frame_at hfr' 32 (by lia) rfl)
    have o104 : RdOK (s.regs.rsp.toBitVec + 104#64) 8 := RdOK.of_wr (frame_at hfr' 40 (by lia) rfl)
    have o112 : RdOK (s.regs.rsp.toBitVec + 112#64) 8 := RdOK.of_wr (frame_at hfr' 48 (by lia) rfl)
    have o120 : RdOK (s.regs.rsp.toBitVec + 120#64) 8 := RdOK.of_wr (frame_at hfr' 56 (by lia) rfl)
    have o3600 : RdOK (s.regs.r14.toBitVec + 3600#64) 8 := by rw [hK.r14]; exact fun j hj => hcl j (by lia)
    have o3608 : RdOK (s.regs.r14.toBitVec + 3608#64) 8 := by
      have := hcl.sub 8 8 (by lia)
      rw [← hK.r14, BitVec.add_assoc] at this; exact this
    simp only [mem, rest, pointsToWords64]
    xstep 16
    have hkw := key_word (dx := s.regs.rdx.toBitVec) (di := s.regs.rdi.toBitVec) (by rw [hK.rdx]; exact hrdx) hk11 (by rw [hK.rdi]; exact hrdi)
    generalize (s.regs.rdx.toBitVec + 8388608#64) <<< 32 ||| s.regs.rdi.toBitVec = kw at hkw ⊢
    generalize ((c0 + (c3 + (c4 + (c5 + kw * 1821285621#64) * 1821285621#64) * 1821285621#64)) * 18446744072069020081#64) >>> 32 = x
    obtain ⟨q, hq, hqr⟩ := slot_of hmk hroom x
    rw [hq]
    have hrd : ∀ c, c < 8 → RdOK (a.base + BitVec.ofNat 64 (64 * q) + BitVec.ofNat 64 (8 * c)) 8 := fun c hc => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact RdOK.of_wr (htab.sub _ 8 (by lia))
    have hea : ∀ c, c < 8 → (a.base + BitVec.ofNat 64 (64 * q) + BitVec.ofNat 64 (8 * c) - a.base).toNat = 8 * (8 * q + c) := fun c hc => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, off_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := a.base.isLt; lia)]; lia
    generalize hpl : a.base + BitVec.ofNat 64 (64 * q) = pl at hrd hea ⊢
    have k0 := hrd 0 (by decide); have k1 := hrd 1 (by decide); have k2 := hrd 2 (by decide); have k3 := hrd 3 (by decide)
    have k4 := hrd 4 (by decide); have k5 := hrd 5 (by decide); have k6 := hrd 6 (by decide); have k7 := hrd 7 (by decide)
    have e0 := hea 0 (by decide); have e1 := hea 1 (by decide); have e2 := hea 2 (by decide); have e3 := hea 3 (by decide)
    have e4 := hea 4 (by decide); have e5 := hea 5 (by decide); have e6 := hea 6 (by decide); have e7 := hea 7 (by decide)
    clear hrd hea
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.reduceMul] at k0 k1 k2 k3 k4 k5 k6 k7 e0 e1 e2 e3 e4 e5 e6 e7
    refine rd64_intro (a := pl) (i := 8 * q + 0) (B := a.base) (ws := a.ws) (by xent) e0 (by lia) (fun r0 => ?_)
    refine rd64_intro (a := pl + 8#64) (i := 8 * q + 1) (B := a.base) (ws := a.ws) (by xent) e1 (by lia) (fun r1 => ?_)
    refine rd64_intro (a := pl + 16#64) (i := 8 * q + 2) (B := a.base) (ws := a.ws) (by xent) e2 (by lia) (fun r2 => ?_)
    refine rd64_intro (a := pl + 24#64) (i := 8 * q + 3) (B := a.base) (ws := a.ws) (by xent) e3 (by lia) (fun r3 => ?_)
    refine rd64_intro (a := pl + 32#64) (i := 8 * q + 4) (B := a.base) (ws := a.ws) (by xent) e4 (by lia) (fun r4 => ?_)
    refine rd64_intro (a := pl + 40#64) (i := 8 * q + 5) (B := a.base) (ws := a.ws) (by xent) e5 (by lia) (fun r5 => ?_)
    refine rd64_intro (a := pl + 48#64) (i := 8 * q + 6) (B := a.base) (ws := a.ws) (by xent) e6 (by lia) (fun r6 => ?_)
    refine rd64_intro (a := pl + 56#64) (i := 8 * q + 7) (B := a.base) (ws := a.ws) (by xent) e7 (by lia) (fun r7 => ?_)
    have hkey : IsKey a.t.regs.rdi.toBitVec.toNat a.vs a.L (keyOf kw [c0, c1, c2, c3, c4, c5]) :=
      ⟨kw, c5, c4, c3, c2, c1, c0, rfl, by rw [← hK.rdi]; exact hkw, hW'⟩
    have hK2 : ∀ s' : MachineData, Kept s s' → Kept a.t s' := fun s' h => hK.trans' h
    xrun hk stops ["inst_lr__miss", "inst_lr__out"]
    all_goals
      xend
      refine ⟨[c0, c1, c2, c3, c4, c5], q, kw, hqr, rfl, hkey, ?_, ?_, ?_⟩
    all_goals clear r0 r1 r2 r3 r4 r5 r6 r7
    all_goals first
      | exact hK2 _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | exact Or.inl rfl
      | (show Satisfies _ m
         rw [hpl, ← hK.rsp, ← hK.r14, ← hK.rsi]
         simp only [mem, rest, pointsToWords64, BitVec.add_assoc, BitVec.reduceAdd]
         xsep hm)
      | (refine Or.inr ⟨rfl, ?_, by
           show BitVec.setWidth 64 (BitVec.setWidth 32 (a.ws.getD ((pl + 32#64 - a.base).toNat / 8) 0#64)) = _
           rw [e4, Nat.mul_div_cancel_left _ (by decide)]; rfl⟩
         rename_i h0 h1 h2 h3 h5 h6 h7
         show [a.ws.getD (8 * q) 0#64, a.ws.getD (8 * q + 1) 0#64, a.ws.getD (8 * q + 2) 0#64, a.ws.getD (8 * q + 3) 0#64,
           a.ws.getD (8 * q + 5) 0#64, a.ws.getD (8 * q + 6) 0#64, a.ws.getD (8 * q + 7) 0#64] = [kw, c5, c4, c3, c2, c1, c0]
         rw [h0, h1, h2, h3, h5, h6, h7])

/-- **The key and the look at its place.** From `inst_lr__cp` with `r8 = -k` and the key's words without an entry: every run reaches
`inst_lr__miss`, or `inst_lr__out` with the answer word of a slot that holds the key; the frame holds the key and the slot's place. -/
theorem key_runs {W : List (BitVec 64)} (hW : KeyCells a.L a.vs.length (fun j => (a.vs.getD j 0).toNat) 0 W)
    (h8 : a.t.regs.r8.toBitVec = 0#64 - a.t.regs.rdx.toBitVec)
    (hmem : Satisfies (mem a a.t.regs.rsp.toBitVec a.t.regs.r14.toBitVec a.t.regs.rsi.toBitVec W a.c64 a.c72) a.t.dmem)
    {Q : MachineState → Prop} (hQ : ∀ st, post a st → Q st) :
    Runs (Kraken.Labels.label! "inst_lr__cp") a.t Q := by
  refine Runs.mono ((cuts a).runs_label (fun | .cp i W => r_cp hk a hf i W) (.cp 0 W) rfl ⟨Kept.refl _, ?_, hf.k1, hW⟩ hmem) hQ
  rw [h8]
  have : a.t.regs.rdx.toBitVec = BitVec.ofNat 64 a.vs.length := by
    rw [← hf.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [this]

end regions

end ConLecheX86.F2.Prove.Walk.LrTopKey
