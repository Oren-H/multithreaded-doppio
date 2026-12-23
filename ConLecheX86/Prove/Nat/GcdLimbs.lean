import ConLecheX86.Prove.Nat.LimbHelp
import ConLecheX86.Prove.Nat.GcdLimbsCode

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.GcdLimbs

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.Pilot

/-- The ghost values of a call: the two inputs (lent read-only) and the limb space (owned). -/
structure Args where
  pa : BitVec 64
  pb : BitVec 64
  L : BitVec 64
  a : List (BitVec 64)
  b : List (BitVec 64)
  lsp : List (BitVec 64)

/-- The larger input length. -/
abbrev Args.mx (x : Args) : Nat := max x.a.length x.b.length
/-- The words per buffer. -/
abbrev Args.m (x : Args) : Nat := x.mx + 1
/-- Buffer `i` of the limb space: `L + 8 m i`. -/
abbrev Args.slot (x : Args) (i : Nat) : BitVec 64 := x.L + BitVec.ofNat 64 (8 * (x.m * i))

variable [XHost] in
def gcdC : Contract Args where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.L ↦₆₄* x.lsp)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = x.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
    t.regs.r8.toBitVec = x.L ∧ t.regs.r9.toBitVec = BitVec.ofNat 64 x.lsp.length ∧
    x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ x.lsp.length < 2 ^ 53 ∧ Canonical x.a ∧ Canonical x.b
  post x _ s := ∃∗ l' : List (BitVec 64),
    ⌜LimbRes x.L x.lsp.length (Nat.gcd (natOfWords x.a) (natOfWords x.b)) s.regs.rax.toBitVec
      s.regs.rdx.toBitVec l'⌝ ∗ ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.L ↦₆₄* l'))
  ends _ t a s := GiveUp t a s
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.RdOK x.pb (8 * x.b.length) ∧
    X86WP.WrOK x.L (8 * x.lsp.length)

inductive Cut | entry | max | loop (k : Nat) (wX wY wZ wQ : List (BitVec 64))

variable [XHost]

/-- The frame below the entry's `rsp` from a cut whose `rsp` is `r = rsp₀ - 56`: the return cell, the four saved
registers, the call's return slot and the callee's grant. -/
abbrev frameTop (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec)

/-- What holds at the head of the loop, besides the buffers' words: `X` at buffer `k`, `Y` at `k + 1`, `Z` at
`k + 2` (mod 3), the quotient buffer at 3, the rest of the limb space at 4. -/
def LoopRegs (x : Args) (t : MachineData) (k : Nat) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbx.toBitVec = x.slot k ∧ s.regs.rbp.toBitVec = x.slot ((k + 1) % 3) ∧ k < 3 ∧
  s.regs.r12.toBitVec.toNat ≤ x.mx ∧ s.regs.r13.toBitVec.toNat ≤ x.mx ∧ 4 * x.m ≤ x.lsp.length ∧
  x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ x.lsp.length < 2 ^ 53

/-- The words of the loop: the four buffers' lengths, `X` and `Y` canonical, the gcd kept. -/
def LoopData (x : Args) (wX wY wZ wQ : List (BitVec 64)) (nX nY : Nat) : Prop :=
  wX.length = x.m ∧ wY.length = x.m ∧ wZ.length = x.m ∧ wQ.length = x.m ∧
  Canonical (wX.take nX) ∧ Canonical (wY.take nY) ∧
  Nat.gcd (natOfWords (wX.take nX)) (natOfWords (wY.take nY)) = Nat.gcd (natOfWords x.a) (natOfWords x.b)

/-- The access facts of the frame at a cut whose `rsp` is `r = rsp₀ - 56`: the 64 bytes from `r` up to the return
cell (slots, saved registers, return cell) and the call's return slot with the callee's grant below `r`. -/
def FrameOK (dg : Nat) (r : BitVec 64) : Prop :=
  X86WP.WrOK r 64 ∧ X86WP.WrOK (r - 8#64 - BitVec.ofNat 64 dg) (dg + 8)

def cuts (dg : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_gcd_limbs" | .max => "nat_gcd_limbs__max" | .loop .. => "nat_gcd_limbs__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ gcdC.args x s ∧ gcdC.acc x s ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 64)) (dg + 72)
    | .max => fun s => t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        Kraken.X64.SysV.SavedRegs t { s with regs := { s.regs with rsp := t.regs.rsp } } ∧ s.df = false ∧
        Kept t s ∧ gcdC.args x s ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 x.mx ∧ gcdC.acc x s ∧
        FrameOK dg s.regs.rsp.toBitVec
    | .loop k wX wY wZ wQ => fun s => LoopRegs x t k s ∧
        LoopData x wX wY wZ wQ s.regs.r12.toBitVec.toNat s.regs.r13.toBitVec.toNat ∧ gcdC.acc x s ∧
        FrameOK dg s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 64)) (dg + 64) ∗ (gcdC.pre x t.noMem ∗ R))
    | .max => fun s => SepProp.Satisfies (frameTop ra t s.regs.rsp.toBitVec ∗ memRegion s.regs.rsp.toBitVec 24 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        (gcdC.pre x t.noMem ∗ R))
    | .loop k wX wY wZ wQ => fun s => SepProp.Satisfies (frameTop ra t s.regs.rsp.toBitVec ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 x.m) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ x.slot 3) ∗
        (s.regs.rsp.toBitVec ↦₆₄ x.slot ((k + 2) % 3)) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.slot k ↦₆₄* wX) ∗ (x.slot ((k + 1) % 3) ↦₆₄* wY) ∗
          (x.slot ((k + 2) % 3) ↦₆₄* wZ) ∗ (x.slot 3 ↦₆₄* wQ) ∗ (x.slot 4 ↦₆₄* x.lsp.drop (4 * x.m))) ∗ R))
  meas
    | .entry => fun _ => natOfWords x.a + 2
    | .max => fun _ => natOfWords x.a + 1
    | .loop _ wX _ _ _ => fun s => natOfWords (wX.take s.regs.r12.toBitVec.toNat)

omit [XHost] in
/-- The grant below the four pushes, as the cut `max` holds it: the three slots, the call's return slot, the
callee's grant. -/
theorem grant_max (r0 : BitVec 64) (dg : Nat) (hd : dg + 64 < 2 ^ 64) :
    memRegion (r0 - 32#64 - BitVec.ofNat 64 (dg + 32)) (dg + 32) =
      memRegion (r0 - 56#64) 24 ∗ memRegion (r0 - 56#64 - 8#64) 8 ∗
        memRegion (r0 - 56#64 - 8#64 - BitVec.ofNat 64 dg) dg := by
  rw [X86WP.region_top_split (r := r0 - 32#64) (n := 24) (by omega) (by omega),
    show dg + 32 - 24 = dg + 8 by omega,
    X86WP.region_top_split (r := r0 - 32#64 - BitVec.ofNat 64 24) (n := 8) (by omega) (by omega),
    show dg + 8 - 8 = dg by omega]
  have e1 : r0 - 32#64 - BitVec.ofNat 64 24 = r0 - 56#64 := by bv_omega
  have e2 : r0 - 32#64 - BitVec.ofNat 64 24 - BitVec.ofNat 64 8 = r0 - 56#64 - 8#64 := by bv_omega
  rw [e2, e1]

theorem frame_of_entry {r : BitVec 64} {dg : Nat} (hdg : dg + 64 < 2 ^ 64)
    (hW : X86WP.WrOK (r - BitVec.ofNat 64 (dg + 64)) (dg + 72)) : FrameOK dg (r - 56#64) := by
  refine ⟨hW.within ?_, hW.within ?_⟩
  · rw [X86WP.sub_sub_sub_cancel]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · have e : r - 56#64 - 8#64 - BitVec.ofNat 64 dg - (r - BitVec.ofNat 64 (dg + 64)) = 0#64 := by
      rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
    rw [e]; simp

theorem r_entry {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 64 < 2 ^ 64) (x : Args)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (gcdC.Outcome (dg + 64) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, hl53, hca, hcb⟩, hacc, hW⟩ := hpre
  xrun hk
  ·
    have hlt : s.regs.rsi.toBitVec.ult s.regs.rcx.toBitVec = false := by assumption
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hlt
    simp only [decide_eq_false_iff_not] at hlt
    xcut .max
    · refine ⟨by rw [hsp], by bv_omega, hsaved, hdf, hkept,
        ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, hl53, hca, hcb⟩, ?_, hacc, ?_⟩
      rw [hsi, Args.mx, Nat.max_eq_left (by omega)]
      exact frame_of_entry hdg hW
    · rw [grant_max _ _ hdg] at hm
      rw [hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, hsp] at hm
      xnorm_at hm
      simp only [frameTop]
      rw [hsp]
      xnormt
      xsep hm
    · show natOfWords x.a + 1 < natOfWords x.a + 2; omega
  ·
    have hlt : s.regs.rsi.toBitVec.ult s.regs.rcx.toBitVec = true := by assumption
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    xcut .max
    · refine ⟨by rw [hsp], by bv_omega, hsaved, hdf, hkept,
        ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, hl53, hca, hcb⟩, ?_, hacc, ?_⟩
      rw [hcx, Args.mx, Nat.max_eq_right (by omega)]
      exact frame_of_entry hdg hW
    · rw [grant_max _ _ hdg] at hm
      rw [hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, hsp] at hm
      xnorm_at hm
      simp only [frameTop]
      rw [hsp]
      xnormt
      xsep hm
    · show natOfWords x.a + 1 < natOfWords x.a + 2; omega
/-! ## The limb space as five pieces -/

/-- The words of buffer `i` at the start: `m` words from word `m i` of the limb space. -/
def Args.sl (x : Args) (i : Nat) : List (BitVec 64) := (x.lsp.drop (x.m * i)).take x.m

omit [XHost] in
theorem drop_split {α : Type} (l : List α) (a m : Nat) : l.drop a = (l.drop a).take m ++ l.drop (a + m) := by
  rw [← List.drop_drop]; exact (List.take_append_drop m _).symm

omit [XHost] in
theorem ofNat_add3 (L : BitVec 64) (a b : Nat) :
    L + BitVec.ofNat 64 a + BitVec.ofNat 64 b = L + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
theorem sl_length (x : Args) (i : Nat) (h : x.m * i + x.m ≤ x.lsp.length) : (x.sl i).length = x.m := by
  simp only [Args.sl, List.length_take, List.length_drop]; omega

omit [XHost] in
theorem slot_succ (x : Args) (i : Nat) : x.slot i + BitVec.ofNat 64 (8 * x.m) = x.slot (i + 1) := by
  simp only [Args.slot, ofNat_add3, Nat.mul_succ, Nat.mul_add]

omit [XHost] in
/-- The limb space as the four buffers and the rest (`4 m ≤ C`). -/
theorem lsp_split (x : Args) (h : 4 * x.m ≤ x.lsp.length) :
    (x.L ↦₆₄* x.lsp) = (x.slot 0 ↦₆₄* x.sl 0) ∗ ((x.slot 1 ↦₆₄* x.sl 1) ∗ ((x.slot 2 ↦₆₄* x.sl 2) ∗
      ((x.slot 3 ↦₆₄* x.sl 3) ∗ (x.slot 4 ↦₆₄* x.lsp.drop (4 * x.m))))) := by
  have e0 : x.lsp = x.sl 0 ++ x.lsp.drop x.m := by
    unfold Args.sl; rw [Nat.mul_zero, List.drop_zero]; exact (List.take_append_drop _ _).symm
  have e1 : x.lsp.drop x.m = x.sl 1 ++ x.lsp.drop (2 * x.m) := by
    have h := drop_split x.lsp x.m x.m
    rw [show x.m + x.m = 2 * x.m by omega] at h
    unfold Args.sl; rw [Nat.mul_one]; exact h
  have e2 : x.lsp.drop (2 * x.m) = x.sl 2 ++ x.lsp.drop (3 * x.m) := by
    have h := drop_split x.lsp (2 * x.m) x.m
    rw [show 2 * x.m + x.m = 3 * x.m by omega] at h
    unfold Args.sl; rw [Nat.mul_comm x.m 2]; exact h
  have e3 : x.lsp.drop (3 * x.m) = x.sl 3 ++ x.lsp.drop (4 * x.m) := by
    have h := drop_split x.lsp (3 * x.m) x.m
    rw [show 3 * x.m + x.m = 4 * x.m by omega] at h
    unfold Args.sl; rw [Nat.mul_comm x.m 3]; exact h
  have l0 := sl_length x 0 (by omega)
  have l1 := sl_length x 1 (by omega)
  have l2 := sl_length x 2 (by omega)
  have l3 := sl_length x 3 (by omega)
  have a0 : x.L = x.slot 0 := by simp [Args.slot]
  conv => lhs; rw [e0, e1, e2, e3]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, ConLecheX86.WordArrays.pointsToWords64_append,
    ConLecheX86.WordArrays.pointsToWords64_append, ConLecheX86.WordArrays.pointsToWords64_append,
    l0, l1, l2, l3, a0, slot_succ, slot_succ, slot_succ, slot_succ]

/-! ## Ends and returns -/

omit [XHost] in
theorem any_base {A R : SepProp} : A ∗ R ⊢ anyHeap ∗ R :=
  SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
theorem any_step {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]; exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- The end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem gcd_exh {dg : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {P : SepProp}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    gcdC.Outcome (dg + 64) x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨Or.inr (Or.inr rfl), h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

omit [XHost] in
theorem canon_len_le {l a : List (BitVec 64)} (hc : Canonical l) (he : natOfWords l = natOfWords a) :
    l.length ≤ a.length := by
  refine Nat.le_of_not_lt fun h => ?_
  have := ConLecheX86.Limbs.natOfWords_lt_of_length_lt a l hc h
  omega

omit [XHost] in
/-- `pilot_nat_add (a, [])` into a buffer longer than `a`: a canonical copy of `a`. -/
theorem add_copy {pa pb po : BitVec 64} {a o o' : List (BitVec 64)} {r : BitVec 64}
    (h : ConLecheX86.Pilot.AddResult ⟨pa, pb, po, a, [], o⟩ r o') (hlt : a.length < o.length)
    (hca : Canonical a) :
    o'.length = o.length ∧ r.toNat ≤ a.length ∧ natOfWords (o'.take r.toNat) = natOfWords a ∧
      Canonical (o'.take r.toNat) := by
  obtain ⟨hl, h⟩ := h
  rw [if_neg (by simp only [List.length_nil]; omega)] at h
  obtain ⟨_, hv, _, hc⟩ := h
  have hv' : natOfWords (o'.take r.toNat) = natOfWords a := by rw [hv]; simp [natOfWords]
  have hc' := hc hca (Or.inl rfl)
  have hle := canon_len_le hc' hv'
  simp only [List.length_take] at hle
  exact ⟨hl, by omega, hv', hc'⟩

/-- Buffer `i` of the limb space is writable. -/
theorem slot_wr (x : Args) (i : Nat) (h : X86WP.WrOK x.L (8 * x.lsp.length))
    (hi : x.m * i + x.m ≤ x.lsp.length) (hl : x.lsp.length < 2 ^ 53) : X86WP.WrOK (x.slot i) (8 * x.m) := by
  refine h.within ?_
  simp only [Args.slot, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  omega

theorem r_max {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 64 < 2 ^ 64)
    (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add")) (x : Args)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (gcdC.Outcome (dg + 64) x R ra t) .max := by
  xenter hk
  obtain ⟨hsp, hal, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, hl53, hca, hcb⟩, hax, hacc,
    hW⟩ := hpre
  obtain ⟨hW, hG⟩ := hW
  have hmx : x.mx < 2 ^ 53 := by simp only [Args.mx]; omega
  have hmxa : x.a.length ≤ x.mx := Nat.le_max_left _ _
  have hmxb : x.b.length ≤ x.mx := Nat.le_max_right _ _
  have hm1 : x.m = x.mx + 1 := rfl
  simp only [frameTop]
  xrun hk
  ·
    have hc : s.regs.r9.toBitVec.ult ((s.regs.rax.toBitVec + 1#64) * 4#64) = false := by assumption
    have hle : 4 * x.m ≤ x.lsp.length := by
      rw [hr9, hax] at hc
      simp only [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_add, decide_eq_false_iff_not] at hc
      simp only [Args.m]; omega
    have em : s.regs.rax.toBitVec + 1#64 = BitVec.ofNat 64 x.m := by
      rw [hax, BitVec.ofNat_add_ofNat]
    have e1 : x.L + BitVec.ofNat 64 (8 * x.m) = x.slot 1 := by simp only [Args.slot, Nat.mul_one]
    have e2 : x.L + BitVec.ofNat 64 (8 * x.m) + BitVec.ofNat 64 (8 * x.m) = x.slot 2 := by
      simp only [Args.slot, ofNat_add3]; congr 2; omega
    have e3 : x.L + BitVec.ofNat 64 (8 * x.m) + BitVec.ofNat 64 (8 * x.m) + BitVec.ofNat 64 (8 * x.m) =
        x.slot 3 := by
      simp only [Args.slot, ofNat_add3]; congr 2; omega
    have a0 : x.L = x.slot 0 := by simp [Args.slot]
    rw [em, ConLecheX86.WordArrays.ofNat_mul8, hr8, e3, e2, e1]
    rw [show gcdC.pre x t.noMem = (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.L ↦₆₄* x.lsp) from rfl,
      lsp_split x hle]
    have hsl0 := sl_length x 0 (by omega)
    xcallH hadd with (⟨x.pa, x.pa, x.slot 0, x.a, [], x.sl 0⟩ : ConLecheX86.Pilot.Args)
    case hd => omega
    case hmem =>
      simp only [natAddC, pointsToWords64RO_nil, SepProp.emp_sepConj]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hdi, hsi, hdi, rfl, ?_, ?_, ha53, by simp, by rw [hsl0]; omega⟩
      · show s.regs.r8.toBitVec = x.slot 0; rw [hr8, a0]
      · show BitVec.ofNat 64 x.m = _; rw [hsl0]
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      refine ⟨hacc.1, X86WP.RdOK.zero _, ?_⟩
      rw [hsl0]; exact slot_wr x 0 hacc.2.2 (by omega) hl53
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      refine wpS_open0 fun o1 h1 => ?_
      xrun hk
      have hsl1 := sl_length x 1 (by omega)
      xcallH hadd with (⟨x.pb, x.pb, x.slot 1, x.b, [], x.sl 1⟩ : ConLecheX86.Pilot.Args)
      case hd => omega
      case hmem =>
        simp only [natAddC, pointsToWords64RO_nil, SepProp.emp_sepConj]
        xnormt
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨hdx, hcx, hdx, rfl, rfl, ?_, hb53, by simp, by rw [hsl1]; omega⟩
        show BitVec.ofNat 64 x.m = _; rw [hsl1]
      case hend => intro _ _ _ h; exact h.elim
      case hacc =>
        refine ⟨hacc.2.1, X86WP.RdOK.zero _, ?_⟩
        rw [hsl1]; exact slot_wr x 1 hacc.2.2 (by omega) hl53
      case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
      case hret =>
        intro s2 _
        refine wpS_open0 fun o2 h2 => ?_
        xrun hk
        obtain ⟨hl1, hr1, hv1, hc1⟩ := add_copy h1 (by rw [hsl0]; omega) hca
        obtain ⟨hl2, hr2, hv2, hc2⟩ := add_copy h2 (by rw [hsl1]; omega) hcb
        have hr1' : s1.regs.rax.toBitVec.toNat ≤ x.a.length := hr1
        have hr2' : s2.regs.rax.toBitVec.toNat ≤ x.b.length := hr2
        have hv1' : natOfWords (o1.take s1.regs.rax.toBitVec.toNat) = natOfWords x.a := hv1
        have hv2' : natOfWords (o2.take s2.regs.rax.toBitVec.toNat) = natOfWords x.b := hv2
        have hc1' : Canonical (o1.take s1.regs.rax.toBitVec.toNat) := hc1
        have hc2' : Canonical (o2.take s2.regs.rax.toBitVec.toNat) := hc2
        xcut (.loop 0 o1 o2 (x.sl 2) (x.sl 3))
        · refine ⟨⟨hsp, hal, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept, ?_, rfl, by decide, ?_, ?_, hle,
            ha53, hb53, hl53⟩, ⟨by rw [hl1, hsl0], by rw [hl2, hsl1], sl_length x 2 (by omega),
            sl_length x 3 (by omega), hc1', hc2', ?_⟩, hacc, hW, hG⟩
          · show s.regs.r8.toBitVec = x.slot 0; rw [hr8, a0]
          · show s1.regs.rax.toBitVec.toNat ≤ x.mx; omega
          · show s2.regs.rax.toBitVec.toNat ≤ x.mx; omega
          · show Nat.gcd (natOfWords (o1.take s1.regs.rax.toBitVec.toNat))
              (natOfWords (o2.take s2.regs.rax.toBitVec.toNat)) = _
            rw [hv1', hv2']
        · simp only [pointsToWords64RO_nil, SepProp.emp_sepConj] at hm
          simp only [frameTop, Nat.zero_add, Nat.reduceMod]
          xsep hm
        · show natOfWords (o1.take s1.regs.rax.toBitVec.toNat) < natOfWords x.a + 1
          rw [hv1']; omega
  ·
    xend
    refine gcd_exh ?_ ?_ hdf hkept hm ?_
    · exact hsaved.2.2.2.2.1
    · exact hsaved.2.2.2.2.2
    · repeat (first | exact any_base | refine any_step ?_)

/-! ## The loop: splits, rotation, the answer -/

omit [XHost] in
theorem take_split (p : BitVec 64) (l : List (BitVec 64)) (n : Nat) (hn : n ≤ l.length) :
    (p ↦₆₄* l) = (p ↦₆₄* l.take n) ∗ ((p + BitVec.ofNat 64 (8 * n)) ↦₆₄* l.drop n) := by
  conv => lhs; rw [← List.take_append_drop n l]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left hn]

omit [XHost] in
theorem rot1 {j : Nat} (h : j < 3) : ((j + 2) % 3 + 1) % 3 = j := by omega

omit [XHost] in
theorem rot2 {j : Nat} (h : j < 3) : ((j + 2) % 3 + 2) % 3 = (j + 1) % 3 := by omega

theorem slot_wr3 (x : Args) (i : Nat) (hi : i ≤ 3) (h : X86WP.WrOK x.L (8 * x.lsp.length))
    (hle : 4 * x.m ≤ x.lsp.length) (hl : x.lsp.length < 2 ^ 53) : X86WP.WrOK (x.slot i) (8 * x.m) :=
  slot_wr x i h (by have := Nat.mul_le_mul_left x.m hi; omega) hl

omit [XHost] in
theorem canon_pos {l : List (BitVec 64)} (hc : Canonical l) (hn : l ≠ []) : 0 < natOfWords l := by
  have h1 := natOfWords_ge_of_canonical l hc hn
  have h2 := Nat.two_pow_pos (64 * (l.length - 1))
  omega

/-- The limb space at the end: the three rotating buffers back in their places, then `Q` and the rest. -/
def asm (j : Nat) (X Y Z : List (BitVec 64)) : List (BitVec 64) :=
  match j with
  | 0 => X ++ (Y ++ Z)
  | 1 => Z ++ (X ++ Y)
  | _ => Y ++ (Z ++ X)

omit [XHost] in
theorem asm_eq (x : Args) {j : Nat} (hj : j < 3) {X Y Z Q rest : List (BitVec 64)} (hX : X.length = x.m)
    (hY : Y.length = x.m) (hZ : Z.length = x.m) (hQ : Q.length = x.m) :
    ((x.slot j ↦₆₄* X) ∗ ((x.slot ((j + 1) % 3) ↦₆₄* Y) ∗ ((x.slot ((j + 2) % 3) ↦₆₄* Z) ∗
      ((x.slot 3 ↦₆₄* Q) ∗ (x.slot 4 ↦₆₄* rest))))) = (x.L ↦₆₄* (asm j X Y Z ++ (Q ++ rest))) := by
  have a0 : x.L = x.slot 0 := by simp [Args.slot]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · simp only [asm, List.append_assoc, ConLecheX86.WordArrays.pointsToWords64_append,
      hX, hY, hZ, hQ, a0, slot_succ, Nat.zero_add, Nat.reduceMod]
  · simp only [asm, List.append_assoc, ConLecheX86.WordArrays.pointsToWords64_append, hX, hY, hZ, hQ, a0,
      slot_succ, Nat.reduceAdd, Nat.reduceMod]
    rw [SepProp.sepConj_left_comm (x.slot 0 ↦₆₄* Z) (x.slot 1 ↦₆₄* X),
      SepProp.sepConj_left_comm (x.slot 0 ↦₆₄* Z) (x.slot 2 ↦₆₄* Y)]
  · simp only [asm, List.append_assoc, ConLecheX86.WordArrays.pointsToWords64_append, hX, hY, hZ, hQ, a0,
      slot_succ, Nat.reduceAdd, Nat.reduceMod]
    conv => rhs; rw [SepProp.sepConj_left_comm (x.slot 1 ↦₆₄* Z) (x.slot 2 ↦₆₄* X),
      SepProp.sepConj_left_comm (x.slot 0 ↦₆₄* Y) (x.slot 2 ↦₆₄* X)]

omit [XHost] in
theorem asm_len (x : Args) {j : Nat} {X Y Z Q : List (BitVec 64)} (hX : X.length = x.m)
    (hY : Y.length = x.m) (hZ : Z.length = x.m) (hQ : Q.length = x.m) (hle : 4 * x.m ≤ x.lsp.length) :
    (asm j X Y Z ++ (Q ++ x.lsp.drop (4 * x.m))).length = x.lsp.length := by
  have : (asm j X Y Z).length = 3 * x.m := by
    unfold asm; split <;> simp only [List.length_append, hX, hY, hZ] <;> omega
  simp only [List.length_append, this, hQ, List.length_drop]; omega

omit [XHost] in
theorem asm_take (x : Args) {j : Nat} (hj : j < 3) {X Y Z Q rest : List (BitVec 64)} (hX : X.length = x.m)
    (hY : Y.length = x.m) (hZ : Z.length = x.m) {n : Nat} (hn : n ≤ x.m) :
    ((asm j X Y Z ++ (Q ++ rest)).drop (x.m * ((j + 1) % 3))).take n = Y.take n := by
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · simp only [asm, List.append_assoc, Nat.zero_add, Nat.reduceMod, Nat.mul_one]
    rw [List.drop_left' hX, List.take_append_of_le_length (by omega)]
  · simp only [asm, List.append_assoc, Nat.reduceAdd, Nat.reduceMod]
    rw [show x.m * 2 = Z.length + X.length by omega, ← List.drop_drop, List.drop_left, List.drop_left,
      List.take_append_of_le_length (by omega)]
  · simp only [asm, List.append_assoc, Nat.reduceAdd, Nat.reduceMod, Nat.mul_zero, List.drop_zero]
    rw [List.take_append_of_le_length (by omega)]

omit [XHost] in
theorem peel (r : BitVec 64) (d : Nat) (hd : d + 8 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (d + 8)) (d + 8) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 d) d := by
  have ha : r - BitVec.ofNat 64 (d + 8) = r - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; bv_omega
  rw [memRegion_split_top (n := 8) (by omega) hd, show d + 8 - 8 = d by omega, ha]

theorem r_loop {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 64 < 2 ^ 64)
    (hdiv : natDivOwnC.Meets dg (Kraken.Labels.label! "nat_divmod")) (x : Args)
    (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (wX wY wZ wQ : List (BitVec 64)) :
    (cuts dg x R ra t).Region (gcdC.Outcome (dg + 64) x R ra t) (.loop j wX wY wZ wQ) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbx, hbp, hj3, h12, h13, hle, ha53, hb53, hl53⟩,
    ⟨hlX, hlY, hlZ, hlQ, hcX, hcY, hgcd⟩, hacc, hW, hG⟩ := hpre
  have hm1 : x.m = x.mx + 1 := rfl
  have hmx : x.mx < 2 ^ 53 := by simp only [Args.mx]; omega
  simp only [frameTop]
  xrun hk
  ·
    have h0 : (s.regs.r12.toBitVec == 0#64) = false := by assumption
    have hnz : s.regs.r12.toBitVec.toNat ≠ 0 := by
      intro h
      have e : s.regs.r12.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simp [h])
      simp [e] at h0
    have hnX : s.regs.r12.toBitVec.toNat ≤ wX.length := by omega
    have hnY : s.regs.r13.toBitVec.toNat ≤ wY.length := by omega
    have htX : (wX.take s.regs.r12.toBitVec.toNat).length = s.regs.r12.toBitVec.toNat := by
      simp only [List.length_take]; omega
    have htY : (wY.take s.regs.r13.toBitVec.toNat).length = s.regs.r13.toBitVec.toNat := by
      simp only [List.length_take]; omega
    have hm53 : x.m < 2 ^ 53 := by omega
    rw [take_split (x.slot j) wX _ hnX, take_split (x.slot ((j + 1) % 3)) wY _ hnY]
    xcallH hdiv with (⟨x.slot ((j + 1) % 3), x.slot j, x.slot 3, x.slot ((j + 2) % 3),
      wY.take s.regs.r13.toBitVec.toNat, wX.take s.regs.r12.toBitVec.toNat, wQ, wZ⟩ : DivArgs)
    case hd => omega
    case hmem =>
      simp only [natDivOwnC, lendC]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hbp, ?_, hbx, ?_, rfl, rfl, by rw [htY]; omega, by rw [htX]; omega, by rw [htX]; omega,
        by rw [htY, hlQ]; omega, by rw [htX, hlZ]; omega, by rw [hlQ]; omega, by rw [hlZ]; omega, hcY, hcX⟩
      · show s.regs.r13.toBitVec = BitVec.ofNat 64 (wY.take s.regs.r13.toBitVec.toNat).length
        rw [htY, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show s.regs.r12.toBitVec = BitVec.ofNat 64 (wX.take s.regs.r12.toBitVec.toNat).length
        rw [htX, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      have w0 := slot_wr3 x j (by omega) hacc.2.2 hle hl53
      have w1 := slot_wr3 x ((j + 1) % 3) (by omega) hacc.2.2 hle hl53
      have w2 := slot_wr3 x ((j + 2) % 3) (by omega) hacc.2.2 hle hl53
      have w3 := slot_wr3 x 3 (by omega) hacc.2.2 hle hl53
      refine ⟨X86WP.RdOK.within_wr w1 ?_, X86WP.RdOK.within_wr w0 ?_, by rw [hlQ]; exact w3,
        by rw [hlZ]; exact w2⟩
      · simp only [BitVec.sub_self, BitVec.toNat_zero, htY]; omega
      · simp only [BitVec.sub_self, BitVec.toNat_zero, htX]; omega
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [natDivOwnC, lendC]
      refine wpS_open fun w hw => ?_
      obtain ⟨hq1, hr1, hlq, hlr, hvq, hvr, hcq, hcr, hdq, hdr⟩ := hw
      xrun hk
      have hlr' : s1.regs.rdx.toBitVec.toNat ≤ (wX.take s.regs.r12.toBitVec.toNat).length := hlr
      have hvr' : natOfWords (w.2.take s1.regs.rdx.toBitVec.toNat) =
          natOfWords (wY.take s.regs.r13.toBitVec.toNat) % natOfWords (wX.take s.regs.r12.toBitVec.toNat) := hvr
      have hcr' : Canonical (w.2.take s1.regs.rdx.toBitVec.toNat) := hcr
      have hr1' : w.2.length = x.m := by
        have h : w.2.length = wZ.length := hr1
        rw [h, hlZ]
      have hq1' : w.1.length = x.m := by
        have h : w.1.length = wQ.length := hq1
        rw [h, hlQ]
      have hne : wX.take s.regs.r12.toBitVec.toNat ≠ [] := by
        intro h
        have e := congrArg List.length h
        simp only [htX, List.length_nil] at e
        exact hnz e
      xcut (.loop ((j + 2) % 3) w.2 wX wY w.1)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, rfl, ?_, Nat.mod_lt _ (by decide), ?_, h12, hle, ha53, hb53,
          hl53⟩, ⟨hr1', hlX, hlY, hq1', hcr', hcX, ?_⟩, hacc, hW, hG⟩
        · show s.regs.rbx.toBitVec = x.slot (((j + 2) % 3 + 1) % 3)
          rw [rot1 hj3]; exact hbx
        · show s1.regs.rdx.toBitVec.toNat ≤ x.mx
          omega
        · show Nat.gcd (natOfWords (w.2.take s1.regs.rdx.toBitVec.toNat))
            (natOfWords (wX.take s.regs.r12.toBitVec.toNat)) = _
          rw [hvr', ← Nat.gcd_rec]; exact hgcd
      · simp only [frameTop]
        rw [rot1 hj3, rot2 hj3, take_split (x.slot j) wX _ hnX, take_split (x.slot ((j + 1) % 3)) wY _ hnY]
        rw [hbp] at hm
        xsep hm
      · show natOfWords (w.2.take s1.regs.rdx.toBitVec.toNat) < natOfWords (wX.take s.regs.r12.toBitVec.toNat)
        rw [hvr']
        exact Nat.mod_lt _ (canon_pos hcX hne)
  ·
    have h0 : s.regs.r12.toBitVec = 0#64 := by assumption
    have hn0 : s.regs.r12.toBitVec.toNat = 0 := by rw [h0]; rfl
    xend
    have hY0 : natOfWords (wY.take s.regs.r13.toBitVec.toNat) = Nat.gcd (natOfWords x.a) (natOfWords x.b) := by
      rw [← hgcd, hn0]; simp [natOfWords]
    rw [asm_eq x hj3 hlX hlY hlZ hlQ] at hm
    refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]; bv_omega
    · apply sysv_ret_mem (by omega)
      have hres : LimbRes x.L x.lsp.length (Nat.gcd (natOfWords x.a) (natOfWords x.b)) s.regs.rbp.toBitVec
          s.regs.r13.toBitVec (asm j wX wY wZ ++ (wQ ++ x.lsp.drop (4 * x.m))) := by
        refine ⟨asm_len x hlX hlY hlZ hlQ hle, x.m * ((j + 1) % 3), hbp, ?_, ?_, ?_⟩
        · have := Nat.mul_le_mul_left x.m (show (j + 1) % 3 ≤ 2 by omega)
          omega
        · rw [asm_take x hj3 hlX hlY hlZ (by omega)]; exact hY0
        · rw [asm_take x hj3 hlX hlY hlZ (by omega)]; exact hcY
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (X86WP.Heap.Entails.sepExists_right
          (asm j wX wY wZ ++ (wQ ++ x.lsp.drop (4 * x.m))) (SepProp.pure_intro hres))))) ?_
      rw [show dg + 64 = dg + 56 + 8 by omega, peel _ (dg + 56) (by omega),
        show dg + 56 = dg + 48 + 8 by omega, peel _ (dg + 48) (by omega),
        show dg + 48 = dg + 40 + 8 by omega, peel _ (dg + 40) (by omega),
        show dg + 40 = dg + 32 + 8 by omega, peel _ (dg + 32) (by omega),
        show dg + 32 = dg + 24 + 8 by omega, peel _ (dg + 24) (by omega),
        show dg + 24 = dg + 16 + 8 by omega, peel _ (dg + 16) (by omega),
        show dg + 16 = dg + 8 + 8 by omega, peel _ (dg + 8) (by omega), peel _ dg (by omega), hsp]
      xnormt
      xsep hm

/-- **`nat_gcd_limbs` meets `gcdC`** on every host that holds its code, at every placement `k`, given the contracts
of its two callees at stack room `dg`: the composition of the three regions. Its stack room is `dg + 64`: the
return cell, four saved registers, three slots and the call's return cell above the callees' room. -/
theorem gcd_meets_code {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 64 < 2 ^ 64)
    (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hdiv : natDivC.Meets dg (Kraken.Labels.label! "nat_divmod")) :
    gcdC.Meets (dg + 64) (Kraken.Labels.label! "nat_gcd_limbs") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts dg x R ra t).runs_label
    (fun | .entry => r_entry hk dg hdg x R ra t | .max => r_max hk dg hdg hadd x R ra t
         | .loop j wX wY wZ wQ => r_loop hk dg hdg (natDivOwn_meets hdiv) x R ra t j wX wY wZ wQ)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk.2⟩ hmem

/-- **`nat_gcd_limbs` (the reader's reading of its pinned text) meets `gcdC`**: for canonical `a`, `b` (lent
read-only) and a limb space `L` of `C < 2^53` words (owned), it either gives up by `cl_exhausted` before any write
(`4 (max(|a|,|b|) + 1) > C`), or returns with `rax`, `rdx` naming a canonical slice of the new limb space whose value
is `gcd(a, b)`, the System V registers kept, nothing outside `L` written. -/
theorem nat_gcd_limbs_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Node1.fn.nat_gcd_limbs k) (dg : Nat)
    (hdg : dg + 64 < 2 ^ 64) (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hdiv : natDivC.Meets dg (Kraken.Labels.label! "nat_divmod")) :
    gcdC.Meets (dg + 64) (Kraken.Labels.label! "nat_gcd_limbs") :=
  gcd_meets_code (code_eq_text ▸ hk) dg hdg hadd hdiv

end ConLecheX86.Prove.Nat.GcdLimbs
