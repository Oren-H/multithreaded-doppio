import ConLecheX86.Prove.Nat.LimbHelp
import ConLecheX86.Prove.Nat.PowLimbsCode
import X86WP.Heap.Narrow

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.PowLimbs

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.Pilot

/-- The ghost values of a call: the base (lent read-only), the exponent, the limb space (owned). -/
structure Args where
  pa : BitVec 64
  L : BitVec 64
  a : List (BitVec 64)
  e : Nat
  lsp : List (BitVec 64)

/-- The words per buffer: `|a| e + 1`. -/
abbrev Args.M (x : Args) : Nat := x.a.length * x.e + 1
/-- Buffer `i` of the limb space: `L + 8 M i`. -/
abbrev Args.slot (x : Args) (i : Nat) : BitVec 64 := x.L + BitVec.ofNat 64 (8 * (x.M * i))

variable [XHost] in
def powC : Contract Args where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.L ↦₆₄* x.lsp)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = BitVec.ofNat 64 x.e ∧ t.regs.rcx.toBitVec = x.L ∧
    t.regs.r8.toBitVec = BitVec.ofNat 64 x.lsp.length ∧
    1 ≤ x.a.length ∧ 1 ≤ x.e ∧ x.a.length * x.e ≤ 2 ^ 22 ∧ x.lsp.length < 2 ^ 53 ∧ Canonical x.a
  post x _ s := ∃∗ l' : List (BitVec 64),
    ⌜LimbRes x.L x.lsp.length (natOfWords x.a ^ x.e) s.regs.rax.toBitVec s.regs.rdx.toBitVec l'⌝ ∗
      ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.L ↦₆₄* l'))
  ends _ t a s := GiveUp t a s
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.WrOK x.L (8 * x.lsp.length)

inductive Cut
  | entry
  | loop (e iR iB iT : Nat) (wR wB wT : List (BitVec 64))
  | square (e iR iB iT : Nat) (wR wB wT : List (BitVec 64))

variable [XHost]

set_option linter.unusedSectionVars false

/-- The frame below the entry's `rsp` from a cut whose `rsp` is `r = rsp₀ - 56`: the return cell and the four
saved registers. -/
abbrev frameTop (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec)

/-- The registers at the loop's two cuts: `R` in buffer `iR` (`rbx`), `B` in buffer `iB` (`rbp`), the spare `T`
in buffer `iT` (slot `16(%rsp)`); `iR, iB, iT` a permutation of `0, 1, 2`. -/
def PowRegs (x : Args) (t : MachineData) (iR iB iT : Nat) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbx.toBitVec = x.slot iR ∧ s.regs.rbp.toBitVec = x.slot iB ∧
  iR < 3 ∧ iB < 3 ∧ iT < 3 ∧ iR ≠ iB ∧ iR ≠ iT ∧ iB ≠ iT ∧
  3 * x.M ≤ x.lsp.length ∧ x.lsp.length < 2 ^ 53 ∧ 1 ≤ x.a.length ∧ x.a.length * x.e ≤ 2 ^ 22 ∧
  Canonical x.a

/-- The words at the loop's cuts: the three buffers' lengths, `R = wR[0, nR)` and `B = wB[0, nB)` canonical and
not zero, `R * B ^ ex = a ^ e₀`. -/
def PowData (x : Args) (e ex : Nat) (wR wB wT : List (BitVec 64)) (nR nB : Nat) : Prop :=
  wR.length = x.M ∧ wB.length = x.M ∧ wT.length = x.M ∧ 1 ≤ nR ∧ nR ≤ x.M ∧ 1 ≤ nB ∧ nB ≤ x.M ∧
  Canonical (wR.take nR) ∧ Canonical (wB.take nB) ∧ 1 ≤ e ∧ e ≤ x.e ∧
  natOfWords (wR.take nR) * natOfWords (wB.take nB) ^ ex = natOfWords x.a ^ x.e

/-- The access facts of the frame at a cut whose `rsp` is `r = rsp₀ - 56`. -/
def FrameOK (dg : Nat) (r : BitVec 64) : Prop :=
  X86WP.WrOK r 64 ∧ X86WP.WrOK (r - 8#64 - BitVec.ofNat 64 dg) (dg + 8)

/-- The memory at the loop's cuts. -/
abbrev LoopMem (dg : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (e iR iB iT : Nat)
    (wR wB wT : List (BitVec 64)) (r : BitVec 64) : SepProp :=
  frameTop ra t r ∗ ((r + 16#64) ↦₆₄ x.slot iT) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 x.M) ∗
    (r ↦₆₄ BitVec.ofNat 64 e) ∗ memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dg) dg ∗
    (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.slot iR ↦₆₄* wR) ∗ (x.slot iB ↦₆₄* wB) ∗ (x.slot iT ↦₆₄* wT) ∗
      (x.slot 3 ↦₆₄* x.lsp.drop (3 * x.M))) ∗ R)

def cuts (dg : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_pow_limbs" | .loop .. => "nat_pow_limbs__loop" | .square .. => "nat_pow_limbs__square"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ powC.args x s ∧ powC.acc x s ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 64)) (dg + 72)
    | .loop e iR iB iT wR wB wT => fun s => PowRegs x t iR iB iT s ∧
        PowData x e e wR wB wT s.regs.r12.toBitVec.toNat s.regs.r13.toBitVec.toNat ∧ powC.acc x s ∧
        FrameOK dg s.regs.rsp.toBitVec
    | .square e iR iB iT wR wB wT => fun s => PowRegs x t iR iB iT s ∧
        PowData x e (2 * (e / 2)) wR wB wT s.regs.r12.toBitVec.toNat s.regs.r13.toBitVec.toNat ∧ powC.acc x s ∧
        FrameOK dg s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 64)) (dg + 64) ∗ (powC.pre x t.noMem ∗ R))
    | .loop e iR iB iT wR wB wT => fun s =>
        SepProp.Satisfies (LoopMem dg x R ra t e iR iB iT wR wB wT s.regs.rsp.toBitVec)
    | .square e iR iB iT wR wB wT => fun s =>
        SepProp.Satisfies (LoopMem dg x R ra t e iR iB iT wR wB wT s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 * x.e + 1
    | .loop e .. => fun _ => 2 * e
    | .square e .. => fun _ => 2 * e - 1

/-! ## Helpers (copies of `GcdLimbs`' local lemmas, in this namespace) -/

theorem frame_of_entry {r : BitVec 64} {dg : Nat} (hdg : dg + 64 < 2 ^ 64)
    (hW : X86WP.WrOK (r - BitVec.ofNat 64 (dg + 64)) (dg + 72)) : FrameOK dg (r - 56#64) := by
  refine ⟨hW.within ?_, hW.within ?_⟩
  · rw [X86WP.sub_sub_sub_cancel]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · have e : r - 56#64 - 8#64 - BitVec.ofNat 64 dg - (r - BitVec.ofNat 64 (dg + 64)) = 0#64 := by
      rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
    rw [e]; simp

theorem drop_split {α : Type} (l : List α) (a m : Nat) : l.drop a = (l.drop a).take m ++ l.drop (a + m) := by
  rw [← List.drop_drop]; exact (List.take_append_drop m _).symm

theorem ofNat_add3 (L : BitVec 64) (a b : Nat) :
    L + BitVec.ofNat 64 a + BitVec.ofNat 64 b = L + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The words of buffer `i` at the start: `M` words from word `M i` of the limb space. -/
def Args.sl (x : Args) (i : Nat) : List (BitVec 64) := (x.lsp.drop (x.M * i)).take x.M

theorem sl_length (x : Args) (i : Nat) (h : x.M * i + x.M ≤ x.lsp.length) : (x.sl i).length = x.M := by
  simp only [Args.sl, List.length_take, List.length_drop]; omega

theorem slot_succ (x : Args) (i : Nat) : x.slot i + BitVec.ofNat 64 (8 * x.M) = x.slot (i + 1) := by
  simp only [Args.slot, ofNat_add3, Nat.mul_succ, Nat.mul_add]

/-- The limb space as the three buffers and the rest (`3 M ≤ C`). -/
theorem lsp_split (x : Args) (h : 3 * x.M ≤ x.lsp.length) :
    (x.L ↦₆₄* x.lsp) = (x.slot 0 ↦₆₄* x.sl 0) ∗ ((x.slot 1 ↦₆₄* x.sl 1) ∗ ((x.slot 2 ↦₆₄* x.sl 2) ∗
      (x.slot 3 ↦₆₄* x.lsp.drop (3 * x.M)))) := by
  have e0 : x.lsp = x.sl 0 ++ x.lsp.drop x.M := by
    unfold Args.sl; rw [Nat.mul_zero, List.drop_zero]; exact (List.take_append_drop _ _).symm
  have e1 : x.lsp.drop x.M = x.sl 1 ++ x.lsp.drop (2 * x.M) := by
    have h := drop_split x.lsp x.M x.M
    rw [show x.M + x.M = 2 * x.M by omega] at h
    unfold Args.sl; rw [Nat.mul_one]; exact h
  have e2 : x.lsp.drop (2 * x.M) = x.sl 2 ++ x.lsp.drop (3 * x.M) := by
    have h := drop_split x.lsp (2 * x.M) x.M
    rw [show 2 * x.M + x.M = 3 * x.M by omega] at h
    unfold Args.sl; rw [Nat.mul_comm x.M 2]; exact h
  have l0 := sl_length x 0 (by omega)
  have l1 := sl_length x 1 (by omega)
  have l2 := sl_length x 2 (by omega)
  have a0 : x.L = x.slot 0 := by simp [Args.slot]
  conv => lhs; rw [e0, e1, e2]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, ConLecheX86.WordArrays.pointsToWords64_append,
    ConLecheX86.WordArrays.pointsToWords64_append, l0, l1, l2, a0, slot_succ, slot_succ, slot_succ]

theorem any_base {A R : SepProp} : A ∗ R ⊢ anyHeap ∗ R :=
  SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

theorem any_step {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]; exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- The end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem pow_exh {dg : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {P : SepProp}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    powC.Outcome (dg + 64) x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨Or.inr (Or.inr rfl), h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

theorem canon_len_le {l a : List (BitVec 64)} (hc : Canonical l) (he : natOfWords l = natOfWords a) :
    l.length ≤ a.length := by
  refine Nat.le_of_not_lt fun h => ?_
  have := ConLecheX86.Limbs.natOfWords_lt_of_length_lt a l hc h
  omega

/-- `pilot_nat_add (a, [])` into a buffer longer than `a`: a canonical copy of `a`. -/
theorem add_copy {pa pb po : BitVec 64} {a o o' : List (BitVec 64)} {r : BitVec 64}
    (h : ConLecheX86.Pilot.AddResult ⟨pa, pb, po, a, [], o⟩ r o') (hlt : a.length < o.length)
    (hca : Canonical a) :
    o'.length = o.length ∧ r.toNat ≤ a.length ∧ natOfWords (o'.take r.toNat) = natOfWords a ∧
      Canonical (o'.take r.toNat) := by
  obtain ⟨hl, h⟩ := h
  rw [ite_eq_right (by simp only [List.length_nil]; omega)] at h
  obtain ⟨_, hv, _, hc⟩ := h
  have hv' : natOfWords (o'.take r.toNat) = natOfWords a := by rw [hv]; simp [natOfWords]
  have hc' := hc hca (Or.inl rfl)
  have hle := canon_len_le hc' hv'
  simp only [List.length_take] at hle
  exact ⟨hl, by omega, hv', hc'⟩

/-- Buffer `i` of the limb space is writable. -/
theorem slot_wr (x : Args) (i : Nat) (h : X86WP.WrOK x.L (8 * x.lsp.length))
    (hi : x.M * i + x.M ≤ x.lsp.length) : X86WP.WrOK (x.slot i) (8 * x.M) := by
  refine h.within ?_
  simp only [Args.slot, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  omega

theorem peel (r : BitVec 64) (d : Nat) (hd : d + 8 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (d + 8)) (d + 8) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 d) d := by
  have ha : r - BitVec.ofNat 64 (d + 8) = r - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; bv_omega
  rw [memRegion_split_top (n := 8) (by omega) hd, show d + 8 - 8 = d by omega, ha]

theorem canon_pos {l : List (BitVec 64)} (hc : Canonical l) (hn : l ≠ []) : 0 < natOfWords l := by
  have h1 := natOfWords_ge_of_canonical l hc hn
  have h2 := Nat.two_pow_pos (64 * (l.length - 1))
  omega

theorem m_eq (k e : Nat) : BitVec.ofNat 64 k * BitVec.ofNat 64 e + 1#64 = BitVec.ofNat 64 (k * e + 1) := by
  rw [← BitVec.ofNat_mul, BitVec.ofNat_add_ofNat]

/-! ## The entry: the frame, the room check, `R = 1`, `B = a` -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 64 < 2 ^ 64)
    (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add")) (x : Args)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (powC.Outcome (dg + 64) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hdx, hcx, hr8, hk1, he1, hke, hl53, hca⟩, hacc, hW⟩ := hpre
  have hM : x.M = x.a.length * x.e + 1 := rfl
  have hek : x.e ≤ x.a.length * x.e := Nat.le_mul_of_pos_left _ hk1
  have hak : x.a.length ≤ x.a.length * x.e := Nat.le_mul_of_pos_right _ he1
  have em : s.regs.rsi.toBitVec * s.regs.rdx.toBitVec + 1#64 = BitVec.ofNat 64 x.M := by
    rw [hsi, hdx, m_eq]
  xrun hk
  ·
    have hc : s.regs.r8.toBitVec.ult (s.regs.rsi.toBitVec * s.regs.rdx.toBitVec + 1#64 +
        (s.regs.rsi.toBitVec * s.regs.rdx.toBitVec + 1#64) * 2#64) = false := by assumption
    have hle : 3 * x.M ≤ x.lsp.length := by
      rw [em, hr8] at hc
      simp only [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_add, decide_eq_false_iff_not] at hc
      omega
    have e1 : x.L + BitVec.ofNat 64 (8 * x.M) = x.slot 1 := by simp only [Args.slot, Nat.mul_one]
    have e2 : x.L + BitVec.ofNat 64 (8 * x.M) + BitVec.ofNat 64 (8 * x.M) = x.slot 2 := by
      simp only [Args.slot, ofNat_add3]; congr 2; omega
    have a0 : x.slot 0 = s.regs.rcx.toBitVec := by rw [hcx]; simp [Args.slot]
    have hsl0 := sl_length x 0 (by omega)
    obtain ⟨w0, ws0, hw0⟩ : ∃ w ws, x.sl 0 = w :: ws := by
      cases h : x.sl 0 with
      | nil => rw [h] at hsl0; simp at hsl0
      | cons w ws => exact ⟨w, ws, rfl⟩
    rw [em, ConLecheX86.WordArrays.ofNat_mul8, hcx, e2, e1, hdx]
    rw [show powC.pre x t.noMem = (x.pa ↦₆₄ᵣ* x.a) ∗ (x.L ↦₆₄* x.lsp) from rfl, lsp_split x hle, hw0,
      pointsToWords64_cons, a0]
    have hwL : X86WP.WrOK s.regs.rcx.toBitVec (8 * x.lsp.length) := by rw [hcx]; exact hacc.2
    have hl8 : 8 ≤ 8 * x.lsp.length := by omega
    xrun hk
    have hF := frame_of_entry hdg hW
    obtain ⟨_, hG⟩ := hF
    have hsl1 := sl_length x 1 (by omega)
    rw [peel _ dg (by omega)]
    xcallH hadd with (⟨x.pa, x.pa, x.slot 1, x.a, [], x.sl 1⟩ : ConLecheX86.Pilot.Args)
    case hd => omega
    case hmem =>
      simp only [natAddC, pointsToWords64RO_nil, SepProp.emp_sepConj]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs =>
      refine ⟨hdi, hsi, hdi, rfl, rfl, ?_, by show x.a.length < 2 ^ 53; omega, by simp, by rw [hsl1]; omega⟩
      show BitVec.ofNat 64 x.M = _; rw [hsl1]
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      refine ⟨hacc.1, X86WP.RdOK.zero _, ?_⟩
      rw [hsl1]; exact slot_wr x 1 hacc.2 (by omega)
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      refine wpS_open0 fun o1 h1 => ?_
      xrun hk
      obtain ⟨hl1, hr1, hv1, hc1⟩ := add_copy h1 (by rw [hsl1]; omega) hca
      have hr1' : s1.regs.rax.toBitVec.toNat ≤ x.a.length := hr1
      have hv1' : natOfWords (o1.take s1.regs.rax.toBitVec.toNat) = natOfWords x.a := hv1
      have hc1' : Canonical (o1.take s1.regs.rax.toBitVec.toNat) := hc1
      have hA : 0 < natOfWords x.a := canon_pos hca (by intro h; rw [h] at hk1; simp at hk1)
      have hn1 : 1 ≤ s1.regs.rax.toBitVec.toNat := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [h0] at hv1'; simp at hv1'; omega
      have hlw : (1#64 :: ws0).length = x.M := by rw [← hsl0, hw0]; rfl
      xcut (.loop x.e 0 1 2 (1#64 :: ws0) o1 (x.sl 2))
      · refine ⟨⟨?_, by bv_omega, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept, ?_, rfl, by decide, by decide,
          by decide, by decide, by decide, by decide, hle, hl53, hk1, hke, hca⟩,
          ⟨hlw, by rw [hl1, hsl1], sl_length x 2 (by omega), ?_, ?_, ?_, ?_, ?_, hc1', he1,
            Nat.le_refl _, ?_⟩, hacc, frame_of_entry hdg hW⟩
        · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
          rw [← hsp]; bv_omega
        · show s.regs.rcx.toBitVec = x.slot 0; exact a0.symm
        · show 1 ≤ (1#64).toNat; decide
        · show (1#64).toNat ≤ x.M; simp only [BitVec.toNat_ofNat]; omega
        · exact hn1
        · show s1.regs.rax.toBitVec.toNat ≤ x.M; omega
        · show Canonical ((1#64 :: ws0).take (1#64).toNat); simp [Canonical]
        · show natOfWords ((1#64 :: ws0).take (1#64).toNat) * natOfWords (o1.take s1.regs.rax.toBitVec.toNat) ^ x.e =
            natOfWords x.a ^ x.e
          rw [hv1']; simp [natOfWords]
      · simp only [pointsToWords64RO_nil, SepProp.emp_sepConj] at hm
        rw [hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, hsp] at hm
        simp only [LoopMem, frameTop, pointsToWords64_cons]
        rw [a0, hsp]
        xnormt
        xsep hm
      · show 2 * x.e < 2 * x.e + 1; omega
  ·
    xend
    refine pow_exh ?_ ?_ hdf hkept hm ?_
    · exact hsaved.2.2.2.2.1
    · exact hsaved.2.2.2.2.2
    · repeat (first | exact any_base | refine any_step ?_)

/-! ## The loop: the room of a product, the splits -/

theorem len_pos {l : List (BitVec 64)} (h : l ≠ []) : 1 ≤ l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

/-- **The room of a product**: two canonical, nonzero factors whose product is at most `a ^ e₀` have together
at most `|a| e₀ + 1` words. -/
theorem fit {X Y a : List (BitVec 64)} {e0 : Nat} (hX : Canonical X) (hY : Canonical Y) (hX0 : X ≠ [])
    (hY0 : Y ≠ []) (h : natOfWords X * natOfWords Y ≤ natOfWords a ^ e0) (he : 1 ≤ e0) :
    X.length + Y.length ≤ a.length * e0 + 1 := by
  have h1 := natOfWords_ge_of_canonical X hX hX0
  have h2 := natOfWords_ge_of_canonical Y hY hY0
  have h3 : natOfWords a ^ e0 < 2 ^ (64 * (a.length * e0)) := by
    rw [← Nat.mul_assoc, Nat.pow_mul]
    exact Nat.pow_lt_pow_left (natOfWords_lt a) (by omega)
  have h4 : 2 ^ (64 * (X.length - 1) + 64 * (Y.length - 1)) < 2 ^ (64 * (a.length * e0)) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul h1 h2) h) h3
  have h5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4
  have := len_pos hX0
  have := len_pos hY0
  omega

theorem take_split (p : BitVec 64) (l : List (BitVec 64)) (n : Nat) (hn : n ≤ l.length) :
    (p ↦₆₄* l) = (p ↦₆₄* l.take n) ∗ ((p + BitVec.ofNat 64 (8 * n)) ↦₆₄* l.drop n) := by
  conv => lhs; rw [← List.take_append_drop n l]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left hn]

theorem shr1 (e : Nat) (he : e < 2 ^ 64) : BitVec.ofNat 64 e >>> 1 = BitVec.ofNat 64 (e / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem take_ne {l : List (BitVec 64)} {n : Nat} (h1 : 1 ≤ n) (hl : n ≤ l.length) : l.take n ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [List.length_take, List.length_nil] at this
  omega

theorem take_len {l : List (BitVec 64)} {n : Nat} (hl : n ≤ l.length) : (l.take n).length = n := by
  simp only [List.length_take]; omega

theorem toBV_ofNat_toNat (b : BitVec 64) {n : Nat} (h : b.toNat = n) : b = BitVec.ofNat 64 n := by
  rw [← h]; simp

theorem low_bit (e : Nat) : (BitVec.setWidth 32 (BitVec.ofNat 64 e) &&& 1#32).toNat = e % 2 := by
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    Nat.and_one_is_mod]
  omega

/-- What the caller reads after `nat_mul` on two canonical, nonzero factors with room for both. -/
theorem mul_step {pa pb po : BitVec 64} {X Y o o' : List (BitVec 64)} {r : BitVec 64}
    (h : MulResult ⟨pa, pb, po, X, Y, o⟩ r o') (hfit : X.length + Y.length ≤ o.length)
    (hX : Canonical X) (hY : Canonical Y) (hX0 : 0 < natOfWords X) (hY0 : 0 < natOfWords Y) :
    o'.length = o.length ∧ 1 ≤ r.toNat ∧ r.toNat ≤ X.length + Y.length ∧
      natOfWords (o'.take r.toNat) = natOfWords X * natOfWords Y ∧ Canonical (o'.take r.toNat) := by
  obtain ⟨hl, h⟩ := h
  rw [ite_eq_right (show ¬ (o.length < X.length + Y.length) by omega)] at h
  obtain ⟨hr, hv, _, hc⟩ := h
  have hv' : natOfWords (o'.take r.toNat) = natOfWords X * natOfWords Y := hv
  have hpos : 0 < natOfWords X * natOfWords Y := Nat.mul_pos hX0 hY0
  refine ⟨hl, ?_, hr, hv', hc hX hY⟩
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [h0] at hv'; simp at hv'; omega

theorem wr_prefix {p : BitVec 64} {n n' : Nat} (h : X86WP.WrOK p n) (hn : n' ≤ n) : X86WP.WrOK p n' :=
  h.within (by simp; omega)

theorem slot_wr3 (x : Args) (i : Nat) (hi : i < 3) (h : X86WP.WrOK x.L (8 * x.lsp.length))
    (hle : 3 * x.M ≤ x.lsp.length) : X86WP.WrOK (x.slot i) (8 * x.M) :=
  slot_wr x i h (by have := Nat.mul_le_mul_left x.M (show i ≤ 2 by omega); omega)

theorem r_loop {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 64 < 2 ^ 64)
    (hmul : natMulOwnC.Meets dg (Kraken.Labels.label! "nat_mul")) (x : Args)
    (R : SepProp) (ra : Int64) (t : MachineData) (e iR iB iT : Nat) (wR wB wT : List (BitVec 64)) :
    (cuts dg x R ra t).Region (powC.Outcome (dg + 64) x R ra t) (.loop e iR iB iT wR wB wT) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbx, hbp, hiR, hiB, hiT, hRB, hRT, hBT, hle, hl53, hk1, hke, hca⟩,
    ⟨hlR, hlB, hlT, hnR1, hnRM, hnB1, hnBM, hcR, hcB, he1, hee, hval⟩, hacc, hW, hG⟩ := hpre
  have hM : x.M = x.a.length * x.e + 1 := rfl
  have hek : x.e ≤ x.a.length * x.e := Nat.le_mul_of_pos_left _ hk1
  xrun hk
  ·
    have h0 : BitVec.setWidth 32 (BitVec.ofNat 64 e) &&& 1#32 = 0#32 := by assumption
    have hev : e % 2 = 0 := by
      have := congrArg BitVec.toNat h0; rw [low_bit] at this; simpa using this
    xcut (.square e iR iB iT wR wB wT)
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbx, hbp, hiR, hiB, hiT, hRB, hRT, hBT, hle, hl53, hk1, hke, hca⟩,
        ⟨hlR, hlB, hlT, hnR1, hnRM, hnB1, hnBM, hcR, hcB, he1, hee, ?_⟩, hacc, hW, hG⟩
      rw [show 2 * (e / 2) = e by omega]; exact hval
    · exact hm
    · show 2 * e - 1 < 2 * e; omega
  ·
    have h0 : (BitVec.setWidth 32 (BitVec.ofNat 64 e) &&& 1#32 == 0#32) = false := by assumption
    have hod : e % 2 = 1 := by
      have h1 : BitVec.setWidth 32 (BitVec.ofNat 64 e) &&& 1#32 ≠ 0#32 := by simpa using h0
      have h2 : (BitVec.setWidth 32 (BitVec.ofNat 64 e) &&& 1#32).toNat ≠ 0 := by
        intro h; exact h1 (BitVec.eq_of_toNat_eq (by simpa using h))
      rw [low_bit] at h2; omega
    have hR0 := canon_pos hcR (take_ne hnR1 (by omega))
    have hB0 := canon_pos hcB (take_ne hnB1 (by omega))
    have hRB1 : natOfWords (wR.take s.regs.r12.toBitVec.toNat) * natOfWords (wB.take s.regs.r13.toBitVec.toNat) ≤
        natOfWords x.a ^ x.e := by
      rw [← hval]
      exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
    have hfit := fit hcR hcB (take_ne hnR1 (by omega)) (take_ne hnB1 (by omega)) hRB1 (by omega)
    rw [take_len (by omega), take_len (by omega)] at hfit
    have hwR := slot_wr3 x iR hiR hacc.2 hle
    have hwB := slot_wr3 x iB hiB hacc.2 hle
    have hwT := slot_wr3 x iT hiT hacc.2 hle
    simp only [LoopMem, frameTop]
    rw [take_split (x.slot iR) wR s.regs.r12.toBitVec.toNat (by omega),
      take_split (x.slot iB) wB s.regs.r13.toBitVec.toNat (by omega)]
    xcallH hmul with (⟨x.slot iR, x.slot iB, x.slot iT, wR.take s.regs.r12.toBitVec.toNat,
      wB.take s.regs.r13.toBitVec.toNat, wT⟩ : MulArgs)
    case hd => omega
    case hmem =>
      simp only [natMulOwnC, lendC]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hbx, toBV_ofNat_toNat _ (take_len (l := wR) (show s.regs.r12.toBitVec.toNat ≤ wR.length by omega)).symm,
        hbp, toBV_ofNat_toNat _ (take_len (l := wB) (show s.regs.r13.toBitVec.toNat ≤ wB.length by omega)).symm,
        rfl, ?_, ?_, ?_, ?_⟩
      · show BitVec.ofNat 64 x.M = _; rw [hlT]
      · show (wR.take _).length < 2 ^ 53; rw [take_len (by omega)]; omega
      · show (wB.take _).length < 2 ^ 53; rw [take_len (by omega)]; omega
      · show wT.length < 2 ^ 53; omega
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      refine ⟨X86WP.RdOK.of_wr (wr_prefix hwR ?_), X86WP.RdOK.of_wr (wr_prefix hwB ?_), ?_⟩
      · show 8 * (wR.take _).length ≤ _; rw [take_len (by omega)]; omega
      · show 8 * (wB.take _).length ≤ _; rw [take_len (by omega)]; omega
      · show X86WP.WrOK (x.slot iT) (8 * wT.length); rw [hlT]; exact hwT
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      refine wpS_open fun o1 h1 => ?_
      xrun hk
      obtain ⟨hl1, hr1, hr1M, hv1, hc1⟩ := mul_step h1 (by rw [take_len (by omega), take_len (by omega), hlT]; omega)
        hcR hcB hR0 hB0
      rw [take_len (by omega), take_len (by omega)] at hr1M
      have hr1' : 1 ≤ s1.regs.rax.toBitVec.toNat := hr1
      have hr1M' : s1.regs.rax.toBitVec.toNat ≤ s.regs.r12.toBitVec.toNat + s.regs.r13.toBitVec.toNat := hr1M
      have hv1' : natOfWords (o1.take s1.regs.rax.toBitVec.toNat) =
          natOfWords (wR.take s.regs.r12.toBitVec.toNat) * natOfWords (wB.take s.regs.r13.toBitVec.toNat) := hv1
      have hc1' : Canonical (o1.take s1.regs.rax.toBitVec.toNat) := hc1
      xcut (.square e iT iB iR o1 wB wR)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, rfl, hbp, hiT, hiB, hiR, Ne.symm hBT, Ne.symm hRT, Ne.symm hRB,
          hle, hl53, hk1, hke, hca⟩, ⟨by rw [hl1, hlT], hlB, hlR, hr1', by omega, hnB1, hnBM, hc1', hcB, he1, hee, ?_⟩,
          hacc, hW, hG⟩
        show natOfWords (o1.take s1.regs.rax.toBitVec.toNat) * natOfWords (wB.take s.regs.r13.toBitVec.toNat) ^
          (2 * (e / 2)) = _
        rw [hv1', ← hval, Nat.mul_assoc, ← Nat.pow_succ', show Nat.succ (2 * (e / 2)) = e by omega]
      · simp only [LoopMem, frameTop]
        rw [take_split (x.slot iR) wR s.regs.r12.toBitVec.toNat (by omega),
          take_split (x.slot iB) wB s.regs.r13.toBitVec.toNat (by omega)]
        rw [hbx] at hm
        xnormt
        xsep hm
      · show 2 * e - 1 < 2 * e; omega

/-! ## The squaring and the answer -/

/-- The buffer at place `j` of the limb space when `R` is at `iR`, `B` at `iB` and `T` at the third place. -/
def pick (iR iB : Nat) (wR wB wT : List (BitVec 64)) (j : Nat) : List (BitVec 64) :=
  if j = iR then wR else if j = iB then wB else wT

theorem pick_self (iR iB : Nat) (wR wB wT : List (BitVec 64)) : pick iR iB wR wB wT iR = wR := ite_eq_left rfl

theorem pick_len {iR iB : Nat} {wR wB wT : List (BitVec 64)} {M : Nat} (hR : wR.length = M) (hB : wB.length = M)
    (hT : wT.length = M) (j : Nat) : (pick iR iB wR wB wT j).length = M := by
  unfold pick
  split
  · exact hR
  · split
    · exact hB
    · exact hT

/-- The limb space as one word list again: the three buffers in their places, then the rest. -/
theorem lsp_join (x : Args) {A B C rest : List (BitVec 64)} (hA : A.length = x.M) (hB : B.length = x.M)
    (hC : C.length = x.M) :
    (x.L ↦₆₄* (A ++ (B ++ (C ++ rest)))) =
      (x.slot 0 ↦₆₄* A) ∗ ((x.slot 1 ↦₆₄* B) ∗ ((x.slot 2 ↦₆₄* C) ∗ (x.slot 3 ↦₆₄* rest))) := by
  have a0 : x.L = x.slot 0 := by simp [Args.slot]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, ConLecheX86.WordArrays.pointsToWords64_append,
    ConLecheX86.WordArrays.pointsToWords64_append, hA, hB, hC, a0, slot_succ, slot_succ, slot_succ]

theorem pick_take (x : Args) {iR iB : Nat} (hiR : iR < 3) {wR wB wT rest : List (BitVec 64)}
    (hR : wR.length = x.M) (hB : wB.length = x.M) (hT : wT.length = x.M) {n : Nat} (hn : n ≤ x.M) :
    ((pick iR iB wR wB wT 0 ++ (pick iR iB wR wB wT 1 ++ (pick iR iB wR wB wT 2 ++ rest))).drop
      (x.M * iR)).take n = wR.take n := by
  have l0 := pick_len (iR := iR) (iB := iB) hR hB hT 0
  have l1 := pick_len (iR := iR) (iB := iB) hR hB hT 1
  obtain rfl | rfl | rfl : iR = 0 ∨ iR = 1 ∨ iR = 2 := by omega
  · rw [Nat.mul_zero, List.drop_zero, pick_self, List.take_append_of_le_length (by omega)]
  · rw [Nat.mul_one, List.drop_left' l0, pick_self, List.take_append_of_le_length (by omega)]
  · rw [show x.M * 2 = (pick 2 iB wR wB wT 0).length + (pick 2 iB wR wB wT 1).length by omega, ← List.drop_drop,
      List.drop_left, List.drop_left, pick_self, List.take_append_of_le_length (by omega)]

set_option maxHeartbeats 1000000 in
theorem r_square {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 64 < 2 ^ 64)
    (hsq : natMulSqC.Meets dg (Kraken.Labels.label! "nat_mul")) (x : Args)
    (R : SepProp) (ra : Int64) (t : MachineData) (e iR iB iT : Nat) (wR wB wT : List (BitVec 64)) :
    (cuts dg x R ra t).Region (powC.Outcome (dg + 64) x R ra t) (.square e iR iB iT wR wB wT) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbx, hbp, hiR, hiB, hiT, hRB, hRT, hBT, hle, hl53, hk1, hke, hca⟩,
    ⟨hlR, hlB, hlT, hnR1, hnRM, hnB1, hnBM, hcR, hcB, he1, hee, hval⟩, hacc, hW, hG⟩ := hpre
  have hM : x.M = x.a.length * x.e + 1 := rfl
  have hek : x.e ≤ x.a.length * x.e := Nat.le_mul_of_pos_left _ hk1
  have hR0 := canon_pos hcR (take_ne hnR1 (by omega))
  have hB0 := canon_pos hcB (take_ne hnB1 (by omega))
  xrun hk
  ·
    have h0 : (BitVec.ofNat 64 e >>> 1 == 0#64) = false := by assumption
    rw [shr1 e (by omega)] at h0 ⊢
    have he2 : 1 ≤ e / 2 := by
      have h1 : BitVec.ofNat 64 (e / 2) ≠ 0#64 := by simpa using h0
      refine Nat.pos_of_ne_zero fun h2 => h1 ?_
      rw [h2]
    have hBB : natOfWords (wB.take s.regs.r13.toBitVec.toNat) * natOfWords (wB.take s.regs.r13.toBitVec.toNat) ≤
        natOfWords x.a ^ x.e := by
      rw [← hval, ← Nat.pow_two]
      exact Nat.le_trans (Nat.pow_le_pow_right hB0 (by omega)) (Nat.le_mul_of_pos_left _ hR0)
    have hfit := fit hcB hcB (take_ne hnB1 (by omega)) (take_ne hnB1 (by omega)) hBB (by omega)
    rw [take_len (by omega)] at hfit
    have hwB := slot_wr3 x iB hiB hacc.2 hle
    have hwT := slot_wr3 x iT hiT hacc.2 hle
    simp only [frameTop]
    rw [take_split (x.slot iB) wB s.regs.r13.toBitVec.toNat (by omega)]
    xcallH hsq with (⟨x.slot iB, x.slot iT, wB.take s.regs.r13.toBitVec.toNat, wT⟩ : SqArgs)
    case hd => omega
    case hmem =>
      simp only [natMulSqC]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      have hn := toBV_ofNat_toNat _ (take_len (l := wB) (show s.regs.r13.toBitVec.toNat ≤ wB.length by omega)).symm
      refine ⟨hbp, hn, hbp, hn, rfl, ?_, ?_, ?_, ?_⟩
      · show BitVec.ofNat 64 x.M = BitVec.ofNat 64 wT.length; rw [hlT]
      · show (wB.take _).length < 2 ^ 53; rw [take_len (by omega)]; omega
      · show (wB.take _).length < 2 ^ 53; rw [take_len (by omega)]; omega
      · show wT.length < 2 ^ 53; omega
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      have hr : X86WP.RdOK (x.slot iB) (8 * (wB.take s.regs.r13.toBitVec.toNat).length) := by
        rw [take_len (by omega)]; exact X86WP.RdOK.of_wr (wr_prefix hwB (by omega))
      refine ⟨hr, hr, ?_⟩
      show X86WP.WrOK (x.slot iT) (8 * wT.length); rw [hlT]; exact hwT
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      refine wpS_open fun o1 h1 => ?_
      xrun hk
      have h1' : MulResult ⟨x.slot iB, x.slot iB, x.slot iT, wB.take s.regs.r13.toBitVec.toNat,
          wB.take s.regs.r13.toBitVec.toNat, wT⟩ s1.regs.rax.toBitVec o1 := h1
      obtain ⟨hl1, hr1, hr1M, hv1, hc1⟩ := mul_step h1' (by rw [take_len (by omega), hlT]; omega) hcB hcB hB0 hB0
      rw [take_len (by omega)] at hr1M
      have hr1' : 1 ≤ s1.regs.rax.toBitVec.toNat := hr1
      have hr1M' : s1.regs.rax.toBitVec.toNat ≤ s.regs.r13.toBitVec.toNat + s.regs.r13.toBitVec.toNat := hr1M
      have hv1' : natOfWords (o1.take s1.regs.rax.toBitVec.toNat) =
          natOfWords (wB.take s.regs.r13.toBitVec.toNat) * natOfWords (wB.take s.regs.r13.toBitVec.toNat) := hv1
      have hc1' : Canonical (o1.take s1.regs.rax.toBitVec.toNat) := hc1
      xcut (.loop (e / 2) iR iT iB wR o1 wB)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hbx, rfl, hiR, hiT, hiB, hRT, hRB, Ne.symm hBT,
          hle, hl53, hk1, hke, hca⟩, ⟨hlR, by rw [hl1, hlT], hlB, hnR1, hnRM, hr1', by omega, hcR, hc1', he2,
          by omega, ?_⟩, hacc, hW, hG⟩
        show natOfWords (wR.take s.regs.r12.toBitVec.toNat) * natOfWords (o1.take s1.regs.rax.toBitVec.toNat) ^
          (e / 2) = _
        rw [hv1', ← hval, ← Nat.pow_two, ← Nat.pow_mul]
      · simp only [LoopMem, frameTop]
        rw [take_split (x.slot iB) wB s.regs.r13.toBitVec.toNat (by omega)]
        rw [hbp] at hm
        xnormt
        xsep hm
      · show 2 * (e / 2) < 2 * e - 1; omega
  ·
    have h0 : BitVec.ofNat 64 e >>> 1 = 0#64 := by assumption
    rw [shr1 e (by omega)] at h0
    have he2 : e / 2 = 0 := by
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hR : natOfWords (wR.take s.regs.r12.toBitVec.toNat) = natOfWords x.a ^ x.e := by
      rw [← hval, he2, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    xend
    refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]; bv_omega
    · apply sysv_ret_mem (by omega)
      have l0 := pick_len (iR := iR) (iB := iB) hlR hlB hlT 0
      have l1 := pick_len (iR := iR) (iB := iB) hlR hlB hlT 1
      have l2 := pick_len (iR := iR) (iB := iB) hlR hlB hlT 2
      have hres : LimbRes x.L x.lsp.length (natOfWords x.a ^ x.e) s.regs.rbx.toBitVec s.regs.r12.toBitVec
          (pick iR iB wR wB wT 0 ++ (pick iR iB wR wB wT 1 ++ (pick iR iB wR wB wT 2 ++ x.lsp.drop (3 * x.M)))) := by
        refine ⟨?_, x.M * iR, hbx, ?_, ?_, ?_⟩
        · simp only [List.length_append, l0, l1, l2, List.length_drop]; omega
        · have := Nat.mul_le_mul_left x.M (show iR ≤ 2 by omega)
          omega
        · rw [pick_take x hiR hlR hlB hlT hnRM]; exact hR
        · rw [pick_take x hiR hlR hlB hlT hnRM]; exact hcR
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (X86WP.Heap.Entails.sepExists_right
          (pick iR iB wR wB wT 0 ++ (pick iR iB wR wB wT 1 ++ (pick iR iB wR wB wT 2 ++ x.lsp.drop (3 * x.M))))
          (SepProp.pure_intro hres))))) ?_
      rw [lsp_join x l0 l1 l2]
      rw [show dg + 64 = dg + 56 + 8 by omega, peel _ (dg + 56) (by omega),
        show dg + 56 = dg + 48 + 8 by omega, peel _ (dg + 48) (by omega),
        show dg + 48 = dg + 40 + 8 by omega, peel _ (dg + 40) (by omega),
        show dg + 40 = dg + 32 + 8 by omega, peel _ (dg + 32) (by omega),
        show dg + 32 = dg + 24 + 8 by omega, peel _ (dg + 24) (by omega),
        show dg + 24 = dg + 16 + 8 by omega, peel _ (dg + 16) (by omega),
        show dg + 16 = dg + 8 + 8 by omega, peel _ (dg + 8) (by omega), peel _ dg (by omega), hsp]
      simp only [frameTop] at hm
      obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ : (iR = 0 ∧ iB = 1 ∧ iT = 2) ∨ (iR = 0 ∧ iB = 2 ∧ iT = 1) ∨
          (iR = 1 ∧ iB = 0 ∧ iT = 2) ∨ (iR = 1 ∧ iB = 2 ∧ iT = 0) ∨ (iR = 2 ∧ iB = 0 ∧ iT = 1) ∨
          (iR = 2 ∧ iB = 1 ∧ iT = 0) := by omega
      all_goals
        simp only [pick, Nat.reduceEqDiff, ↓reduceIte]
        xnormt
        xsep hm

/-! ## The function -/

/-- `nat_pow_limbs` meets `powC` at every placement `k` of its blocks, given `pilot_nat_add` and `nat_mul`
meeting their contracts with the grant `dg`: the composition of the three regions. -/
theorem nat_pow_limbs_meets_code {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 64 < 2 ^ 64)
    (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hmul : natMulC.Meets dg (Kraken.Labels.label! "nat_mul")) :
    powC.Meets (dg + 64) (Kraken.Labels.label! "nat_pow_limbs") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hown := natMulOwn_meets hmul
  have hsq := natMulSq_meets hmul
  exact (cuts dg x R ra t).runs_label
    (fun | .entry => r_entry hk dg hdg hadd x R ra t
         | .loop e iR iB iT wR wB wT => r_loop hk dg hdg hown x R ra t e iR iB iT wR wB wT
         | .square e iR iB iT wR wB wT => r_square hk dg hdg hsq x R ra t e iR iB iT wR wB wT)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk.2⟩ hmem

/-- **`nat_pow_limbs` meets its contract**: the code the reader reads from the pinned text, placed anywhere in
any host program, with `pilot_nat_add` and `nat_mul` meeting their contracts, computes `a ^ e` into the limb
space (`LimbRes`), keeps `a` and the caller's frame, or ends at `cl_exhausted` when `3 (|a| e + 1) > C`. -/
theorem nat_pow_limbs_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Node1.fn.nat_pow_limbs k) (dg : Nat)
    (hdg : dg + 64 < 2 ^ 64) (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hmul : natMulC.Meets dg (Kraken.Labels.label! "nat_mul")) :
    powC.Meets (dg + 64) (Kraken.Labels.label! "nat_pow_limbs") :=
  nat_pow_limbs_meets_code (code_eq_text ▸ hk) dg hdg hadd hmul

end ConLecheX86.Prove.Nat.PowLimbs
