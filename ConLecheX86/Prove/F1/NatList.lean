import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Pilot.WordArrays
import ConLecheX86Text.F1Ind
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.KeyLemmas
import ConLecheX86.Prove.F1.NatListLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F1.NatList

open ConLecheX86.Prove.F1

structure Args where
  p : BitVec 64
  L : List (BitVec 8)
  d : BitVec 64
  d0 : BitVec 64
  d1 : BitVec 64
  S : BitVec 64
  lb : BitVec 64
  LW : List (BitVec 64)
  top : Nat
  fuel : BitVec 64

/-- LISTBUF's words after the NATs `xs` are written from word `top` on. -/
def put (LW : List (BitVec 64)) (top : Nat) (xs : List Nat) : List (BitVec 64) :=
  LW.take top ++ xs.map (BitVec.ofNat 64) ++ LW.drop (top + xs.length)

def Cells (x : Args) (w0 w1 : BitVec 64) (LW : List (BitVec 64)) (top : Nat) (f : BitVec 64) : SepProp :=
  (x.d ↦₆₄ w0) ∗ ((x.d + 8#64) ↦₆₄ w1) ∗ (x.lb ↦₆₄* LW) ∗
    ((x.S + 760#64) ↦₆₄ (x.lb + BitVec.ofNat 64 (8 * top))) ∗
    ((x.S + 768#64) ↦₆₄ (x.lb + BitVec.ofNat 64 (8 * x.LW.length))) ∗ ((x.S + 64#64) ↦₆₄ f)

/-- What a return gives, besides the cells: the array text read, its NATs, the bounds, the fuel used. -/
def Res (x : Args) (rdx : BitVec 64) (xs : List Nat) (f : BitVec 64) : Prop :=
  ∃ n, rdx = x.p + BitVec.ofNat 64 n ∧ n ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take n ∧
    ConLeche.Json.parseValue (line x.L) = some (.arr (xs.map numJ), (line x.L).drop n) ∧
    (∀ v ∈ xs, v < 10 ^ 19) ∧ x.top + xs.length ≤ x.LW.length ∧ f.toNat + (xs.length - 1) = x.fuel.toNat

variable [XHost]

def AccX (x : Args) : Prop :=
  X86WP.RdOK x.p x.L.length ∧ X86WP.WrOK x.d 16 ∧ X86WP.WrOK x.lb (8 * x.LW.length) ∧
    X86WP.WrOK (x.S + 760#64) 8 ∧ X86WP.RdOK (x.S + 768#64) 8 ∧ X86WP.WrOK (x.S + 64#64) 8

/-- The contract of `pi_natlist`. -/
def natListC : Contract Args where
  pre x _ := (x.p ↦ᵣ x.L) ∗ Cells x x.d0 x.d1 x.LW x.top x.fuel
  args x t := t.regs.rdi.toBitVec = x.p ∧ LineInv x.L ∧ t.regs.rsi.toBitVec = x.d ∧
    t.regs.r14.toBitVec = x.S ∧ x.top ≤ x.LW.length ∧ 8 * x.LW.length < 2 ^ 64
  post x _ s := ∃∗ xs : List Nat, ∃∗ f : BitVec 64, ⌜Res x s.regs.rdx.toBitVec xs f⌝ ∗
    ((x.p ↦ᵣ x.L) ∗ Cells x (x.lb + BitVec.ofNat 64 (8 * x.top)) (BitVec.ofNat 64 xs.length)
      (put x.LW x.top xs) (x.top + xs.length) f)
  ends _ t a s := GiveUpAt t a s
  acc x _ := AccX x

/-- The loop's facts at `pi_natlist__elem`: the cursor `c`, the NATs `xs` read, the fuel word `f`. -/
def Inv (x : Args) (c : Nat) (xs : List Nat) (f : BitVec 64) : Prop :=
  c ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take c ∧ Cont x.L xs c ∧ (∀ v ∈ xs, v < 10 ^ 19) ∧
    x.top + xs.length ≤ x.LW.length ∧ f.toNat + xs.length = x.fuel.toNat

/-! ## Machine-side helpers -/

omit [XHost] in
/-- The line's bytes from `c` on, split off as the callee's. -/
theorem ro_split (p : BitVec 64) (L : List (BitVec 8)) {c : Nat} (hc : c ≤ L.length) :
    (p ↦ᵣ L) = (p ↦ᵣ L.take c) ∗ ((p + BitVec.ofNat 64 c) ↦ᵣ L.drop c) := by
  conv => lhs; rw [← List.take_append_drop c L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hc]

/-- A readable span from the cursor on, from the contract's access fact. -/
theorem rd_from {p a : BitVec 64} {N j : Nat} (h : X86WP.RdOK p N) (ha : a = p + BitVec.ofNat 64 j)
    (hj : j ≤ N) (hj64 : j < 2 ^ 64) : X86WP.RdOK a (N - j) := by
  subst ha
  apply h.within
  rw [off_toNat hj64]; omega

omit [XHost] in
/-- The line invariant from the cursor `c` on, when no LF comes before it. -/
theorem lineInv_drop {L : List (BitVec 8)} {c : Nat} (h : LineInv L) (hno : 0x0A#8 ∉ L.take c) :
    LineInv (L.drop c) := by
  obtain ⟨⟨e, he, hlen⟩, h64⟩ := h
  have hce : c ≤ e := by
    rcases Nat.lt_or_ge e c with h' | h'
    · exfalso; apply hno
      rw [List.mem_iff_getElem?]
      exact ⟨e, by rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd h' h), he]⟩
    · exact h'
  refine ⟨⟨e - c, ?_, by simp; omega⟩, by simp; omega⟩
  rw [List.getElem?_drop, show c + (e - c) = e by omega, he]

/-- A byte read of a read-only byte list, stated at the goal (the memory assertion taken from it). -/
theorem wpS_rd {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} (off : Nat) {addr : BitVec 64}
    (h : P ⊢ (a ↦ᵣ L) ∗ F) (hoff : off < L.length) (haddr : addr = a + BitVec.ofNat 64 off)
    (k : X86WP.MemRd (SepProp.Satisfies P) addr .W8 (L.getD off 0#8) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) := by
  apply k
  have r := rd_at off .W8 h (by simp only [Width.bytes]; omega) haddr
  rwa [show Width.W8.bytes = 1 from rfl, Key.load8 L off hoff] at r

omit [XHost] in
theorem nolf_one {L : List (BitVec 8)} (h : 1 ≤ L.length) (hb : L.getD 0 0#8 ≠ 0x0A#8) :
    0x0A#8 ∉ L.take 1 := by
  obtain ⟨a, L', rfl⟩ : ∃ a L', L = a :: L' := by
    cases L with
    | nil => simp at h
    | cons a L' => exact ⟨a, L', rfl⟩
  simp only [List.take_succ_cons, List.take_zero, List.mem_singleton]
  intro he; apply hb; simp [he]

omit [XHost] in
theorem put_nil (LW : List (BitVec 64)) (top : Nat) : put LW top [] = LW := by
  simp [put]

omit [XHost] in
theorem getD_drop1 {L : List (BitVec 8)} {j : Nat} (h : 1 + j < L.length) :
    (L.drop 1).getD j 0#8 = L[1 + j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem h, Option.getD_some]

omit [XHost] in
theorem getD_zero {L : List (BitVec 8)} (h : 0 < L.length) : L.getD 0 0#8 = L[0] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

omit [XHost] in
theorem line_cons_of {L : List (BitVec 8)} {k : Nat} {b : BitVec 8} (hk : k < L.length) (hb : L[k] = b)
    (hne : b ≠ 0x0A#8) : line (L.drop k) = UInt8.ofBitVec b :: line (L.drop (k + 1)) := by
  rw [line_of_ne hk (by rw [hb]; exact hne), hb]

omit [XHost] in
theorem line_ne_cons {L : List (BitVec 8)} {k : Nat} {b c : BitVec 8} (hk : k < L.length) (hb : L[k] = b)
    (hne : b ≠ c) : ∀ r, line (L.drop k) ≠ UInt8.ofBitVec c :: r := by
  intro r h
  by_cases hlf : b = 0x0A#8
  · rw [line_of_lf hk (hb.trans hlf)] at h; cases h
  · rw [line_cons_of hk hb hlf] at h
    injection h with h1
    exact hne (by simpa using congrArg UInt8.toBitVec h1)

omit [XHost] in
/-- The line opens with `[`. -/
theorem line_open {L : List (BitVec 8)} (h : 0 < L.length) (hb : L.getD 0 0#8 = 91#8) :
    line L = 0x5B :: line (L.drop 1) := by
  have := line_cons_of (k := 0) (b := 91#8) h (by rw [← getD_zero h]; exact hb) (by decide)
  rw [List.drop_zero] at this; exact this

omit [XHost] in
theorem grant32 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 32) 32 =
      memRegion (r - BitVec.ofNat 64 8) 8 ∗ (memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8 ∗
        (memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8 ∗
        memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8)) := by
  rw [X86WP.region_top_split (n := 8) (by omega) (by omega), show 32 - 8 = 24 by omega,
    X86WP.region_top_split (r := r - BitVec.ofNat 64 8) (n := 8) (by omega) (by omega),
    show 24 - 8 = 16 by omega,
    X86WP.region_top_split (r := r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) (n := 8) (by omega) (by omega),
    show 16 - 8 = 8 by omega]

/-- A return of `pi_natlist`: what the contract's outcome asks, from the result and the memory. -/
theorem nl_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (xs : List Nat) (f : BitVec 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : Res x st.regs.rdx.toBitVec xs f)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 32) 32 ∗
      (((x.p ↦ᵣ x.L) ∗ Cells x (x.lb + BitVec.ofNat 64 (8 * x.top)) (BitVec.ofNat 64 xs.length)
        (put x.LW x.top xs) (x.top + xs.length) f) ∗ R)) :
    natListC.Outcome 32 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left ?_))
  simp only [natListC]
  exact X86WP.Heap.Entails.sepExists_right xs
    (X86WP.Heap.Entails.sepExists_right f (SepProp.pure_intro hres))

omit [XHost] in
theorem any_frame {Q R : SepProp} : (Q ∗ R) ⊢ anyHeap ∗ R :=
  SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- A jump to one of the three exits: the contract's end, the caller's frame unchanged. -/
theorem nl_rej {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} {P : SepProp}
    (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (ha : ConLecheX86.Prove.Exit.GiveUp a := by
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)) :
    natListC.Outcome 32 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

omit [XHost] in
/-- A word array around cell `i`, the address in the `lb + 8 i` form the code computes. -/
theorem words_at (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take i) ∗ ((a + BitVec.ofNat 64 (8 * i)) ↦₆₄ ws.getD i 0#64) ∗
        ((a + BitVec.ofNat 64 (8 * i) + 8#64) ↦₆₄* ws.drop (i + 1)) := by
  rw [ConLecheX86.WordArrays.words_split a ws i hi, ConLecheX86.WordArrays.ofNat_mul8]

omit [XHost] in
theorem put_eq (LW : List (BitVec 64)) (top : Nat) (xs : List Nat) :
    put LW top xs = (LW.take top ++ xs.map (BitVec.ofNat 64)) ++ LW.drop (top + xs.length) := rfl

omit [XHost] in
theorem put_length {LW : List (BitVec 64)} {top : Nat} {xs : List Nat} (h : top + xs.length ≤ LW.length) :
    (put LW top xs).length = LW.length := by
  simp only [put, List.length_append, List.length_take, List.length_map, List.length_drop]; omega

omit [XHost] in
/-- LISTBUF after one more NAT: the words below the new cell and above it as before. -/
theorem put_snoc_split (lb : BitVec 64) {LW : List (BitVec 64)} {top : Nat} {xs : List Nat} (v : Nat)
    (hi : top + xs.length < LW.length) :
    (lb ↦₆₄* put LW top (xs ++ [v])) =
      (lb ↦₆₄* (put LW top xs).take (top + xs.length)) ∗
      ((lb + BitVec.ofNat 64 (8 * (top + xs.length))) ↦₆₄ BitVec.ofNat 64 v) ∗
      ((lb + BitVec.ofNat 64 (8 * (top + xs.length)) + 8#64) ↦₆₄*
        (put LW top xs).drop (top + xs.length + 1)) := by
  have hA : (LW.take top ++ xs.map (BitVec.ofNat 64)).length = top + xs.length := by
    simp only [List.length_append, List.length_take, List.length_map]; omega
  have e : put LW top (xs ++ [v]) =
      (LW.take top ++ xs.map (BitVec.ofNat 64)) ++ (BitVec.ofNat 64 v :: LW.drop (top + xs.length + 1)) := by
    simp only [put, List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_cons,
      List.length_nil, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have e1 : (put LW top xs).take (top + xs.length) = LW.take top ++ xs.map (BitVec.ofNat 64) := by
    rw [put_eq]; exact List.take_left' hA
  have e2 : (put LW top xs).drop (top + xs.length + 1) = LW.drop (top + xs.length + 1) := by
    rw [put_eq]
    have := List.drop_length_add_append (l₁ := LW.take top ++ xs.map (BitVec.ofNat 64))
      (l₂ := LW.drop (top + xs.length)) 1
    rw [hA] at this
    rw [this]; simp [List.drop_drop]
  rw [e, e1, e2, ConLecheX86.WordArrays.pointsToWords64_append, pointsToWords64_cons, hA]

omit [XHost] in
theorem kept_trans {t s : MachineData} (h1 h2 : Kept t s) (c : MachineData := t) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-- A callee's give-up exit: the contract's end, the caller's frame unchanged. -/
theorem nl_end {x : Args} {R : SepProp} {ra : Int64} {t c st : MachineData} {a : Int64} {F : SepProp}
    (he : GiveUpAt c a st) (h14 : c.regs.r14 = t.regs.r14) (h15 : c.regs.r15 = t.regs.r15)
    (hkc : Kept t c) (hm : st.dmem ⊨ anyHeap ∗ F) (hF : anyHeap ∗ F ⊢ anyHeap ∗ R) :
    natListC.Outcome 32 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨he.1, he.2.1.trans h14, he.2.2.1.trans h15, he.2.2.2.1, kept_trans hkc he.2.2.2.2⟩,
    SepProp.Satisfies.mono hF hm⟩

omit [XHost] in
theorem getD_dropk {L : List (BitVec 8)} {a k : Nat} (h : a + k < L.length) :
    (L.drop a).getD k 0#8 = L[a + k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem h, Option.getD_some]

omit [XHost] in
/-- LISTBUF's top word after one more NAT. -/
theorem top_next (lb : BitVec 64) (top : Nat) (xs : List Nat) (v : Nat) :
    lb + BitVec.ofNat 64 (8 * (top + (xs ++ [v]).length)) =
      lb + BitVec.ofNat 64 (8 * (top + xs.length)) + 8#64 := by
  rw [List.length_append, List.length_singleton, show 8 * (top + (xs.length + 1)) = 8 * (top + xs.length) + 8 by
    omega, BitVec.ofNat_add, BitVec.add_assoc]

omit [XHost] in
theorem len_next (xs : List Nat) (v : Nat) :
    BitVec.ofNat 64 (xs ++ [v]).length = BitVec.ofNat 64 xs.length + 1#64 := by
  rw [List.length_append, List.length_singleton, BitVec.ofNat_add]

omit [XHost] in
theorem all_next {xs : List Nat} {v : Nat} (h : ∀ w ∈ xs, w < 10 ^ 19) (hv : v < 10 ^ 19) :
    ∀ w ∈ xs ++ [v], w < 10 ^ 19 := by
  intro w hw
  rcases List.mem_append.mp hw with h' | h'
  · exact h w h'
  · rw [List.mem_singleton] at h'; rw [h']; exact hv

omit [XHost] in
theorem ofNat_add2 (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem pre_eq (x : Args) (t : MachineData) :
    natListC.pre x t = (x.p ↦ᵣ x.L) ∗ Cells x x.d0 x.d1 x.LW x.top x.fuel := rfl

end ConLecheX86.Prove.F1.NatList
