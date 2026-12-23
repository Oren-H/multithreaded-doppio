import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.StrLemmas
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Pins.Str

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsStr

def b0 : Program := ⸨prog|
pn_str:
  cmpb $34, (%rdi)
  jne cl_exhausted
  pushq %rbx
  leaq 1(%rdi), %rbx
  movq %rbx, %rdi
  leaq 864(%r14), %rsi
  callq ps_str
  cmpq %rbx, 864(%r14)
  jne cl_exhausted
  popq %rbx
  retq⸩

def code : Program := b0

/-! ## Bytes and lists -/

/-- The line's first byte split off: the callee gets the bytes after the quote. -/
theorem ro_split1 (p : BitVec 64) (L : List (BitVec 8)) (h : 1 ≤ L.length) :
    (p ↦ᵣ L) = (p ↦ᵣ L.take 1) ∗ ((p + 1#64) ↦ᵣ L.drop 1) := by
  conv => lhs; rw [← List.take_append_drop 1 L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left h]

/-- The byte the `cmpb $34` compared. -/
theorem byte0_eq {L : List (BitVec 8)} (h : 1 ≤ L.length)
    (he : wordOfBytes .W8 ((L.drop 0).take 1) = 34#8) : L[0] = 0x22#8 := by
  have e := congrArg BitVec.toNat he
  rw [wob8_at (by omega)] at e
  exact BitVec.eq_of_toNat_eq e

/-- The line invariant after the opening quote. -/
theorem lineInv_drop1 {L : List (BitVec 8)} (hL : LineInv L) (h1 : 1 ≤ L.length) (h0 : L[0] = 0x22#8) :
    LineInv (L.drop 1) := by
  obtain ⟨⟨e, he, hlen⟩, h64⟩ := hL
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [List.getElem?_eq_getElem h1, h0] at he
    exact absurd (Option.some.inj he) (by decide)
  refine ⟨⟨e - 1, ?_, by simp only [List.length_drop]; omega⟩, by simp only [List.length_drop]; omega⟩
  rw [List.getElem?_drop, show 1 + (e - 1) = e by omega, he]

/-- No backslash among the first `n` bytes: none in the first `n` bytes of the line either. -/
theorem nobs_line {X : List (BitVec 8)} {n : Nat} (h : 0x5C#8 ∉ X.take n) : (92 : UInt8) ∉ (line X).take n := by
  intro hm
  have hp : (line X).take n <+: (bytesU X).take n :=
    List.prefix_take_iff.mpr ⟨(List.take_prefix n _).trans (List.takeWhile_prefix _), List.length_take_le _ _⟩
  have hm2 := hp.subset hm
  rw [bytesU, ← List.map_take] at hm2
  obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hm2
  apply h
  have : b = 0x5C#8 := by
    have := congrArg UInt8.toBitVec hbe
    simpa using this
  exact this ▸ hb

theorem line_length_le (L : List (BitVec 8)) : (line L).length ≤ L.length := by
  have := (List.takeWhile_prefix (l := bytesU L) (· != 10)).length_le
  rw [bytesU_length] at this
  exact this

/-- No LF among the first `n ≤ |X|` bytes: the line is at least `n` bytes long. -/
theorem le_line {X : List (BitVec 8)} {n : Nat} (h : 0x0A#8 ∉ X.take n) (hn : n ≤ X.length) :
    n ≤ (line X).length := by
  have e := line_drop (L := X) (k := n) hn (fun j hj hc => h (by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp [hc]⟩))
  rw [e, List.length_append, bytesU_length, List.length_take]
  omega

/-- The quote is not an LF: no LF among the first `n + 1` bytes when none is among the `n` after it. -/
theorem nolf_cons {L : List (BitVec 8)} {n : Nat} (hL1 : 1 ≤ L.length) (h0 : L[0] ≠ 0x0A#8)
    (h : 0x0A#8 ∉ (L.drop 1).take n) : 0x0A#8 ∉ L.take (n + 1) := by
  match L, hL1 with
  | a :: rest, _ =>
    simp only [List.getElem_cons_zero] at h0
    simp only [List.drop_succ_cons, List.drop_zero] at h
    simp only [List.take_succ_cons, List.mem_cons, not_or]
    exact ⟨fun e => h0 e.symm, h⟩

/-- What ps_str's return on its fast path gives is `StrAt` at the quote. -/
theorem strAt_of {x : Args} {sl w0 w1 : BitVec 64} {n : Nat} {str : String} {rax rdx : BitVec 64}
    (hL1 : 1 ≤ x.L.length) (h0 : x.L[0] = 0x22#8)
    (hout : StrOut ⟨x.p + 1#64, x.L.drop 1, sl, w0, w1, x.S, x.base, x.buf⟩ rax rdx n str)
    (hnb : 0x5C#8 ∉ (x.L.drop 1).take n)
    (hby : bytesU ((x.L.drop 1).take str.utf8ByteSize) = str.toUTF8.toList) :
    StrAt x rax rdx := by
  obtain ⟨hp, hn, hlf, hdx, hax⟩ := hout
  have hline : line x.L = 34 :: line (x.L.drop 1) := by
    have := line_of_ne (L := x.L) (k := 0) (by omega) (by rw [h0]; decide)
    rw [List.drop_zero, h0] at this
    exact this
  refine ⟨n + 1, str, ?_, ?_, nolf_cons hL1 (by rw [h0]; decide) hlf, ?_, hax, hby⟩
  · rw [hline, List.drop_succ_cons]
    exact rdStr_of_parse hp (nobs_line hnb)
  · rw [List.length_drop] at hn
    omega
  · rw [hdx, BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (1#64)]

/-- A read-only lend and an owned byte list at the same address, both nonempty, cannot be separate. -/
theorem ro_rw_false {a a' : BitVec 64} {L B : List (BitVec 8)} {F : SepProp} {m : Mem 64}
    (ha : a = a') (hL : L ≠ []) (hB : B ≠ []) (h : m ⊨ (a ↦ᵣ L) ∗ (a' ↦ₛ B) ∗ F) : False := by
  subst ha
  obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  obtain ⟨c, B', rfl⟩ := List.exists_cons_of_ne_nil hB
  obtain ⟨h, hh, -⟩ := h
  obtain ⟨h1, h2, hd, -, H1, H2⟩ := hh
  obtain ⟨h11, h12, -, rfl, H11, -⟩ := H1
  obtain ⟨h21, h22, -, rfl, H21, -⟩ := H2
  obtain ⟨h211, h212, -, rfl, H211, -⟩ := H21
  have H11' : h11 = Heap.singletonRO a b := H11
  have H211' : h211 = Heap.singleton a c := H211
  have e1 : (h11.union h12).phys a = some (.ro b) := by
    rw [H11']; simp [Heap.union, Heap.singletonRO]
  have e2 : ((h211.union h212).union h22).phys a = some (.rw c) := by
    rw [H211']; simp [Heap.union, Heap.singleton]
  have := hd.1 a
  rw [e1, e2] at this
  rcases this with h | h | ⟨b', h1', h2'⟩
  · cases h
  · cases h
  · cases h2'

variable [XHost]

omit [XHost] in
/-- The memory after a call whose post opens two ghost values under a pure fact. -/
theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [SepProp.sepExists_sepConj, SepProp.sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [SepProp.sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm,
    SepProp.pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

/-- `sat_open2` under a WP judgement. -/
theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

omit [XHost] in
theorem kept_trans {t u : MachineData} (h1 h2 : Kept t u) (s : MachineData := t) : Kept t u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

omit [XHost] in
theorem any_frame3 {A B C R : SepProp} : (anyHeap ∗ A ∗ B ∗ C ∗ R) ⊢ anyHeap ∗ R := by
  simp only [← SepProp.sepConj_assoc]; exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
theorem drop3 {A B C R : SepProp} : (A ∗ B ∗ (C ∗ R)) ⊢ anyHeap ∗ R := by
  simp only [← SepProp.sepConj_assoc]; exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- A load of word `j` of a word list, stated at the goal (the memory assertion taken from it). -/
theorem wpS_rdw {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (j : Nat) {addr : BitVec 64}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hj : j < ws.length) (haddr : addr = a + BitVec.ofNat 64 (8 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr .W64 (ws.getD j 0#64) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) :=
  k (rd_word h j hj haddr)

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

end ConLecheX86.Prove.Pins.Str
