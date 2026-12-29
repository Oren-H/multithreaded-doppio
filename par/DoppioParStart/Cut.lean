import DoppioParStart.State
import Doppio.Start.Args
import Kraken.Tactics
import Kraken.X64.Sep

/-!
# The choice of a cut point

`cut_ends` (199, `_start__cut`, to 234, `_start__fork`): the code that chooses where a range starts comes to its end on every
path, whatever bytes `cl_parse` left in the work region. It reads only the work region, changes no memory, and keeps every
register that the forks need (`Same`). Which number it leaves in `r14` is not said: it matters for the speed only.
-/

open Kraken.X64

namespace Doppio.Par.Fork

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Check ConLecheX86.Start
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Text.Start.code ++ rest)] {image : Nat → Prop}
  {himg : X86WP.Heap.Heap} {b : ByteArray} {w : List (BitVec 8)}

/-- **What the choice of a cut point keeps**: the memory, the direction flag, and the registers that hold something for the
forks. -/
structure Same (d d' : MachineData) : Prop where
  df : d'.df = d.df
  mem : d'.dmem = d.dmem
  rsp : d'.regs.rsp = d.regs.rsp
  rbx : d'.regs.rbx = d.regs.rbx
  rbp : d'.regs.rbp = d.regs.rbp
  r8 : d'.regs.r8 = d.regs.r8
  r10 : d'.regs.r10 = d.regs.r10
  r12 : d'.regs.r12 = d.regs.r12
  r13 : d'.regs.r13 = d.regs.r13
  r15 : d'.regs.r15 = d.regs.r15

theorem Same.trans {d d' d'' : MachineData} (h : Same d d') (h' : Same d' d'') : Same d d'' :=
  ⟨h'.df.trans h.df, h'.mem.trans h.mem, h'.rsp.trans h.rsp, h'.rbx.trans h.rbx, h'.rbp.trans h.rbp, h'.r8.trans h.r8,
    h'.r10.trans h.r10, h'.r12.trans h.r12, h'.r13.trans h.r13, h'.r15.trans h.r15⟩

theorem Shared.same {d d' : MachineData} (h : Shared image himg b w d) (s : Same d d') : Shared image himg b w d' :=
  h.regs image s.df (by rw [s.rsp]) s.rbx s.rbp s.r12 s.r13 s.mem

/-- `n` mapped bytes are some `n` bytes, split off the memory as Kraken's load and store rules want it. -/
theorem split_at {m : DataMem} {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) (h : ∀ i, i < n → (a + BitVec.ofNat 64 i) ∈ m) :
    ∃ bs : List UInt8, bs.length = n ∧ (m =⋆ Eq (bs.At a) ⋆ Eq (without m a n)) := by
  refine ⟨List.ofFn fun i : Fin n => (m[a + BitVec.ofNat 64 i.val]?).getD 0, by simp, ?_⟩
  have := focus (m := m) (a := a) (bs := List.ofFn fun i : Fin n => (m[a + BitVec.ofNat 64 i.val]?).getD 0)
    (fun i hi => by
      have hi' : i < n := by simpa using hi
      have hm := h i hi'
      rw [mem_iff_isSome_getElem?] at hm
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hm
      simp only [List.getElem_ofFn, hx, Option.getD_some]) (by simpa using hn)
  simpa using this

/-- **A load from the work region**: the `n` bytes at the offset `o`, when they lie in it. -/
theorem Shared.load {d : MachineData} (h : Shared image himg b w d) {a : BitVec 64} {n : Nat}
    (hle : (a - d.regs.r12.toBitVec).toNat + n ≤ d.regs.r13.toNat) :
    ∃ bs : List UInt8, bs.length = n ∧ (d.dmem =⋆ Eq (bs.At a) ⋆ Eq (without d.dmem a n)) := by
  have hok := h.workOk
  refine split_at (by omega) fun i hi => ?_
  have hin : (a + BitVec.ofNat 64 i - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat := by
    have e : a + BitVec.ofNat 64 i - d.regs.r12.toBitVec = (a - d.regs.r12.toBitVec) + BitVec.ofNat 64 i := by
      bv_omega
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := Nat.mod_le ((a - d.regs.r12.toBitVec).toNat + i % 2 ^ 64) (2 ^ 64)
    have := Nat.mod_le i (2 ^ 64)
    omega
  have hw := h.work (a + BitVec.ofNat 64 i) (X86WP.Heap.HeapCell.rw (w[(a + BitVec.ofNat 64 i - d.regs.r12.toBitVec).toNat]'(by
    rw [h.wlen]; exact hin))) (by
      show (w[(a + BitVec.ofNat 64 i - d.regs.r12.toBitVec).toNat]?).map _ = _
      rw [List.getElem?_eq_getElem (by rw [h.wlen]; exact hin)]
      rfl)
  rw [get?_eq_getElem?] at hw
  exact mem_of_getElem? hw

/-- The fixed offsets lie in the work region. -/
theorem Shared.field {d : MachineData} (h : Shared image himg b w d) (K : Int64) {k : Nat}
    (hK : K.toBitVec = BitVec.ofNat 64 k) (hk : k ≤ 4000) :
    ∃ bs : List UInt8, bs.length = 8 ∧
      (d.dmem =⋆ Eq (bs.At (BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 d.regs.r12.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 K.toInt))) ⋆ Eq (without d.dmem (BitVec.setWidth 64 (BitVec.ofInt 64
          (BitVec.ofNat 64 d.regs.r12.toNat).toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 K.toInt)) 8)) := by
  have hr := h.room
  rw [addr_disp, hK]
  refine h.load ?_
  rw [sub_add_ofNat (by omega)]
  omega

/-- The address of `k(%base,%index)`, as Kraken computes it. -/
theorem addr_bi (x y : UInt64) (k : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 y.toNat).toInt * ((1 : Nat) : Int)) + BitVec.ofInt 64 k.toInt) =
      x.toBitVec + y.toBitVec + k.toBitVec := by
  have e1 : ∀ z : UInt64, BitVec.ofNat 64 z.toNat = z.toBitVec := fun z => BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt z.toBitVec.isLt)
  have e2 : BitVec.ofInt 64 k.toInt = k.toBitVec := by
    rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
  rw [e1, e1, e2, BitVec.ofInt_toInt, Int.natCast_one, Int.mul_one, BitVec.ofInt_toInt, BitVec.setWidth_eq]

/-- **A load from a record that was checked to lie in the work region**: `n` bytes at `k(%r12,%rax)`. -/
theorem Shared.at_index {d : MachineData} (h : Shared image himg b w d) (K : Int64) {k n : Nat}
    (hK : K.toBitVec = BitVec.ofNat 64 k) (hk : d.regs.rax.toNat + k + n ≤ d.regs.r13.toNat) :
    ∃ bs : List UInt8, bs.length = n ∧
      (d.dmem =⋆ Eq (bs.At (BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 d.regs.r12.toNat).toInt +
          BitVec.ofInt 64 ((BitVec.ofNat 64 d.regs.rax.toNat).toInt * ((1 : Nat) : Int)) + BitVec.ofInt 64 K.toInt))) ⋆
        Eq (without d.dmem (BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 d.regs.r12.toNat).toInt +
          BitVec.ofInt 64 ((BitVec.ofNat 64 d.regs.rax.toNat).toInt * ((1 : Nat) : Int)) + BitVec.ofInt 64 K.toInt)) n)) := by
  have hok := h.workOk
  rw [addr_bi, hK]
  refine h.load ?_
  have e : d.regs.r12.toBitVec + d.regs.rax.toBitVec + BitVec.ofNat 64 k - d.regs.r12.toBitVec =
      d.regs.rax.toBitVec + BitVec.ofNat 64 k := by bv_omega
  have e' : d.regs.rax.toBitVec.toNat = d.regs.rax.toNat := rfl
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, e']
  have := Nat.mod_le (d.regs.rax.toNat + k % 2 ^ 64) (2 ^ 64)
  have := Nat.mod_le k (2 ^ 64)
  omega

/-- A run of Kraken's step over this program. -/
abbrev Runs (Q : MachineState → Prop) (d : MachineData) (k : Nat) : Prop :=
  Eventually (step1 (Text.Start.code ++ rest).toExecutable) Q ⟨d, (Text.Start.code ++ rest).toExecutable.addrOf k⟩

/-- **Where one round of the search goes**: to `_start__fork` (234), or back to the head of the search (209) with the same
`r14` and `rsi`; every register that the forks need is kept in both. -/
structure Ways (Q : MachineState → Prop) (d₀ : MachineData) (r si : UInt64) : Prop where
  found : ∀ d, Same d₀ d → Runs rest Q d 234
  next : ∀ d, Same d₀ d → d.regs.r14 = r → d.regs.rsi = si → Runs rest Q d 209

variable {Q : MachineState → Prop} {d₀ : MachineData} {si r : UInt64}

/-- 228: the number of the expression of a definition, a theorem or an opaque: above `r9`, the search is over. -/
theorem look_number (W : Ways rest Q d₀ r si) {d : MachineData} (S : Same d₀ d) (h : Shared image himg b w d)
    (h14 : d.regs.r14 = r) (hsi : d.regs.rsi = si) (hlen : si.toNat + 32 ≤ d.regs.r13.toNat)
    (hax : d.regs.rax.toNat ≤ si.toNat) : Runs rest Q d 228 := by
  obtain ⟨vs, hvl, hvm⟩ := h.at_index 20 (k := 20) (n := 4) rfl (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact hvm
  case h_len => tactic => exact hvl
  kstep 2
  tactic =>
  refine all_ite (fun _ => ?_) (fun _ => ?_)
  · exact W.next _ (S.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) h14 hsi
  · sym =>
    kstep 1
    tactic =>
    exact W.found _ (S.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- 224: the kind of the record: another one than the three goes back to the head of the search. -/
theorem look_kind (W : Ways rest Q d₀ r si) {d : MachineData} (S : Same d₀ d) (h : Shared image himg b w d)
    (h14 : d.regs.r14 = r) (hsi : d.regs.rsi = si) (hlen : si.toNat + 32 ≤ d.regs.r13.toNat)
    (hax : d.regs.rax.toNat ≤ si.toNat) : Runs rest Q d 224 := by
  obtain ⟨vs, hvl, hvm⟩ := h.at_index 0 (k := 0) (n := 1) rfl (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact hvm
  case h_len => tactic => exact hvl
  kstep 3
  tactic =>
  refine all_ite (fun _ => ?_) (fun _ => ?_)
  · exact W.next _ (S.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) h14 hsi
  · exact look_number rest W (S.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (h.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) h14 hsi hlen hax

/-- 218: the number of the record, and its offset in the work region, checked against `rsi`. -/
theorem look_record (W : Ways rest Q d₀ r si) {d : MachineData} (S : Same d₀ d) (h : Shared image himg b w d)
    (h14 : d.regs.r14 = r) (hsi : d.regs.rsi = si) (hlen : si.toNat + 32 ≤ d.regs.r13.toNat)
    (hax : d.regs.rax.toNat ≤ si.toNat) : Runs rest Q d 218 := by
  obtain ⟨vs, hvl, hvm⟩ := h.at_index 0 (k := 0) (n := 4) rfl (by omega)
  obtain ⟨rs, hrl, hrm⟩ := h.field 1080 (k := 1080) rfl (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact hvm
  case h_len => tactic => exact hvl
  kstep 2
  case h_mem => tactic => exact hrm
  case h_len => tactic => exact hrl
  kstep 3
  tactic =>
  rename_i v _ c _
  have hc : c = v - d.regs.rsi.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hv : BitVec.ofNat 64 (BitVec.ofNat 64 v.toNat).toNat = v := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value c v
  subst hc
  simp only [hv, ja_cond]
  by_cases hgt : d.regs.rsi.toBitVec.toNat < v.toNat
  · simp only [hgt, decide_true, ↓reduceIte]
    exact W.found _ (S.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine look_kind rest W (S.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (h.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) h14 hsi hlen ?_
    rw [← hsi]
    exact Nat.le_of_not_lt hgt

/-- 213: the offset of the declaration's place in the list, checked against `rsi`. -/
theorem look_place (W : Ways rest Q d₀ r si) {d : MachineData} (S : Same d₀ d) (h : Shared image himg b w d)
    (h14 : d.regs.r14 = r) (hsi : d.regs.rsi = si) (hlen : si.toNat + 32 ≤ d.regs.r13.toNat) : Runs rest Q d 213 := by
  obtain ⟨ls, hll, hlm⟩ := h.field 1192 (k := 1192) rfl (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact hlm
  case h_len => tactic => exact hll
  kstep 4
  tactic =>
  rename_i v _ c _
  have hc : c = v - d.regs.rsi.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hv : BitVec.ofNat 64 (BitVec.ofNat 64 v.toNat).toNat = v := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value c v
  subst hc
  simp only [hv, ja_cond]
  by_cases hgt : d.regs.rsi.toBitVec.toNat < v.toNat
  · simp only [hgt, decide_true, ↓reduceIte]
    exact W.found _ (S.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine look_record rest W (S.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (h.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) h14 hsi hlen ?_
    rw [← hsi]
    exact Nat.le_of_not_lt hgt

/-- 209 (`_start__look`): the next place of the list; behind its end the search is over. `cs`: the 8 bytes at 1200, the length of
the list. The number of places left gets smaller. -/
theorem look_head {d : MachineData} (S : Same d₀ d) (h : Shared image himg b w d) (hsi : d.regs.rsi = si)
    (hlen : si.toNat + 32 ≤ d.regs.r13.toNat) {cs : List UInt8} (hcl : cs.length = 8) {A : BitVec 64} {R : DataMem → Prop}
    (hA : A = BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 d₀.regs.r12.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 1200)))
    (hcm : (Eq (cs.At A) ⋆ R) d₀.dmem)
    (found : ∀ d, Same d₀ d → Runs rest Q d 234)
    (next : ∀ d', Same d₀ d' → d'.regs.rsi = si →
      (d'.regs.r14.toBitVec = d.regs.r14.toBitVec + 1#64) →
      (d.regs.r14.toBitVec + 1#64).toNat < (BitVec.ofInt 64 (Int.ofBytes cs)).toNat → Runs rest Q d' 209) :
    Runs rest Q d 209 := by
  subst hA
  have hcm' := hcm
  rw [← S.mem, ← S.r12] at hcm'
  sym =>
  kstep 2
  case h_mem => tactic => exact hcm'
  case h_len => tactic => exact hcl
  kstep 1
  tactic =>
  rename_i v _ c _
  have hv' : v = d.regs.r14.toBitVec + 1#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    first | rfl | exact BitVec.add_comm _ _
  have hc : c = v - BitVec.ofInt 64 (Int.ofBytes cs) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hv : BitVec.ofNat 64 (BitVec.ofNat 64 v.toNat).toNat = v := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value c v
  subst hc
  simp only [hv, jae_cond]
  by_cases hge : (BitVec.ofInt 64 (Int.ofBytes cs)).toNat ≤ v.toNat
  · simp only [hge, decide_true, ↓reduceIte]
    exact found _ (S.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine look_place rest (r := ⟨v⟩) (si := si) ⟨found, fun d' S' h14 hs => next d' S' hs ?_ ?_⟩
      (S.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (h.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl hsi hlen
    · rw [h14]
      exact hv'
    · rw [← hv']
      omega

/-- **The search comes to its end**, by induction on the places left. -/
theorem look_loop (h : Shared image himg b w d₀) (hlen : si.toNat + 32 ≤ d₀.regs.r13.toNat)
    (found : ∀ d, Same d₀ d → Runs rest Q d 234) {cs : List UInt8} (hcl : cs.length = 8) {A : BitVec 64} {R : DataMem → Prop}
    (hA : A = BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 d₀.regs.r12.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 1200)))
    (hcm : (Eq (cs.At A) ⋆ R) d₀.dmem) (n : Nat) :
    ∀ d, Same d₀ d → d.regs.rsi = si →
      (BitVec.ofInt 64 (Int.ofBytes cs)).toNat - (d.regs.r14.toBitVec + 1#64).toNat ≤ n → Runs rest Q d 209 := by
  induction n with
  | zero =>
    intro d S hs hn
    exact look_head rest S (h.same S) hs (by rw [S.r13]; exact hlen) hcl hA hcm found
      fun d' _ _ _ hlt => absurd hlt (by omega)
  | succ n ih =>
    intro d S hs hn
    refine look_head rest S (h.same S) hs (by rw [S.r13]; exact hlen) hcl hA hcm found
      fun d' S' hs' h14 hlt => ih d' S' hs' ?_
    rw [h14]
    have hc := (BitVec.ofInt 64 (Int.ofBytes cs)).isLt
    have e := BitVec.toNat_add (d.regs.r14.toBitVec + 1#64) 1#64
    have e1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [e1, Nat.mod_eq_of_lt (by omega)] at e
    omega

/-- `divq %rcx` with 0 in `rdx` and not 0 in `rcx`: some quotient and some remainder, and no fault. (Stepping it with `kstep` makes
the kernel compute with `rdx * 2 ^ 64`.) -/
theorem div_effects [Kraken.Labels] [a : AddressSize] (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) (hdx : s.regs.rdx.toBitVec = 0#64)
    (hcx : s.regs.rcx.toBitVec ≠ 0#64)
    (h : ∀ (q r : BitVec 64) (status : StatusFlags),
      (next { s with regs := { s.regs with rax := ⟨q⟩, rdx := ⟨r⟩ }, status }).All post) :
    (Operation.interp (w := .W64) (.div (.reg (.low .rcx .W64))) p s next jmp).All post := by
  have hq : ∀ n : Nat, n = s.regs.rax.toBitVec.toNat →
      (s.regs.rcx.toBitVec == 0 || (BitVec.ofNat 64 (n / s.regs.rcx.toBitVec.toNat)).toNat != n / s.regs.rcx.toBitVec.toNat) = false := by
    rintro n rfl
    have h1 := Nat.div_le_self s.regs.rax.toBitVec.toNat s.regs.rcx.toBitVec.toNat
    have h2 := s.regs.rax.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa using hcx
  unfold Operation.interp
  simp only [RegOrMem.interp]
  have g : ∀ v : BitVec 64, BitVec.take (BitVec.drop v 0) 64 = v := fun v => by
    simp only [BitVec.take, BitVec.drop, Nat.sub_zero, BitVec.extractLsb'_eq_self]
  have gc : s.regs.get (.low .rcx .W64) = s.regs.rcx.toBitVec := g _
  have gd : s.regs.get (.low .rdx .W64) = 0#64 := (g _).trans hdx
  have ga : s.regs.get (.low .rax .W64) = s.regs.rax.toBitVec := g _
  have e : ∀ x y : Nat, (0#64 : BitVec 64).toNat * x + y = y := fun x y => by
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]
  rw [gc, gd, ga, e]
  have hq' := hq _ rfl
  generalize s.regs.rax.toBitVec.toNat / s.regs.rcx.toBitVec.toNat = q at hq' ⊢
  generalize s.regs.rax.toBitVec.toNat % s.regs.rcx.toBitVec.toNat = r
  simp only [hq', Bool.false_eq_true, ↓reduceIte]
  exact fun status => h _ _ status

/-- 205: the division. -/
theorem div_run {d : MachineData} (hdx : d.regs.rdx.toBitVec = 0#64) (hcx : d.regs.rcx.toBitVec ≠ 0#64)
    (h : ∀ (q r : BitVec 64) (status : StatusFlags),
      Runs rest Q { d with regs := { d.regs with rax := ⟨q⟩, rdx := ⟨r⟩ }, status } 206) : Runs rest Q d 205 :=
  step_at (d := .instr (.regular .W64 .W64 (.div (.reg (.low .rcx .W64))))) rfl
    (@div_effects (_) (.mk .W64) d _ _ _ _ hdx hcx h)

/-- A 64-bit value that Kraken has read as a number twice. -/
theorem ofNat_shift (x : BitVec 64) : BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) = x := by
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- 199 (`_start__cut`): **the choice of a cut point ends**, at `_start__fork`, with everything kept that the forks need. The
divisor, `20 * (r15 + 1)`, is not 0, and the quotient fits, because `rdx` is 0. -/
theorem cut_ends {d : MachineData} (h : Shared image himg b w d) (h15 : d.regs.r15.toNat ≤ 16)
    (found : ∀ d', Same d d' → Runs rest Q d' 234) : Runs rest Q d 199 := by
  sym =>
  kstep 5
  tactic =>
  rename_i vc _ _ _ _ _ v0 _
  refine div_run rest ?_ ?_ ?_
  · show BitVec.setWidth 64 v0 = 0#64
    simp (config := { zetaDelta := true })
  · show vc ≠ 0#64
    have hvc : vc = (d.regs.r15.toBitVec + 1#64) * 20#64 :=
      congrArg (· * 20#64) ((ofNat_shift _).trans (addr_disp d.regs.r15 1))
    have h15' : d.regs.r15.toBitVec.toNat ≤ 16 := h15
    rw [hvc]
    clear_value vc
    intro h0
    have h1 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_mul, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (20#64 : BitVec 64).toNat = 20 from rfl, show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
    omega
  · intro q r status
    sym =>
    kstep 3
    tactic =>
    have hroom := h.room
    obtain ⟨cs, hcl, hcm⟩ := h.field 1200 (k := 1200) rfl (by omega)
    refine look_loop rest (d₀ := d) h (si := ⟨d.regs.r13.toBitVec + (-32 : Int64).toBitVec⟩) ?_ found hcl rfl hcm _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (congrArg UInt64.ofBitVec (addr_disp d.regs.r13 (-32)))
      (Nat.le_refl _)
    have e := BitVec.toNat_add d.regs.r13.toBitVec (-32 : Int64).toBitVec
    have e1 : (-32 : Int64).toBitVec.toNat = 2 ^ 64 - 32 := by decide
    have e2 : d.regs.r13.toBitVec.toNat = d.regs.r13.toNat := rfl
    have := d.regs.r13.toBitVec.isLt
    show (d.regs.r13.toBitVec + (-32 : Int64).toBitVec).toNat + 32 ≤ d.regs.r13.toNat
    omega

end Doppio.Par.Fork
