import X86ArmRelease.Process
import Doppio.Headline.Witness

/-!
# A state in which Linux starts the process exists

`entry_exists`: for every command line, and every place of the program below `2 ^ 32`, there is a state as `Entry` asks
for. So `ArmProcess` is not about nothing. The memory is built as in `Doppio/Headline/Witness.lean`.
-/

namespace X86Arm.Release

open Kraken (Directive Program WellFormedLayout Layout)
open ConLecheX86.Start Doppio.Witness

/-- What is at an address in a memory of blocks is in one of them. -/
theorem store_dom : ∀ {bs : List (Nat × List UInt8)}, (∀ b ∈ bs, b.1 + b.2.length ≤ 2 ^ 64) → ∀ {x : BitVec 64} {v},
    (store bs)[x]? = some v → ∃ b ∈ bs, b.1 ≤ x.toNat ∧ x.toNat < b.1 + b.2.length
  | [], _, x, v, h => by simp [store] at h
  | c :: bs, hf, x, v, h => by
    have hc := hf c List.mem_cons_self
    by_cases hx : (x - BitVec.ofNat 64 c.1).toNat < c.2.length
    · exact ⟨c, List.mem_cons_self, in_block hc hx⟩
    · rw [store, getElem?_storeBytes_out (by omega) hx] at h
      obtain ⟨b, hb, h⟩ := store_dom (fun d hd => hf d (List.mem_cons_of_mem _ hd)) h
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- Blocks in front leave what is behind them, when nothing of it is in them. -/
theorem store_append : ∀ {as bs : List (Nat × List UInt8)}, (∀ b ∈ as, b.1 + b.2.length ≤ 2 ^ 64) → ∀ {x : BitVec 64},
    (∀ b ∈ as, ¬ (b.1 ≤ x.toNat ∧ x.toNat < b.1 + b.2.length)) → (store (as ++ bs))[x]? = (store bs)[x]?
  | [], _, _, _, _ => rfl
  | c :: as, bs, hf, x, h => by
    have hc := hf c List.mem_cons_self
    rw [List.cons_append, store, getElem?_storeBytes_out (by omega) fun hx => h c List.mem_cons_self (in_block hc hx)]
    exact store_append (fun d hd => hf d (List.mem_cons_of_mem _ hd)) fun d hd => h d (List.mem_cons_of_mem _ hd)

theorem hasAt_mono {m m' : DataMem} (h : ∀ (x : BitVec 64) (v : UInt8), m[x]? = some v → m'[x]? = some v) {a : BitVec 64} {bs : List UInt8}
    (hh : HasAt m a bs) : HasAt m' a bs := fun i hi => h _ _ (hh i hi)

theorem argsAt_mono {m m' : DataMem} (h : ∀ (x : BitVec 64) (v : UInt8), m[x]? = some v → m'[x]? = some v) {sp : BitVec 64}
    {args : List (List UInt8)} (ha : ArgsAt m sp args) : ArgsAt m' sp args :=
  ⟨ha.1, hasAt_mono h ha.2.1, fun i hi => by
    obtain ⟨p, h1, ⟨h2, h3⟩, h4⟩ := ha.2.2 i hi
    exact ⟨p, hasAt_mono h h1, ⟨hasAt_mono h h2, h3⟩, h4⟩⟩

variable (q : AProg) [l : WellFormedLayout q]

/-- Where the program begins. -/
def base : Nat := q.toExecutable.startAddr.toBitVec.toNat

/-- The bytes of the directive `i`, if it is data. -/
def dirBytes (i : Nat) : List UInt8 :=
  match q[i]? with
  | some d => (@dirImage q.toExecutable.labels d (q.toExecutable.addrOf i)).map .ofBitVec
  | none => []

/-- The blocks of the program's data. -/
def dataBlocks : List (Nat × List UInt8) :=
  (List.range q.length).map fun i => (base q + q.toExecutable.sizeBefore i, dirBytes q i)

theorem dirBytes_length (i : Nat) : q.toExecutable.sizeBefore i + (dirBytes q i).length ≤ q.toExecutable.sizeBefore (i + 1) := by
  unfold dirBytes
  cases h : q[i]? with
  | none => exact Kraken.Executable.sizeBefore_mono _ (Nat.le_succ i)
  | some d =>
    have h1 := arm_dirImage_size h (L := q.toExecutable.labels) (q.toExecutable.addrOf i)
    have h2 : q.toExecutable.sizeBefore (i + 1) = q.toExecutable.sizeBefore i + l.size i := size_eq q h
    rw [h2, List.length_map]
    exact Nat.add_le_add_left h1 _

theorem before_le (i : Nat) : q.toExecutable.sizeBefore i ≤ q.toExecutable.sizeBefore q.length := by
  by_cases h : i ≤ q.length
  · exact Kraken.Executable.sizeBefore_mono _ h
  · rw [Kraken.Executable.sizeBefore, Kraken.Executable.sizeBefore, List.take_of_length_le, List.take_of_length_le]
    · exact Nat.le_refl _
    · simp [Layout.apply]
    · simp [Layout.apply]; omega

theorem addr_toNat (i : Nat) :
    (q.toExecutable.addrOf i).toBitVec = BitVec.ofNat 64 (base q + q.toExecutable.sizeBefore i) := by
  show (_ + Int64.ofNat _).toBitVec = _
  rw [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.ofNat_add, base, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem data_fits (hfit : base q + q.toExecutable.sizeBefore q.length ≤ 2 ^ 32) :
    ∀ b ∈ dataBlocks q, b.1 + b.2.length ≤ 2 ^ 32 := by
  intro b hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  have := dirBytes_length q i
  have := before_le q (i + 1)
  dsimp only
  omega

theorem data_apart : (dataBlocks q).Pairwise Apart := by
  refine List.pairwise_map.mpr ((List.pairwise_lt_range).imp fun {i j} h => .inl ?_)
  have h1 := dirBytes_length q i
  have h2 : q.toExecutable.sizeBefore (i + 1) ≤ q.toExecutable.sizeBefore j := Kraken.Executable.sizeBefore_mono _ h
  dsimp only
  omega

/-- **A state in which Linux starts the process with the command line `args` exists**, wherever below `2 ^ 32` the
program `q` lies. -/
theorem entry_exists (hfit : base q + q.toExecutable.sizeBefore q.length ≤ 2 ^ 32) (args : List (List UInt8))
    (h0 : ∀ a ∈ args, 0 ∉ a) (hn : args.length < 2 ^ 32) (hl : (args.map List.length).sum < 2 ^ 32) :
    ∃ p, X86Arm.Entry q args p := by
  have hs : sp = 0x7ff000000000 := rfl
  have e : BitVec.ofNat 64 sp - 8#64 = BitVec.ofNat 64 (sp - 8) := ofNat_sub_8 (by omega) (by omega)
  have hf := data_fits q hfit
  have hr := stack_range hn hl
  have hfa : ∀ b ∈ dataBlocks q ++ stackBlocks args, b.1 + b.2.length ≤ 2 ^ 64 := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · have := hf b hb; omega
    · have := (hr b hb).2; omega
  have hap : (dataBlocks q ++ stackBlocks args).Pairwise Apart := by
    refine List.pairwise_append.mpr ⟨data_apart q, stack_apart, fun b hb c hc => .inl ?_⟩
    have := hf b hb
    have := (hr c hc).1
    omega
  -- the stack alone, as the release has it
  have hargs : ArgsAt (store (stackBlocks args)) (BitVec.ofNat 64 sp) args := by
    have hL : (⟨0, []⟩ : Doppio.File).loaded = [] := by decide
    have := args_at (f := ⟨0, []⟩) (args := args) (by rw [hL]; exact .nil) (by rw [hL]; intro g hg; cases hg) hn hl h0
    rw [Doppio.Witness.blocks, hL] at this
    exact this
  have hmono : ∀ (x : BitVec 64) v, (store (stackBlocks args))[x]? = some v →
      (store (dataBlocks q ++ stackBlocks args))[x]? = some v := by
    intro x v hv
    obtain ⟨b, hb, h1, _⟩ := store_dom (fun b hb => hfa b (List.mem_append_right _ hb)) hv
    rw [store_append (fun b hb => hfa b (List.mem_append_left _ hb)), hv]
    intro c hc h
    have := hf c hc
    have := (hr b hb).1
    omega
  let t : AData :=
    { regs := { SP := .ofBitVec (BitVec.ofNat 64 sp) }
      status := ⟨false, false, false, false⟩
      dmem := store (dataBlocks q ++ stackBlocks args) }
  refine ⟨⟨⟨t, @Kraken.Labels.label! q.toExecutable.labels "_arm_start"⟩, none⟩, rfl, (by decide : sp % 16 = 0), argsAt_mono hmono hargs,
    fun x hx => ?_, ?_, rfl⟩
  · have hx : (x - (BitVec.ofNat 64 sp - 8#64)).toNat < 8 := hx
    rw [e] at hx
    have a := in_block (a := sp - 8) (n := 8) (by omega) hx
    refine ⟨?_, ?_⟩
    · show x ∈ store (dataBlocks q ++ stackBlocks args)
      have h := store_get hap hfa (b := (sp - 8, List.replicate 8 0))
        (List.mem_append_right _ (by simp [stackBlocks])) (i := (x - BitVec.ofNat 64 (sp - 8)).toNat)
        (by rw [List.length_replicate]; exact hx)
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h
      refine Std.ExtHashMap.mem_iff_isSome_getElem?.mpr ?_
      rw [h, List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hx)]
      rfl
    · rintro ⟨i, d, hd, _, r, hr, h⟩
      have h1 : q.toExecutable.sizeBefore (i + 1) = q.toExecutable.sizeBefore i + l.size i := size_eq q hd
      have hr : r < l.size i := hr
      have h2 := before_le q (i + 1)
      rw [addr_toNat q i, BitVec.toNat_ofNat] at h
      omega
  · intro i d hd j b hj
    show (store (dataBlocks q ++ stackBlocks args))[_]? = _
    have hi := (List.getElem?_eq_some_iff.mp hd).1
    have hb : (dirBytes q i)[j]? = some (.ofBitVec b) := by
      unfold dirBytes; rw [hd]; simp only [List.getElem?_map, hj]; rfl
    have h := store_get hap hfa (b := (base q + q.toExecutable.sizeBefore i, dirBytes q i))
      (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)) (i := j)
      (List.getElem?_eq_some_iff.mp hb).1
    rw [addr_toNat q i, ← BitVec.ofNat_add, h]
    exact hb

#print axioms entry_exists

end X86Arm.Release
