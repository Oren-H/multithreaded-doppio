import X86Arm.Bytes.Place
import Doppio.Bytes.Section
import Std.Data.HashMap

/-!
# The check that a file holds a program, as a function

`check f q m` is a computation: it goes through the program `q` and the bytes of the file `f` side by side. `check_sound`:
when it answers `true`, the file holds the program (`Holds`). `m` says where the labels are; it is only a hint, and a wrong
one makes the check fail.

`arm/build.sh` runs it, as compiled code, on every binary that it makes (`x86arm --check`). So neither the printer of the
assembly text nor the assembler nor the linker has to be trusted. What such a run does not give is a theorem: Lean's
kernel has not computed `check` on the binary, the compiled program has.
-/

namespace X86Arm.Bytes

open Kraken (Directive)
open Doppio (File Segment)

/-! ## The bytes, fast -/

/-- The bytes of the file, 1024 to a row. -/
def table (f : File) : Array (Array Nat) :=
  Array.ofFn (n := (f.size + 1023) / 1024) fun q => (Doppio.Bytes.leBytes 1024 (f.chunk q)).toArray

/-- The byte at the offset `o`, from the table. -/
def look (size : Nat) (t : Array (Array Nat)) (o : Nat) : Nat :=
  if o < size then (t.getD (o / 1024) #[]).getD (o % 1024) 0 else 0

theorem look_eq (f : File) : look f.size (table f) = f.byte := by
  funext o
  unfold look File.byte
  by_cases h : o < f.size
  · rw [ite_eq_left h, ite_eq_left h]
    have h1 : o / 1024 < (f.size + 1023) / 1024 := by omega
    have h2 : (table f).getD (o / 1024) #[] = (Doppio.Bytes.leBytes 1024 (f.chunk (o / 1024))).toArray := by
      rw [Array.getD_eq_getD_getElem?, table, Array.getElem?_ofFn, dite_eq_left h1]; rfl
    rw [h2, Array.getD_eq_getD_getElem?, List.getElem?_toArray, Doppio.Bytes.leBytes_getElem? _ _ _ (by omega)]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

/-- `fetch`, with the byte at an offset and the executable segments given. -/
def fetchBy (get : Nat → Nat) (code : List Segment) (a : Nat) : Option Decoded :=
  match code.find? fun g => g.addr ≤ a && a < g.addr + g.filesz with
  | none => none
  | some g =>
    if a % 4 = 0 ∧ a + 4 ≤ g.addr + g.filesz then
      decode (((List.range 4).map fun i => get (g.offset + (a - g.addr) + i)).foldr (fun b v => b + 256 * v) 0)
    else none

theorem fetchBy_eq (f : File) {a : Nat} (ha : a < 2 ^ 64) : fetchBy f.byte f.code a = fetch f (.ofNat a) := by
  have e : (Int64.ofNat a).toBitVec.toNat = a := by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  unfold fetchBy fetch
  dsimp only
  rw [e]
  rfl

/-! ## One directive -/

section
variable (get : Nat → Nat) (code : List Segment) (lab : Places)

/-- From the offset `o` on there are the bytes `bs`. -/
def bytesOk : Nat → List (BitVec 8) → Bool
  | _, [] => true
  | o, b :: bs => get o == b.toNat && bytesOk (o + 1) bs

def dataOk (g : Segment) (a : Nat) (bs : List (BitVec 8)) : Bool :=
  decide (a + bs.length ≤ g.addr + g.filesz) && bytesOk get (g.offset + (a - g.addr)) bs

/-- The directive `d`, the `i`-th, is at the address `a` in the segment `g`. -/
def cellOk (g : Segment) (i : Nat) (d : ADir) (a : Nat) : Bool :=
  match d with
  | .label l => decide (lab l = some (a, i))
  | .instr x => decide (a + 4 ≤ g.addr + g.filesz) &&
      match resolve lab a x with
      | some y => decide (fetchBy get code a = some (.instr y))
      | none => false
  | .word n (.int64 v) => dataOk get g a (@dirImage noLabels (.word n (.int64 v)) 0) &&
      (!decide ((.word n (.int64 v) : ADir) = svc) || decide (fetchBy get code a = some .syscall))
  | .byteArray c => dataOk get g a (@dirImage noLabels (.byteArray c) 0)
  | _ => false

/-- The address after the directive `d` at `a`. -/
def after (d : ADir) (a : Nat) : Nat :=
  match d with
  | .instr _ => a + 4
  | .word n _ => a + n
  | .byteArray c => a + c.size
  | _ => a

/-- A gap: the program goes on in the next segment. -/
def isGap : ADir → Bool
  | .align n none => n != 0
  | _ => false

/-- The program from the directive `i` on lies in the segment `g` from the address `a` on, and in the segments `gs`. -/
def walk : List ADir → Nat → Nat → Segment → List Segment → Bool
  | [], _, a, _, _ => decide (a < 2 ^ 32)
  | d :: ds, i, a, g, gs =>
    if isGap d then
      match gs with
      | [] => false
      | g' :: gs' => decide (a ≤ g'.addr) && walk ds (i + 1) g'.addr g' gs'
    else cellOk get code lab g i d a && walk ds (i + 1) (after d a) g gs

end

theorem bytesOk_get {get : Nat → Nat} : ∀ {bs : List (BitVec 8)} {o : Nat}, bytesOk get o bs = true →
    ∀ j b, bs[j]? = some b → get (o + j) = b.toNat
  | [], _, _, _, _, h => by simp at h
  | c :: bs, o, h, j, b, hj => by
    unfold bytesOk at h
    rw [Bool.and_eq_true] at h
    cases j with
    | zero => cases hj; exact Nat.eq_of_beq_eq_true h.1
    | succ j =>
      have := bytesOk_get h.2 j b hj
      rwa [Nat.add_assoc, Nat.add_comm 1] at this

section
variable {f : File} {lab : Places}

theorem dataOk_data {g : Segment} {a : Nat} {bs : List (BitVec 8)} (hg : g ∈ f.loaded) (ha : g.addr ≤ a)
    (h : dataOk f.byte g a bs = true) : HasData f a bs := by
  unfold dataOk at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  exact ⟨g, ⟨hg, ha, h.1⟩, bytesOk_get h.2⟩

theorem cellOk_cell {g : Segment} {i : Nat} {d : ADir} {a : Nat} (hg : g ∈ f.loaded) (ha : g.addr ≤ a)
    (hs : g.addr + g.filesz < 2 ^ 32) (h : cellOk f.byte f.code lab g i d a = true) :
    Cell f lab i d a (after d a) := by
  unfold cellOk at h
  split at h
  · exact ⟨of_decide_eq_true h, rfl⟩
  · rename_i x
    rw [Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i y hy
      rw [decide_eq_true_iff, fetchBy_eq f (by omega)] at h2
      exact ⟨rfl, ⟨g, hg, ha, h1⟩, y, hy, h2⟩
    · cases h2
  · rename_i n v
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨rfl, dataOk_data hg ha h1, fun e => ?_⟩
    have h3 : a + n ≤ g.addr + g.filesz := by
      unfold dataOk at h1
      rw [Bool.and_eq_true, decide_eq_true_iff] at h1
      have := h1.1
      rwa [show (@dirImage noLabels (.word n (.int64 v)) 0).length = n by simp [dirImage, Int.toBytes_length]] at this
    rw [decide_eq_true e, Bool.not_true, Bool.false_or, decide_eq_true_iff, fetchBy_eq f (by omega)] at h2
    exact h2
  · exact ⟨rfl, dataOk_data hg ha h⟩
  · cases h

theorem after_le (d : ADir) (a : Nat) : a ≤ after d a := by
  unfold after; split <;> omega

theorem walk_cells (hs : ∀ g ∈ f.loaded, g.addr + g.filesz < 2 ^ 32) :
    ∀ {ds : List ADir} {i a : Nat} {g : Segment} {gs : List Segment}, g ∈ f.loaded → (∀ g ∈ gs, g ∈ f.loaded) →
    g.addr ≤ a → walk f.byte f.code lab ds i a g gs = true →
    ∃ pos : Nat → Nat, pos 0 = a ∧ pos ds.length < 2 ^ 32 ∧
      ∀ k d, ds[k]? = some d → Cell f lab (i + k) d (pos k) (pos (k + 1))
  | [], i, a, g, gs, _, _, _, h => ⟨fun _ => a, rfl, of_decide_eq_true h, fun k d hd => by simp at hd⟩
  | d :: ds, i, a, g, gs, hg, hgs, ha, h => by
    have key : ∀ b, Cell f lab i d a b →
        (∃ pos : Nat → Nat, pos 0 = b ∧ pos ds.length < 2 ^ 32 ∧
          ∀ k d, ds[k]? = some d → Cell f lab (i + 1 + k) d (pos k) (pos (k + 1))) →
        ∃ pos : Nat → Nat, pos 0 = a ∧ pos (d :: ds).length < 2 ^ 32 ∧
          ∀ k e, (d :: ds)[k]? = some e → Cell f lab (i + k) e (pos k) (pos (k + 1)) := by
      rintro b hc ⟨pos, rfl, h1, h2⟩
      refine ⟨fun k => match k with | 0 => a | k + 1 => pos k, rfl, h1, fun k e he => ?_⟩
      cases k with
      | zero => cases he; exact hc
      | succ k =>
        have := h2 k e he
        rwa [Nat.add_assoc, Nat.add_comm 1] at this
    unfold walk at h
    split at h
    · rename_i hd
      split at h
      · cases h
      · rename_i g' gs'
        rw [Bool.and_eq_true, decide_eq_true_iff] at h
        refine key g'.addr ?_ (walk_cells hs (hgs _ List.mem_cons_self) (fun g hg => hgs g (List.mem_cons_of_mem _ hg))
          (Nat.le_refl _) h.2)
        unfold isGap at hd
        split at hd
        · exact ⟨by simpa using hd, h.1⟩
        · cases hd
    · rw [Bool.and_eq_true] at h
      exact key _ (cellOk_cell hg ha (hs g hg) h.1) (walk_cells hs hg hgs (Nat.le_trans ha (after_le d a)) h.2)

end

/-! ## The whole file -/

/-- The label's place that the hint `m` gives, if that directive is the label. -/
def places (q : Array ADir) (m : Std.HashMap String (Nat × Nat)) : Places := fun l =>
  match m[l]? with
  | some b => if q[b.2]? = some (.label l) then some b else none
  | none => none

/-- **The check that the file `f` holds the program `q`.** -/
def check (f : File) (q : AProg) (m : Std.HashMap String (Nat × Nat)) : Bool :=
  let lab := places q.toArray m
  let loaded := f.loaded
  loaded.all (fun g => decide (g.filesz ≤ g.memsz) && decide (g.addr + g.filesz < 2 ^ 32)) &&
  (match lab "_arm_start" with | some b => b.1 == f.entry | none => false) &&
  match loaded with
  | [] => false
  | g :: gs => walk (look f.size (table f)) f.code lab q 0 g.addr g gs

/-- **When the check answers `true`, the file holds the program.** -/
theorem check_sound {f : File} {q : AProg} {m : Std.HashMap String (Nat × Nat)} (h : check f q m = true) :
    ∃ pos, Holds f q (places q.toArray m) pos := by
  unfold check at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, look_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 := fun g hg => List.all_eq_true.mp h1 g hg
  simp only [Bool.and_eq_true, decide_eq_true_iff] at h1
  split at h3
  · cases h3
  rename_i g gs hl
  obtain ⟨pos, _, h4, h5⟩ := walk_cells (fun g hg => (h1 g hg).2) (by rw [hl]; exact List.mem_cons_self)
    (fun g hg => by rw [hl]; exact List.mem_cons_of_mem _ hg) (Nat.le_refl _) h3
  have h5 : ∀ i d, q[i]? = some d → Cell f (places q.toArray m) i d (pos i) (pos (i + 1)) := fun i d hd => by
    have := h5 i d hd
    rwa [Nat.zero_add] at this
  refine ⟨pos, h5, h4, fun l b hb => ?_, ?_, fun g hg => (h1 g hg).1⟩
  · have hq : q[b.2]? = some (.label l) := by
      unfold places at hb
      split at hb
      · split at hb
        · rename_i c _ e
          cases hb
          rwa [List.getElem?_toArray] at e
        · cases hb
      · cases hb
    refine ⟨hq, ?_⟩
    have := (h5 _ _ hq).1
    rw [hb] at this
    exact congrArg Prod.fst (Option.some.inj this)
  · split at h2
    · rename_i b hb
      exact ⟨b.2, by rw [hb, ← Nat.eq_of_beq_eq_true h2]⟩
    · cases h2

/-- The place of the file's segments, as a computation: one after the other, below `2 ^ 32`. -/
def inOrder : List Segment → Bool
  | [] => true
  | g :: gs => decide (g.addr + g.memsz ≤ 2 ^ 32) && gs.all (fun h => decide (g.addr + g.memsz ≤ h.addr)) && inOrder gs

theorem inOrder_sound : ∀ {gs : List Segment}, inOrder gs = true →
    gs.Pairwise (fun g h => g.addr + g.memsz ≤ h.addr) ∧ ∀ g ∈ gs, g.addr + g.memsz ≤ 2 ^ 32
  | [], _ => ⟨.nil, fun _ h => by cases h⟩
  | g :: gs, h => by
    unfold inOrder at h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨i1, i2⟩ := inOrder_sound h3
    refine ⟨.cons (fun x hx => of_decide_eq_true (List.all_eq_true.mp h2 x hx)) i1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact i2 x hx

/-- Where the labels of `q` are in a file whose segments are `gs`: a hint for `check`. -/
def findPlaces (gs : List Segment) (q : AProg) : Std.HashMap String (Nat × Nat) := Id.run do
  let mut m := {}
  let mut i := 0
  let mut a := match gs with | g :: _ => g.addr | [] => 0
  let mut gs := gs.drop 1
  for d in q do
    if let .label l := d then m := m.insert l (a, i)
    if isGap d then
      a := match gs with | g :: _ => g.addr | [] => 0
      gs := gs.drop 1
    else a := after d a
    i := i + 1
  return m

end X86Arm.Bytes
