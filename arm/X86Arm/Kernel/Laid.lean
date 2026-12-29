import X86Arm.Bytes.Check
import X86Arm.Process
import Doppio.Bytes.Labels

/-!
# The program and the bytes in parts

`translateWhole` and `Bytes.Holds` speak of the whole program. Lean's kernel cannot compute them in one go, so this file
cuts both into parts at the same places:

* `Laid f t s ds u`: the x86-64 directives `ds`, translated, are what the file `f` holds from the state `s` (the number
  of the directive, its address, the number of labels so far, the live flags) to the state `u`. Two parts that follow
  each other make one part (`Laid.append`).
* `whole`: the parts of the whole program make `translateWhole … = some q` and `Holds f q`.

The table `t` has the address, the number and the live flags of every label. It need not be right: a part with a wrong
entry cannot be proved. Nothing here is trusted.
-/

namespace X86Arm.Kernel

open X86Arm.Bytes
open Doppio (File Segment)
open Doppio.Bytes (nameKey)
open Kraken (Directive Program Label)

/-! ## The table of labels -/

/-- The live flags as a number below 16. -/
def liveOf (n : Nat) : Live := ⟨Nat.beq (n % 2) 1, Nat.beq (n / 2 % 2) 1, Nat.beq (n / 4 % 2) 1, Nat.beq (n / 8 % 2) 1⟩

/-- **A table of labels**: a search tree over the numbers of the names. An entry is one number: the address in the low
32 bits, the number of the directive in the next 32, then the live flags. -/
inductive Tree where
  | leaf
  | node (key entry : Nat) (left right : Tree)

namespace Tree

def find (k : Nat) : Tree → Option Nat
  | .leaf => none
  | .node key entry left right =>
    bif Nat.beq k key then some entry else bif Nat.ble k key then left.find k else right.find k

def size : Tree → Nat
  | .leaf => 0
  | .node _ _ l r => Nat.succ (Nat.add l.size r.size)

def entries : Tree → List (Nat × Nat)
  | .leaf => []
  | .node k e l r => (k, e) :: (l.entries ++ r.entries)

/-- The address and the number of a label. -/
def place (t : Tree) : Places := fun l => (t.find (nameKey l)).map fun e => (e % 4294967296, e / 4294967296 % 4294967296)

/-- The live flags at a label. -/
def live (t : Tree) : LabelLive := fun l => (t.find (nameKey l)).map fun e => liveOf (e / 18446744073709551616)

theorem length_entries : ∀ t : Tree, t.entries.length = t.size
  | .leaf => rfl
  | .node k e l r => by simp [entries, size, length_entries l, length_entries r]

theorem find_mem {k e : Nat} : ∀ {t : Tree}, t.find k = some e → (k, e) ∈ t.entries
  | .leaf, h => by cases h
  | .node k' e' l r, h => by
    unfold find at h
    cases h1 : Nat.beq k k'
    · rw [h1, cond_false] at h
      refine List.mem_cons_of_mem _ (List.mem_append.mpr ?_)
      cases h2 : Nat.ble k k' <;> rw [h2] at h
      · exact .inr (find_mem h)
      · exact .inl (find_mem h)
    · rw [h1, cond_true] at h
      cases h
      rw [Nat.eq_of_beq_eq_true h1]
      exact List.mem_cons_self

end Tree

/-! ## A name is its number -/

theorem key_pos (bs : List UInt8) : 0 < bs.reverse.foldl (fun n b => Nat.add (Nat.mul n 256) b.toNat) 1 := by
  cases bs with
  | nil => exact Nat.one_pos
  | cons b bs =>
    have := key_pos bs
    rw [List.reverse_cons, List.foldl_append]
    show 0 < _ * 256 + _
    omega

theorem key_inj : ∀ {as bs : List UInt8}, as.reverse.foldl (fun n b => Nat.add (Nat.mul n 256) b.toNat) 1 =
    bs.reverse.foldl (fun n b => Nat.add (Nat.mul n 256) b.toNat) 1 → as = bs
  | [], [], _ => rfl
  | [], b :: bs, h => by
    have := key_pos bs
    rw [List.reverse_cons, List.foldl_append] at h
    have h : 1 = _ * 256 + b.toNat := h
    omega
  | a :: as, [], h => by
    have := key_pos as
    rw [List.reverse_cons, List.foldl_append] at h
    have h : _ * 256 + a.toNat = 1 := h
    omega
  | a :: as, b :: bs, h => by
    rw [List.reverse_cons, List.foldl_append, List.reverse_cons, List.foldl_append] at h
    have h : _ * 256 + a.toNat = _ * 256 + b.toNat := h
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    rw [key_inj (as := as) (bs := bs) (by omega), UInt8.toNat_inj.mp (show a.toNat = b.toNat by omega)]

theorem nameKey_inj {a b : String} (h : nameKey a = nameKey b) : a = b := by
  unfold nameKey at h
  rw [← List.reverse_reverse a.toByteArray.data.toList, ← List.reverse_reverse b.toByteArray.data.toList] at h
  have h := List.reverse_inj.mp (key_inj h)
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h))

/-! ## Parts of the AArch64 program -/

/-- A place in the AArch64 program: the number of the directive, its address, the number of labels before it. -/
structure Pos where
  i : Nat
  a : Nat
  n : Nat

/-- The number of labels that a directive is. -/
def one : ADir → Nat
  | .label _ => 1
  | _ => 0

/-- **The file holds the directives `ds`** from the place `s` to the place `u`. -/
inductive Cells (f : File) (lab : Places) : Pos → AProg → Pos → Prop
  | nil {s} : Cells f lab s [] s
  | cons {i a n d b ds u} : Cell f lab i d a b → Cells f lab ⟨i + 1, b, n + one d⟩ ds u → Cells f lab ⟨i, a, n⟩ (d :: ds) u

theorem Cells.append {f lab s ds u es v} (h : Cells f lab s ds u) (h' : Cells f lab u es v) :
    Cells f lab s (ds ++ es) v := by
  induction h with
  | nil => exact h'
  | cons c _ ih => exact .cons c (ih h')

theorem Cells.length {f lab s ds u} (h : Cells f lab s ds u) : u.i = s.i + ds.length := by
  induction h with
  | nil => rfl
  | cons c _ ih => rw [ih]; simp only [List.length_cons]; omega

theorem Cells.pos {f lab s ds u} (h : Cells f lab s ds u) : ∃ pos : Nat → Nat, pos 0 = s.a ∧ pos ds.length = u.a ∧
    ∀ k d, ds[k]? = some d → Cell f lab (s.i + k) d (pos k) (pos (k + 1)) := by
  induction h with
  | @nil s => exact ⟨fun _ => s.a, rfl, rfl, fun k d hd => by simp at hd⟩
  | cons c _ ih =>
    rename_i i a n d b ds u _
    obtain ⟨pos, h0, h1, h2⟩ := ih
    dsimp only at h0 h2
    refine ⟨fun k => match k with | 0 => a | k + 1 => pos k, rfl, h1, fun k e he => ?_⟩
    cases k with
    | zero => cases he; rw [← h0] at c; exact c
    | succ k =>
      have := h2 k e he
      rwa [Nat.add_assoc, Nat.add_comm 1] at this

/-- The entries of the table that the labels of a part are at. -/
theorem Cells.hits {f} {t : Tree} {s ds u} (h : Cells f t.place s ds u) : ∃ xs : List (Nat × Nat),
    u.n = s.n + xs.length ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∈ t.entries ∧
      ∃ k l, ds[k]? = some (.label l) ∧ x.1 = nameKey l ∧ x.2 / 4294967296 % 4294967296 = s.i + k := by
  induction h with
  | nil => exact ⟨[], rfl, .nil, fun x hx => by cases hx⟩
  | cons c _ ih =>
    rename_i i a n d b ds u _
    obtain ⟨xs, h1, h2, h3⟩ := ih
    dsimp only at h1 h3 ⊢
    have hs : ∀ x ∈ xs, x ∈ t.entries ∧ ∃ k l, (d :: ds)[k]? = some (.label l) ∧ x.1 = nameKey l ∧
        x.2 / 4294967296 % 4294967296 = i + k ∧ 0 < k := fun x hx => by
      obtain ⟨h4, k, l, h5, h6, h7⟩ := h3 x hx
      exact ⟨h4, k + 1, l, h5, h6, by omega, by omega⟩
    by_cases hd : ∃ l, d = .label l
    · obtain ⟨l, rfl⟩ := hd
      have c : t.place l = some (a, i) := c.1
      unfold Tree.place at c
      obtain ⟨e, he, c⟩ := Option.map_eq_some_iff.mp c
      have c : e / 4294967296 % 4294967296 = i := congrArg Prod.snd c
      refine ⟨(nameKey l, e) :: xs, by rw [h1, List.length_cons]; show n + 1 + _ = _; omega,
        List.nodup_cons.mpr ⟨fun hx => ?_, h2⟩, fun x hx => ?_⟩
      · obtain ⟨_, k, _, _, _, h7, h8⟩ := hs _ hx
        dsimp only at h7
        omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨Tree.find_mem he, 0, l, rfl, rfl, c⟩
        · obtain ⟨h4, k, l, h5, h6, h7, _⟩ := hs x hx
          exact ⟨h4, k, l, h5, h6, h7⟩
    · have h0 : one d = 0 := by
        cases d <;> first | rfl | exact absurd ⟨_, rfl⟩ hd
      refine ⟨xs, by rw [h1, h0]; omega, h2, fun x hx => ?_⟩
      obtain ⟨h4, k, l, h5, h6, h7, _⟩ := hs x hx
      exact ⟨h4, k, l, h5, h6, h7⟩

theorem subset_back {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} (hn : xs.Nodup) (hs : xs ⊆ ys)
    (hl : ys.length ≤ xs.length) : ys ⊆ xs := by
  intro y hy
  by_cases h : y ∈ xs
  · exact h
  · have h1 := hn.length_le_of_subset (l₂ := ys.erase y) fun x hx =>
      (List.mem_erase_of_ne (by rintro rfl; exact h hx)).mpr (hs hx)
    have h2 := List.length_erase_of_mem hy
    have h3 := List.length_pos_of_mem hy
    omega

/-- **The parts of a whole program**: when it has as many labels as the table has entries, the file holds it. -/
theorem holds_of_cells {f : File} {t : Tree} {q : AProg} {a : Nat} {u : Pos} (h : Cells f t.place ⟨0, a, 0⟩ q u)
    (hn : t.size = u.n) (hl : u.a < 2 ^ 32) (he : ∃ i, t.place "_arm_start" = some (f.entry, i))
    (hm : ∀ g ∈ f.loaded, g.filesz ≤ g.memsz) : ∃ pos, Holds f q t.place pos := by
  obtain ⟨pos, _, h1, h2⟩ := h.pos
  have h2 : ∀ i d, q[i]? = some d → Cell f t.place i d (pos i) (pos (i + 1)) := fun i d hd => by
    have := h2 i d hd
    rwa [Nat.zero_add] at this
  obtain ⟨xs, h3, h4, h5⟩ := h.hits
  have hs := subset_back h4 (fun x hx => (h5 x hx).1)
    (by rw [Tree.length_entries, hn, h3]; exact Nat.le_of_eq (Nat.zero_add _))
  refine ⟨pos, h2, by rw [h1]; exact hl, fun l b hb => ?_, he, hm⟩
  have hb0 := hb
  unfold Tree.place at hb
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨_, k, l', h6, h7, h8⟩ := h5 _ (hs (Tree.find_mem he))
  obtain rfl := nameKey_inj h7
  have h8 : e / 4294967296 % 4294967296 = 0 + k := h8
  dsimp only
  rw [h8, Nat.zero_add]
  refine ⟨h6, ?_⟩
  have := (h2 _ _ h6).1
  rw [hb0] at this
  exact congrArg Prod.fst (Option.some.inj this)

/-! ## Parts of the translation -/

/-- **The blocks of the directives `ds`**, where the flags `g` are live before the first and `g'` after the last. -/
inductive Tr (L : LabelLive) : Live → XProg → List (List ADir) → Live → Prop
  | nil {g} : Tr L g [] [] g
  | cons {g g1 g' d b ds bs} : trDir L g g1 d = some b → Tr L g1 ds bs g' → Tr L g (d :: ds) (b :: bs) g'

theorem Tr.append {L g ds bs g1 es cs g'} (h : Tr L g ds bs g1) (h' : Tr L g1 es cs g') : Tr L g (ds ++ es) (bs ++ cs) g' := by
  induction h with
  | nil => exact h'
  | cons c _ ih => exact .cons c (ih h')

theorem Tr.length {L g ds bs g'} (h : Tr L g ds bs g') : bs.length = ds.length := by
  induction h with
  | nil => rfl
  | cons c _ ih => simp [ih]

theorem Tr.blocks {L g ds bs g'} (h : Tr L g ds bs g') : ∃ fs : List Live, ∀ (live : Nat → Live) (k : Nat),
    (∀ j, live (k + j) = fs.getD j .none) → g' = .none →
      trBlocks L (annotate live ds k) = some bs ∧ headLive (annotate live ds k) = g := by
  induction h with
  | nil => exact ⟨[], fun live k _ hg => ⟨rfl, hg.symm⟩⟩
  | cons c _ ih =>
    rename_i g g1 g' d b ds bs _
    obtain ⟨fs, h⟩ := ih
    refine ⟨g :: fs, fun live k hl hg => ?_⟩
    obtain ⟨h1, h2⟩ := h live (k + 1) (fun j => by
      have := hl (j + 1)
      rwa [show k + 1 + j = k + (j + 1) by omega]) hg
    have h0 : live k = g := hl 0
    refine ⟨?_, h0⟩
    show trBlocks L ((live k, d) :: annotate live ds (k + 1)) = _
    rw [trBlocks, h2, h0, c, h1]

/-- A place in both programs: in the AArch64 program, and the live flags of the x86-64 one. -/
structure St where
  pos : Pos
  live : Live

/-- **A part**: the x86-64 directives `ds`, translated, are what the file holds from `s` to `u`. -/
def Laid (f : File) (t : Tree) (s : St) (ds : XProg) (u : St) : Prop :=
  ∃ bs, Tr t.live s.live ds bs u.live ∧ Cells f t.place s.pos bs.flatten u.pos

/-- **Two parts that follow each other make one part.** -/
theorem Laid.append {f t s ds u es v} (h : Laid f t s ds u) (h' : Laid f t u es v) : Laid f t s (ds ++ es) v := by
  obtain ⟨bs, h1, h2⟩ := h
  obtain ⟨cs, h3, h4⟩ := h'
  exact ⟨bs ++ cs, h1.append h3, by rw [List.flatten_append]; exact h2.append h4⟩

theorem Laid.nil {f t s} : Laid f t s [] s := ⟨[], .nil, .nil⟩

/-! ## The whole program -/

/-- What `translate` makes of a gap. -/
def armGap : List ADir := [.align gapDir none]

theorem tr_gap (L : LabelLive) : Tr L .none gap1 [armGap] .none := .cons rfl .nil

theorem tr_holes {L : LabelLive} : ∀ {bl : List (String × List ADir)}, (∀ b ∈ bl, L b.1 = some .none) →
    Tr L .none (bl.flatMap fun b => [.label b.1, .byteArray (blank (4 * b.2.length))])
      ((bl.flatMap fun b => [.label b.1, .byteArray (blank (4 * b.2.length))]).map ([·])) .none
  | [], _ => .nil
  | b :: bl, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append]
    refine Tr.append (g1 := .none) (.cons (g1 := .none) ?_ (.cons (g1 := .none) (by simp [trDir]) .nil))
      (tr_holes fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp [trDir, h b List.mem_cons_self]

/-- A gap: the program goes on at another address. -/
theorem cells_gap {f lab} {s : Pos} {b : Nat} (h : s.a ≤ b) :
    Cells f lab s armGap ⟨s.i + 1, b, s.n⟩ :=
  .cons (b := b) ⟨by decide, h⟩ .nil

/-- **What the parts of the whole program prove**: that `translateWhole` accepts the texts, and that the file holds what it
makes of them. -/
theorem whole {f : File} {t : Tree} {start sro code ro : XProg} {a b2 b3 b4 : Nat} {u1 u2 u3 u4 u5 : Pos}
    (h1 : Laid f t ⟨⟨0, a, 0⟩, .none⟩ start ⟨u1, .none⟩)
    (h2 : Cells f t.place u1 filled.flatten u2)
    (g2 : u2.a ≤ b2) (h3 : Laid f t ⟨⟨u2.i + 1, b2, u2.n⟩, .none⟩ sro ⟨u3, .none⟩)
    (g3 : u3.a ≤ b3) (h4 : Laid f t ⟨⟨u3.i + 1, b3, u3.n⟩, .none⟩ code ⟨u4, .none⟩)
    (g4 : u4.a ≤ b4) (h5 : Laid f t ⟨⟨u4.i + 1, b4, u4.n⟩, .none⟩ ro ⟨u5, .none⟩)
    (hos : (osBlocks.all fun b => decide (t.live b.1 = some .none)) = true)
    (hs : t.live "_start" = some .none) (hs0 : start[0]? = some (.label "_start"))
    (hn : t.size = u5.n) (hl : u5.a < 2 ^ 32) (he : ∃ i, t.place "_arm_start" = some (f.entry, i))
    (hm : ∀ g ∈ f.loaded, g.filesz ≤ g.memsz) :
    ∃ live q pos, translateWhole live t.live start sro code ro = some q ∧ Holds f q t.place pos := by
  have hos : ∀ b ∈ osBlocks, t.live b.1 = some .none := fun b hb => of_decide_eq_true (List.all_eq_true.mp hos b hb)
  obtain ⟨bs1, r1, c1⟩ := h1
  obtain ⟨bs3, r3, c3⟩ := h3
  obtain ⟨bs4, r4, c4⟩ := h4
  obtain ⟨bs5, r5, c5⟩ := h5
  have hr := r1.append ((tr_holes hos).append ((tr_gap _).append (r3.append ((tr_gap _).append (r4.append
    ((tr_gap _).append r5))))))
  obtain ⟨fs, hf⟩ := hr.blocks
  obtain ⟨e1, e2⟩ := hf (fun k => fs.getD k .none) 0 (fun j => congrArg (fs.getD · .none) (Nat.zero_add j)) rfl
  have hc := c1.append (h2.append ((cells_gap g2).append (c3.append ((cells_gap g3).append (c4.append
    ((cells_gap g4).append c5))))))
  obtain ⟨pos, hh⟩ := holds_of_cells hc hn hl he hm
  refine ⟨fun k => fs.getD k .none, _, pos, ?_, hh⟩
  unfold translateWhole
  dsimp only
  have ec : ∀ c ∈ calls, t.live c.name = some .none := fun c hc =>
    hos (c.name, routine c) (List.mem_append_left _ (List.mem_map_of_mem hc))
  have e3 : trBlocks t.live (annotate (fun k => fs.getD k .none) (start ++ restText sro code ro) 0) = _ := e1
  have e4 : headLive (annotate (fun k => fs.getD k .none) (start ++ restText sro code ro) 0) = .none := e2
  rw [e3, ite_eq_left ⟨e4, ec, hs, hs0⟩]
  dsimp only
  have l1 : bs1.length = start.length := r1.length
  rw [← l1, List.drop_left, ← List.drop_drop, List.drop_left, List.take_left]
  have l2 : (armHoles.map fun x => [x]).length = armHoles.length := List.length_map _
  have e5 : ∀ rest, List.take armHoles.length ((osBlocks.flatMap fun b =>
      [(.label b.1 : ADir), .byteArray (blank (4 * b.2.length))]).map (fun x => [x]) ++ rest) = armHoles.map fun x => [x] :=
    fun rest => by rw [← l2]; exact List.take_left
  have e6 : ∀ rest, List.drop armHoles.length ((osBlocks.flatMap fun b =>
      [(.label b.1 : ADir), .byteArray (blank (4 * b.2.length))]).map (fun x => [x]) ++ rest) = rest :=
    fun rest => by rw [← l2]; exact List.drop_left
  rw [ite_eq_left (e5 _), e6]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]

end X86Arm.Kernel
