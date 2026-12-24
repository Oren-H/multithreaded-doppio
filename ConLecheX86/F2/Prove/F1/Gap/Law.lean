import ConLecheX86.F2.Prove.F1.RenumLines
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.Prove.F10.PartTwinC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche.Frontend
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg MapImg MapOK Rooms offIds IdCells IdAcc MaskScr NamAcc)
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.Link.Renum (dense_bind)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply (ImgOK)
open ConLecheX86.F2.Prove.F1.Masks (MasksOK Covers NamesOf)

namespace ConLecheX86.F2.Prove.F1.Gap

/-! ## One kind -/

/-- **One id map** (`cells`, over the capacity `cap`) with its counter `n` stands for the values `a`, in the order of their lines, under the renumbering `r`; `g`: something may
be bound above a counter. -/
structure KindOK (a : Array Handle) (r : IdRen) (cells : List (BitVec 32)) (n cap : Nat) (g : Bool) : Prop where
  len : cap ≤ cells.length
  le : n ≤ cap
  next : r.next = a.size
  /-- As many values as bound ids below the capacity. -/
  card : a.size = (List.range cap).countP fun i => (r.get i).isSome
  bound : ∀ i j, r.get i = some j → i < cap ∧ ∃ h : j < a.size, (cells.getD i 0#32).toNat = a[j]
  free : ∀ i, r.get i = none → cells.getD i 0#32 = 0#32
  live : ∀ j (h : j < a.size), a[j] ≠ 0
  below : ∀ i, i < n → (r.get i).isSome
  dense : g = false → r = .dense a.size ∧ n = a.size

variable {a : Array Handle} {r : IdRen} {cells : List (BitVec 32)} {n cap : Nat} {g : Bool} {i : Nat}

/-- **THE LOOK-UP**: a word that is not 0 is the value that the model looks up under the id's place. -/
theorem KindOK.look (h : KindOK a r cells n cap g) (hne : cells.getD i 0#32 ≠ 0#32) : lk a (r.word i) = .ok (cells.getD i 0#32).toNat := by
  cases hr : r.get i with
  | none => exact absurd (h.free i hr) hne
  | some j =>
    obtain ⟨-, hj, hc⟩ := h.bound i j hr
    unfold lk IdRen.word
    rw [hr, Option.getD_some, Array.getElem?_eq_getElem hj, hc]

/-- The looked-up value is one of the kind's. -/
theorem KindOK.look_mem (h : KindOK a r cells n cap g) (hne : cells.getD i 0#32 ≠ 0#32) : (cells.getD i 0#32).toNat ∈ a := by
  cases hr : r.get i with
  | none => exact absurd (h.free i hr) hne
  | some j => obtain ⟨-, hj, hc⟩ := h.bound i j hr; rw [hc]; exact Array.getElem_mem hj

/-- Unbound exactly where the word is 0. -/
theorem KindOK.get_none (h : KindOK a r cells n cap g) (h0 : cells.getD i 0#32 = 0#32) : r.get i = none := by
  cases hr : r.get i with
  | none => rfl
  | some j =>
    obtain ⟨-, hj, hc⟩ := h.bound i j hr
    rw [h0] at hc
    exact absurd hc.symm (h.live j hj)

/-- There are at most as many values as the capacity; fewer when an id below it is unbound. -/
theorem KindOK.size_le (h : KindOK a r cells n cap g) : a.size ≤ cap := by
  rw [h.card]; exact Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)

theorem KindOK.size_lt (h : KindOK a r cells n cap g) (hi : i < cap) (h0 : cells.getD i 0#32 = 0#32) : a.size < cap := by
  have hn := h.get_none h0
  have hc : (List.range cap).countP (fun i => (r.get i).isSome) < (List.range cap).length := by
    rcases Nat.lt_or_ge ((List.range cap).countP fun i => (r.get i).isSome) (List.range cap).length with hl | hl
    · exact hl
    · have hall := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length hl) i (List.mem_range.mpr hi)
      rw [hn] at hall; exact absurd hall (by decide)
  rw [List.length_range] at hc
  rw [h.card]; exact hc

/-- One more id bound: one more counted. -/
theorem countP_bind (r : IdRen) {i : Nat} (hn : r.get i = none) : ∀ cap, i < cap →
    (List.range cap).countP (fun k => ((r.bind i).get k).isSome) = (List.range cap).countP (fun k => (r.get k).isSome) + 1 := by
  have hk : ∀ k, k ≠ i → ((r.bind i).get k).isSome = (r.get k).isSome := fun k h => by
    show (if k = i then some r.next else r.get k).isSome = _
    rw [ite_eq_right h]
  have hi : ((r.bind i).get i).isSome = true := by
    show (if i = i then some r.next else r.get i).isSome = _
    rw [ite_eq_left rfl]; rfl
  have hlow : ∀ c, c ≤ i → (List.range c).countP (fun k => ((r.bind i).get k).isSome) = (List.range c).countP (fun k => (r.get k).isSome) := fun c hc =>
    List.countP_congr fun k hk' => by rw [hk k (Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.mem_range.mp hk') hc))]
  intro cap
  induction cap with
  | zero => intro h; exact absurd h (Nat.not_lt_zero _)
  | succ c ih =>
    intro h
    rw [List.range_succ, List.countP_append, List.countP_append]
    simp only [List.countP_singleton]
    by_cases hc : c = i
    · subst hc
      rw [hlow c (Nat.le_refl _), hi, hn]; simp
    · rw [ih (by omega), hk c hc]; omega

/-- **THE BINDING**: an unbound id below the capacity is bound to the handle `v`, not 0. The model binds it to the next place; the counter goes up when the id was the counter,
else the mark is set. -/
theorem KindOK.bind (h : KindOK a r cells n cap g) (hcap : cap ≤ 2 ^ 32) (hi : i < cap) (h0 : cells.getD i 0#32 = 0#32) {v : BitVec 32} (hv : v ≠ 0#32) :
    r.free i = true ∧ nextId a r.next = .ok () ∧
      KindOK (a.push v.toNat) (r.bind i) (cells.set i v) (if i = n then n + 1 else n) cap (g || decide (i ≠ n)) := by
  have hn := h.get_none h0
  have hlt := h.size_lt hi h0
  have hget : ∀ k, (r.bind i).get k = if k = i then some r.next else r.get k := fun _ => rfl
  refine ⟨ConLecheX86.Link.Renum.free_iff.mpr ⟨hn, ?_⟩, ?_, ?_⟩
  · rw [h.next]; unfold unbound; omega
  · unfold nextId; rw [h.next, ite_eq_left ⟨rfl, by omega⟩]
  refine ⟨by rw [List.length_set]; exact h.len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split
    · omega
    · exact h.le
  · show r.next + 1 = _
    rw [Array.size_push, h.next]
  · rw [Array.size_push, countP_bind r hn cap hi, ← h.card]
  · intro k j hk
    rw [hget] at hk
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl] at hk
      cases hk
      refine ⟨hi, by rw [Array.size_push, h.next]; exact Nat.lt_succ_self _, ?_⟩
      have hlen : k < cells.length := Nat.lt_of_lt_of_le hi h.len
      simp only [h.next, Array.getElem_push_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hlen, Option.getD_some]
    · rw [ite_eq_right hki] at hk
      obtain ⟨h1, h2, h3⟩ := h.bound k j hk
      refine ⟨h1, by rw [Array.size_push]; exact Nat.lt_succ_of_lt h2, ?_⟩
      rw [Array.getElem_push_lt h2, ← h3, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun e => hki e.symm)]
  · intro k hk
    rw [hget] at hk
    by_cases hki : k = i
    · rw [ite_eq_left hki] at hk; cases hk
    · rw [ite_eq_right hki] at hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun e => hki e.symm), ← List.getD_eq_getElem?_getD]
      exact h.free k hk
  · intro j hj
    rw [Array.size_push] at hj
    by_cases hja : j < a.size
    · rw [Array.getElem_push_lt hja]; exact h.live j hja
    · have : j = a.size := by omega
      subst this
      rw [Array.getElem_push_eq]
      exact fun e => hv (BitVec.eq_of_toNat_eq e)
  · intro k hk
    rw [hget]
    by_cases hki : k = i
    · rw [ite_eq_left hki]; rfl
    · rw [ite_eq_right hki]
      split at hk
      · exact h.below k (by omega)
      · exact h.below k hk
  · intro hg
    rw [Bool.or_eq_false_iff] at hg
    obtain ⟨hg, hin⟩ := hg
    obtain ⟨hr, hna⟩ := h.dense hg
    have hin' : i = n := by simpa using hin
    rw [ite_eq_left hin', Array.size_push, hr, hin', hna, dense_bind]
    exact ⟨rfl, rfl⟩

/-- A mark set does not make the law false. -/
theorem KindOK.mark (h : KindOK a r cells n cap g) (g' : Bool) (hg : g = true → g' = true) : KindOK a r cells n cap g' :=
  { h with dense := fun e => h.dense (by cases g with | false => rfl | true => rw [hg rfl] at e; exact e) }

/-- Zeros behind a list are no words of it. -/
theorem getD_zeros (c : List (BitVec 32)) (d i : Nat) : (c ++ List.replicate d 0#32).getD i 0#32 = c.getD i 0#32 := by
  rcases Nat.lt_or_ge i c.length with hi | hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi, List.getElem?_eq_none hi, List.getElem?_replicate]
    split <;> rfl

/-- **More words behind the map**: the same values under a greater capacity, when the words added are 0. -/
theorem KindOK.widen (h : KindOK a r cells n cap g) (k d : Nat) (hd : cap + k ≤ cells.length + d) : KindOK a r (cells ++ List.replicate d 0#32) n (cap + k) g := by
  have hc := getD_zeros cells d
  have hno : ∀ i, cap ≤ i → (r.get i).isSome = false := fun i hi => by
    cases hr : r.get i with
    | none => rfl
    | some j => exact absurd (h.bound i j hr).1 (Nat.not_lt.mpr hi)
  refine ⟨by rw [List.length_append, List.length_replicate]; exact hd, Nat.le_trans h.le (Nat.le_add_right _ _), h.next, ?_, fun i j hr => ?_, fun i hr => by rw [hc]; exact h.free i hr, h.live, h.below, h.dense⟩
  · rw [List.range_add, List.countP_append, ← h.card, List.countP_eq_zero.mpr, Nat.add_zero]
    intro i hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
    rw [hno _ (Nat.le_add_right _ _)]; exact Bool.false_ne_true
  · obtain ⟨h1, h2, h3⟩ := h.bound i j hr
    exact ⟨Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _), h2, by rw [hc]; exact h3⟩

/-! ## The three kinds -/

/-- **The law of the id maps** at a parse state `p` and a renumbering `m`: the store's image, the three maps under one mark, every value decodes, and the masks cover the level names (`MasksOK`). -/
structure GapOK (p : PState) (m : RenMap) (img : StoreImg2) (ids : IdImg) (g : Bool) : Prop where
  st : StoreImgOK2 p.st img
  nm : KindOK p.names m.names ids.nm.cells ids.nn ids.cap g
  lv : KindOK p.levels m.levels ids.lv.cells ids.nl ids.cap g
  ex : KindOK p.exprs m.exprs ids.ex.cells ids.ne ids.cap g
  room : Rooms ids
  nmDec : ConLecheX86.Link.Parse.AllDec p.st.decodeN p.names
  lvDec : ConLecheX86.Link.Parse.AllDec p.st.decodeL p.levels
  exDec : ConLecheX86.Link.Parse.AllDec p.st.decodeE p.exprs
  masks : MasksOK ids.tab p.st ids.ex.cells ids.lv.cells ids.exm ids.lvm ids.xl

/-- With the mark 0 a map is an array without gaps. -/
theorem KindOK.mapOK {M : MapImg} (h : KindOK a r M.cells n cap false) : MapOK a M n cap := by
  obtain ⟨hr, hn⟩ := h.dense rfl
  refine ⟨hn, h.len, h.le, fun k hk => ?_, fun k hk => h.free k (by rw [hr]; exact ite_eq_right (by omega))⟩
  obtain ⟨-, hj, hc⟩ := h.bound k k (by rw [hr]; exact ite_eq_left hk)
  exact hc

/-- An array without gaps, no value 0: the map under the identity. -/
theorem KindOK.of_mapOK {M : MapImg} (h : MapOK a M n cap) (hl : ∀ j (h : j < a.size), a[j] ≠ 0) (g : Bool) :
    KindOK a (.dense a.size) M.cells n cap g := by
  have hget : ∀ i, (IdRen.dense a.size).get i = if i < a.size then some i else none := fun _ => rfl
  have hn := h.size
  refine ⟨h.len, h.le, rfl, ?_, ?_, ?_, hl, ?_, fun _ => ⟨rfl, hn⟩⟩
  · have hle : a.size ≤ cap := hn ▸ h.le
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [List.range_add, List.countP_append]
    have h1 : (List.range a.size).countP (fun i => ((IdRen.dense a.size).get i).isSome) = a.size := by
      rw [List.countP_eq_length.mpr, List.length_range]
      intro i hi; rw [hget, ite_eq_left (List.mem_range.mp hi)]; rfl
    have h2 : ((List.range d).map (a.size + ·)).countP (fun i => ((IdRen.dense a.size).get i).isSome) = 0 := by
      rw [List.countP_eq_zero]
      intro i hi
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hi
      rw [hget, ite_eq_right (by omega)]; exact Bool.false_ne_true
    rw [h1, h2]; exact (Nat.add_zero _).symm
  · intro i j hij
    rw [hget] at hij
    by_cases hi : i < a.size
    · rw [ite_eq_left hi] at hij; cases hij
      exact ⟨Nat.lt_of_lt_of_le hi (hn ▸ h.le), hi, h.cell i hi⟩
    · rw [ite_eq_right hi] at hij; cases hij
  · intro i hi
    rw [hget] at hi
    refine h.zero i ?_
    rcases Nat.lt_or_ge i a.size with h1 | h1
    · rw [ite_eq_left h1] at hi; cases hi
    · omega
  · intro i hi
    rw [hget, ite_eq_left (by omega)]; rfl

/-- The renumbering of a parse state whose ids came without a gap. -/
abbrev denseOf (p : PState) : RenMap := .dense p.names.size p.levels.size p.exprs.size

/-- **With the mark 0** the maps are arrays without gaps: what the fast ways of `ps_lines` read. -/
theorem GapOK.dense {p : PState} {m : RenMap} {img : StoreImg2} {ids : IdImg} (h : GapOK p m img ids false) :
    ImgOK p img ids ∧ m = denseOf p := by
  refine ⟨⟨h.st, h.nm.mapOK, h.lv.mapOK, h.ex.mapOK, h.room, h.nmDec, h.lvDec, h.exDec, h.masks⟩, ?_⟩
  cases m
  simp only [denseOf, RenMap.dense, RenMap.mk.injEq]
  exact ⟨(h.nm.dense rfl).1, (h.lv.dense rfl).1, (h.ex.dense rfl).1⟩

/-- No value of a kind is 0. -/
structure LiveVals (p : PState) : Prop where
  nm : ∀ j (h : j < p.names.size), p.names[j] ≠ 0
  lv : ∀ j (h : j < p.levels.size), p.levels[j] ≠ 0
  ex : ∀ j (h : j < p.exprs.size), p.exprs[j] ≠ 0

/-- **And back**: what a fast way leaves is the law with the mark 0. -/
theorem GapOK.of_dense {p : PState} {img : StoreImg2} {ids : IdImg} (h : ImgOK p img ids) (hl : LiveVals p) : GapOK p (denseOf p) img ids false :=
  ⟨h.st, .of_mapOK h.nm hl.nm _, .of_mapOK h.lv hl.lv _, .of_mapOK h.ex hl.ex _, h.room, h.nmDec, h.lvDec, h.exDec, h.masks⟩

/-- The word `S_GAPS`. -/
def gapWord (g : Bool) : BitVec 32 := if g then 1#32 else 0#32

/-- The cells of the id maps, the word `S_GAPS` and the two words of a line's masks (`MaskScr`: they hold anything between two lines). -/
def GCells (S : BitVec 64) (ids : IdImg) (g : Bool) : SepProp := IdCells S ids ∗ ((S + 3696#64) ↦₃₂ gapWord g) ∗ MaskScr S

def GCellsK (S : BitVec 64) (ids : IdImg) (g : Bool) (k : BitVec 32) : SepProp :=
  IdCells S ids ∗ ((S + 3696#64) ↦₃₂ gapWord g) ∗ ((S + 4032#64) ↦₃₂ k) ∗ memRegion (S + 4040#64) 8

/-- The line binds the number that is due: its kind's counter. -/
def Due (ids : IdImg) : LineRec → Prop
  | .name i _ => i = ids.nn
  | .level i _ => i = ids.nl
  | .expr i _ => i = ids.ne
  | _ => True

/-- **What becomes of the mark** `S_GAPS`: it stays set, and a line that binds the number that is due does not set it. -/
def MarkOK (ids : IdImg) (g g' : Bool) (L : LineRec) : Prop := (g = true → g' = true) ∧ (g = false → Due ids L → g' = false)

variable [XHost]

/-- The ghost values of an applier's call. -/
structure GArgs (V : Tables2) (R : Type) where
  p : PState
  m : RenMap
  img : StoreImg2
  vi : V.Img
  ids : IdImg
  g : Bool
  i : Nat
  r : R

def applyG (V : Tables2) {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop) : Contract (GArgs V R) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗ GCells t.regs.r14.toBitVec x.ids x.g)
  args x t := GapOK x.p x.m x.img x.ids x.g ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t
  post x t _ := ∃∗ p' : PState, ∃∗ m' : RenMap, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg, ∃∗ g' : Bool,
    ⌜(∃ j r', renLine x.m (mk x.i x.r) = some (mk j r', m') ∧ entry x.p j r' = .ok p') ∧ GapOK p' m' img' ids' g' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧ IdKeep x.ids ids' ∧
        MarkOK x.ids x.g g' (mk x.i x.r)⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗ GCells t.regs.r14.toBitVec ids' g'))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ IdAcc x.ids ∧ NamAcc t.regs.r14.toBitVec

end ConLecheX86.F2.Prove.F1.Gap

/-! ## The capacity, and the law after the masks are given up -/

namespace ConLecheX86.F2.Prove.F1.Gap

/-- The capacity is a number of 32 bits. -/
theorem GapOK.cap {p : PState} {m : RenMap} {img : StoreImg2} {ids : IdImg} {g : Bool} (h : GapOK p m img ids g) : ids.cap ≤ 2 ^ 32 :=
  Nat.le_trans (Nat.le_add_right _ _) h.room.le

/-- **The law of the maps without masks**: the levels' map has its last words back, 0; the names' and the expressions' maps count to the same end. -/
theorem GapOK.off {p : PState} {m : RenMap} {img : StoreImg2} {ids : IdImg} {g : Bool} (h : GapOK p m img ids g) : GapOK p m img (offIds ids) g := by
  have hR := h.room
  have e : ∀ {A : Array Handle} {r : IdRen} {c : List (BitVec 32)} {n : Nat}, KindOK A r c n ids.cap g → c.length = ids.cap + ids.xl → KindOK A r c n (ids.cap + ids.xl) g := fun hK hl => by
    have := hK.widen ids.xl 0 (by omega); rwa [List.replicate_zero, List.append_nil] at this
  have hc : ∀ i, (ids.lv.cells ++ List.replicate ids.xl 0#32).getD i 0#32 = ids.lv.cells.getD i 0#32 := getD_zeros _ _
  refine ⟨h.st, e h.nm hR.nm, h.lv.widen ids.xl ids.xl (by rw [hR.lv]; exact Nat.le_refl _), e h.ex hR.ex, hR.off, h.nmDec, h.lvDec, h.exDec, ⟨h.masks.tab, Nat.zero_le _, rfl, h.masks.llen, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi hne => ?_⟩⟩
  show Covers _ _ (NamesOf p.st ((ids.lv.cells ++ List.replicate ids.xl 0#32).getD i 0#32).toNat)
  rw [hc]
  exact h.masks.lv i hi (by rw [← hc]; exact hne)

end ConLecheX86.F2.Prove.F1.Gap
