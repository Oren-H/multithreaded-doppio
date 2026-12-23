-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Some lemmas follow Batteries (https://github.com/leanprover-community/batteries, commit b4b25a3).
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Pins.IdnameLemmas
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Roots.Prove.PinsC16.IdnameLemmas
import ConLecheX86.F2.Roots.Prove.PinsC16.DumpLemmas
import ConLecheX86.F2.Roots.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Prove.PinsC16.InternC2Facts

open Kraken.X64

open ConLecheX86.Model
open_if_ns ConLecheX86.Model.Pins
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Idname
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins ConLecheX86.Prove.Pins.Idname
open_if_ns ConLecheX86.F2.Prove.Pins

/-! ## Characters of ASCII bytes -/

/-- A byte as a character. -/
def chr (b : UInt8) : Char := Char.ofNat b.toNat

theorem chr_val {b : UInt8} (h : b.toNat < 128) : (chr b).val.toNat = b.toNat := by
  unfold chr Char.ofNat
  rw [dite_eq_left_of_eq_true (eq_true (Or.inl (by omega)))]
  simp [Char.ofNatAux]

theorem chr_size {b : UInt8} (h : b.toNat < 128) : (chr b).utf8Size = 1 := by
  unfold Char.utf8Size
  have := chr_val h
  have h1 : (chr b).val ≤ 0x7f := by
    rw [UInt32.le_iff_toNat_le]; simp only [UInt32.toNat_ofNat]; omega
  simp [h1]

theorem enc_chr {b : UInt8} (h : b.toNat < 128) : String.utf8EncodeChar (chr b) = [b] := by
  rw [String.utf8EncodeChar_eq_singleton (chr_size h)]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, chr_val h]
  omega

theorem flat_enc (d : List UInt8) (h : ∀ b ∈ d, b.toNat < 128) :
    (d.map chr).flatMap String.utf8EncodeChar = d := by
  induction d with
  | nil => rfl
  | cons b d ih =>
    simp only [List.map_cons, List.flatMap_cons]
    rw [enc_chr (h b (by simp)), ih (fun c hc => h c (by simp [hc]))]
    rfl

/-- The UTF-8 bytes of the string of ASCII bytes `d` are `d` (`utf8Bytes`, `st_intern_str`'s form). -/
theorem utf8Bytes_ofList (d : List UInt8) (h : ∀ b ∈ d, b.toNat < 128) :
    utf8Bytes (String.ofList (d.map chr)) = d := by
  unfold utf8Bytes
  rw [String.toByteArray_ofList, List.utf8Encode, flat_enc d h]

/-- A string whose UTF-8 bytes are the ASCII bytes `B` is the string of their characters. -/
theorem string_of_ascii {s : String} {B : List UInt8} (h : s.toUTF8.toList = B)
    (ha : ∀ b ∈ B, b.toNat < 128) : s = String.ofList (B.map chr) := by
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [String.toByteArray_ofList, List.utf8Encode, flat_enc B ha, ← h,
    ConLecheX86.Prove.F1.PsStr.toList_eq]
  rfl

/-! ## `String.splitOn` at one character -/

section Split
open String

/-- The UTF-8 byte length of a list of characters (Batteries' `String.utf8Len`). -/
def utf8Len : List Char → Nat
  | []    => 0
  | c::cs => utf8Len cs + c.utf8Size

@[simp] theorem utf8Len_nil : utf8Len [] = 0 := rfl
@[simp] theorem utf8Len_cons (c cs) : utf8Len (c :: cs) = utf8Len cs + c.utf8Size := rfl
@[simp] theorem utf8Len_append (cs₁ cs₂) : utf8Len (cs₁ ++ cs₂) = utf8Len cs₁ + utf8Len cs₂ := by
  induction cs₁ <;> simp [*, Nat.add_right_comm]

theorem utf8Len_eq_zero {l : List Char} : utf8Len l = 0 ↔ l = [] := by
  cases l <;> simp [Nat.ne_zero_iff_zero_lt.mpr (Char.utf8Size_pos _)]

theorem utf8ByteSize_ofList (cs) : utf8ByteSize (String.ofList cs) = utf8Len cs := by
  induction cs with
  | nil => simp [utf8Len]
  | cons c cs ih =>
    rw [utf8Len, ← ih, ← List.singleton_append, String.ofList_append,
      utf8ByteSize_append, Nat.add_comm]
    congr
    rw [← size_toByteArray, String.toByteArray_ofList, List.utf8Encode_singleton,
      List.size_toByteArray, length_utf8EncodeChar]

theorem rawEndPos_ofList (cs : List Char) : rawEndPos (ofList cs) = ⟨utf8Len cs⟩ := by
  apply Pos.Raw.ext
  simp [String.rawEndPos, utf8ByteSize_ofList]

theorem utf8GetAux_of_valid (cs cs' : List Char) {i p : Nat} (hp : i + utf8Len cs = p) :
    Pos.Raw.utf8GetAux (cs ++ cs') ⟨i⟩ ⟨p⟩ = cs'.headD default := by
  match cs, cs' with
  | [], [] => rfl
  | [], c::cs' => simp [← hp, Pos.Raw.utf8GetAux]
  | c::cs, cs' =>
    simp only [List.cons_append, Pos.Raw.utf8GetAux, Char.reduceDefault]
    rw [ite_eq_right]
    case hnc =>
      simp only [← hp, utf8Len_cons, Pos.Raw.ext_iff]
      have := Char.utf8Size_pos c; omega
    refine utf8GetAux_of_valid cs cs' ?_
    simp only [utf8Len_cons] at hp
    dsimp only
    omega

theorem get_of_valid (cs cs' : List Char) :
    Pos.Raw.get (ofList (cs ++ cs')) ⟨utf8Len cs⟩ = cs'.headD default := by
  rw [Pos.Raw.get, String.toList_ofList]
  exact utf8GetAux_of_valid _ _ (Nat.zero_add _)

theorem next_of_valid (cs : List Char) (c : Char) (cs' : List Char) :
    Pos.Raw.next (ofList (cs ++ c :: cs')) ⟨utf8Len cs⟩ = ⟨utf8Len cs + c.utf8Size⟩ := by
  simp only [Pos.Raw.next, get_of_valid]; rfl

theorem atEnd_iff (s : String) (p : Pos.Raw) : p.atEnd s ↔ s.rawEndPos ≤ p :=
  decide_eq_true_iff

theorem go₂_append_left : ∀ (s t : List Char) (i e : Nat),
    e = utf8Len s + i → Pos.Raw.extract.go₂ (s ++ t) ⟨i⟩ ⟨e⟩ = s
  | [], t, i, _, rfl => by cases t <;> simp [Pos.Raw.extract.go₂]
  | c :: cs, t, i, _, rfl => by
    have hne : (⟨i⟩ : Pos.Raw) ≠ ⟨utf8Len (c :: cs) + i⟩ := by
      simp only [ne_eq, Pos.Raw.mk.injEq, utf8Len_cons]; have := Char.utf8Size_pos c; omega
    simp only [List.cons_append, Pos.Raw.extract.go₂, hne, ↓reduceIte, List.cons.injEq, true_and]
    apply go₂_append_left
    simp only [utf8Len_cons]; omega

theorem go₁_append_right : ∀ (s t : List Char) (i b : Nat) (e : Pos.Raw),
    b = utf8Len s + i → Pos.Raw.extract.go₁ (s ++ t) ⟨i⟩ ⟨b⟩ e = Pos.Raw.extract.go₂ t ⟨b⟩ e
  | [], t, i, _, e, rfl => by cases t <;> simp [Pos.Raw.extract.go₁, Pos.Raw.extract.go₂]
  | c :: cs, t, i, _, e, rfl => by
    have hne : (⟨i⟩ : Pos.Raw) ≠ ⟨utf8Len (c :: cs) + i⟩ := by
      simp only [ne_eq, Pos.Raw.mk.injEq, utf8Len_cons]; have := Char.utf8Size_pos c; omega
    simp only [Pos.Raw.extract.go₁, List.cons_append, hne, ↓reduceIte]
    apply go₁_append_right
    simp only [utf8Len_cons]; omega

theorem extract_of_valid (l m r : List Char) :
    Pos.Raw.extract (ofList (l ++ m ++ r)) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ = ofList m := by
  simp only [Pos.Raw.extract]
  split
  · next h =>
    have : utf8Len m = 0 := by simp at h; omega
    rw [utf8Len_eq_zero.1 this]
  · congr
    rw [List.append_assoc, String.toList_ofList, go₁_append_right _ _ _ _ _ (by rfl)]
    apply go₂_append_left; apply Nat.add_comm

theorem splitOnAux_one (c : Char) : ∀ (r l m : List Char) (acc : List String),
    String.splitOnAux (ofList (l ++ m ++ r)) (String.singleton c) ⟨utf8Len l⟩
      ⟨utf8Len l + utf8Len m⟩ 0 acc
      = acc.reverse ++ (List.splitOnPPrepend (· == c) r m.reverse).map ofList := by
  intro r
  induction r with
  | nil =>
    intro l m acc
    rw [String.splitOnAux]
    simp only [List.append_nil]
    have hend : Pos.Raw.atEnd (ofList (l ++ m)) ⟨utf8Len l + utf8Len m⟩ := by
      rw [atEnd_iff, rawEndPos_ofList, Pos.Raw.mk_le_mk, utf8Len_append]; exact Nat.le_refl _
    rw [ite_eq_left hend]
    simpa using extract_of_valid l m []
  | cons c' r ih =>
    intro l m acc
    rw [String.splitOnAux]
    have hne : ¬ (Pos.Raw.atEnd (ofList (l ++ m ++ c' :: r)) ⟨utf8Len l + utf8Len m⟩) := by
      rw [atEnd_iff, rawEndPos_ofList, Pos.Raw.mk_le_mk]
      simp only [utf8Len_append, utf8Len_cons]
      have := Char.utf8Size_pos c'
      omega
    rw [ite_eq_right hne]
    have hg : Pos.Raw.get (ofList (l ++ m ++ c' :: r)) ⟨utf8Len l + utf8Len m⟩ = c' := by
      have := get_of_valid (l ++ m) (c' :: r)
      simpa [List.append_assoc] using this
    have hgs : Pos.Raw.get (String.singleton c) 0 = c := by
      have := get_of_valid [] [c]
      simpa using this
    have hn : Pos.Raw.next (ofList (l ++ m ++ c' :: r)) ⟨utf8Len l + utf8Len m⟩ =
        ⟨utf8Len l + utf8Len m + c'.utf8Size⟩ := by
      have := next_of_valid (l ++ m) c' r
      simpa [List.append_assoc] using this
    rw [hg, hgs, List.splitOnPPrepend_cons_eq_ite]
    by_cases hc : c' = c
    · subst hc
      simp only [beq_self_eq_true, ite_true, hn]
      have hns : Pos.Raw.next (String.singleton c') 0 = ⟨c'.utf8Size⟩ := by
        have := next_of_valid [] c' []
        simpa using this
      have hend : Pos.Raw.atEnd (String.singleton c') ⟨c'.utf8Size⟩ := by
        rw [show String.singleton c' = ofList [c'] by simp, atEnd_iff, rawEndPos_ofList]
        simp
      rw [hns, ite_eq_left hend]
      have hu : Pos.Raw.unoffsetBy ⟨utf8Len l + utf8Len m + c'.utf8Size⟩ ⟨c'.utf8Size⟩
          = ⟨utf8Len l + utf8Len m⟩ := by
        simp [Pos.Raw.unoffsetBy]
      rw [hu, extract_of_valid l m (c' :: r)]
      have := ih (l ++ m ++ [c']) [] (ofList m :: acc)
      simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
        utf8Len_append, utf8Len_cons, utf8Len_nil, Nat.add_zero, Nat.zero_add, List.reverse_nil] at this ⊢
      rw [show utf8Len l + (utf8Len m + c'.utf8Size) = utf8Len l + utf8Len m + c'.utf8Size by omega] at this
      rw [this, List.splitOnPPrepend_nil_right]
      simp
    · have hb : (c' == c) = false := by simpa using hc
      simp only [hb, Bool.false_eq_true, ite_false]
      have hu : Pos.Raw.unoffsetBy ⟨utf8Len l + utf8Len m⟩ 0 = ⟨utf8Len l + utf8Len m⟩ := by
        simp [Pos.Raw.unoffsetBy]
      rw [hu, hn]
      have := ih l (m ++ [c']) acc
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        utf8Len_append, utf8Len_cons, utf8Len_nil, Nat.zero_add, List.reverse_append,
        List.reverse_cons, List.reverse_nil] at this ⊢
      rw [show utf8Len l + (utf8Len m + c'.utf8Size) = utf8Len l + utf8Len m + c'.utf8Size by omega] at this
      rw [this]

/-- **`splitOn` at a one-character separator** is the list split. -/
theorem splitOn_one (s : String) (c : Char) :
    s.splitOn (String.singleton c) = (s.toList.splitOn c).map ofList := by
  rw [String.splitOn, ite_eq_right (by simp)]
  have := splitOnAux_one c s.toList [] [] []
  simp only [List.nil_append, utf8Len_nil, Nat.add_zero, List.reverse_nil, ofList_toList] at this
  refine this.trans ?_
  rw [List.splitOnPPrepend_nil_right]
  rfl
end Split

/-! ## The components -/

/-- The class of a byte in `pn_idname__cls` (2: a first byte `A-Z a-z _`, 1: a rest byte `0-9 ' ! ?`, 0: other). -/
def clsOf (b : Nat) : BitVec 8 := Tabs.idnameCls.getD b 0#8

/-- An identifier byte: class 1 or 2. -/
def IdB (b : UInt8) : Prop := clsOf b.toNat ≠ 0#8

/-- A component: a nonempty run of identifier bytes. -/
def IdOK (d : List UInt8) : Prop := d ≠ [] ∧ ∀ b ∈ d, IdB b

def flatDot (ds : List (List UInt8)) : List UInt8 := ds.flatMap (· ++ [46])

/-- A component as a string. -/
def compStr (d : List UInt8) : String := String.ofList (d.map chr)

/-- The name of the components: `.str (… (.str .anonymous c₁) …) cₖ`. -/
def nameOf (ds : List (List UInt8)) : ConLeche.Name := (ds.map compStr).foldl ConLeche.Name.str .anonymous

set_option maxRecDepth 20000 in
theorem cls_ascii : ∀ n, n < 256 → clsOf n ≠ 0#8 → n < 128 ∧ n ≠ 46 := by
  unfold clsOf; decide

theorem idB_ascii {b : UInt8} (h : IdB b) : b.toNat < 128 ∧ b ≠ 46 := by
  have := cls_ascii b.toNat b.toNat_lt h
  refine ⟨this.1, fun he => this.2 ?_⟩
  rw [he]; rfl

theorem flatDot_snoc (ds : List (List UInt8)) (d : List UInt8) :
    flatDot (ds ++ [d]) = flatDot ds ++ d ++ [46] := by
  simp [flatDot, List.flatMap_append, List.append_assoc]

theorem flatDot_inter {α : Type} (f : UInt8 → α) (a : α) (ha : f 46 = a) :
    ∀ (ds : List (List UInt8)) (d : List UInt8),
      (flatDot ds ++ d).map f = [a].intercalate ((ds ++ [d]).map (List.map f))
  | [], d => by simp [flatDot]
  | x :: xs, d => by
    have ih := flatDot_inter f a ha xs d
    have hne : (xs ++ [d]).map (List.map f) ≠ [] := by simp
    rw [List.cons_append, List.map_cons, List.intercalate_cons_of_ne_nil hne, ← ih]
    simp [flatDot, ha, List.append_assoc]

theorem compStr_ne {d : List UInt8} (h : d ≠ []) : (compStr d).isEmpty = false := by
  rw [String.isEmpty_eq_false_iff]
  intro he
  have := congrArg String.toList he
  rw [compStr, String.toList_ofList] at this
  simp at this
  exact h this

theorem chr_dot : chr 46 = '.' := rfl

theorem dot_singleton : "." = String.singleton '.' := rfl

theorem chr_ne_dot {b : UInt8} (h : IdB b) : chr b ≠ '.' := by
  intro he
  obtain ⟨h1, h2⟩ := idB_ascii h
  have := congrArg (fun c => c.val.toNat) he
  simp only [chr_val h1] at this
  apply h2
  apply UInt8.toNat_inj.mp
  rw [this]; rfl

/-- **The string's name.** When the UTF-8 bytes of `s` are the components `ds`, each followed by `.`, then the
component `d`, every component a nonempty run of identifier bytes, M6's `nameOfStr s` is the fold of them. -/
theorem nameOfStr_of {s : String} {ds : List (List UInt8)} {d : List UInt8}
    (hB : s.toUTF8.toList = flatDot ds ++ d) (hds : ∀ x ∈ ds, IdOK x) (hd : IdOK d) :
    nameOfStr s = some (nameOf (ds ++ [d])) := by
  have hall : ∀ x ∈ ds ++ [d], IdOK x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hds x hx
    · rw [List.mem_singleton.mp hx]; exact hd
  have hasc : ∀ b ∈ flatDot ds ++ d, b.toNat < 128 := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · simp only [flatDot, List.mem_flatMap, List.mem_append, List.mem_singleton] at hb
      obtain ⟨x, hx, hb | hb⟩ := hb
      · exact (idB_ascii ((hds x hx).2 b hb)).1
      · rw [hb]; decide
    · exact (idB_ascii (hd.2 b hb)).1
  have hs := string_of_ascii hB hasc
  have hsplit : s.splitOn "." = (ds ++ [d]).map compStr := by
    rw [dot_singleton, splitOn_one, hs, String.toList_ofList, flatDot_inter chr '.' chr_dot,
      List.splitOn_intercalate]
    · simp [compStr]
    · intro l hl
      simp only [List.mem_map] at hl
      obtain ⟨x, hx, rfl⟩ := hl
      intro hm
      simp only [List.mem_map] at hm
      obtain ⟨b, hb, he⟩ := hm
      exact chr_ne_dot ((hall x hx).2 b hb) he
    · simp
  have hne : ((ds ++ [d]).map compStr).all (fun c => !c.isEmpty) = true := by
    rw [List.all_eq_true]
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    rw [compStr_ne (hall x hx).1]; rfl
  unfold nameOfStr
  simp only [hsplit, hne, ite_true]
  rfl

/-- **One more component** (M1's `encodeN`, prefix first): the old run, `internS` of the component, `mkNStr`. -/
theorem nameH_snoc {ds : List (List UInt8)} {d : List UInt8} {st0 st1 st2 st3 : Store} {h hx h' : Handle}
    (h1 : nameHMkF2 (nameOf ds) st0 = some (h, st1)) (h2 : st1.internSC2 (compStr d) = some (hx, st2))
    (h3 : st2.mkNStr2 h hx = some (h', st3)) : nameHMkF2 (nameOf (ds ++ [d])) st0 = some (h', st3) := by
  have e : nameOf (ds ++ [d]) = .str (nameOf ds) (compStr d) := by
    simp [nameOf, List.foldl_append]
  rw [e]
  change st0.encodeNMkF2 (.str (nameOf ds) (compStr d)) = _
  change st0.encodeNMkF2 (nameOf ds) = _ at h1
  simp only [Store.encodeNMkF2, h1, Store.encodeSMkF2, h2, bind, Option.bind, h3]

theorem nameH_nil {st st' : Store} {h : Handle} (hi : st.mkNAnon2 = some (h, st')) :
    nameHMkF2 (nameOf []) st = some (h, st') := hi

/-! ## The whole store after a T_GEN maker -/

/-- **The declaration words are kept** by an intern (at `internC2`: found, found as a chunk (`hitSt`), or added at
`placeU st.top v`) whose new name node (if any) has its declaration word, unit `h + 4`, zero. -/
theorem declWordOK_of_intern {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF2)
    (hi : st.internC2 v = some (h, st')) {img img' : StoreImg2} (hok : StoreImgOK2 st img)
    (hgr : Grow2 img img') (hfr : (∃ nv, v = .n nv) → Fresh02 img img' h 2)
    (hdl : ConLecheX86.Prove.PinsC16.DeclLive st)
    (hd : DeclWordOK2 st img.us) : DeclWordOK2 st' img'.us := by
  have hw1 := hok.wf
  have old : DeclWordOK2 st img'.us := ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_grow hd hok hgr
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact old
  · intro g hg
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hg
    exact old g (by rw [ConLecheX86.F2.Prove.PinsC16.decodeN_of_hitSt hn]; rfl)
  · intro g hg
    have hdecl : (ConLecheX86.Link.addNode2 st v).declOf g = st.declOf g := rfl
    rw [hdecl]
    by_cases hgt : g = placeU st.top v
    · subst hgt
      obtain ⟨p, hp⟩ := ConLecheX86.F2.Prove.PinsC16.Dump.decodeN_top_name hg
      have hle := top_le_place st.top v
      have htop := hok.top
      have h0 : u64At img'.us (placeU st.top v + 2 * 2) = 0 := hfr ⟨p, hp⟩ (by
        (try simp only [ConLecheX86.Model.Handle] at *); omega)
      rw [h0]
      have hz : st.declOf (placeU st.top v) = 0 := by
        rcases Nat.eq_zero_or_pos (st.declOf (placeU st.top v)) with h0 | hpos
        · exact h0
        · have := hdl _ (Nat.pos_iff_ne_zero.mp hpos)
          (try simp only [ConLecheX86.Model.Handle] at *); omega
      simp [hz]
    · exact old g (ConLecheX86.F2.Prove.PinsC16.Dump.decodeN_old hw1 hgt hg)

variable [X86WP.XHost] in
theorem made_lift {st st' : Store} {w : WholeImg2} {img' : StoreImg2} {g' : GenImg} {v : Node} {h : Handle}
    {e : ConLecheX86.Prove.PinsC16.Env} {anonH lzH : Handle} {B S : BitVec 64} {fw : List Nat}
    (hi : st.internC2 v = some (h, st')) (hv : ∀ i, v ≠ .e (.bvar i)) (hk : st.KidsOK v)
    (hfw : (∃ nv, v = .n nv) → 2 ∈ fw)
    (hok : StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (himg : StoreImgOK2 st' img') (hgen : GenOKx st' g') (hpay : PayloadOK2 st' img'.us)
    (hgr : Grow2 w.img img') (hgb : g'.base = w.g.base) (hgl : g'.lg = w.g.lg)
    (hfresh : ∀ x ∈ fw, Fresh02 w.img img' h x) (hacc : WholeAcc2 B S w) :
    StoreOK st' ⟨img', g', w.bv⟩ anonH lzH ∧ StoreEnvOK st' ⟨img', g', w.bv⟩ e ∧
      WGrow2 w ⟨img', g', w.bv⟩ ∧ WholeAcc2 B S ⟨img', g', w.bv⟩ ∧ Store.Ext st st' := by
  have _ := hk
  have hwf := hok.1.wf
  have hX := ConLecheX86.F2.Prove.PinsC16.Dump.intern_extC2 hwf hi
  have hga : GenAcc g' := by
    unfold GenAcc GenImg.n
    rw [hgb, hgl]
    exact hacc.2.1
  exact ⟨⟨⟨himg, hgen, hpay, ConLecheX86.F2.Prove.PinsC16.bvarOK_of_internC2 hwf hok.1.bv hv hi⟩, hok.2.ext hX⟩,
    ⟨litResOK_of_internC2 hi henv.1, declWordOK_of_intern hok.1.img.wf2 hi hok.1.img hgr
      (fun hn => hfresh 2 (hfw hn)) henv.2.2 henv.2.1, declLive_of_internC2 hi henv.2.2⟩,
    hgr, ⟨hacc.1.of_grow hgr, hga, hacc.2.2⟩, hX⟩

variable [X86WP.XHost] in
/-- `made_lift` for a fixed-kind maker, through
`internC2_fixed`. -/
theorem made_lift_fixed {st st' : Store} {w : WholeImg2} {img' : StoreImg2} {g' : GenImg} {v : Node} {h : Handle}
    {e : ConLecheX86.Prove.PinsC16.Env} {anonH lzH : Handle} {B S : BitVec 64} {fw : List Nat}
    (hc : v.chunk2 = false)
    (hi : st.intern2 v = some (h, st')) (hv : ∀ i, v ≠ .e (.bvar i)) (hk : st.KidsOK v)
    (hfw : (∃ nv, v = .n nv) → 2 ∈ fw)
    (hok : StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (himg : StoreImgOK2 st' img') (hgen : GenOKx st' g') (hpay : PayloadOK2 st' img'.us)
    (hgr : Grow2 w.img img') (hgb : g'.base = w.g.base) (hgl : g'.lg = w.g.lg)
    (hfresh : ∀ x ∈ fw, Fresh02 w.img img' h x) (hacc : WholeAcc2 B S w) :
    StoreOK st' ⟨img', g', w.bv⟩ anonH lzH ∧ StoreEnvOK st' ⟨img', g', w.bv⟩ e ∧
      WGrow2 w ⟨img', g', w.bv⟩ ∧ WholeAcc2 B S ⟨img', g', w.bv⟩ ∧ Store.Ext st st' :=
  made_lift ((ConLecheX86.Model.Store.internC2_fixed hc).trans hi) hv hk hfw hok henv himg hgen hpay hgr hgb hgl
    hfresh hacc

end ConLecheX86.F2.Prove.PinsC16.Idname
