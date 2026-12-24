import ConLecheX86.Prove.F1.LpsFacts
import ConLecheX86.Prove.F1.PaPush
import ConLecheX86.Prove.F1.Line
import ConLecheX86.F2.Prove.F1.OwnRec
import ConLecheX86.M5.LinkSpec

open Kraken.X64

open X86WP X86WP.Heap
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLeche.Frontend
open ConLecheX86.Prove.F1 (bytesU Bnd Look)
open ConLecheX86.Model.Renum
open ConLecheX86.F2.Prove.F1.Masks (MasksOK OwnW OwnAtW)

namespace ConLecheX86.Prove.F1.PaDecl

open ConLecheX86.Prove.F1.Apply

/-- Word `i` of a word list (0 past its end). -/
abbrev wd (lw : List (BitVec 64)) (i : Nat) : BitVec 64 := lw.getD i 0#64

/-- The common data of a record other than an inductive. -/
def recCV : DeclRec → CVRec
  | .ax cv _ => cv
  | .defn cv _ _ _ => cv
  | .thm cv _ => cv
  | .opaq cv _ _ => cv
  | .quot cv _ => cv
  | .ind _ _ _ => ⟨0, [], 0⟩

def KindOK (lw : List (BitVec 64)) (sb : List (BitVec 8)) : DeclRec → Prop
  | .ax _ u => (wd lw 0).toNat = 17 ∧ (wd lw 6 = 0#64 → u = false) ∧ sb = []
  | .defn _ v h s => (wd lw 0).toNat = 18 ∧ (wd lw 6).toNat = v ∧ (wd lw 7).toNat = hintCode (hintOf h) ∧
      (∀ n, h = .regular n → (wd lw 8).toNat = n) ∧ (wd lw 10).toNat = sb.length ∧ bytesU sb = s.toUTF8.toList
  | .thm _ v => (wd lw 0).toNat = 19 ∧ (wd lw 6).toNat = v ∧ sb = []
  | .opaq _ v u => (wd lw 0).toNat = 20 ∧ (wd lw 6).toNat = v ∧ (wd lw 7 = 0#64 → u = false) ∧ sb = []
  | .quot _ k => (wd lw 0).toNat = 21 ∧ (wd lw 7).toNat = sb.length ∧ bytesU sb = k.toUTF8.toList
  | .ind _ _ _ => False

def strPtr (lw : List (BitVec 64)) : DeclRec → BitVec 64
  | .defn .. => wd lw 9
  | .quot .. => wd lw 6
  | _ => 0#64

structure Args where
  p : PState
  m : IdImg
  d : DeclImg
  /-- The records DECL holds (a prefix the parse state does not see, such as the prelude's, included). -/
  ds : Array DeclH
  lw : List (BitVec 64)
  r : DeclRec
  lps : List (BitVec 64)
  sb : List (BitVec 8)
  ren : RenMap

def LRecOK (x : Args) : Prop :=
  x.lw.length = 12 ∧ (wd x.lw 2).toNat = (recCV x.r).name ∧ (wd x.lw 4).toNat = x.lps.length ∧
    x.lps.map BitVec.toNat = (recCV x.r).levelParams ∧ (wd x.lw 5).toNat = (recCV x.r).type ∧
    KindOK x.lw x.sb x.r

/-- The record with the places in the ids' stead, as `renLine` has it. -/
abbrev recG (x : Args) : DeclRec := declIds x.ren.names.word x.ren.exprs.word x.r

/-- **One declaration made**: the model's record over handles, of the renumbered line, and the area holding the records with it pushed;
the areas' places and capacities unchanged; what the names bits of all records claim is true. -/
def DeclStep (x : Args) (d' : DeclImg) : Prop :=
  ∃ dh, declOfH x.p (recG x) = .ok dh ∧ DeclsOK (x.ds.push dh) d' ∧
    d'.db = x.d.db ∧ d'.cap = x.d.cap ∧ d'.bb = x.d.bb ∧ d'.bcap = x.d.bcap ∧ OwnW x.p.st d'

structure MaskRd (x : Args) : Prop where
  masks : MasksOK x.m.tab x.p.st x.m.ex.cells x.m.lv.cells x.m.exm x.m.lvm x.m.xl
  dec : ConLecheX86.Link.Parse.AllDec x.p.st.decodeE x.p.exprs
  own : OwnW x.p.st x.d

/-- pa_lps's ghost value at the call. -/
def lx (x : Args) : PaLps.Args := ⟨x.m, x.d, x.lps, x.p.names⟩

def cvOf (x : Args) : CValH :=
  ⟨(x.m.nm.cells.getD (recCV x.r).name 0#32).toNat, PaLps.hsOf (lx x), (x.m.ex.cells.getD (recCV x.r).type 0#32).toNat⟩

theorem or_shl_toNat {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    ((a <<< 32) ||| b).toNat = 2 ^ 32 * a.toNat + b.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt hb]

theorem or_shl8_toNat {a b : BitVec 64} (ha : a.toNat < 2 ^ 56) (hb : b.toNat < 2 ^ 8) :
    ((a <<< 8) ||| b).toNat = 2 ^ 8 * a.toNat + b.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt hb]

/-! ## DEF's hints in `w0` and `w3` -/

theorem hintCode_lt (h : ConLeche.ReducibilityHint) : hintCode h < 3 := by cases h <;> simp [hintCode]

/-- `w3` on the regular path (`w7 = 2`): the height. -/
theorem hint_reg {w7 w8 : BitVec 64} {hs : HintsRec} (hh7 : w7.toNat = hintCode (hintOf hs)) (h2 : w7 = 2#64)
    (hh8 : ∀ n, hs = .regular n → w8.toNat = n) : w8.toNat = hintHeight (hintOf hs) := by
  cases hs with
  | regular n => exact hh8 n rfl
  | «abbrev» => rw [h2] at hh7; simp [hintOf, hintCode] at hh7
  | «opaque» => rw [h2] at hh7; simp [hintOf, hintCode] at hh7

/-- `w3` on the other path: 0. -/
theorem hint_nreg {w7 : BitVec 64} {hs : HintsRec} (hh7 : w7.toNat = hintCode (hintOf hs))
    (h2 : (w7 == 2#64) = false) : (0#64).toNat = hintHeight (hintOf hs) := by
  cases hs with
  | regular n =>
    exfalso
    have : w7 = 2#64 := BitVec.eq_of_toNat_eq (by rw [hh7]; rfl)
    simp [this] at h2
  | «abbrev» => rfl
  | «opaque» => rfl

/-- DEF's `w0`, without the names bit. -/
theorem hint_w0 {w7 : BitVec 64} {h : ConLeche.ReducibilityHint} (hh7 : w7.toNat = hintCode h) :
    FirstW ((w7 <<< 8) ||| 2#64) (2 + 256 * hintCode h) := by
  have := hintCode_lt h
  refine .plain ?_ (by omega)
  rw [or_shl8_toNat (by omega) (by decide), hh7]
  simp only [BitVec.toNat_ofNat]
  omega

theorem hint_lt {w7 : BitVec 64} {h : ConLeche.ReducibilityHint} (hh7 : w7.toNat = hintCode h) : ((w7 <<< 8) ||| 2#64).toNat < 2 ^ 62 := by
  have := hintCode_lt h
  rw [or_shl8_toNat (by omega) (by decide), hh7]
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## The names bit -/

/-- An expression's word that is not 0 decodes. -/
theorem MaskRd.dec_at {x : Args} (h : MaskRd x) (hex : Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap) {i : Nat} (hb : Bnd x.m.ex.cells x.m.cap i) :
    (x.p.st.decodeE (x.m.ex.cells.getD i 0#32).toNat).isSome := by
  obtain ⟨h1, h2⟩ := hex.at hb
  rw [← h2]
  have e : x.p.exprs.getD (x.ren.exprs.word i) 0 = x.p.exprs[x.ren.exprs.word i] := by simp [Array.getD, h1]
  rw [e]
  exact h.dec _ (Array.getElem_mem h1)

/-- The kinds of a record that has a value beside its type: the names bit is theirs. -/
def HasVal : DeclH → Prop
  | .defnDecl .. | .thmDecl .. | .opaqueDecl .. => True
  | _ => False

/-- The word of the names bit. -/
def bit62 : BitVec 64 := 4611686018427387904#64

theorem or_bit62 {w : BitVec 64} (h : w.toNat < 2 ^ 62) : (w ||| bit62).toNat = w.toNat + 2 ^ 62 := by
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [BitVec.toNat_or, show bit62.toNat = 2 ^ 62 * 1 from rfl, Nat.or_comm, ← this]
  omega

theorem ownBit_plain {w : BitVec 64} (h : w.toNat < 2 ^ 62) : ownBit w = 0 := by unfold ownBit; omega

theorem firstW_bit {w : BitVec 64} {n : Nat} (h : FirstW w n) (hw : w.toNat < 2 ^ 62) : FirstW (w ||| bit62) n := by
  unfold FirstW at h
  rw [ownBit_plain hw] at h
  exact (FirstW.own (by rw [or_bit62 hw, h]) (by omega)).1

/-- **The names bit set** in the first word of a record with a value: the same record. -/
theorem declAt_bit {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 w3 : BitVec 64} {r : DeclH} (h : DeclAt ws top w0 w1 w2 w3 r) (hv : HasVal r) (hw : w0.toNat < 2 ^ 62) :
    DeclAt ws top (w0 ||| bit62) w1 w2 w3 r := by
  cases r with
  | defnDecl cv v hh => exact ⟨firstW_bit h.1 hw, h.2⟩
  | thmDecl cv v => exact ⟨firstW_bit h.1 hw, h.2⟩
  | opaqueDecl cv v => exact ⟨firstW_bit h.1 hw, h.2⟩
  | axiomDecl => exact hv.elim
  | quotDecl => exact hv.elim
  | indDecl => exact hv.elim

/-! ## Strings by their bytes -/

theorem bytes_loop_eq (a : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop a i r = r.reverse ++ a.data.toList.drop i := by
  fun_induction ByteArray.toList.loop a i r with
  | case1 i r h ih =>
    rw [ih]
    have h' : i < a.data.toList.length := by simp only [Array.length_toList]; exact h
    rw [List.drop_eq_getElem_cons h', List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    simp only [ByteArray.get!, Array.getElem_toList]
    exact getElem!_pos a.data i h
  | case2 i r h =>
    have h' : a.data.toList.length ≤ i := by simp only [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le h', List.append_nil]

theorem bytes_toList_data (a : ByteArray) : a.toList = a.data.toList := by
  rw [ByteArray.toList, bytes_loop_eq]; rfl

theorem bytes_toList_inj {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  rw [bytes_toList_data, bytes_toList_data] at h
  exact ByteArray.ext (Array.ext' h)

theorem str_of_bytes {s t : String} (h : s.toUTF8.toList = t.toUTF8.toList) : s = t :=
  String.toByteArray_inj.mp (bytes_toList_inj h)

theorem wob16_toNat (a b : BitVec 8) : (wordOfBytes .W16 [a, b]).toNat = a.toNat + 256 * b.toNat := by
  unfold wordOfBytes Int.ofBytes
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Width.bits]
  rw [BitVec.toNat_ofInt]
  have ha := a.isLt
  have hb := b.isLt
  simp only [UInt8.toNat_ofBitVec, Int.zero_mul, Int.zero_add]
  omega

theorem wob32_toNat (a b c d : BitVec 8) :
    (wordOfBytes .W32 [a, b, c, d]).toNat = a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat := by
  unfold wordOfBytes Int.ofBytes
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Width.bits]
  rw [BitVec.toNat_ofInt]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [UInt8.toNat_ofBitVec, Int.zero_mul, Int.zero_add]
  omega

theorem u8_eq {a : BitVec 8} {e : UInt8} (h : a.toNat = e.toNat) : UInt8.ofBitVec a = e :=
  UInt8.toNat_inj.mp (by rw [UInt8.toNat_ofBitVec]; exact h)

/-- A 4-byte string, by its little-endian word. -/
theorem str4 {sb : List (BitVec 8)} {s t : String} (hb : bytesU sb = s.toUTF8.toList) (hl : sb.length = 4)
    {e f g i : UInt8} (ht : t.toUTF8.toList = [e, f, g, i])
    (h : (wordOfBytes .W32 (sb.take 4)).toNat =
      e.toNat + 256 * f.toNat + 65536 * g.toNat + 16777216 * i.toNat) : s = t := by
  match sb, hl with
  | [a, b, c, d], _ =>
    simp only [List.take_succ_cons, List.take_zero] at h
    rw [wob32_toNat] at h
    apply str_of_bytes
    rw [← hb, ht]
    have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
    have := e.toNat_lt; have := f.toNat_lt; have := g.toNat_lt; have := i.toNat_lt
    simp only [bytesU, List.map_cons, List.map_nil]
    rw [u8_eq (e := e) (by omega), u8_eq (e := f) (by omega), u8_eq (e := g) (by omega), u8_eq (e := i) (by omega)]

/-- A 3-byte string, by its little-endian half-word (as `movzwl` loads it) and its third byte. -/
theorem str3 {sb : List (BitVec 8)} {s t : String} (hb : bytesU sb = s.toUTF8.toList) (hl : sb.length = 3)
    {e f g : UInt8} (ht : t.toUTF8.toList = [e, f, g])
    (h : (BitVec.setWidth 32 (wordOfBytes .W16 (sb.take 2))).toNat = e.toNat + 256 * f.toNat)
    (h2 : (wordOfBytes .W8 ((sb.drop 2).take 1)).toNat = g.toNat) : s = t := by
  match sb, hl with
  | [a, b, c], _ =>
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at h h2
    rw [BitVec.toNat_setWidth, wob16_toNat] at h
    rw [wob8_toNat] at h2
    apply str_of_bytes
    rw [← hb, ht]
    have := a.isLt; have := b.isLt; have := e.toNat_lt; have := f.toNat_lt
    simp only [bytesU, List.map_cons, List.map_nil]
    rw [u8_eq (e := e) (by omega), u8_eq (e := f) (by omega), u8_eq h2]

theorem str_safe {sb : List (BitVec 8)} {s : String} (hb : bytesU sb = s.toUTF8.toList) (hl : sb.length = 4)
    (h : wordOfBytes .W32 (sb.take 4) = 1701208435#32) : s = "safe" :=
  str4 hb hl (by decide +kernel : "safe".toUTF8.toList = [115, 97, 102, 101]) (by rw [h]; decide)

theorem str_type {sb : List (BitVec 8)} {s : String} (hb : bytesU sb = s.toUTF8.toList) (hl : sb.length = 4)
    (h : wordOfBytes .W32 (sb.take 4) = 1701869940#32) : s = "type" :=
  str4 hb hl (by decide +kernel : "type".toUTF8.toList = [116, 121, 112, 101]) (by rw [h]; decide)

theorem str_ctor {sb : List (BitVec 8)} {s : String} (hb : bytesU sb = s.toUTF8.toList) (hl : sb.length = 4)
    (h : wordOfBytes .W32 (sb.take 4) = 1919906915#32) : s = "ctor" :=
  str4 hb hl (by decide +kernel : "ctor".toUTF8.toList = [99, 116, 111, 114]) (by rw [h]; decide)

theorem str_lift {sb : List (BitVec 8)} {s : String} (hb : bytesU sb = s.toUTF8.toList) (hl : sb.length = 4)
    (h : wordOfBytes .W32 (sb.take 4) = 1952868716#32) : s = "lift" :=
  str4 hb hl (by decide +kernel : "lift".toUTF8.toList = [108, 105, 102, 116]) (by rw [h]; decide)

theorem str_ind {sb : List (BitVec 8)} {s : String} (hb : bytesU sb = s.toUTF8.toList) (hl : sb.length = 3)
    (h : BitVec.setWidth 32 (wordOfBytes .W16 (sb.take 2)) = 28265#32)
    (h2 : wordOfBytes .W8 ((sb.drop 2).take 1) = 100#8) : s = "ind" :=
  str3 hb hl (by decide +kernel : "ind".toUTF8.toList = [105, 110, 100]) (by rw [h]; decide) (by rw [h2]; decide)

theorem pack_mod {A B : Nat} (hB : B < 2 ^ 32) : (2 ^ 32 * A + B) % 2 ^ 32 = B := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hB]

theorem pack_div {A B : Nat} (hB : B < 2 ^ 32) : (2 ^ 32 * A + B) / 2 ^ 32 = A := by
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hB, Nat.add_zero]

theorem lk_ok {a : Array Handle} {i : Nat} (h : i < a.size) : lk a i = .ok (a.getD i 0) := by
  simp [lk, h, Array.getD]

theorem cell_lt {mi : MapImg} {j : Nat} : (BitVec.setWidth 64 (mi.cells.getD j 0#32)).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_setWidth]; have := (mi.cells.getD j 0#32).isLt; omega

theorem kind_thm {lw : List (BitVec 64)} {sb : List (BitVec 8)} {r : DeclRec} (h : KindOK lw sb r)
    (h0 : lw.getD 0 0#64 = 19#64) : ∃ cv v, r = .thm cv v ∧ (lw.getD 6 0#64).toNat = v ∧ sb = [] := by
  cases r
  case thm cv v => exact ⟨cv, v, rfl, h.2.1, h.2.2⟩
  all_goals (simp only [KindOK, wd] at h <;> (have h1 := h.1; rw [h0] at h1; simp at h1))

theorem kind_ax {lw : List (BitVec 64)} {sb : List (BitVec 8)} {r : DeclRec} (h : KindOK lw sb r)
    (h0 : lw.getD 0 0#64 = 17#64) : ∃ cv u, r = .ax cv u ∧ (lw.getD 6 0#64 = 0#64 → u = false) ∧ sb = [] := by
  cases r
  case ax cv u => exact ⟨cv, u, rfl, h.2.1, h.2.2⟩
  all_goals (simp only [KindOK, wd] at h <;> (have h1 := h.1; rw [h0] at h1; simp at h1))

theorem kind_opq {lw : List (BitVec 64)} {sb : List (BitVec 8)} {r : DeclRec} (h : KindOK lw sb r)
    (h0 : lw.getD 0 0#64 = 20#64) : ∃ cv v u, r = .opaq cv v u ∧ (lw.getD 6 0#64).toNat = v ∧
      (lw.getD 7 0#64 = 0#64 → u = false) ∧ sb = [] := by
  cases r
  case opaq cv v u => exact ⟨cv, v, u, rfl, h.2.1, h.2.2.1, h.2.2.2⟩
  all_goals (simp only [KindOK, wd] at h <;> (have h1 := h.1; rw [h0] at h1; simp at h1))

theorem kind_def {lw : List (BitVec 64)} {sb : List (BitVec 8)} {r : DeclRec} (h : KindOK lw sb r)
    (h0 : lw.getD 0 0#64 = 18#64) : ∃ cv v hs sf, r = .defn cv v hs sf ∧ (lw.getD 6 0#64).toNat = v ∧
      (lw.getD 7 0#64).toNat = hintCode (hintOf hs) ∧ (∀ n, hs = .regular n → (lw.getD 8 0#64).toNat = n) ∧
      (lw.getD 10 0#64).toNat = sb.length ∧ bytesU sb = sf.toUTF8.toList := by
  cases r
  case defn cv v hs sf => exact ⟨cv, v, hs, sf, rfl, h.2⟩
  all_goals (simp only [KindOK, wd] at h <;> (have h1 := h.1; rw [h0] at h1; simp at h1))

theorem kind_quot {lw : List (BitVec 64)} {sb : List (BitVec 8)} {r : DeclRec} (h : KindOK lw sb r)
    (h0 : lw.getD 0 0#64 = 21#64) : ∃ cv k, r = .quot cv k ∧ (lw.getD 7 0#64).toNat = sb.length ∧
      bytesU sb = k.toUTF8.toList := by
  cases r
  case quot cv k => exact ⟨cv, k, rfl, h.2⟩
  all_goals (simp only [KindOK, wd] at h <;> (have h1 := h.1; rw [h0] at h1; simp at h1))

theorem decl_thm {p : PState} {cvr : CVRec} {v : Nat} {cv : CValH} (hc : cvH p cvr = .ok cv)
    (hv : v < p.exprs.size) : declOfH p (.thm cvr v) = .ok (.thmDecl cv (p.exprs.getD v 0)) := by
  simp [declOfH, hc, lk_ok hv] <;> rfl

theorem decl_ax {p : PState} {cvr : CVRec} {cv : CValH} (hc : cvH p cvr = .ok cv) :
    declOfH p (.ax cvr false) = .ok (.axiomDecl cv) := by
  simp [declOfH, hc] <;> rfl

theorem decl_opq {p : PState} {cvr : CVRec} {v : Nat} {cv : CValH} (hc : cvH p cvr = .ok cv)
    (hv : v < p.exprs.size) : declOfH p (.opaq cvr v false) = .ok (.opaqueDecl cv (p.exprs.getD v 0)) := by
  simp [declOfH, hc, lk_ok hv] <;> rfl

theorem decl_def {p : PState} {cvr : CVRec} {v : Nat} {hs : HintsRec} {cv : CValH} (hc : cvH p cvr = .ok cv)
    (hv : v < p.exprs.size) :
    declOfH p (.defn cvr v hs "safe") = .ok (.defnDecl cv (p.exprs.getD v 0) (hintOf hs)) := by
  simp [declOfH, hc, lk_ok hv] <;> rfl

theorem decl_quot {p : PState} {cvr : CVRec} {k : String} {qk : ConLeche.QuotKind} {cv : CValH} (hc : cvH p cvr = .ok cv)
    (hk : (k = "type" ∧ qk = .type) ∨ (k = "ctor" ∧ qk = .ctor) ∨ (k = "lift" ∧ qk = .lift) ∨
      (k = "ind" ∧ qk = .ind)) :
    declOfH p (.quot cvr k) = .ok (.quotDecl qk cv) := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [declOfH, hc] <;> rfl

theorem cv_at (x : Args) {w1 : BitVec 64} {ty : Nat} (hroom : x.d.top + PaLps.wN (lx x) ≤ x.d.bw.length)
    (hk : x.lps.length < 2 ^ 32) (h1 : w1.toNat % 2 ^ 32 = (x.m.nm.cells.getD (recCV x.r).name 0#32).toNat)
    (h2 : w1.toNat / 2 ^ 32 = x.d.top) (hty : ty = (x.m.ex.cells.getD (recCV x.r).type 0#32).toNat) :
    CVAt (PaLps.lpsOut (lx x)) (x.d.top + PaLps.wN (lx x)) w1 ty (cvOf x) :=
  ⟨h1, by rw [h2]; exact PaLps.lpsOut_at (lx x) hroom hk, hty⟩

/-- `cvH` of the renumbered record succeeds when the name, the type and every level-parameter id are bound. -/
theorem cv_ok (x : Args) (hnm : Look x.p.names x.ren.names.word x.m.nm.cells x.m.cap) (hex : Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap)
    (hrec : LRecOK x) (hn : Bnd x.m.nm.cells x.m.cap (x.lw.getD 2 0#64).toNat) (ht : Bnd x.m.ex.cells x.m.cap (x.lw.getD 5 0#64).toNat)
    (hids : ∀ i (hi : i < x.lps.length), Bnd x.m.nm.cells x.m.cap (x.lps[i]).toNat) :
    cvH x.p (cvIds x.ren.names.word x.ren.exprs.word (recCV x.r)) = .ok (cvOf x) := by
  obtain ⟨-, hname, -, hlpsv, htype, -⟩ := hrec
  simp only [wd] at hname htype
  have h1 := hnm.look _ hn.2
  have h2 := hex.look _ ht.2
  have h3 := hnm.mapM x.lps hids
  rw [hname] at h1
  rw [htype] at h2
  rw [hlpsv] at h3
  simp only [cvH, cvIds, h1, h2, h3, cvOf]
  rfl

/-! ## The kinds' records, renumbered -/

theorem declG_thm {x : Args} {cvr : CVRec} {v : Nat} {cv : CValH} (hr : x.r = .thm cvr v) (hc : cvH x.p (cvIds x.ren.names.word x.ren.exprs.word cvr) = .ok cv)
    (hex : Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap) (hv : Bnd x.m.ex.cells x.m.cap v) :
    declOfH x.p (recG x) = .ok (.thmDecl cv (x.m.ex.cells.getD v 0#32).toNat) := by
  have h := hex.at hv
  show declOfH x.p (declIds _ _ x.r) = _
  rw [hr, ← h.2]; exact decl_thm hc h.1

theorem declG_opq {x : Args} {cvr : CVRec} {v : Nat} {cv : CValH} (hr : x.r = .opaq cvr v false) (hc : cvH x.p (cvIds x.ren.names.word x.ren.exprs.word cvr) = .ok cv)
    (hex : Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap) (hv : Bnd x.m.ex.cells x.m.cap v) :
    declOfH x.p (recG x) = .ok (.opaqueDecl cv (x.m.ex.cells.getD v 0#32).toNat) := by
  have h := hex.at hv
  show declOfH x.p (declIds _ _ x.r) = _
  rw [hr, ← h.2]; exact decl_opq hc h.1

theorem declG_def {x : Args} {cvr : CVRec} {v : Nat} {hs : HintsRec} {cv : CValH} (hr : x.r = .defn cvr v hs "safe")
    (hc : cvH x.p (cvIds x.ren.names.word x.ren.exprs.word cvr) = .ok cv) (hex : Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap) (hv : Bnd x.m.ex.cells x.m.cap v) :
    declOfH x.p (recG x) = .ok (.defnDecl cv (x.m.ex.cells.getD v 0#32).toNat (hintOf hs)) := by
  have h := hex.at hv
  show declOfH x.p (declIds _ _ x.r) = _
  rw [hr, ← h.2]; exact decl_def hc h.1

theorem declG_ax {x : Args} {cvr : CVRec} {cv : CValH} (hr : x.r = .ax cvr false) (hc : cvH x.p (cvIds x.ren.names.word x.ren.exprs.word cvr) = .ok cv) :
    declOfH x.p (recG x) = .ok (.axiomDecl cv) := by
  show declOfH x.p (declIds _ _ x.r) = _
  rw [hr]; exact decl_ax hc

theorem declG_quot {x : Args} {cvr : CVRec} {k : String} {qk : ConLeche.QuotKind} {cv : CValH} (hr : x.r = .quot cvr k)
    (hc : cvH x.p (cvIds x.ren.names.word x.ren.exprs.word cvr) = .ok cv)
    (hk : (k = "type" ∧ qk = .type) ∨ (k = "ctor" ∧ qk = .ctor) ∨ (k = "lift" ∧ qk = .lift) ∨ (k = "ind" ∧ qk = .ind)) :
    declOfH x.p (recG x) = .ok (.quotDecl qk cv) := by
  show declOfH x.p (declIds _ _ x.r) = _
  rw [hr]; exact decl_quot hc hk

end ConLecheX86.Prove.F1.PaDecl
