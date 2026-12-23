import ConLecheX86.Hand.Prove.F1.PsHexSpec
import ConLecheX86.Prove.F1.ValBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStrC16 (StrArgs StrOut StrWhere StrRes psStrC clsAddr)
open ConLecheX86.Prove.F1.PsStr (clsBytes)

namespace ConLecheX86.Hand.Prove.F1.PsHex

/-! ## The result -/

/-- What a return gives: con-leche's `parseStringRest` of the line reads the string `str` and leaves the line after `n`
bytes (no LF among them), `v` is the value of `str` as pairs of lowercase hexadecimal digits, `rdx = p + n`,
`rax = |v|`, and STRBUF begins with the bytes `v`. -/
def HexRes (x : StrArgs) (rax rdx : BitVec 64) (buf' : List (BitVec 8)) : Prop :=
  ∃ (n : Nat) (str : String) (v : ByteArray),
    ConLeche.Json.parseStringRest (line x.L) = some (str, (line x.L).drop n) ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ Spec.hexValue? str = some v ∧ rdx = x.p + BitVec.ofNat 64 n ∧
    rax = BitVec.ofNat 64 v.size ∧ v.size ≤ x.cap ∧ buf'.length = x.cap ∧
    bytesU (buf'.take v.size) = v.data.toList

/-! ## The loop's state -/

/-- A string's UTF-8 bytes. -/
abbrev sbytes (s : String) : List UInt8 := s.toUTF8.data.toList

theorem sbytes_length (s : String) : (sbytes s).length = s.utf8ByteSize := by
  show s.toUTF8.size = _
  rw [String.toUTF8_eq_toByteArray]; rfl

structure Hx where
  n : Nat
  str : String
  src : BitVec 64
  m : Nat
  buf : List (BitVec 8)
  v : List UInt8

/-- The string's bytes that are still to be read lie at `src`: in the line, or in STRBUF after the bytes read. -/
def SrcAt (x : StrArgs) (h : Hx) : Prop :=
  (h.src = x.p ∧ (sbytes h.str).length ≤ x.L.length ∧
    ∀ j, j < (sbytes h.str).length → (x.L[j]?).map UInt8.ofBitVec = (sbytes h.str)[j]?) ∨
  (h.src = x.base ∧ (sbytes h.str).length ≤ x.cap ∧
    ∀ j, 2 * h.v.length ≤ j → j < (sbytes h.str).length → (h.buf[j]?).map UInt8.ofBitVec = (sbytes h.str)[j]?)

/-- The loop's invariant. -/
structure HInv (x : StrArgs) (h : Hx) : Prop where
  parse : ConLeche.Json.parseStringRest (line x.L) = some (h.str, (line x.L).drop h.n)
  len : h.n ≤ x.L.length
  nolf : 0x0A#8 ∉ x.L.take h.n
  two : (sbytes h.str).length = 2 * h.m
  room : h.m ≤ x.cap
  val : Spec.hexBytes? ((sbytes h.str).take (2 * h.v.length)) = some h.v
  vle : h.v.length ≤ h.m
  blen : h.buf.length = x.cap
  bval : bytesU (h.buf.take h.v.length) = h.v
  src : SrcAt x h
  L64 : x.L.length < 2 ^ 64
  c28 : x.cap ≤ 2 ^ 28

/-- The loop's state when the byte of the next pair is stored. -/
def Hx.next (h : Hx) (a b : Nat) : Hx :=
  { h with v := h.v ++ [UInt8.ofNat (16 * a + b)],
           buf := h.buf.take h.v.length ++ BitVec.ofNat 8 (16 * a + b) :: h.buf.drop (h.v.length + 1) }

theorem HInv.next {x : StrArgs} {h : Hx} (hi : HInv x h) (hlt : h.v.length < h.m) {a b : Nat}
    (ha : ((sbytes h.str)[2 * h.v.length]?).bind Spec.hexDigit? = some a)
    (hb : ((sbytes h.str)[2 * h.v.length + 1]?).bind Spec.hexDigit? = some b) : HInv x (h.next a b) := by
  obtain ⟨c, hc, hca⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨d, hd, hdb⟩ := Option.bind_eq_some_iff.mp hb
  have hkb : h.v.length < h.buf.length := by rw [hi.blen]; exact Nat.lt_of_lt_of_le hlt hi.room
  have hlen : (h.next a b).v.length = h.v.length + 1 := by simp [Hx.next]
  refine ⟨hi.parse, hi.len, hi.nolf, hi.two, hi.room, ?_, ?_, ?_, ?_, ?_, hi.L64, hi.c28⟩
  · rw [hlen]; exact hexBytes_step hi.val hc hd hca hdb
  · rw [hlen]; exact hlt
  · exact (store_length _ hkb).trans hi.blen
  · rw [hlen]
    show bytesU ((h.buf.take h.v.length ++ BitVec.ofNat 8 (16 * a + b) :: h.buf.drop (h.v.length + 1)).take
      (h.v.length + 1)) = h.v ++ [UInt8.ofNat (16 * a + b)]
    rw [store_take _ hkb]
    have e := hi.bval
    simp only [bytesU, List.map_append, List.map_cons, List.map_nil] at e ⊢
    rw [e]
    rfl
  · rcases hi.src with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · refine Or.inr ⟨h1, h2, fun j hj hj2 => ?_⟩
      rw [hlen] at hj
      show ((h.buf.take h.v.length ++ BitVec.ofNat 8 (16 * a + b) :: h.buf.drop (h.v.length + 1))[j]?).map _ = _
      rw [store_get _ hkb (by omega)]
      exact h3 j (by omega) hj2

theorem HInv.done {x : StrArgs} {h : Hx} (hi : HInv x h) (heq : h.v.length = h.m) :
    HexRes x (BitVec.ofNat 64 h.m) (x.p + BitVec.ofNat 64 h.n) h.buf := by
  refine ⟨h.n, h.str, ⟨h.v.toArray⟩, hi.parse, hi.len, hi.nolf, ?_, rfl, ?_, ?_, hi.blen, ?_⟩
  · have := hi.val
    rw [heq, ← hi.two, List.take_length] at this
    show (Spec.hexBytes? (sbytes h.str)).map _ = _
    rw [this]; rfl
  · show _ = BitVec.ofNat 64 h.v.toArray.size
    rw [List.size_toArray, heq]
  · show h.v.toArray.size ≤ _
    rw [List.size_toArray, heq]; exact hi.room
  · show bytesU (h.buf.take h.v.toArray.size) = _
    rw [List.size_toArray]; exact hi.bval

/-- The state after `ps_str`: its string has an even number of bytes, half of them fit into STRBUF. -/
theorem HInv.start {x : StrArgs} {rax rdx ptr : BitVec 64} {buf' : List (BitVec 8)} (hinv : LineInv x.L)
    (hbuf : x.buf.length = x.cap) (hcap : x.cap ≤ 2 ^ 28) (h : StrRes x rax rdx ptr buf')
    (heven : BitVec.setWidth 32 rax &&& 1#32 = 0#32) (hroom : (BitVec.ofNat 64 x.cap).ult (rax >>> 1) = false) :
    ∃ hx : Hx, HInv x hx ∧ hx.v = [] ∧ hx.src = ptr ∧ hx.buf = buf' ∧ rax >>> 1 = BitVec.ofNat 64 hx.m ∧
      rdx = x.p + BitVec.ofNat 64 hx.n := by
  obtain ⟨n, str, ⟨h1, h2, h3, h4, h5⟩, hw⟩ := h
  have hL := hinv.2
  have hN : str.utf8ByteSize < 2 ^ 64 := by
    rcases hw with ⟨-, -, hn, -⟩ | ⟨-, hl, hb, -⟩
    · omega
    · have := congrArg List.length hb
      rw [bytesU_length, List.length_take, toList_data, sbytes_length] at this
      omega
  have hmod : str.utf8ByteSize % 2 = 0 := by
    have := congrArg BitVec.toNat heven
    rw [h5] at this
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [show (1 % 2 ^ 32 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod] at this
    omega
  have hshr : rax >>> 1 = BitVec.ofNat 64 (str.utf8ByteSize / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [h5, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hm : str.utf8ByteSize / 2 ≤ x.cap := by
    rw [hshr] at hroom
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
    omega
  have h2N : (sbytes str).length = 2 * (str.utf8ByteSize / 2) := by rw [sbytes_length]; omega
  refine ⟨⟨n, str, ptr, str.utf8ByteSize / 2, buf', []⟩, ⟨h1, h2, h3, h2N, hm, rfl, Nat.zero_le _, ?_, rfl, ?_, hL, hcap⟩,
    rfl, rfl, rfl, hshr, h4⟩
  · rcases hw with ⟨-, he, -⟩ | ⟨-, hl, -⟩
    · show buf'.length = _; rw [he]; exact hbuf
    · exact hl
  · have key : ∀ (l : List (BitVec 8)), bytesU (l.take str.utf8ByteSize) = str.toUTF8.toList →
        ∀ j, j < (sbytes str).length → (l[j]?).map UInt8.ofBitVec = (sbytes str)[j]? := by
      intro l hl j hj
      rw [toList_data] at hl
      rw [sbytes_length] at hj
      show _ = (str.toUTF8.data.toList)[j]?
      rw [← hl]
      simp only [bytesU, List.getElem?_map, List.getElem?_take, hj, ite_true]
    rcases hw with ⟨hp, -, hn, -, hb⟩ | ⟨hp, hl, hb, -⟩
    · exact Or.inl ⟨hp, by rw [sbytes_length]; show str.utf8ByteSize ≤ _; omega, key _ hb⟩
    · refine Or.inr ⟨hp, ?_, fun j _ hj => key _ hb j hj⟩
      have := congrArg List.length hb
      rw [bytesU_length, List.length_take, toList_data, sbytes_length] at this
      rw [sbytes_length]; show str.utf8ByteSize ≤ _; omega

variable [XHost]

/-- A byte of the string that is still to be read: its load, its access and its value. -/
theorem HInv.byte {x : StrArgs} {h : Hx} (hi : HInv x h) {j : Nat} (hj : 2 * h.v.length ≤ j) (hj2 : j < 2 * h.m)
    {M F1 F2 : SepProp} (h1 : M ⊢ (x.p ↦ᵣ x.L) ∗ F1) (h2 : M ⊢ (x.base ↦ₛ h.buf) ∗ F2)
    (hrL : X86WP.RdOK x.p x.L.length) (hwB : X86WP.WrOK x.base x.cap) {addr : BitVec 64}
    (ha : addr = h.src + BitVec.ofNat 64 j) :
    ∃ b : BitVec 8, X86WP.MemRd (Satisfies M) addr .W8 b ∧ X86WP.RdOK addr 1 ∧
      (sbytes h.str)[j]? = some (UInt8.ofBitVec b) := by
  subst ha
  have hwob : ∀ b : BitVec 8, wordOfBytes .W8 [b] = b := fun b => BitVec.eq_of_toNat_eq (wob8_toNat b)
  rw [← hi.two] at hj2
  rcases hi.src with ⟨e, hl, hb⟩ | ⟨e, hl, hb⟩
  · have hjL : j < x.L.length := by omega
    refine ⟨x.L[j], ?_, ?_, ?_⟩
    · have := rd_at j .W8 h1 (by simp only [Width.bytes]; omega) (addr := h.src + BitVec.ofNat 64 j) (by rw [e])
      rwa [take1_of_lt hjL, hwob] at this
    · rw [e]; exact hrL.sub j 1 (by omega)
    · rw [← hb j hj2, List.getElem?_eq_getElem hjL]; rfl
  · have hjb : j < h.buf.length := by rw [hi.blen]; omega
    refine ⟨h.buf[j], ?_, ?_, ?_⟩
    · have := MemRd.of_bytes_at (off := j) (w := .W8) h2 (by simp only [Width.bytes]; omega)
      rwa [take1_of_lt hjb, hwob, ← e] at this
    · rw [e]; exact X86WP.RdOK.of_wr (hwB.sub j 1 (by omega))
    · rw [← hb j hj hj2, List.getElem?_eq_getElem hjb]; rfl

end ConLecheX86.Hand.Prove.F1.PsHex
