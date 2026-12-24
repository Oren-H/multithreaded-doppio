import ConLecheX86.F2.Prove.PinsC16.Blob.Cuts
import ConLecheX86.Hand.Prove.F1.PsLinesPredict

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Blob
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding DeclLive EntArgs Env EnvCells StoreEnvOK StoreOK TabDec WGeo
open_if_ns ConLecheX86.F2.Prove.Pins
open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16

/-! ## Bytes from a load -/

theorem wob_toNat {w : Width} (l : List (BitVec 8)) (hl : l.length = w.bytes) : (wordOfBytes w l).toNat = ConLecheX86.Prove.F1.Swar.hor (l.map BitVec.toNat) := by
  unfold wordOfBytes
  rw [BitVec.toNat_ofInt, ConLecheX86.Prove.F1.Swar.ofBytes_hor]
  have h := ConLecheX86.Prove.F1.Swar.hor_lt (l.map BitVec.toNat) ConLecheX86.Prove.F1.Swar.map_toNat_lt
  rw [List.length_map, hl] at h
  have e : 8 * w.bytes = w.bits := by cases w <;> rfl
  rw [e] at h
  rw [show ((ConLecheX86.Prove.F1.Swar.hor (l.map BitVec.toNat) : Nat) : Int) % ((2 ^ w.bits : Nat) : Int) = ((ConLecheX86.Prove.F1.Swar.hor (l.map BitVec.toNat) % 2 ^ w.bits : Nat) : Int) from
    (Int.natCast_emod _ _).symm, Int.toNat_natCast, Nat.mod_eq_of_lt h]

/-- A load that is equal to the word of the bytes `c`: the bytes are `c`. -/
theorem wob_take {w : Width} {L c : List (BitVec 8)} (hc : c.length = w.bytes) (hL : w.bytes ≤ L.length) (h : wordOfBytes w (L.take w.bytes) = wordOfBytes w c) : L.take w.bytes = c := by
  have h' := congrArg BitVec.toNat h
  have hl : (L.take w.bytes).length = w.bytes := by rw [List.length_take]; omega
  rw [wob_toNat _ hl, wob_toNat _ hc] at h'
  have h3 := ConLecheX86.Hand.Prove.F1.PsLinesPredict.hor_inj _ _ (by rw [List.length_map, List.length_map, hl, hc])
    (fun a ha => ConLecheX86.Prove.F1.Swar.map_toNat_lt a ha) (fun a ha => ConLecheX86.Prove.F1.Swar.map_toNat_lt a ha) h'
  exact (List.map_inj_right (fun x y hxy => BitVec.eq_of_toNat_eq hxy)).1 h3

theorem take_add_of {L a b : List (BitVec 8)} {i j : Nat} (h1 : L.take i = a) (h2 : (L.drop i).take j = b) : L.take (i + j) = a ++ b := by
  rw [List.take_add, h1, h2]

theorem beg_a {B : List (BitVec 8)} {c : Nat} (hl : c + 5 ≤ B.length) (h1 : wordOfBytes .W32 ((B.drop c).take 4) = 576791131#32)
    (h2 : wordOfBytes .W8 ((B.drop (c + 4)).take 1) = 44#8) : (B.drop c).take 5 = BlobShort.Kind.bytes .a := by
  have e1 := wob_take (w := .W32) (L := B.drop c) (c := [0x5B#8, 0x22#8, 0x61#8, 0x22#8]) rfl (by rw [List.length_drop]; show 4 ≤ _; omega) (h1.trans (by decide))
  have e2 := wob_take (w := .W8) (L := B.drop (c + 4)) (c := [0x2C#8]) rfl (by rw [List.length_drop]; show 1 ≤ _; omega) (h2.trans (by decide))
  rw [← List.drop_drop] at e2
  exact take_add_of (i := 4) (j := 1) e1 e2

/-- `["lam",`. -/
theorem beg_lam {B : List (BitVec 8)} {c : Nat} (hl : c + 7 ≤ B.length) (h1 : wordOfBytes .W32 ((B.drop c).take 4) = 1634476635#32)
    (h2 : wordOfBytes .W32 ((B.drop (c + 3)).take 4) = 740453729#32) : (B.drop c).take 7 = BlobShort.Kind.bytes .lam := by
  have e1 := wob_take (w := .W32) (L := B.drop c) (c := [0x5B#8, 0x22#8, 0x6C#8, 0x61#8]) rfl (by rw [List.length_drop]; show 4 ≤ _; omega) (h1.trans (by decide))
  have e2 := wob_take (w := .W32) (L := B.drop (c + 3)) (c := [0x61#8, 0x6D#8, 0x22#8, 0x2C#8]) rfl (by rw [List.length_drop]; show 4 ≤ _; omega) (h2.trans (by decide))
  rw [← List.drop_drop] at e2
  have e3 : (B.drop c).take 3 = [0x5B#8, 0x22#8, 0x6C#8] := by
    have := congrArg (List.take 3) e1
    rwa [List.take_take] at this
  exact take_add_of (i := 3) (j := 4) e3 e2

/-- `["fa",`. -/
theorem beg_fa {B : List (BitVec 8)} {c : Nat} (hl : c + 6 ≤ B.length) (h1 : wordOfBytes .W32 ((B.drop c).take 4) = 1634083419#32)
    (h2 : wordOfBytes .W16 ((B.drop (c + 4)).take 2) = 11298#16) : (B.drop c).take 6 = BlobShort.Kind.bytes .fa := by
  have e1 := wob_take (w := .W32) (L := B.drop c) (c := [0x5B#8, 0x22#8, 0x66#8, 0x61#8]) rfl (by rw [List.length_drop]; show 4 ≤ _; omega) (h1.trans (by decide))
  have e2 := wob_take (w := .W16) (L := B.drop (c + 4)) (c := [0x22#8, 0x2C#8]) rfl (by rw [List.length_drop]; show 2 ≤ _; omega) (h2.trans (by decide))
  rw [← List.drop_drop] at e2
  exact take_add_of (i := 4) (j := 2) e1 e2

theorem Beg.le {x : BlobArgs} {g : LG} {K : BlobShort.Kind} (h : Beg x g K) (hend : EndInv x.L x.m) (hc : g.c ≤ x.m) : g.c + K.len ≤ x.m := by
  refine le_m_of_noLF (win_lf hend) hc ?_
  rw [h]
  cases K <;> decide

/-! ## The digits -/

theorem isD_ne_lf {b : BitVec 8} (h : ConLecheX86.Prove.F1.Swar.IsD b) : b ≠ 0x0A#8 := by
  intro e; subst e; exact absurd h.1 (by decide)

theorem Dig.noLF {D : List (BitVec 8)} {k : Nat} {y : BitVec 32} (h : Dig D k y) : 0x0A#8 ∉ D.take k := by
  intro hm
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  have hik : i < k := by rw [List.length_take] at hi; omega
  rw [List.getElem_take] at he
  exact isD_ne_lf (h.dig i hik) he

/-- The program's marks are `m4`. -/
theorem marks_eq (X : BitVec 32) : (BitVec.setWidth 32 (BitVec.setWidth 64 X + 1987475062#64) ||| X) &&& 2155905152#32 = ConLecheX86.F2.Prove.PinsC16.Num4.m4 X := by
  unfold ConLecheX86.F2.Prove.PinsC16.Num4.m4
  have e : BitVec.setWidth 32 (BitVec.setWidth 64 X + 1987475062#64) = X + 1987475062#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_add]
    have h := X.isLt
    show (X.toNat % 2 ^ 64 + 1987475062) % 2 ^ 64 % 2 ^ 32 = (X.toNat + 1987475062) % 2 ^ 32
    omega
  rw [e]

theorem lead_of {D : List (BitVec 8)} (h : 4 ≤ D.length) {X : BitVec 32} (hX : X = ConLecheX86.F2.Prove.PinsC16.Num4.x4 D) (hl : (BitVec.setWidth 8 X == 0#8) = false) :
    D[0] ≠ 0x30#8 := by
  intro e
  have := (ConLecheX86.F2.Prove.PinsC16.Num4.first_zero h).2 e
  rw [hX, this] at hl
  simp at hl

/-- A 32-bit value in a 64-bit register, read again. -/
theorem sw32 (y : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 y) = y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

/-- No mark: four digits. -/
theorem num_four {D : List (BitVec 8)} (h : 4 < D.length) {X : BitVec 32} (hX : X = ConLecheX86.F2.Prove.PinsC16.Num4.x4 D)
    (hm : (BitVec.setWidth 32 (BitVec.setWidth 64 X + 1987475062#64) ||| X) &&& 2155905152#32 = 0#32) (hl : (BitVec.setWidth 8 X == 0#8) = false) : Dig D 4 X := by
  have h4 : 4 ≤ D.length := by omega
  rw [marks_eq, hX] at hm
  obtain ⟨h1, h2⟩ := ConLecheX86.F2.Prove.PinsC16.Num4.four h4 hm
  exact ⟨by decide, by decide, h, h1, lead_of h4 hX hl, by rw [hX]; exact h2⟩

/-- A mark: the word that the scan looks at is not zero. -/
theorem num_nz {D : List (BitVec 8)} (h : 4 < D.length) {X : BitVec 32} (hX : X = ConLecheX86.F2.Prove.PinsC16.Num4.x4 D)
    (hm : ((BitVec.setWidth 32 (BitVec.setWidth 64 X + 1987475062#64) ||| X) &&& 2155905152#32 == 0#32) = false) :
    X86WP.bswap32 ((BitVec.setWidth 32 (BitVec.setWidth 64 X + 1987475062#64) ||| X) &&& 2155905152#32) ≠ 0#32 := by
  rw [marks_eq, hX] at hm ⊢
  obtain ⟨-, -, -, -, h1, -⟩ := ConLecheX86.F2.Prove.PinsC16.Num4.less (D := D) (by omega) (by simpa using hm)
  exact h1

/-- A mark behind the first byte: one to three digits, the word shifted, the number of bytes to pass. -/
theorem num_less {D : List (BitVec 8)} (h : 4 < D.length) {X : BitVec 32} (hX : X = ConLecheX86.F2.Prove.PinsC16.Num4.x4 D)
    (hm : ((BitVec.setWidth 32 (BitVec.setWidth 64 X + 1987475062#64) ||| X) &&& 2155905152#32 == 0#32) = false) (hl : (BitVec.setWidth 8 X == 0#8) = false)
    (hk : (31#32 - (X86WP.bswap32 ((BitVec.setWidth 32 (BitVec.setWidth 64 X + 1987475062#64) ||| X) &&& 2155905152#32)).clz ^^^ 31#32 == 0#32) = false) :
    ∃ k y, Dig D k y ∧
      X <<< ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (-(31#32 - (X86WP.bswap32 ((BitVec.setWidth 32 (BitVec.setWidth 64 X + 1987475062#64) ||| X) &&&
        2155905152#32)).clz ^^^ 31#32)))).toNat &&& 31) = y ∧
      BitVec.setWidth 64 ((31#32 - (X86WP.bswap32 ((BitVec.setWidth 32 (BitVec.setWidth 64 X + 1987475062#64) ||| X) &&& 2155905152#32)).clz ^^^ 31#32) >>> 3) = BitVec.ofNat 64 k := by
  have h4 : 4 ≤ D.length := by omega
  have hlead := lead_of h4 hX hl
  rw [marks_eq, hX] at hm hk ⊢
  obtain ⟨k, hk4, hd, -, -, hc, hv⟩ := ConLecheX86.F2.Prove.PinsC16.Num4.less h4 (by simpa using hm)
  rw [hc] at hk ⊢
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with e | e
    · subst e; simp at hk
    · exact e
  refine ⟨k, _, ?_, rfl, ?_⟩
  · have e : ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (-(BitVec.ofNat 32 (8 * k))))).toNat &&& 31) = 32 - 8 * k := by
      obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      all_goals decide
    rw [e]
    exact ⟨hk1, by omega, by omega, hd, hlead, hv hk1⟩
  · obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals decide

/-! ## A slot -/

/-- A slot of the table read in two halves. -/
theorem slot_facts [XHost] {P F : SepProp} {W r12 X : BitVec 64} {tmp : List (BitVec 64)} {tab : Array HVal} {u : Nat} (hP : P ⊢ ((W + 32768#64) ↦₆₄* tmp) ∗ F)
    (hl : tmp.length = 131072) (hT : TmpOK tmp tab) (hu : u < tab.size) (h12 : r12 = W + 32768#64) (hX : X = BitVec.ofNat 64 u) (hw : X86WP.WrOK (W + 32768#64) (8 * 131072)) :
    X86WP.MemRd (Satisfies P) (r12 + X * 8#64 + 4#64) .W32 (BitVec.setWidth 32 (slotOf tab[u] >>> 32)) ∧
      X86WP.MemRd (Satisfies P) (r12 + X * 8#64) .W32 (BitVec.setWidth 32 (slotOf tab[u])) ∧ X86WP.RdOK (r12 + X * 8#64 + 4#64) 4 ∧ X86WP.RdOK (r12 + X * 8#64) 4 := by
  have hsz := hT.1
  have hv : tmp.getD u 0#64 = slotOf tab[u] := (hT.2 u hu).1
  have e0 : r12 + X * 8#64 = (W + 32768#64) + BitVec.ofNat 64 (8 * u) := by rw [h12, hX, ConLecheX86.WordArrays.ofNat_mul8]
  have e4 : r12 + X * 8#64 + 4#64 = (W + 32768#64) + BitVec.ofNat 64 (8 * u + 4) := by rw [e0, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have k0 : (r12 + X * 8#64 - (W + 32768#64)).toNat = 8 * u := by
    rw [e0, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  have k4 : (r12 + X * 8#64 + 4#64 - (W + 32768#64)).toNat = 8 * u + 4 := by
    rw [e4, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ConLecheX86.Prove.Store.MemRd.of_words64_in_at (w := .W32) hP k4 (by omega) (by simp only [Width.bytes]; omega) (by rw [hl]; omega)
    rwa [show (8 * u + 4) / 8 = u by omega, show 8 * ((8 * u + 4) % 8) = 32 by omega, hv] at h
  · have h := ConLecheX86.Prove.Store.MemRd.of_words64_in_low (w := .W32) hP k0 (by omega) (by rw [hl]; omega)
    rwa [show 8 * u / 8 = u by omega, hv] at h
  · rw [e4]; exact X86WP.RdOK.of_wr (hw.sub (8 * u + 4) 4 (by omega))
  · rw [e0]; exact X86WP.RdOK.of_wr (hw.sub (8 * u) 4 (by omega))

end ConLecheX86.F2.Prove.PinsC16.Blob
