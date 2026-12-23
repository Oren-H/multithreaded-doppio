import ConLecheX86.Prove.PinsC16.Dump
import ConLecheX86.Prove.Pins.Ref
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.OpSpec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.Str
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Pins.Lit
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Rules.Window

open Kraken.X64

set_option autoImplicit false
set_option relaxedAutoImplicit false

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open ConLecheX86.Prove.PinsC16.Dump

namespace ConLecheX86.Prove.PinsC16.DumpEntry
open ConLecheX86.Prove.Pins

variable [XHost]

/-! ## The header's fields -/

omit [XHost] in
/-- A field literal `,` LF `P` before the toolchain line: the closed line is no toolchain line. -/
theorem field_tc {B Q T P : List (BitVec 8)} {c a : Nat} {hdr : Lines} (hT : T = 44#8 :: 0x0A#8 :: P)
    (h : HCur B c a hdr Q) (htc : hdrTc none hdr = none) (hm : (B.drop c).take T.length = T)
    (hP : 0x0A#8 ∉ P) (hNP : NQ P) (h2 : 2 ≤ Q.length) (hne : F1.bytesU (Q.take 2) ≠ [34, 116]) :
    ∃ hdr', HCur B (c + T.length) (c + 2) hdr' P ∧ hdrTc none hdr' = none := by
  refine ⟨_, hcur_field hT h hm hP hNP, ?_⟩
  rw [hdrTc_append, htc]
  simp only [hdrTc]
  exact tc_none h.2.2.2.1 h2 (by have := h.2.2.1; omega) hne

omit [XHost] in
/-- A field literal after the toolchain line. -/
theorem field_keep {B Q T P : List (BitVec 8)} {c a : Nat} {hdr : Lines} {tc : String}
    (hT : T = 44#8 :: 0x0A#8 :: P) (h : HCur B c a hdr Q) (htc : hdrTc none hdr = some tc)
    (hm : (B.drop c).take T.length = T) (hP : 0x0A#8 ∉ P) (hNP : NQ P) :
    ∃ hdr', HCur B (c + T.length) (c + 2) hdr' P ∧ hdrTc none hdr' = some tc :=
  ⟨_, hcur_field hT h hm hP hNP, hdrTc_keep htc _⟩

omit [XHost] in
/-- The field literal that closes the toolchain line (`"toolchain":`, the string `pn_str` read, `,` LF). -/
theorem field_tcl {B Q T P : List (BitVec 8)} {a c n : Nat} {hdr : Lines} {str : String}
    (hT : T = 44#8 :: 0x0A#8 :: P) (hQ : Q = (Tabs.dumpLits.drop 65).take 12) (hc : c = a + 12)
    (h : HCur B (c + n) a hdr Q) (htc : hdrTc none hdr = none)
    (hm : (B.drop (c + n)).take T.length = T) (hP : 0x0A#8 ∉ P) (hNP : NQ P)
    (hno : 0x0A#8 ∉ (B.drop c).take n)
    (hrd : rdStr (F1.line (B.drop c)) = some (str, (F1.line (B.drop c)).drop n)) :
    ∃ hdr', HCur B (c + n + T.length) (c + n + 2) hdr' P ∧ hdrTc none hdr' = some str := by
  refine ⟨_, hcur_field hT h hm hP hNP, ?_⟩
  rw [hdrTc_append, htc]
  simp only [hdrTc]
  subst hT
  obtain ⟨h44, -⟩ := take_split (B := B) (c := c + n) (m := 2) (n := P.length) (X := [44#8, 0x0A#8]) (Y := P)
    (by rw [show 2 + P.length = (44#8 :: 0x0A#8 :: P).length by simp; omega]; exact hm) rfl rfl
  subst hQ
  exact tc_line h.2.2.2.1 hc hno h44 hrd

omit [XHost] in
theorem rws_set {rws : List (BitVec 64)} {v : BitVec 64} (hl : rws.length = 256) :
    (rws.set 0 v).length = 256 ∧ (rws.set 0 v).getD 0 0 = v := by
  refine ⟨by rw [List.length_set]; exact hl, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, hl]

/-- The frame's room, from the entry's grant of `G + 40` bytes. -/
theorem frame_room {r0 : BitVec 64} {G : Nat} (hG : G + 40 < 2 ^ 64)
    (hr : X86WP.RdOK (r0 - BitVec.ofNat 64 (G + 40)) (G + 40 + 8))
    (hw : X86WP.WrOK (r0 - BitVec.ofNat 64 (G + 40)) (G + 40 + 8)) :
    X86WP.RdOK (r0 - 40#64 - BitVec.ofNat 64 G) G ∧ X86WP.WrOK (r0 - 40#64 - BitVec.ofNat 64 G) G := by
  have e1 : r0 - 40#64 - BitVec.ofNat 64 G = r0 - BitVec.ofNat 64 (G + 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨by rw [e1]; exact hr.within (by simp only [BitVec.sub_self, BitVec.toNat_zero]; omega),
    by rw [e1]; exact hw.within (by simp only [BitVec.sub_self, BitVec.toNat_zero]; omega)⟩

/-! ## The entry: the prologue and the header up to `"orderResidual":[` -/

/-! ## The whole function -/

end ConLecheX86.Prove.PinsC16.DumpEntry
