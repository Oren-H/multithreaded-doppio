import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.XGetC
import ConLecheX86.Prove.Kept.XGetL
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F8Tower1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept.XPut

/-! ## The probe's stop (pure) -/

namespace PL

open ConLecheX86.Prove.Kept.XGet

theorem stopAux_empty (t : XImg) {h f d : Nat} (hz : t.slot (t.walk (t.home h) d) = 0#64) :
    t.stopAux h (f + 1) d = t.walk (t.home h) d := by
  simp only [XImg.stopAux, hz, ↓reduceIte]

theorem stopAux_hit (t : XImg) {h f d : Nat} (hz : t.slot (t.walk (t.home h) d) ≠ 0#64)
    (hl : lo32 (t.slot (t.walk (t.home h) d)) = h) :
    t.stopAux h (f + 1) d = t.walk (t.home h) d := by
  simp only [XImg.stopAux, hz, hl, ↓reduceIte]

theorem stopAux_next (t : XImg) {h f d : Nat} (hz : t.slot (t.walk (t.home h) d) ≠ 0#64)
    (hl : lo32 (t.slot (t.walk (t.home h) d)) ≠ h) :
    t.stopAux h (f + 1) d = t.stopAux h f (d + 1) := by
  simp only [XImg.stopAux, hz, hl, ↓reduceIte]

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

end PL

variable [XHost]

end ConLecheX86.Prove.Kept.XPut
