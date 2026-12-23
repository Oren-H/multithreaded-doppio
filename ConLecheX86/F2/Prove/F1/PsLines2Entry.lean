import ConLecheX86.F2.Prove.F1.PsLines2Mem
import ConLecheX86.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F10.PartTwinC
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost] {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop}

/-- The ghost of the entry: nothing known of the ids, the tables empty. -/
def gFresh (vn vm vl : List (BitVec 32)) (w20 last pnam : BitVec 32) (lim : BitVec 64) : Rd where
  fn := fnW 255#8 255#8
  ie := ieW 255#8
  off := 0#32
  w20 := w20
  cnt := 0#64
  kn := (List.replicate 4096 0#64).set 0 1#64
  vn := vn
  km := (List.replicate 1024 0#64).set 0 1#64
  vm := vm
  kl := (List.replicate 1024 0#64).set 0 1#64
  vl := vl
  nimg := 0#64
  pimg := 0#64
  noff := BitVec.ofInt 32 (-6)
  last := last
  pnam := pnam
  lim := lim

omit [XHost] in
theorem gFresh_ok (p : PState) (m : IdImg) {vn vm vl : List (BitVec 32)} (l1 : vn.length = 8192) (l2 : vm.length = 2048)
    (l3 : vl.length = 2048) (w20 last pnam : BitVec 32) {lim : BitVec 64} (hl : lim = 0#64 ∨ lim = 8#64) :
    RdSt LG p m (gFresh vn vm vl w20 last pnam lim) where
  name := NameSt.reset _
  pnam := fun h => absurd rfl h
  num := Tab.fresh (by rw [slot_one12]; decide) l1
  nam := Tab.fresh (by rw [slot_one10]; decide) l2
  lst := Tab.fresh (by rw [slot_one10]; decide) l3
  lim := hl
  bare := fun _ => ⟨rfl, rfl, rfl⟩

theorem set0 (n : Nat) (a b : BitVec 64) : (List.replicate (n + 1) a).set 0 b = b :: List.replicate n a := by
  rw [List.replicate_succ, List.set_cons_zero]

theorem fresh_cells (S : BitVec 64) {z1 z2 : List (BitVec 64)} {vn vm vl : List (BitVec 32)} {w20 w v : BitVec 32} {lim : BitVec 64}
    (h1 : z1 = List.replicate 4095 0#64) (h2 : z2 = List.replicate 1023 0#64) :
    RdCells S (gFresh vn vm vl w20 w v lim) = (((S + 2097152#64) ↦₆₄ 1#64) ∗ ((S + 2162688#64) ↦₆₄ 1#64) ∗ ((S + 2359296#64) ↦₆₄ 1#64) ∗
      ((S + 2424832#64) ↦₆₄ 0#64) ∗ ((S + 2424840#64) ↦₆₄ 0#64) ∗ ((S + 2424848#64) ↦₃₂ 4294967290#32) ∗
      ((S + 2424888#64) ↦₆₄ lim) ∗ RdK S z1 z2 vn vm vl w v) := by
  have e1 : (List.replicate 4096 0#64).set 0 1#64 = 1#64 :: z1 := by rw [h1]; exact set0 4095 _ _
  have e2 : (List.replicate 1024 0#64).set 0 1#64 = 1#64 :: z2 := by rw [h2]; exact set0 1023 _ _
  unfold RdCells gFresh RdK
  dsimp only
  rw [e1, e2, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  have a1 : S + 2097152#64 + 8#64 = S + 2097160#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : S + 2162688#64 + 8#64 = S + 2162696#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : S + 2359296#64 + 8#64 = S + 2359304#64 := by rw [BitVec.add_assoc]; rfl
  rw [a1, a2, a3, show BitVec.ofInt 32 (-6) = 4294967290#32 by decide]
  ac_rfl

end ConLecheX86.F2.Prove.F1.PsLines2
