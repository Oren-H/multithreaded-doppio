import ConLecheX86.F2.Prove.F11.DpinsCuts
import ConLecheX86.F2.Prove.F11.Code.IbTargetPins
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DpinsR3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.F2.Prove.F11.Pins
open_if_ns ConLecheX86.Prove.F11.Pins
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetPins (code)

variable [XHost] (T : TierI)

namespace R3

open_if_ns ConLecheX86.Prove.F11.Pins.R3
/-- A read-only piece of the opened views, put in front of a cut's memory. -/
theorem memC_ro {a : IArgs T PinsA} {w : W} {R : SepProp} {ra : Int64} {t : MachineData} {g : G T}
    {o24 : Option (BitVec 64)} {o32 : Option (BitVec 32)} {ob : Option (List (BitVec 8))} {r : BitVec 64}
    {X : SepProp} {m : DataMem} (hX : W.cells a.a w ⊢ X ∗ anyHeap) (hm : m ⊨ MemC T a w R ra t g o24 o32 ob r) :
    m ⊨ X ∗ MemC T a w R ra t g o24 o32 ob r := by
  unfold MemC at hm ⊢
  have h1 : m ⊨ W.cells a.a w ∗ (FrameM t ra a.rt o24 o32 ob r ∗ KCells T.V a.S a.B g.x ∗
      KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.top a.rl ∗ Lists a.rt g.L g.lv g.top ∗
      memRegion a.lo (r.toNat - a.lo.toNat) ∗ R) := by
    refine Satisfies.mono ?_ hm
    simp only [sepConj_left_comm (W.cells a.a w)]
    exact entails_refl _
  have h2 := sat_ro_get (ROPlain.wcells a.a w) hX h1
  refine Satisfies.mono (sepConj_mono_right ?_) h2
  simp only [sepConj_left_comm (W.cells a.a w)]
  exact entails_refl _

theorem memC_any {a : IArgs T PinsA} {w : W} {R : SepProp} {ra : Int64} {t : MachineData} {g : G T}
    {o24 : Option (BitVec 64)} {o32 : Option (BitVec 32)} {ob : Option (List (BitVec 8))} {r : BitVec 64}
    {m : DataMem} (hm : m ⊨ MemC T a w R ra t g o24 o32 ob r) : m ⊨ anyHeap ∗ R := by
  unfold MemC at hm
  have := Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm
  exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb this)))))

/-- A cut's memory without the live list. -/
def MemCL (a : IArgs T PinsA) (w : W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T)
    (o24 : Option (BitVec 64)) (o32 : Option (BitVec 32)) (ob : Option (List (BitVec 8))) (r : BitVec 64) :
    SepProp :=
  FrameM t ra a.rt o24 o32 ob r ∗ KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
    IbRoom a.S a.rb g.top a.rl ∗ W.cells a.a w ∗
    (memRegion a.rt (g.L.toNat - a.rt.toNat) ∗
      memRegion (g.L + BitVec.ofNat 64 (4 * g.lv.length)) (g.top.toNat - g.L.toNat - 4 * g.lv.length)) ∗
    memRegion a.lo (r.toNat - a.lo.toNat) ∗ R

/-- A cut's memory: the live list and the rest. -/
theorem memC_list (a : IArgs T PinsA) (w : W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T)
    (o24 : Option (BitVec 64)) (o32 : Option (BitVec 32)) (ob : Option (List (BitVec 8))) (r : BitVec 64) :
    MemC T a w R ra t g o24 o32 ob r =
      (X86WP.Heap.pointsToWords32 g.L g.lv ∗ MemCL T a w R ra t g o24 o32 ob r) := by
  unfold MemC MemCL Lists; rw [ConLecheX86.Prove.F11.Pins.R3.w32_eq]; ac_rfl

/-- Back to the cut's memory: the piece in front dropped, the live list at its address. -/
theorem memC_back {a : IArgs T PinsA} {w : W} {R : SepProp} {ra : Int64} {t : MachineData} {g : G T}
    {o24 : Option (BitVec 64)} {o32 : Option (BitVec 32)} {ob : Option (List (BitVec 8))} {r : BitVec 64}
    {X : SepProp} {m : DataMem} {L : BitVec 64} (hL : L = g.L)
    (hm : m ⊨ X ∗ (X86WP.Heap.pointsToWords32 L g.lv ∗ MemCL T a w R ra t g o24 o32 ob r)) :
    m ⊨ MemC T a w R ra t g o24 o32 ob r := by
  have := Satisfies.drop_left hm
  rw [hL, ← memC_list] at this
  exact this

/-- The scan's registers at the next RS entry (`rsi + 48`, `ecx - 1`). -/
theorem scan_next {a : IArgs T PinsA} {c : Nat} {rsi rcx : BitVec 64}
    (hrsi : rsi = shRecs a.a.hdr + BitVec.ofNat 64 (48 * c))
    (hcx : rcx.toNat = a.a.p.recs.length - c) (hcn : c < a.a.p.recs.length) (hnr : a.a.p.recs.length < 2 ^ 32) :
    rsi + 48#64 = shRecs a.a.hdr + BitVec.ofNat 64 (48 * (c + 1)) ∧
      (BitVec.setWidth 64 (BitVec.setWidth 32 rcx - 1#32)).toNat = a.a.p.recs.length - (c + 1) ∧
      c + 1 ≤ a.a.p.recs.length := by
  refine ⟨?_, ?_, by omega⟩
  · rw [hrsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : rcx.toNat < 2 ^ 32)]
    omega

end R3

open R3

end ConLecheX86.F2.Prove.F11.Pins
