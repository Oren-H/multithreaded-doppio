import ConLecheX86.F2.Prove.F11.DpinsCuts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.DpinsR3
import ConLecheX86.F2.Prove.F7.KCall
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
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DpinsR2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

/-- a call to a function in the knot
form (`wpS_callK`). -/
syntax "r2callKF2 " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| r2callKF2 $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

namespace ConLecheX86.F2.Prove.F11.Pins
open_if_ns ConLecheX86.Prove.F11.Pins
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetPins (code)

variable [XHost] (T : TierI)

namespace R2

open_if_ns ConLecheX86.Prove.F11.Pins.R2
/-- `Com` at a state that differs from the cut's only in registers other than `rsp rbx r14 r15` and the flags. -/
theorem com_regs {nd : Nat} {a : IArgs T PinsA} {w : W} {t s s' : MachineData} {g : G T}
    (h : Com T nd a w t s g) (hsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx = s.regs.rbx)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hk : Kept t s') :
    Com T nd a w t s' g := by
  obtain ⟨h1, h2, h3, h4, h5, _, h7⟩ := h
  exact ⟨by rw [hsp]; exact h1, by rw [hbx]; exact h2, by rw [h14]; exact h3, by rw [h15]; exact h4,
    by rw [hdf]; exact h5, hk, h7⟩

/-- A live name handle is below `2^32`. -/
theorem lt32_of_decodeN {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeN h).isSome) : h < 2 ^ 32 := by
  have hne : st.viewN? h ≠ none := by
    intro h0
    rw [Store.decodeN, h0] at hd
    simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact (handle_bounds hwf ‹_›).2
  · exact absurd rfl hne

/-- A read-only piece of the opened views put in front of a cut's memory (the views kept). -/
theorem sat_memC_get {a : IArgs T PinsA} {w : W} {R : SepProp} {ra : Int64} {t : MachineData} {g : G T}
    {o24 : Option (BitVec 64)} {o32 : Option (BitVec 32)} {ob : Option (List (BitVec 8))} {r : BitVec 64}
    {X : SepProp} {m : Mem 64} (hX : W.cells a.a w ⊢ X ∗ anyHeap) (hm : m ⊨ MemC T a w R ra t g o24 o32 ob r) :
    m ⊨ X ∗ MemC T a w R ra t g o24 o32 ob r := by
  have e : MemC T a w R ra t g o24 o32 ob r = W.cells a.a w ∗ (FrameM t ra a.rt o24 o32 ob r ∗
      KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.top a.rl ∗
      Lists a.rt g.L g.lv g.top ∗ memRegion a.lo (r.toNat - a.lo.toNat) ∗ R) := by
    unfold MemC; ac_rfl
  rw [e] at hm ⊢
  exact sat_ro_get (ROPlain.wcells _ _) hX hm

/-- The same, on the memory assertion of a `wpS` goal. -/
theorem wpS_memC_get {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {a : IArgs T PinsA} {w : W} {R : SepProp} {ra : Int64} {t : MachineData} {g : G T}
    {o24 : Option (BitVec 64)} {o32 : Option (BitVec 32)} {ob : Option (List (BitVec 8))} {r : BitVec 64}
    {X : SepProp} (hX : W.cells a.a w ⊢ X ∗ anyHeap)
    (h : wpS p Q E s (Satisfies (X ∗ MemC T a w R ra t g o24 o32 ob r))) :
    wpS p Q E s (Satisfies (MemC T a w R ra t g o24 o32 ob r)) :=
  wpS_conseq (fun _ hm => sat_memC_get T hX hm) h

end R2

end ConLecheX86.F2.Prove.F11.Pins
