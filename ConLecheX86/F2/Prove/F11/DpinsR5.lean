import ConLecheX86.F2.Prove.F11.DpinsCuts
import X86WP.Rules.AddrArith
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
import ConLecheX86.Prove.F11.DpinsR5
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

syntax "r5callKF2 " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| r5callKF2 $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

namespace ConLecheX86.F2.Prove.F11.Pins
open_if_ns ConLecheX86.Prove.F11.Pins
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetPins (code)

variable [XHost] (T : TierI)

namespace R5

open_if_ns ConLecheX86.Prove.F11.Pins.R5
/-- A live name handle is below `2^32`. -/
theorem lt32_of_decodeN' {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeN h).isSome) : h < 2 ^ 32 := by
  have hne : st.viewN? h ≠ none := by
    intro h0
    rw [Store.decodeN, h0] at hd
    simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact (handle_bounds hwf ‹_›).2
  · exact absurd rfl hne

/-- The cut memory with the buffer unwritten is the one with some 16 bytes in it. -/
theorem memC_buf_open (a : IArgs T PinsA) (w : W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T)
    (o24 : Option (BitVec 64)) (o32 : Option (BitVec 32)) (r : BitVec 64) :
    MemC T a w R ra t g o24 o32 none r ⊢
      ∃∗ bs : List (BitVec 8), ⌜bs.length = 16⌝ ∗ MemC T a w R ra t g o24 o32 (some bs) r := by
  intro h hh
  obtain ⟨h1, h2, d, e, hf, hr⟩ := hh
  obtain ⟨bs, hb⟩ := ConLecheX86.Prove.F11.Pins.R5.frame_buf_open t ra a.rt o24 o32 r h1 hf
  dsimp only at hb
  rw [pure_sepConj] at hb
  refine ⟨bs, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨hb.1, h1, h2, d, e, hb.2, hr⟩

/-- The SHAPE header's first word (`SH_K` in its low half), read only, put in front at the address `b` of `rbx`. -/
theorem memC_hdr0 {a : IArgs T PinsA} {w : W} {R : SepProp} {ra : Int64} {t : MachineData} {g : G T}
    {o24 : Option (BitVec 64)} {o32 : Option (BitVec 32)} {ob : Option (List (BitVec 8))} {r b : BitVec 64}
    {m : Mem 64} (hb : b = a.a.pa) (hlen : 0 < a.a.hdr.length) (hm : m ⊨ MemC T a w R ra t g o24 o32 ob r) :
    m ⊨ (b ↦₆₄ᵣ a.a.hdr.getD 0 0#64) ∗ MemC T a w R ra t g o24 o32 ob r := by
  subst hb
  have e : MemC T a w R ra t g o24 o32 ob r = (a.a.pa ↦₆₄ᵣ* a.a.hdr) ∗ (FrameM t ra a.rt o24 o32 ob r ∗
      KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.top a.rl ∗
      ((shMembers a.a.hdr ↦₆₄ᵣ* w.mw) ∗ ((shCtors a.a.hdr ↦₆₄ᵣ* w.cw) ∗ csLpsRO w.cw a.a.p.allCtors) ∗
        ((shRecs a.a.hdr ↦₆₄ᵣ* w.rw) ∗ rsLpsRO w.rw a.a.p.recs) ∗
        (shLps a.a.hdr ↦₃₂ᵣ* (BitVec.ofNat 32 a.a.p.lps.length :: w.vl)) ∗ (w.bb ↦₆₄ᵣ* w.bw)) ∗
      Lists a.rt g.L g.lv g.top ∗ memRegion a.lo (r.toNat - a.lo.toNat) ∗ R) := by
    simp only [MemC, W.cells]; ac_rfl
  rw [e] at hm ⊢
  have := sat_ro_get (ROPlain.pointsToWords64RO _ _) (words64RO_one a.a.pa a.a.hdr 0 hlen) hm
  have e0 : a.a.pa + BitVec.ofNat 64 (8 * 0) = a.a.pa := by simp
  rwa [e0] at this

end R5

open R5

end ConLecheX86.F2.Prove.F11.Pins
