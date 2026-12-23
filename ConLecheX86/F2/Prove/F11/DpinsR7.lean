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
import ConLecheX86.Prove.F11.DpinsR7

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

namespace R7

open_if_ns ConLecheX86.Prove.F11.Pins.R7
/-- **The model at the end**: every check passed, `targetRecPins` returns at `σ3`. -/
theorem model_end {a : IArgs T PinsA} {w : W} {σ3 : RState} {wantAux : List Handle}
    (hwok : W.ok a.a w) (hst5 : St5 T a wantAux σ3) (hchk4 : Chk4 a.a.p wantAux)
    (hnd : nameNodup (a.a.p.recs.map (·.cvR.name)) = true)
    (hw0 : (w.bw.getD w.bo 0#64).toNat % 2 ^ 16 = a.a.p.k)
    (hw1 : (w.bw.getD w.bo 0#64).toNat / 2 ^ 16 % 2 ^ 16 = a.a.p.numCtors)
    (hw2 : (w.bw.getD w.bo 0#64).toNat / 2 ^ 32 % 2 ^ 16 = a.a.p.recs.length)
    (hnames : ∀ j' (hj : j' < a.a.p.allCtors.length), j' < a.a.p.numCtors →
       (a.a.p.allCtors[j']).1.name = (w.bw.getD (w.bo + 1 + 4 * (a.a.p.k + j') + 1) 0#64).toNat % 2 ^ 32) :
    @targetRecPinsMkF2 RState T.I a.a.p a.a.block a.σ = .ok ((), σ3) := by
  obtain ⟨want, σ1, n0, σ2, ⟨⟨⟨h1, h2⟩, h3⟩, h3c, h4, -⟩, h5⟩ := hst5
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hblk, -, -⟩ := hwok
  refine trp_ok T h1 h2 h3 h3c h4 h5 hchk4 hnd ?_
  obtain ⟨nT, nC, nR, cvTs, cs, rs, hsp, hT, hC, hR, hwd, hlT, hlC, hlR, hcs⟩ := blockSplit_of_blockAt hblk
  rw [hwd] at hw0 hw1 hw2
  have eT : nT = a.a.p.k := by omega
  have eC : nC = a.a.p.numCtors := by omega
  have eR : nR = a.a.p.recs.length := by omega
  have hnc := numCtors_eq a.a.p
  refine ⟨cvTs, cs, rs, hsp, by omega, by omega, ?_⟩
  apply List.ext_getElem (by simp only [List.length_map]; omega)
  intro j h1 h2
  simp only [List.length_map] at h1 h2
  simp only [List.getElem_map]
  rw [hnames j h1 (by omega), ← hcs j h2, eT]

end R7

end ConLecheX86.F2.Prove.F11.Pins
