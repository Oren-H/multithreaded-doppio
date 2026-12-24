import ConLecheX86.F2.Prove.F11.G4T.FieldsOf
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsOf

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf (code)
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.viewFVarTy_apply ExprOpsAux.tagV)

section RegionsO

variable [XHost] (T : TierI)

/-- The loop's facts after field `i`, of kind `c`. -/
theorem loopRegs_next {nd : Nat} {a : IArgs T Args} {t s s' : MachineData} {g : G T} {σ' : RState}
    {x' : KImg T.V} {φ' : Nat} {c : ClassField} {top' : BitVec 64}
    (hlr : LoopRegs T nd a t s g) (hb : Base T nd a t s') (hiF : g.i < nF T a) (hc : KindsOK [c])
    (hbx' : s'.regs.rbx.toBitVec.toNat = g.i + 1)
    (h12' : s'.regs.r12.toBitVec = a.rt + BitVec.ofNat 64 (8 * (g.i + 1)))
    (hstep : ∀ rest σ'', @classFieldsOf RState T.I a.a.p a.a.ihs (g.i + 1) (a.a.fvs.drop (g.i + 1)) σ' =
        .ok (rest, σ'') →
      @classFieldsOf RState T.I a.a.p a.a.ihs g.i (a.a.fvs[g.i]'hiF :: a.a.fvs.drop (g.i + 1)) g.σ =
        .ok (c :: rest, σ''))
    (hrep' : KRep T.V a.fe x' σ') (hgeo' : KGeom T.V g.x x') (hext' : g.σ.store.Ext σ'.store) (hφ' : φ' ≤ g.φ) (hext'_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ'.store g.x.img x'.img)
    (hroom' : IbRoomOK a.rb top' a.rl) (htop' : g.top.toNat ≤ top'.toNat) :
    LoopRegs T nd a t s' ⟨g.i + 1, σ', x', φ', g.ks ++ [c], top'⟩ := by
  obtain ⟨-, -, hksl, hks, -, -, hpfx, -, hgeo, hext, hφ, hext_pk, -, htop⟩ := hlr
  refine ⟨hb, hiF, by simp [hksl], ?_, hbx', h12', ConLecheX86.Prove.F11.G4T.FieldsOf.prefix_step c hiF hpfx hstep, hrep', hgeo.trans hgeo',
    hext.trans hext', Nat.le_trans hφ' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk), hroom', Nat.le_trans htop htop'⟩
  intro k hk
  rcases List.mem_append.mp hk with hk | hk
  · exact hks k hk
  · exact hc k hk

end RegionsO

end ConLecheX86.F2.Prove.F11.G4T.FieldsOf
