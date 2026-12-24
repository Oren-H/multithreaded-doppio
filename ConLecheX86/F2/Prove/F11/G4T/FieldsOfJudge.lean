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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsOfJudge
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsOf.Judge
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsOf.Judge
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T.FieldsOf
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf (code)

/-! ## The model: an ordinary field -/

section Model

variable {I : IndCtx RState}

end Model

/-! ## The loop's facts after an ordinary field -/

section Loop

variable [XHost] (T : TierI)

def gOrd (g : G T) (h : H T) : G T :=
  { i := g.i + 1, σ := h.σ, x := h.x, φ := h.φ, ks := g.ks ++ [.ordinary], top := g.top }

/-- **The loop's facts at `i + 1`** after an ordinary field (NEXT [77-79]: `rbx = i + 1`, `r12 = KINDS + 8 (i+1)`). -/
theorem loopRegs_ord {nd : Nat} {a : IArgs T Args} {t s s' : MachineData} {g : G T} {h : H T} {w : Handle}
    (hL : LoopRegs T nd a t s g) (hB : Base T nd a t s') (hi : g.i < nF T a)
    (hbx : s'.regs.rbx.toBitVec.toNat = g.i + 1)
    (h12 : s'.regs.r12.toBitVec = a.rt + BitVec.ofNat 64 (8 * (g.i + 1)))
    (hw : @fvarTypeD RState T.I (a.a.fvs.getD g.i 0) g.σ = .ok (w, g.σ))
    (ho : @nestOcc RState T.I a.a.p.memberNames 0 0 w g.σ = .ok (false, h.σ))
    (hh : (a.a.ihs.filter (·.1 == g.i)).length = 0)
    (hrep : KRep T.V a.fe h.x h.σ) (hgeo : KGeom T.V g.x h.x) (hext : g.σ.store.Ext h.σ.store) (hφ : h.φ ≤ g.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store h.σ.store g.x.img h.x.img) :
    LoopRegs T nd a t s' (gOrd T g h) := by
  obtain ⟨-, -, hksl, hks, -, -, hpfx, -, hgeo0, hext0, hφ0, hext0_pk, hroom, htop⟩ := hL
  refine ⟨hB, hi, ?_, ConLecheX86.Prove.F11.G4T.FieldsOf.Judge.kindsOK_ord hks, hbx, h12, ConLecheX86.Prove.F11.G4T.FieldsOf.Judge.prefix_ord hpfx hi hw ho hh, hrep, hgeo0.trans hgeo,
    hext0.trans hext, Nat.le_trans hφ hφ0, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext0 hext hext0_pk hext_pk), hroom, htop⟩
  show (g.ks ++ [ClassField.ordinary]).length = g.i + 1
  rw [List.length_append, hksl]; rfl

end Loop

/-! ## The region `judge` -/

section Region

variable [XHost] (T : TierI)

end Region

end ConLecheX86.F2.Prove.F11.G4T.FieldsOf.Judge
