import ConLecheX86.F2.Prove.F11.NestN.NctxClose258
import ConLecheX86.F2.Prove.F11.NestN.NctxRet
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix NctxPre NsCells NsAcc NsRO ListOut)
open_if_ns ConLecheX86.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.F2.Prove.F11.NestN.Nctx
open ConLecheX86.F2.Prove.F11.NestN.NctxClose258

set_option autoImplicit false

namespace ConLecheX86.F2.Prove.F11.NestN.NctxClose258
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN

variable [XHost]

theorem close_outcome (T : TierI) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (a : IArgs T NcA) (R : SepProp) (ra : Int64) (t st : MachineData)
    (r w1 w2 w3 w4 X : BitVec 64) (ctx : NestCtx) (hs : List Handle) (n : Nat)
    (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt0 rt' : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 40#64) (hlo : a.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrax : st.regs.rax.toBitVec = X)
    (hres : @blockNestCtxMkF2 RState T.I a.a.p a.σ = .ok ((ctx, hs), σ') ∧
      (ctxSig FA nd).res (ctx, hs) σ' st.noMem ∧
      KRep T.V a.fe x' σ' ∧ IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧
      a.rt.toNat ≤ rt'.toNat ∧ IbRoomOK a.rb rt' a.rl)
    (hge : a.rt.toNat ≤ X.toNat) (htop : X.toNat + round8 (128 + 12 * n) = rt0.toNat)
    (hrt : rt0.toNat ≤ rt'.toNat) (hwr : WrOK X (128 + 12 * n))
    (hm : st.dmem ⊨ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ w1) ∗ ((r + 24#64) ↦₆₄ w2) ∗
      ((r + 16#64) ↦₆₄ w3) ∗ ((r + 8#64) ↦₆₄ w4) ∗ memRegion r 8 ∗
      KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ ROCells a.a.R ∗
      (NctxFix X ctx hs ∗ ((X + 88#64) ↦₆₄ 0#64) ∗ ((X + 96#64) ↦₆₄ 0#64) ∗
        ((X + 104#64) ↦₆₄ 0#64) ∗ ((X + 112#64) ↦₆₄ 0#64) ∗ ((X + 120#64) ↦₆₄ 0#64) ∗
        RoomBytes a.rt (X.toNat - a.rt.toNat) ∗ RoomBytes (X + 128#64) (rt'.toNat - (X.toNat + 128))) ∗
      memRegion a.lo (r.toNat - a.lo.toNat) ∗ R) :
    (ctxC T FA nd).Outcome 0 a R ra t ⟨st, ra⟩ := by
  refine NctxRet.ret_outcome T FA nd a R ra t st r w1 w2 w3 w4 ctx hs σ' x' φ' rt'
    hr hlo hrsp hdf hsaved hkept hres ?_ ?_
  · rw [hrax]; exact close_pure hge htop hrt hwr
  · rw [hrax]
    exact Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (sepConj_mono_right (state_words_close X _))))))))))))) hm

end ConLecheX86.F2.Prove.F11.NestN.NctxClose258
