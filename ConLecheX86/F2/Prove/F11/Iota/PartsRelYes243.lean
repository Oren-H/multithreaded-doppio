import ConLecheX86.F2.Prove.F11.Iota.PartsRelCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsRelModel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.ListEqForms
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.PartsRelForms
import ConLecheX86.F2.Prove.F11.Iota.PartsRelRec
import ConLecheX86.F2.Prove.F11.Iota.PartsRelSlice
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)

namespace ConLecheX86.F2.Prove.F11.Iota.PR243
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.F2.Prove.F11.Iota.PartsRel (pr_ret)

variable [XHost] (T : TierI)

theorem yes_ret {L : EnvLink T.V} {nd : Nat} {a : IArgs T PR} {R : SepProp} {ra : Int64} {t st : MachineData}
    (r : BitVec 64) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 40#64) (hrsp : st.regs.rsp.toBitVec = r + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hlo : a.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (h1 : (a.a.p'.idx == a.a.p.idx) = true) (h2 : (a.a.p'.us == a.a.p.us) = true)
    (h3 : (a.a.p'.params == a.a.p.params) = true)
    (hlvl : (@listLvlEq RState T.I a.a.p'.fieldDoms a.a.p.fieldDoms : AM RState Bool) a.σ = .ok (true, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = 1)
    (hrep : KRep T.V a.fe x' σ') (hgeo : IGeom T a.x x') (hka : KAcc T.V a.S a.B x')
    (hext : a.σ.store.Ext σ'.store) (hφ : φ' ≤ a.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img) (hrt : a.rt.toNat ≤ rt'.toNat)
    (hroom : IbRoomOK a.rb rt' a.rl) (henv : x'.env = a.x.env)
    {w1 w2 w3 w4 w5 : BitVec 64}
    (hm : st.dmem ⊨ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ w1) ∗ ((r + 24#64) ↦₆₄ w2) ∗
        ((r + 16#64) ↦₆₄ w3) ∗ ((r + 8#64) ↦₆₄ w4) ∗ (r ↦₆₄ w5) ∗
        ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
          (a.a.base ↦₆₄* a.a.ws) ∗ (a.a.pbase ↦₆₄* a.a.pws) ∗
          memRegion a.rt (rt'.toNat - a.rt.toNat) ∗
          memRegion a.lo (r.toNat - a.lo.toNat)) ∗ R)) :
    (iotaPartsRelCA T L nd).Outcome 0 a R ra t ⟨st, ra⟩ :=
  pr_ret T r true σ' x' φ' rt' hr hrsp hdf hsaved hkept hlo
    (by rw [ConLecheX86.F2.Prove.F11.Iota.PartsRelM.ipr_all h1 h2 h3]; exact ConLecheX86.F2.Prove.F11.Iota.PartsRelM.lvl_true hlvl)
    hrax hrep hgeo hka hext hφ hext_pk hrt hroom henv hm

theorem no_fire_ret {L : EnvLink T.V} {nd : Nat} {a : IArgs T PR} {R : SepProp} {ra : Int64}
    {t st : MachineData}
    (r : BitVec 64) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 40#64) (hrsp : st.regs.rsp.toBitVec = r + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hlo : a.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (h1 : (a.a.p'.idx == a.a.p.idx) = true) (h2 : (a.a.p'.us == a.a.p.us) = true)
    (h3 : (a.a.p'.params == a.a.p.params) = true)
    (hlvl : (@listLvlEq RState T.I a.a.p'.fieldDoms a.a.p.fieldDoms : AM RState Bool) a.σ = .ok (false, σ'))
    (hfire : a.a.rl.fire ≠ .plain)
    (hrax : st.regs.rax.toBitVec.toNat = 0)
    (hrep : KRep T.V a.fe x' σ') (hgeo : IGeom T a.x x') (hka : KAcc T.V a.S a.B x')
    (hext : a.σ.store.Ext σ'.store) (hφ : φ' ≤ a.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img) (hrt : a.rt.toNat ≤ rt'.toNat)
    (hroom : IbRoomOK a.rb rt' a.rl) (henv : x'.env = a.x.env)
    {w1 w2 w3 w4 w5 : BitVec 64}
    (hm : st.dmem ⊨ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ w1) ∗ ((r + 24#64) ↦₆₄ w2) ∗
        ((r + 16#64) ↦₆₄ w3) ∗ ((r + 8#64) ↦₆₄ w4) ∗ (r ↦₆₄ w5) ∗
        ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
          (a.a.base ↦₆₄* a.a.ws) ∗ (a.a.pbase ↦₆₄* a.a.pws) ∗
          memRegion a.rt (rt'.toNat - a.rt.toNat) ∗
          memRegion a.lo (r.toNat - a.lo.toNat)) ∗ R)) :
    (iotaPartsRelCA T L nd).Outcome 0 a R ra t ⟨st, ra⟩ :=
  pr_ret T r false σ' x' φ' rt' hr hrsp hdf hsaved hkept hlo
    (by
      rw [ConLecheX86.F2.Prove.F11.Iota.PartsRelM.ipr_all h1 h2 h3, ConLecheX86.F2.Prove.F11.Iota.PartsRelM.lvl_false hlvl]
      exact ConLecheX86.F2.Prove.F11.Iota.PartsRelM.iprK_other hfire σ')
    hrax hrep hgeo hka hext hφ hext_pk hrt hroom henv hm

end ConLecheX86.F2.Prove.F11.Iota.PR243
