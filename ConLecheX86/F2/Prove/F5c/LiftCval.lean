import ConLecheX86.F2.Prove.F5c.LiftCty
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.F5c.LiftFacts
import ConLecheX86.F2.Prove.F5c.LiftGap
import ConLecheX86.F2.Compose.LinkF8.Ct
import ConLecheX86.Prove.F5c.LiftCval
import ConLecheX86.F2.Prove.F5c.LiftNV
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5c.CtAt
open ConLecheX86.F2.Prove.Kept.Fresh (NameOK)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT)
open ConLecheX86.F2.Prove.F5c.Lift.Facts
open ConLecheX86.F2.Prove.Kept (cvalRead)
open ConLecheX86.Prove.F5c.Lift.Facts (sigmaC sigmaC_meets namesDec_of_mem ext_res freshFor_shape cvPutS_live
  levels_decode viewE_of_decodeE constTyAtFH_hit constValAtFH_hit BvarOK.res)
open ConLecheX86.F2.Prove.F5c.Lift.Cty (keptW')
open ConLecheX86.Prove.F5c.CtAt (defnVal)
open ConLecheX86.Prove.F5c.Lift.Cval (defnVal_some)
open ConLecheX86.Prove.F5c.Lift.Facts (XRel.congr PairRel.congr SideRel.congr)

namespace ConLecheX86.F2.Prove.F5c.Lift.Cval
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.Lift

variable [XHost]

omit [XHost] in
/-- **The tables' EQUAL STATE of the kept part after the put** (`keptOKW_put` with the constant-value memo
changed). -/
theorem keptOKW_putV {L2 : Lim2} {fe : EnvV} {img img' : StoreImg2} {kp kp' : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState} {kk : Nat} (r : HSet)
    (m : Memo Handle Handle) (hk : ConLecheX86.F2.Prove.View.KeptOKW L2 fe img kp σ)
    (hs : WStep σ.store kk img.us img'.us)
    (h89 : ConLecheX86.F2.Prove.View.T89Rel { σ with store := { σ.store with res := r }, constVal := m } img'.us)
    (hx : kp'.x = kp.x) (hp : kp'.p = kp.p) (hr : kp'.rule = kp.rule) (hq : kp'.leqv = kp.leqv)
    (hwl : kp'.walk.length = Walk.aWords) (hst : Walk.StampsLe kp'.gen kp'.walk) (hwf : σ.store.WF2)
    (hl : kp'.l = kp.l := by first | rfl | assumption) (hlbB : kp'.lbvB = kp.lbvB := by first | rfl | assumption)
    (hlbv : kp'.lbv = kp.lbv := by first | rfl | assumption)
    (hwb : kp'.wb = kp.wb := by first | rfl | assumption)
    (ht1 : kp'.t1m = kp.t1m := by first | rfl | assumption) (ht2 : kp'.t2m = kp.t2m := by first | rfl | assumption)
    (hhm : kp'.mem.fr.home = kp.mem.fr.home := by first | rfl | assumption)
    (hln : kp'.mem.fr.len = kp.mem.fr.len := by first | rfl | assumption) :
    ConLecheX86.F2.Prove.View.KeptOKW L2 fe img' kp' { σ with store := { σ.store with res := r }, constVal := m } := by
  refine ⟨⟨?_, ?_, ?_⟩, h89, ?_, ?_, ?_, hk.inst, hwl, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht1, ht2]; exact ConLecheX86.F2.Prove.F5c.Lift.Facts.T12Rel.step hk.krel.t12 hs rfl rfl rfl rfl (fun _ => rfl)
  · rw [hx]; exact XRel.congr hk.krel.x rfl rfl
  · rw [hp, hhm]; exact PairRel.congr hk.krel.pair rfl rfl rfl
  · exact ConLecheX86.F2.Prove.F5c.Lift.Facts.T11Rel.step hk.t11 hs rfl rfl (fun _ => rfl)
  · rw [hr, hq]; exact SideRel.congr hk.side rfl rfl rfl
  · rw [hq]; exact hk.leqvVals
  · rw [hl]; exact ConLecheX86.Prove.Kept.LocRel.of_eq hk.lrel rfl rfl rfl
  · rw [hl]; exact hk.lbound
  · rw [hhm, hln]; exact hk.hbound
  · rw [hlbv]; exact hk.lbvLen
  · rw [hlbB]; exact hk.lbvFit
  · show (ConLecheX86.F2.Prove.View.KeptW.lbvI kp').OK { σ.store with res := r }
    rw [show ConLecheX86.F2.Prove.View.KeptW.lbvI kp' = ConLecheX86.F2.Prove.View.KeptW.lbvI kp by
      simp only [ConLecheX86.F2.Prove.View.KeptW.lbvI, hlbB, hlbv]]
    exact ConLecheX86.F2.Prove.View.lbvOK_ext hk.lbvOK hwf
      (⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩ : σ.store.Ext { σ.store with res := r })
  · rw [hx, hp, hr, hq, hl, hlbB, hwb, ht1, ht2]; exact hk.geom

end ConLecheX86.F2.Prove.F5c.Lift.Cval
