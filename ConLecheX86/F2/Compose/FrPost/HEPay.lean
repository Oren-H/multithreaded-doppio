import ConLecheX86.F2.Compose.FrPost.HpostTAtE
import ConLecheX86.F2.Compose.FrPost.HpostTAtQ
import ConLecheX86.F2.Prove.F9.ClEnvGeomM
import ConLecheX86.F2.M4a.FrontPacked

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Compose.Value (prelude3)
open ConLecheX86.F2.Compose.FrPost.PostJ (FrCallJ postFactsJ)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)
open ConLecheX86.F2.Compose.FrPost.GhostAt (OutJ qAt)

namespace ConLecheX86.F2.Compose.FrPost.HEPay

variable [XHost]

theorem frontPads_qAt (h64 : System.Platform.numBits = 64) {code ro} {k0 k1 : Nat} :
    ∀ (a : CallArgs) (g : OutJ a), FrCallJ code ro k0 k1 a →
      postFactsJ (fun _ _ => true) prelude3 (xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ∀ (σ : (ConLecheX86.F2.Compose.Supply.HclImcMAt.MMi a).I.P.St) rs,
        (ConLecheX86.F2.Compose.Supply.HclImcMAt.MMi a).I.P.front a.b a.pb = .ok (σ, rs) →
          ConLecheX86.Model.Store.FrontPads2 σ.core.store (qAt a g).g0.w.img.us := by
  intro a g hc hf σ rs hfr
  have htop := ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.front_topJ5At
    (L2 := (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) h64 hc.1
    (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M)
    (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.initAt_instance_store
      (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M) g hc.2.2.2.2.2.1 hf
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj (hfr.symm.trans htop.1))
  exact hf.2.2.2.2.2.2.2.2.1.2.2.2.2.2

omit [XHost] in
/-- The front's store is tiled to its top, at any start of the reduction state that keeps the store. -/
theorem tiled_of_front {L2 : ConLecheX86.Model.Lim2} {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB b pb : ByteArray}
    {ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState} (hinis : ∀ n st, (ini n st).store = st) {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2} {rs : List ConLecheX86.Model.DeclH}
    (h : (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB ini).front b pb = .ok (σ, rs)) : σ.core.store.TiledS2 σ.core.store.top :=
  ConLecheX86.Link.frontH_tiledS2F2 (C := ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2)) (prep := ConLecheX86.Model.Prep.prepH) (init := ini) hinis h

/-- **The arena the front hands over is laid out up to every node** (`Laid`): its store is tiled to its top (`frontH_tiledS2F2`), and its pads have tag byte 0. -/
theorem laid_qAt (h64 : System.Platform.numBits = 64) {code ro} {k0 k1 : Nat} :
    ∀ (a : CallArgs) (g : OutJ a), FrCallJ code ro k0 k1 a →
      postFactsJ (fun _ _ => true) prelude3 (xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.Model.Store.Laid (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size)
        (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M) a g).rs.store
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.w.img.us := by
  intro a g hc hf
  have hi := ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.initAt_instance_store (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
  have htop := ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.front_topJ5At
    (L2 := (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) h64 hc.1
    (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M) hi g hc.2.2.2.2.2.1 hf
  have hok : ConLecheX86.Prove.Store.StoreImgOK2 g.p3.st g.img := ConLecheX86.F2.Prove.F1.Gap.GapAt.st hf.2.2.2.2.2.2.2.1
  exact ConLecheX86.Model.Store.Laid.of_tiled hok.wf2
    (tiled_of_front hi htop.1)
    (frontPads_qAt h64 a g hc hf _ _ htop.1)

theorem hE_qAt (h64 : System.Platform.numBits = 64) {code ro} {k0 k1 : Nat} :
    ∀ (a : CallArgs) (g : OutJ a), FrCallJ code ro k0 k1 a →
      postFactsJ (fun _ _ => true) prelude3 (xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.HpostTAtE.Etwin a
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 :=
  fun a g hc hf =>
    ConLecheX86.F2.Compose.FrPost.FrontEnvE.e_of_entry' hc.1 (qAt a g).g0 rfl rfl
      (ConLecheX86.F2.Prove.F9.ClEnvGeomM.wEnd_of_call hc.2.1 hc.1 hc.2.2.2.2.1)
      (frontPads_qAt h64 a g hc hf)

end ConLecheX86.F2.Compose.FrPost.HEPay
