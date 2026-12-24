import ConLecheX86.F2.Prove.F11.RfvBGoSlot
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.HoleBStable
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvBC
import ConLecheX86.F2.Prove.F11.RfvBCode
import ConLecheX86.F2.Prove.F11.RfvBGoCuts
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.FvAtMErase
import ConLecheX86.F2.Prove.F11.RfvGoArm

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.GoM

open ConLecheX86.F2.Prove.F11.Replace (rfv_grows)
open ConLecheX86.F2.Prove.F11.Rfv.GoM (grow_tr)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvBCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.RfvB
/-- **The ghost state after a recursive visit** from the ghost state `g` (the post of `goC` at `RA.sub x g`). -/
theorem GS.OK.after_go {V : Tables2} {x : RA V} {S : BitVec 64} {g : GS V} (hg : ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.OK x S g) {f : FvMap}
    (hfok : FvMapOK g.st f) {a r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)}
    (ha : (g.st.decodeE a).isSome) (hrun : ConLecheX86.F2.Prove.F11.Replace.rfv f a g.st = some (r, st'))
    (haft : RAfter S (ConLecheX86.F2.Prove.F11.RfvB.GoM.RA.sub x g) st' img' vi' ws') :
    ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.OK x S ⟨st', img', vi', ws'⟩ ∧ Ext g.st st' ∧ (st'.decodeE r).isSome := by
  obtain ⟨hok, hvok, hvacc, hgr, hlen, hmemo, hst, hlive⟩ := haft
  have hg2 := ConLecheX86.F2.Prove.F11.Replace.rfv_grows hg.img.wf2 hfok ha hrun
  exact ⟨⟨hok, hvok, hvacc, grow_tr hg.grow hgr, Ext.trans hg.ext hg2.2.1, hlen, hmemo, hst,
    fun k hk hne => LiveFrom.trans (hg.live k hk hne) (hlive k hk hne)⟩, hg2.2.1, hg2.2.2⟩

/-- **The ghost state after a maker**: the store and its image grown, the area unchanged. -/
theorem GS.OK.after_mk {V : Tables2} {x : RA V} {S : BitVec 64} {g : GS V} (hg : ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.OK x S g) {st' : Store}
    {img' : StoreImg2} {vi' : V.Img} (hx : Ext g.st st') (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi')
    (hvacc : V.acc S vi') (hgr : Grow2 g.img img') : ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.OK x S ⟨st', img', vi', g.ws⟩ :=
  ⟨hok, hvok, hvacc, grow_tr hg.grow hgr, Ext.trans hg.ext hx, hg.len,
    hg.memo.mono (ConLecheX86.F2.Prove.F11.RfvB.HoleM.rfvP_mono hg.img.wf2 hx hok.wf2), hg.stamps, hg.live⟩

end ConLecheX86.F2.Prove.F11.RfvB.GoM
