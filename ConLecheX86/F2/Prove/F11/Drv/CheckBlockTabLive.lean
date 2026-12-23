import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Tbl.BtTabLive
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

/-- **`ib_block_tables`' answer is live, from the contract's `res` as the call site has it.** `hres` is
`Drv.tablesIC`'s `res` field verbatim (the pair), `hm` the model equation of the call's return, `hx2` the
growth from the call's store to whatever store the fact is wanted in — `rfl`-style `Store.Ext.refl` for the
call's own store, or the composition of the later steps' `Ext`s. -/
theorem tabLive_of_tablesRes (I : IndCtx RState) {p : BlockShape} {σ σ' : RState}
    {v : Option (List ProjTableH)} {ts : List ProjTableH} {st : Store} {s : MachineData}
    (hm : @blockTablesF2 RState I p p.projMembers σ = .ok (v, σ'))
    (hres : (v = none → s.regs.rax.toBitVec = 0#64) ∧
      ∀ ts', v = some ts' → ∀ t ∈ ts', ∀ e ∈ t.bodies.toList, LiveE σ'.store e)
    (hv : v = some ts) (hlive : G2.ShapeLive σ.store p) (hx : σ.store.Ext σ'.store)
    (hwf : σ'.store.WF) (hx2 : σ'.store.Ext st) :
    ∀ tb ∈ ts, Blk.TabLive st tb :=
  ConLecheX86.F2.Prove.F11.Tbl.TabLiveB.tabLive_of_btRes I hm hv hlive hx hwf hres.2 hx2

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock
