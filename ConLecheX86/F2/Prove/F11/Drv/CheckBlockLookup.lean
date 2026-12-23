import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Compose.Bridge.Ovl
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

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Compose.Bridge

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

section Lookup

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

theorem lookupOK_of_krep {fe : EnvV} {x : KImg (tierE W K I hI hN).V} {σ : RState}
    (h : KRep (tierE W K I hI hN).V fe x σ) : G2.LookupOK σ.store fe :=
  ⟨h.2.2.1.names, h.2.2.1.types, h.2.2.1.tctors, h.2.2.1.lives, h.2.2.1.tbodies, h.2.2.1.decs⟩

/-- **The view at a knot call's return represents the store it is read in** (`EnvOKW.rep`), which is
`ovl_lookupOK_popped`'s `hr`. -/
theorem envRep_of_krep {fe : EnvV} {x : KImg (tierE W K I hI hN).V} {σ : RState}
    (h : KRep (tierE W K I hI hN).V fe x σ) :
    F2.Prove.Env.EnvRep σ.store fe x.img x.env :=
  h.2.2.1.rep

theorem tail_lookupOK {a : IArgs (tierE W K I hI hN) CbA} {fe5 : EnvV}
    {x0 x5 : KImg (tierE W K I hI hN).V} {σ5 : RState} {o : List CInfoH}
    (hrep0 : KRep (tierE W K I hI hN).V a.fe x0 a.σ)
    (hrep5 : KRep (tierE W K I hI hN).V fe5 x5 σ5)
    (hx : a.σ.store.Ext σ5.store)
    (hgrow : fe5 = { a.fe with ovl := o ++ a.fe.ovl }) :
    G2.LookupOK σ5.store a.fe :=
  ConLecheX86.F2.Compose.Bridge.ovl_lookupOK_popped (lookupOK_of_krep hrep0) hx (lookupOK_of_krep hrep5) (envRep_of_krep hrep5)
    (by rw [hgrow]) o (by rw [hgrow])

theorem tail_lookupOK_popped {a : IArgs (tierE W K I hI hN) CbA} {fe5 : EnvV}
    {x0 x5 : KImg (tierE W K I hI hN).V} {σ5 : RState} {o : List CInfoH} {n : Nat}
    (hrep0 : KRep (tierE W K I hI hN).V a.fe x0 a.σ)
    (hrep5 : KRep (tierE W K I hI hN).V fe5 x5 σ5)
    (hx : a.σ.store.Ext σ5.store)
    (hgrow : fe5 = { a.fe with ovl := o ++ a.fe.ovl })
    (hview : fe5.popOvlTo n = a.fe) :
    G2.LookupOK σ5.store (fe5.popOvlTo n) := by
  rw [hview]
  exact tail_lookupOK hrep0 hrep5 hx hgrow

theorem tail_lookupOK_popped' {a : IArgs (tierE W K I hI hN) CbA} {fe5 : EnvV}
    {x0 x5 : KImg (tierE W K I hI hN).V} {σ5 : RState} {n : Nat}
    (hrep0 : KRep (tierE W K I hI hN).V a.fe x0 a.σ)
    (hrep5 : KRep (tierE W K I hI hN).V fe5 x5 σ5)
    (hx : a.σ.store.Ext σ5.store)
    (hgrow : ∃ o, fe5 = { a.fe with ovl := o ++ a.fe.ovl })
    (hview : fe5.popOvlTo n = a.fe) :
    G2.LookupOK σ5.store (fe5.popOvlTo n) :=
  let ⟨_, h⟩ := hgrow
  tail_lookupOK_popped hrep0 hrep5 hx h hview

end Lookup

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock
