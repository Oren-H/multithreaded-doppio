import ConLecheX86.F2.Prove.F11.DgenPopLaw
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockLookup
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

section PopLaw

variable [XHost]

theorem popLookup_tierE (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
    (I : IndCtx RState) (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO
      (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) :
    ∀ (fe0 fe1 : EnvV) (x0 x1 : ConLecheX86.F2.Prove.F7.KImg (tierE W K I hI hN).V) (s0 s1 : RState)
      (new : List CInfoH),
      ConLecheX86.F2.Prove.F7.KRep (tierE W K I hI hN).V fe0 x0 s0 →
      ConLecheX86.F2.Prove.F7.KRep (tierE W K I hI hN).V fe1 x1 s1 →
      s0.store.Ext s1.store → fe1.base = fe0.base → fe1.ovl = new ++ fe0.ovl →
      G2.LookupOK s1.store fe0 := by
  intro fe0 fe1 x0 x1 s0 s1 new h0 h1 hx hb hov
  exact ConLecheX86.F2.Compose.Bridge.ovl_lookupOK_popped
    (ConLecheX86.F2.Prove.F11.Drv.CheckBlock.lookupOK_of_krep h0) hx
    (ConLecheX86.F2.Prove.F11.Drv.CheckBlock.lookupOK_of_krep h1)
    (ConLecheX86.F2.Prove.F11.Drv.CheckBlock.envRep_of_krep h1) hb new hov

theorem popLookup_law (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
    (I : IndCtx RState) (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO
      (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) :
    ConLecheX86.F2.Prove.F11.PopLookup (tierE W K I hI hN) :=
  popLookup_tierE W K I hI hN

end PopLaw

end ConLecheX86.F2.Prove.F11.Drv
