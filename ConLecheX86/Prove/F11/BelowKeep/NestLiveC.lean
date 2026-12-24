import ConLecheX86.Prove.F11.BelowKeep.NestAnch
import ConLecheX86.Prove.F11.BelowKeep.EnvDecOK
import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.Nest.Keeps158

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.BelowKeep.NestLiveC

open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.NestAnch
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop EnvDecOK)

/-- Every entry of the nest state's table is live. -/
def TblLive (st : Store) (ns : NestState) : Prop := ∀ e ∈ ns.ctorNfs.toList, Dgen.NfLive st e

theorem nfLive_ext {st st' : Store} (hx : st.Ext st') {e : NestCtorNf} (h : Dgen.NfLive st e) :
    Dgen.NfLive st' e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨XSt.liveNm _ st st' hx h1, ?_, LiveE.ext hx h3, fun g hg => LiveE.ext hx (h4 g hg)⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h2
  rw [ConLecheX86.Link.decodeLs_ext hx hu]; rfl

theorem TblLive.ext {st st' : Store} (hx : st.Ext st') {ns : NestState} (h : TblLive st ns) : TblLive st' ns :=
  fun e he => nfLive_ext hx (h e he)

variable (T : TierI) [XHost]

/-! ## The refinements -/

/-! ## The ten contracts and the root -/

section Nest

variable (hRF : ∀ (ctx : NestCtx) (prog : List NestHole) (n : Nat) (e : Handle) (σ : RState) (r : Handle)
    (σ' : RState), (@replaceFVars RState T.I (.holeImg ctx prog n) e) σ = .ok (r, σ') → StOK σ.store →
    LiveE σ'.store r)

variable (hGC : ∀ (fe : EnvV) (nPc : Nat) (cs : List Handle) (out : List (CValH × Nat)) (σ : RState)
    (r : List (CValH × Nat)) (σ' : RState), (@nestGroupCtors RState T.I fe nPc cs out) σ = .ok (r, σ') →
    StOK σ.store → OvlDec σ.store fe → EnvDec σ.store fe → (∀ c ∈ out, Leaf.LiveNm σ.store c.1.name) →
    ∀ c ∈ r, Leaf.LiveNm σ'.store c.1.name)

variable (hT : KeepsExtTop T)

variable (hE : EnvDecOK T)

end Nest

end ConLecheX86.Prove.F11.BelowKeep.NestLiveC
