import ConLecheX86.Prove.F11.BelowKeep.NestLivePos
import ConLecheX86.Prove.F11.BelowKeep.NestAnchRead

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.BelowKeep.NestLiveC

open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop EnvDecOK)

variable (T : TierI) [XHost]

/-- Part A in the section's run form. -/
theorem rfLive : ∀ (ctx : NestCtx) (prog : List NestHole) (n : Nat) (e : Handle) (σ : RState) (r : Handle)
    (σ' : RState), (@replaceFVars RState T.I (.holeImg ctx prog n) e) σ = .ok (r, σ') → StOK σ.store →
    LiveE σ'.store r :=
  fun _ _ _ _ _ _ _ hrun hok => NestAnchRead.replaceFVars_holeImg_live T hok hrun

/-- Part B in the section's run form. -/
theorem gcLive : ∀ (fe : EnvV) (nPc : Nat) (cs : List Handle) (out : List (CValH × Nat)) (σ : RState)
    (r : List (CValH × Nat)) (σ' : RState), (@nestGroupCtors RState T.I fe nPc cs out) σ = .ok (r, σ') →
    StOK σ.store → OvlDec σ.store fe → EnvDec σ.store fe → (∀ c ∈ out, Leaf.LiveNm σ.store c.1.name) →
    ∀ c ∈ r, Leaf.LiveNm σ'.store c.1.name :=
  fun fe nPc cs out _ _ _ hrun hok hov hbd hout =>
    NestAnchRead.nestGroupCtors_liveNm T fe nPc cs out hok hov hbd hout hrun

variable (hT : KeepsExtTop T)
variable (hE : EnvDecOK T)
include hT hE

theorem npCL_closed {nd d : Nat} {f : Int64} (h : (Nest.npC T nd).Meets d f) : (npCL T nd).Meets d f :=
  npCL_of T (rfLive T) (gcLive T) hT hE h

theorem nfdCL_closed {nd d : Nat} {f : Int64} (h : (Nest.nfdC T nd).Meets d f) : (nfdCL T nd).Meets d f :=
  nfdCL_of T (rfLive T) (gcLive T) hT hE h

theorem ncsCL_closed {EL : Leaf.EnvLink T.V} {nd d : Nat} {f : Int64} (h : (Nest.ncsC T EL nd).Meets d f) :
    (ncsCL T EL nd).Meets d f :=
  ncsCL_of T (rfLive T) (gcLive T) hT hE h

theorem nfCL_closed {nd d : Nat} {f : Int64} (h : (Nest.nfC T nd).Meets d f) : (nfCL T nd).Meets d f :=
  nfCL_of T (rfLive T) (gcLive T) hT hE h

theorem ncnCL_closed {nd d : Nat} {f : Int64} (h : (Nest.ncnC T nd).Meets d f) : (ncnCL T nd).Meets d f :=
  ncnCL_of T (rfLive T) (gcLive T) hT hE h

theorem nckCL_closed {nd d : Nat} {f : Int64} (h : (Nest.nckC T nd).Meets d f) : (nckCL T nd).Meets d f :=
  nckCL_of T (rfLive T) (gcLive T) hT hE h

theorem ncCL_closed {nd d : Nat} {f : Int64} (h : (Nest.ncC T nd).Meets d f) : (ncCL T nd).Meets d f :=
  ncCL_of T (rfLive T) (gcLive T) hT hE h

theorem seedsKCL_closed {d : Nat} {f : Int64} (h : (Nest.seedsKC T).Meets d f) : (seedsKCL T).Meets d f :=
  seedsKCL_of T (rfLive T) (gcLive T) hT hE h

theorem rootCL_closed {d : Nat} {f : Int64} (h : (NestN.rootC T).Meets d f) : (rootCL T).Meets d f :=
  rootCL_of T (rfLive T) (gcLive T) hT hE h

theorem posCL_closed {nd d : Nat} {f : Int64} (h : (NestN.Nctx.posC T nd).Meets d f) : (posCL T nd).Meets d f :=
  posCL_of T (rfLive T) (gcLive T) hT hE h

omit hT hE in
theorem ctorNfCL_closed {nd d : Nat} {f : Int64} (h : (NestSt.CtorNf.ctorNfC T nd).Meets d f) :
    (ctorNfCL T nd).Meets d f :=
  ctorNfCL_of T (rfLive T) h

end ConLecheX86.Prove.F11.BelowKeep.NestLiveC
