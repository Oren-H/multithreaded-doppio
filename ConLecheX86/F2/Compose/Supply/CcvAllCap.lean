import ConLecheX86.F2.Prove.F11.CcvBridge
import ConLecheX86.F2.Prove.F11.CcvEight158
import ConLecheX86.F2.Prove.F11.CcvCompose
import ConLecheX86.F2.Compose.Bridge.CcvEight158b
import ConLecheX86.F2.Compose.Bridge.CcvResolveAt
import ConLecheX86.F2.Compose.Closed.HmeqWalk
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.Prove.F11.CcvEight158
import ConLecheX86.M3b.ProjGuard
import ConLecheX86.Hand.F2.Prove.F9.ResolveCR
import ConLecheX86.Hand.F2.Compose.Bridge.CcvHlb278R
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR
import ConLecheX86.Hand.F2.Prove.F11.CcvEight158R
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Arms (resolveAt resolveAtR)
open ConLecheX86.F2.Prove.F9.Arms (CcvI calleeNeed)
open ConLecheX86.F2.Prove.F11 (TierI CcvFacts CcvFactsR)

namespace ConLecheX86.F2.Compose.Supply.CcvAllCap

variable [XHost]

/-- **The `has_loose_bvar_in` premise of `ccvIC_meets`**, from the reader's contract and the equation `hhlb`
between the tier's `hlb` parameter and the walk the code runs. -/
theorem hlbW_all_cap (T : TierI) (K : ColdI T.core) (hlb : Store → Handle → Bool)
    (hf : CcvFactsR T K hlb) (L : ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView T.V)
    (hhlb : ∀ (st : Store) (e : Handle) (b : Bool),
      looseBVarInS st 4294967295 e 0 = some b → hlb st e = b)
    (hc : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in")) :
    ∀ cap, (CcvI.hlbW (T.toCcvR K hlb hf cap)).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in") :=
  fun cap => ConLecheX86.F2.Compose.Bridge.CcvHlb278.hlbW_of_readCR T K hlb hf cap L hhlb hc

/-! ## `hhlb` where the tier's `hlb` is the walk itself -/

omit [XHost] in
/-- **`hhlb` holds by computation at `fun st h => (looseBVarInS st (2 ^ 32 - 1) h 0).getD true`.** Where the
walk answers `some b` the default `true` is not taken, so the tier's parameter is the walk's answer. -/
theorem hhlb_getD :
    ∀ (st : Store) (e : Handle) (b : Bool),
      looseBVarInS st 4294967295 e 0 = some b →
        (fun (st : Store) (h : Handle) => (looseBVarInS st (2 ^ 32 - 1) h 0).getD true) st e = b := by
  intro st e b h
  show (looseBVarInS st (2 ^ 32 - 1) e 0).getD true = b
  rw [show (2 ^ 32 - 1 : Nat) = 4294967295 from rfl, h]
  rfl

/-- **The `has_loose_bvar_in` premise of `ccvIC_meets` with no side condition**, at the `hlb` that is the walk
itself: only the reader's contract is left. -/
theorem hlbW_all_cap_getD (T : TierI) (K : ColdI T.core)
    (hf : CcvFactsR T K (fun st h => (looseBVarInS st (2 ^ 32 - 1) h 0).getD true))
    (L : ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView T.V)
    (hc : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in")) :
    ∀ cap, (CcvI.hlbW (T.toCcvR K (fun st h => (looseBVarInS st (2 ^ 32 - 1) h 0).getD true) hf cap)).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in") :=
  hlbW_all_cap T K (fun st h => (looseBVarInS st (2 ^ 32 - 1) h 0).getD true) hf L hhlb_getD hc

end ConLecheX86.F2.Compose.Supply.CcvAllCap
