import ConLecheX86.F2.Compose.Bridge.CcvAllLP278
import ConLecheX86.F2.Prove.F11.CcvBridgeE
import ConLecheX86.Prove.F11.StreamRecs
import ConLecheX86.Prove.F11.Nest.EForm
import AsmRead
import Kraken.X64.Parser
import X86WP.Policy
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Compose.Bridge.WalkFuelK (ent_of_eq)
open ConLecheX86.Prove.F9.Arms (resZ pureChk calleeNeed)
open ConLecheX86.Prove.F9.Lp (names PsOK)
open ConLecheX86.Prove.F1.Decl (u32At lpsWords)
open ConLecheX86.Compose.Bridge.RefineRes (meets_refine_res)
open ConLecheX86.Compose.Bridge.CcvArmsB.AllLP (pvOf tailOf pvOf_length names_pv psOK_pv u32At_slice
  resZ_of_toNat)
open ConLecheX86.Compose.Bridge.CcvAllLP278 (sliceRO_split)
open ConLecheX86.F2.Compose.Bridge.CcvAllLP278 (pure_of_satF)

namespace ConLecheX86.F2.Compose.Bridge.CcvAllLpWE191

variable {L2 : ConLecheX86.Model.Lim2}

variable [XHost]

theorem q_of_satE (T : ConLecheX86.F2.Prove.F11.TierI) (K : ColdI T.core) (hlb : Store → Handle → Bool)
    (hf : ConLecheX86.F2.Prove.F11.CcvFactsR T K hlb) (cap : Nat) {α β : Type}
    (sig : ConLecheX86.F2.Prove.F9.Arms.CcvI.WSig (T.toCcvE K hlb hf cap) α β)
    (m' : ConLecheX86.F2.Prove.F9.Arms.CcvI.WArgs (T.toCcvE K hlb hf cap) α → Except Exit (β × DS T.core))
    {a : ConLecheX86.F2.Prove.F9.Arms.CcvI.WArgs (T.toCcvE K hlb hf cap) α} {t : MachineData} {R : SepProp}
    {mm : Mem 64}
    (h : mm ⊨ ((T.toCcvE K hlb hf cap).amW sig m').pre a t ∗ R) :
    ConLecheX86.F2.Prove.F11.CcvQ T a.S a.B a.d a.σ.core a.g.1 := by
  simp only [ConLecheX86.F2.Prove.F9.Arms.CcvI.amW, ConLecheX86.F2.Prove.F11.TierI.toCcvE,
    ConLecheX86.F2.Prove.F11.TierI.toCcvR, ConLecheX86.F2.Prove.F11.CcvW] at h
  rw [sepConj_assoc] at h
  exact pure_of_satF h

end ConLecheX86.F2.Compose.Bridge.CcvAllLpWE191
