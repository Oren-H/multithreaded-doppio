import ConLecheX86.Compose.Bridge.CcvAllLP278
import ConLecheX86.Compose.Bridge.WalkFuelK
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.LpsTier
import ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP
import ConLecheX86.F2.Prove.F9.LpTopC
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F11.CcvBridge
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Views2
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

namespace ConLecheX86.F2.Compose.Bridge.CcvAllLP278

variable {L2 : ConLecheX86.Model.Lim2}

def storeRestF (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

theorem pure_of_satF {φ : Prop} {P R : SepProp} {m : Mem 64} (h : m ⊨ (⌜φ⌝ ∗ P) ∗ R) : φ := by
  obtain ⟨hh, hp, -⟩ := h
  rw [sepConj_assoc, pure_sepConj] at hp
  exact (show φ ∧ _ from hp).1

variable [XHost]

theorem q_of_satF (T : ConLecheX86.F2.Prove.F11.TierI) (K : ColdI T.core) (hlb : Store → Handle → Bool)
    (hf : ConLecheX86.F2.Prove.F11.CcvFactsR T K hlb) (cap : Nat) {α β : Type}
    (sig : ConLecheX86.F2.Prove.F9.Arms.CcvI.WSig (T.toCcvR K hlb hf cap) α β)
    (m' : ConLecheX86.F2.Prove.F9.Arms.CcvI.WArgs (T.toCcvR K hlb hf cap) α → Except Exit (β × DS T.core))
    {a : ConLecheX86.F2.Prove.F9.Arms.CcvI.WArgs (T.toCcvR K hlb hf cap) α} {t : MachineData} {R : SepProp}
    {mm : Mem 64}
    (h : mm ⊨ ((T.toCcvR K hlb hf cap).amW sig m').pre a t ∗ R) :
    ConLecheX86.F2.Prove.F11.CcvQ T a.S a.B a.d a.σ.core a.g.1 := by
  simp only [ConLecheX86.F2.Prove.F9.Arms.CcvI.amW, ConLecheX86.F2.Prove.F11.TierI.toCcvR,
    ConLecheX86.F2.Prove.F11.CcvW] at h
  rw [sepConj_assoc] at h
  exact pure_of_satF h

end ConLecheX86.F2.Compose.Bridge.CcvAllLP278
