import ConLecheX86.F2.Prove.F11.DgenRFc
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.RFc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen ConLecheX86.Prove.F11.Dgen.RFc

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen

variable [XHost] (T : TierI)

theorem inRO_rdok {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) (hacc : ROAcc R) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub (8 * o) (8 * rec.length) (by omega)
    · exact ih ⟨c', hc', o, rfl, hl, hr⟩ hacc.2

/-- **What `EntOK` gives at `P0`**: `genSig`'s records (`GenIn`), the store facts (`GenLive`) and the chunks'
access (`ROAcc`). -/
theorem entry_facts {nd : Nat} {made : K → IArgs T GA → G T → SepProp} {a : IArgs T GA}
    (h : EntOK T (P0 T nd made) a) :
    GenIn a.a.toGenA ∧ GenLive a.σ.store a.a.toGenA ∧ ROAcc a.a.R := by
  obtain ⟨s0, hargs, hacc⟩ := h
  exact ⟨hargs.2.2.1.1.2.2.2.2.2.2.1, hargs.2.2.1.1.2.2.2.2.2.2.2, hacc.2.2.1.1⟩

/-- **`xcells` at `P0`** (`Laws.xcells`). -/
theorem xcells_P0 {nd : Nat} {made : K → IArgs T GA → G T → SepProp} {a : IArgs T GA}
    (h : EntOK T (P0 T nd made) a) :
    ∃ (hdr mw rw : List (BitVec 64)) (X : SepProp),
      (P0 T nd made).sig.xcells a.a = (a.a.pa ↦₆₄ᵣ* hdr) ∗ (shMembers hdr ↦₆₄ᵣ* mw) ∗ (a.a.rdA ↦₆₄ᵣ* rw) ∗ X ∧
      hdr.length = shWords ∧ ShK a.a.p hdr ∧ MsTypes a.a.p mw ∧ ShLarge a.a.p hdr ∧ ShElim a.a.p hdr ∧
      RdOK a.a.pa (8 * shWords) ∧ RdOK (shMembers hdr) (8 * mw.length) ∧
      1 ≤ rw.length ∧ (hi32 rw 0).toNat = nCls T a ∧ RdOK a.a.rdA (8 * rw.length) := by
  obtain ⟨⟨⟨hdr, mw, cw, rs, hS⟩, ⟨rw, hrw, hlen4, -, hnc, -⟩, -⟩, -, hacc⟩ := entry_facts T h
  have hrw' : InRO a.a.R a.a.rdA rw := hrw
  have hph : RdOK a.a.pa (8 * shWords) := by
    have := inRO_rdok hS.hdrIn hacc
    rwa [hS.hlen] at this
  have hmt : MsTypes a.a.p mw := by
    unfold MsTypes
    exact ⟨hS.mlen, fun t ht => (hS.mem t ht).type⟩
  refine ⟨hdr, mw, rw, (P0 T nd made).sig.xcells a.a, ?_, hS.hlen, hS.k, hmt, hS.large, hS.elim, hph,
    inRO_rdok hS.mwIn hacc, by omega, hnc, inRO_rdok hrw' hacc⟩
  show ROCells a.a.R ∗ ROCells32 a.a.R32 ∗ a.a.b.cells =
    (a.a.pa ↦₆₄ᵣ* hdr) ∗ (shMembers hdr ↦₆₄ᵣ* mw) ∗ (a.a.rdA ↦₆₄ᵣ* rw) ∗
      (ROCells a.a.R ∗ ROCells32 a.a.R32 ∗ a.a.b.cells)
  apply SepProp.Entails.antisymm
  · refine SepProp.entails_trans (sepConj_mono_left (ro_take hS.hdrIn)) ?_
    refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take hS.mwIn))) ?_
    refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_left (ro_take hrw')))) ?_
    xent
  · refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give hS.hdrIn))
    refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (ro_give hS.mwIn)))
    refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (sepConj_mono_left (ro_give hrw'))))
    xent

/-- **`members_live` at `P0`** (`Laws.members_live`). -/
theorem members_live_P0 {nd : Nat} {made : K → IArgs T GA → G T → SepProp} {a : IArgs T GA}
    (h : EntOK T (P0 T nd made) a) :
    ∀ i (hi : i < a.a.p.members.length), LiveE a.σ.store (a.a.p.members[i]).cvT.type := by
  intro i hi
  obtain ⟨-, hL, -⟩ := entry_facts T h
  exact (hL.1.1 _ (List.getElem_mem hi)).1.1.2

/-- **`elim_live` at `P0`** (`Laws.elim_live`). -/
theorem elim_live_P0 {nd : Nat} {made : K → IArgs T GA → G T → SepProp} {a : IArgs T GA}
    (h : EntOK T (P0 T nd made) a) (_hl : a.a.p.large = true) : Leaf.LiveNm a.σ.store a.a.p.elim :=
  (entry_facts T h).2.1.2.2.2.1

/-- **`Laws` at `P0`** from the facts of `made` and the stack bound (the fields `made_step`, `made_ed`, `need`). -/
theorem laws_P0 (nd : Nat) (made : K → IArgs T GA → G T → SepProp) (a : IArgs T GA) (nFy nP nZ : Nat)
    (hstep : MadeStep T made a)
    (hed : ∀ (g : G T) (e : Handle) (σ' : RState) (x' : KImg T.V) (φ' : Nat), Prog T a .fc g →
      g.j = nCls T a → @structElimLevelF2 RState T.I a.a.p.elim a.a.p.large g.σ = .ok (e, σ') →
      g.σ.store.Ext σ'.store → made .fc a g ⊢ made .ed a (gEd T g e σ' x' φ'))
    (hneed : 128 + nFy ≤ nd + 128 ∧ 128 + nP ≤ nd + 128 ∧ 128 + nZ ≤ nd + 128) :
    Laws T (P0 T nd made) a nFy nP nZ where
  xcells := xcells_P0 T
  members_live := members_live_P0 T
  elim_live := elim_live_P0 T
  made_step := hstep
  made_ed := hed
  need := hneed

end ConLecheX86.F2.Prove.F11.Dgen.RFc
