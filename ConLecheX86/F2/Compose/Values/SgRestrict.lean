import ConLecheX86.Hand.F2.Compose.Values.ArmsGeoR
import ConLecheX86.Prove.F9.ArmX193
import X86WP.Mech.Conseq

open Kraken.X64

open Std Std.ExtHashMap X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms (ArmsIR)
open ConLecheX86.Prove.F9.Decl (KArgs Gated)
open ConLecheX86.Prove.F9.ArmX (kindXC gateXC)
open ConLecheX86.Compose.Values.ArmsGeo (meets_of_map meets_of_family)
open ConLecheX86.F2.Compose.Values.ArmsGeo (restrictLoR)

namespace ConLecheX86.F2.Compose.Values.SgRestrict

variable [XHost] (A : ArmsIR)

/-- A call's ghost at a restriction read at `A`. -/
def ofK (G1 : A.G → Prop) (h1 : ∀ σ g σ' g', A.Grows σ g σ' g' → G1 g → G1 g')
    (x : KArgs (restrictLoR A G1 h1).toIface) : KArgs A.toIface :=
  ⟨x.S, x.B, x.d, x.σ, x.g, x.k, x.r, x.lo⟩

/-- A call's ghost at `A` read at a restriction. -/
def toK (G1 : A.G → Prop) (h1 : ∀ σ g σ' g', A.Grows σ g σ' g' → G1 g → G1 g')
    (x : KArgs A.toIface) : KArgs (restrictLoR A G1 h1).toIface :=
  ⟨x.S, x.B, x.d, x.σ, x.g, x.k, x.r, x.lo⟩

/-- **A kind's contract at a restriction** from its value at `A`. -/
theorem kind_restrict (G1 : A.G → Prop) (h1 : ∀ σ g σ' g', A.Grows σ g σ' g' → G1 g → G1 g') {tg : Option Nat}
    {d : Nat} {e : Int64} (h : (kindXC A.toIface tg).Meets d e) :
    (kindXC (restrictLoR A G1 h1).toIface tg).Meets d e :=
  meets_of_map (c := kindXC (restrictLoR A G1 h1).toIface tg) (c' := kindXC A.toIface tg) (ofK A G1 h1)
    (fun _ _ => rfl) (fun _ _ _ _ _ hs => hs)
    (fun x t hx => by
      obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, a11⟩ := hx
      exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9.1, a10⟩, a11⟩)
    (fun _ _ hs => hs) h

/-- What an accepted pass of the gates leaves, at a restriction and at `A`. -/
theorem gated_of {G1 : A.G → Prop} {h1 : ∀ σ g σ' g', A.Grows σ g σ' g' → G1 g → G1 g'} {S B : BitVec 64}
    {r : A.toIface.P.Rec} {σ : A.toIface.P.St} {g : A.toIface.G}
    {p : (A.toIface.P.St × A.toIface.G) × (A.toIface.P.St × A.toIface.G)}
    (h : Gated (restrictLoR A G1 h1).toIface S B r σ g p) : Gated A.toIface S B r σ g p :=
  ⟨h.before, h.kind, h.after, h.grow1, h.grow2, h.grow, h.top, h.inv⟩

variable {ι : Type} (Gk : ι → A.G → Prop) (hk : ∀ i σ g σ' g', A.Grows σ g σ' g' → Gk i g → Gk i g')
  (hall : ∀ g, ∃ i, Gk i g)

include hall in
/-- **`decl_gate` at `A`** from its values at every restriction. -/
theorem gate_restrict {d : Nat} {e : Int64} (h : ∀ i, (gateXC (restrictLoR A (Gk i) (hk i)).toIface).Meets d e) :
    (gateXC A.toIface).Meets d e := by
  refine meets_of_family (c := gateXC A.toIface) (fun i => gateXC (restrictLoR A (Gk i) (hk i)).toIface)
    (fun i => toK A (Gk i) (hk i)) (fun _ _ _ => rfl) ?_ ?_ (fun _ _ _ hs => hs) h
  · intro i x R ra t st ho
    rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hkp, hr⟩ | he
    · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
        (fun _ h => SepProp.Satisfies.mono (sepConj_mono_left (sepConj_mono_left ?_)) h) h) hmem⟩, hkp, hr⟩
      refine sepExists_elim fun p => ?_
      refine Entails.trans ?_ (sepExists_intro (P := fun p =>
        ⌜Gated A.toIface x.S x.B x.r x.σ x.g p⌝ ∗
          (ConLecheX86.Prove.F9.Decl.Cells A.toIface x.S x.B x.d p.2.1 p.2.2 ∗
            ConLecheX86.Prove.F9.Decl.StackCells x.lo t.noMem)) p)
      refine sepConj_mono_left ?_
      intro hh hp
      exact ⟨hp.1, gated_of A hp.2⟩
    · exact Or.inr he
  · intro x t hx
    obtain ⟨i, hi⟩ := hall x.g
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hx
    exact ⟨i, a1, a2, a3, a4, a5, a6, a7, a8, ⟨a9, hi⟩, a10⟩

end ConLecheX86.F2.Compose.Values.SgRestrict
