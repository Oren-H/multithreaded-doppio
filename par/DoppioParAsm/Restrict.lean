import ConLecheX86.F2.Compose.Values.SgRestrict
import DoppioParAsm.Gate

/-!
# `decl_gate` with the counter, from every restriction of the view

The release proves its string gates at restrictions of the arms' view, one for every place where the pinned constants may
lie (`SgRestrict.lean`). The same for `decl_gate` with the counter: from `decl_kind` at the view to every restriction, and
from every restriction back to the view.
-/

open Kraken.X64

open Std Std.ExtHashMap X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms (ArmsIR)
open ConLecheX86.Prove.F9.Decl (KArgs Gated)
open ConLecheX86.Prove.F9.ArmX (kindXC gateXC)
open ConLecheX86.Compose.Values.ArmsGeo (meets_of_map meets_of_family)
open ConLecheX86.F2.Compose.Values.ArmsGeo (restrictLoR)

namespace Doppio.Par

variable [XHost] (A : ArmsIR) (rec : A.toIface.P.Rec → WM A.toIface.P.St Unit) (hb : BasisStable A.toIface rec)

/-- **`decl_kind` with the counter at a restriction**, from its value at `A`. -/
theorem kind_restrict_cnt (G1 : A.G → Prop) (h1 : ∀ σ g σ' g', A.Grows σ g σ' g' → G1 g → G1 g') {tg : Option Nat}
    {d : Nat} {e : Int64} (h : (kindXC (cntI A.toIface rec hb) tg).Meets d e) :
    (kindXC (cntI (restrictLoR A G1 h1).toIface rec hb) tg).Meets d e :=
  meets_of_map (c := kindXC (cntI (restrictLoR A G1 h1).toIface rec hb) tg) (c' := kindXC (cntI A.toIface rec hb) tg)
    (fun x => ⟨x.S, x.B, x.d, x.σ, x.g, x.k, x.r, x.lo⟩)
    (fun _ _ => rfl) (fun _ _ _ _ _ hs => hs)
    (fun x t hx => by
      obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, a11⟩ := hx
      exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9.1, a10⟩, a11⟩)
    (fun _ _ hs => hs) h

/-- What an accepted pass of the gates leaves, at a restriction and at `A`. -/
theorem gated_of_cnt {G1 : A.G → Prop} {h1 : ∀ σ g σ' g', A.Grows σ g σ' g' → G1 g → G1 g'} {S B : BitVec 64}
    {r : A.toIface.P.Rec} {σ : A.toIface.P.St × BitVec 64} {g : A.toIface.G}
    {p : ((A.toIface.P.St × BitVec 64) × A.toIface.G) × ((A.toIface.P.St × BitVec 64) × A.toIface.G)}
    (h : Gated (cntI (restrictLoR A G1 h1).toIface rec hb) S B r σ g p) : Gated (cntI A.toIface rec hb) S B r σ g p :=
  ⟨h.before, h.kind, h.after, h.grow1, h.grow2, h.grow, h.top, h.inv⟩

variable {ι : Type} (Gk : ι → A.G → Prop) (hk : ∀ i σ g σ' g', A.Grows σ g σ' g' → Gk i g → Gk i g')
  (hall : ∀ g, ∃ i, Gk i g)

include hall in
/-- **`decl_gate` with the counter at `A`** from its values at every restriction. -/
theorem gate_restrict_cnt {d : Nat} {e : Int64}
    (h : ∀ i, (gateXC (cntI (restrictLoR A (Gk i) (hk i)).toIface rec hb)).Meets d e) :
    (gateXC (cntI A.toIface rec hb)).Meets d e := by
  refine meets_of_family (c := gateXC (cntI A.toIface rec hb))
    (fun i => gateXC (cntI (restrictLoR A (Gk i) (hk i)).toIface rec hb))
    (fun i x => ⟨x.S, x.B, x.d, x.σ, x.g, x.k, x.r, x.lo⟩) (fun _ _ _ => rfl) ?_ ?_ (fun _ _ _ hs => hs) h
  · intro i x R ra t st ho
    rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hkp, hr⟩ | he
    · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
        (fun _ h => SepProp.Satisfies.mono (sepConj_mono_left (sepConj_mono_left ?_)) h) h) hmem⟩, hkp, hr⟩
      refine sepExists_elim fun p => ?_
      refine Entails.trans ?_ (sepExists_intro (P := fun p =>
        ⌜Gated (cntI A.toIface rec hb) x.S x.B x.r x.σ x.g p⌝ ∗
          (ConLecheX86.Prove.F9.Decl.Cells (cntI A.toIface rec hb) x.S x.B x.d p.2.1 p.2.2 ∗
            ConLecheX86.Prove.F9.Decl.StackCells x.lo t.noMem)) p)
      refine sepConj_mono_left ?_
      intro hh hp
      exact ⟨hp.1, gated_of_cnt A rec hb hp.2⟩
    · exact Or.inr he
  · intro x t hx
    obtain ⟨i, hi⟩ := hall x.g
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hx
    exact ⟨i, a1, a2, a3, a4, a5, a6, a7, a8, ⟨a9, hi⟩, a10⟩

end Doppio.Par

#print axioms Doppio.Par.kind_restrict_cnt
#print axioms Doppio.Par.gate_restrict_cnt
