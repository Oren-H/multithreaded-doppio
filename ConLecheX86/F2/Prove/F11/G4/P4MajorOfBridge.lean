import ConLecheX86.F2.Prove.F11.G4.P4Expect
import ConLecheX86.Prove.F11.G4.P4RoomBound
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P4Expect

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P4

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

/-- **The return memory of `majorOfC` is that of `majorOfCE`**: the IbRoom's top cell beside `out` gives the bound. -/
theorem majorOfC_post_ent (nd : Nat) (a : IArgs T G4T.IbTargetMajorOf.Args) (t s : MachineData) :
    (ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.majorOfC T L nd).post a t s ⊢ (majorOfCE T L nd).post a t s := by
  intro h hh
  obtain ⟨v, σ', x', φ', rt', hh⟩ := hh
  refine ⟨v, σ', x', φ', rt', ?_⟩
  dsimp only at hh ⊢
  rw [pure_sepConj] at hh ⊢
  obtain ⟨hf, hm⟩ := hh
  refine ⟨hf, ?_⟩
  by_cases hb : a.rt.toNat + 64 ≤ rt'.toNat
  · refine (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left ?_))))) h hm
    intro h' hh'
    show (ConLecheX86.Prove.F11.G4.P4.outE a.a v s a.rt rt').holds h'
    unfold ConLecheX86.Prove.F11.G4.P4.outE
    rw [pure_sepConj]
    exact ⟨hb, hh'⟩
  · exact absurd hm (Never.right (Never.right (Never.split (x := a.S + 944#64)
      (Owns.right (Owns.left (Owns.cell64 _ _)))
      (Owns.right (Owns.left (out_owns hb hf.1.2.2.2.2.2.2.2.2.1 _))))) h)

theorem majorOfCE_of_majorOfC {nd d : Nat} {e : Int64} (hc : (ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.majorOfC T L nd).Meets d e) :
    (majorOfCE T L nd).Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) (hc x R ra t hcall hargs hacc hstk)
  rcases hst with ⟨h1, ⟨hrsp, hdf, hsv, hm⟩, hk, hres⟩ | h2
  · refine Or.inl ⟨h1, ⟨hrsp, hdf, hsv, ?_⟩, hk, hres⟩
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h' => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun m hm' => Satisfies.mono (sepConj_mono_left (majorOfC_post_ent T L nd x t.noMem st.data.noMem)) hm') h') hm
  · exact Or.inr h2

end ConLecheX86.F2.Prove.F11.G4.P4
