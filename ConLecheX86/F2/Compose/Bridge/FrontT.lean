import ConLecheX86.Compose.Bridge.FrontT
import ConLecheX86.Compose.Bridge.LimbT
import ConLecheX86.F2.Compose.Bridge.LimbT
import ConLecheX86.Prove.F10.BiInit.Whole
import ConLecheX86.F2.Prove.F10.BiInit.Whole
import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-- **A maker over `V` is a maker over `limbT V lb nl`**: the maker writes no limb word, so the limb cells are a
frame. The ghost's limb list comes back unchanged, with its length (`ok`) and its access fact (`acc`), which the
call's own `args` and `acc` hold. -/
theorem mkVC_limbT {V : Tables2} (lb : BitVec 64 → BitVec 64) (nl : Nat)
    {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat}
    {E : MachineData → SepProp} {eacc : MachineData → Prop} {d : Nat} {e : Int64}
    (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.limbT V lb nl) need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hv, hlen⟩, hneed⟩ := hargs
  obtain ⟨hsa, ⟨hva, hwr⟩, hea⟩ := hacc
  refine ⟨⟨y.st, y.img, y.vi.1⟩, LimbAt t.noMem.regs.r14.toBitVec (lb t.noMem.regs.r14.toBitVec) y.vi.2,
    ?_, ⟨hso, hv, hneed⟩, ⟨hsa, hva, hea⟩, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · show (StoreCells2 _ _ y.img ∗ ((V.cells _ y.vi.1 ∗ LimbAt _ _ y.vi.2) ∗ E _)) ⊢
      (StoreCells2 _ _ y.img ∗ (V.cells _ y.vi.1 ∗ E _)) ∗ LimbAt _ _ y.vi.2
    rw [ConLecheX86.Compose.Bridge.limb_out]
    exact entails_refl _
  · intro s
    simp only [mkVC2]
    rw [sepExists_sepConj]
    refine sepExists_elim fun st' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun img' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun vi' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmod, hso', hv', hva', hg, hfr⟩ => ?_
    intro hp hh
    refine sepExists_intro st' hp (sepExists_intro img' hp (sepExists_intro (vi', y.vi.2) hp
      (pure_intro ⟨hmod, hso', ⟨hv', hlen⟩, ⟨hva', hwr⟩, hg, hfr⟩ hp ?_)))
    show (StoreCells2 _ _ img' ∗ ((V.cells _ vi' ∗ LimbAt _ _ y.vi.2) ∗ E _)).holds hp
    rw [ConLecheX86.Compose.Bridge.limb_out]
    exact hh

end ConLecheX86.F2.Compose.Bridge
