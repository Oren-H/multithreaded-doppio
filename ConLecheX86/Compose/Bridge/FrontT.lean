import ConLecheX86.Compose.Bridge.LimbT
import ConLecheX86.Prove.F10.BiInit.Whole
import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F10.BiInit.MakerModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.BiInit (BiTabs BiMakers wholeT)
open ConLecheX86.Prove.F10.FrMain (frV)

namespace ConLecheX86.Compose.Bridge

/-- The limb space's size in words at the front: `C_LIMB / 8` (the layout's `S_LIMB_CAP`). -/
abbrev frontNL : Nat := ConLecheX86.Model.Layout.C_LIMB / 8

variable [XHost]

/-- **The front's tables**: the store's other tables `storeT` with the limb space at
`limbW S` (`S + W_LIMB`), `C_LIMB / 8` words. It is the front's tier because the parse writes limbs
(`nat_from_dec`); `BiInit.wholeT` has no limb cells, and a front stated there cannot be supplied with `pg_line`. -/
def frontT : BiTabs where
  V := limbT storeT ConLecheX86.Prove.View.limbW frontNL
  flag := fun hn hok hv => ⟨wholeT.flag hn hok hv.1, hv.2⟩

omit [XHost] in
theorem limb_out (A B L E : SepProp) : (A ∗ ((B ∗ L) ∗ E)) = ((A ∗ (B ∗ E)) ∗ L) := by
  rw [sepConj_assoc A (B ∗ E) L, sepConj_right_comm B E L]

/-- **A maker over `V` is a maker over `limbT V lb nl`**: the maker writes no limb word, so the limb cells are a
frame. The ghost's limb list comes back unchanged, with its length (`ok`) and its access fact (`acc`), which the
call's own `args` and `acc` hold. -/
theorem mkVC_limbT {V : Tables} (lb : BitVec 64 → BitVec 64) (nl : Nat)
    {need : Store → StoreImg → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat}
    {E : MachineData → SepProp} {eacc : MachineData → Prop} {d : Nat} {e : Int64}
    (hm : (mkVC V need model fw E eacc).Meets d e) :
    (mkVC (limbT V lb nl) need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hv, hlen⟩, hneed⟩ := hargs
  obtain ⟨hsa, ⟨hva, hwr⟩, hea⟩ := hacc
  refine ⟨⟨y.st, y.img, y.vi.1⟩, LimbAt t.noMem.regs.r14.toBitVec (lb t.noMem.regs.r14.toBitVec) y.vi.2,
    ?_, ⟨hso, hv, hneed⟩, ⟨hsa, hva, hea⟩, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · show (StoreCells _ _ y.img ∗ ((V.cells _ y.vi.1 ∗ LimbAt _ _ y.vi.2) ∗ E _)) ⊢
      (StoreCells _ _ y.img ∗ (V.cells _ y.vi.1 ∗ E _)) ∗ LimbAt _ _ y.vi.2
    rw [limb_out]
    exact entails_refl _
  · intro s
    simp only [mkVC]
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
    show (StoreCells _ _ img' ∗ ((V.cells _ vi' ∗ LimbAt _ _ y.vi.2) ∗ E _)).holds hp
    rw [limb_out]
    exact hh

end ConLecheX86.Compose.Bridge
