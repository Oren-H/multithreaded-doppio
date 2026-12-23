import ConLecheX86.F2.Prove.F10.FrVLift
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Supply.FrVMakers
import ConLecheX86.F2.Prove.F10.BiInit.Defs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F10.FrMain (frV mkVC_frV)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs BiMakers0)
open ConLecheX86.F2.Compose.Supply.FrVMakers (frKeep_one)

namespace ConLecheX86.F2.Compose.Supply.PartFront

variable [XHost]

/-- **A maker's promise on fewer fresh words**: `mkVC2` with fresh words `fw` met gives it with any `fw'` among
them. -/
theorem mkVC_fw_sub {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw fw' : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop} (hfw : ∀ w ∈ fw', w ∈ fw)
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 V need model fw' E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  refine ⟨⟨y.st, y.img, y.vi⟩, emp, ?_, hargs, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · show _ ⊢ _ ∗ emp
    rw [sepConj_emp]
    exact entails_refl _
  · intro s
    show _ ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, _
    simp only [mkVC2, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmod, hso', hvo', hva', hgr, hfr, hpz⟩ => ?_
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' ?_))
    refine entails_trans ?_
      (SepProp.pure_intro ⟨hmod, hso', hvo', hva', hgr, fun w hw => hfr w (hfw w hw), hpz⟩)
    rw [sepConj_emp]
    exact entails_refl _

theorem mk_nanon_frV {T : BiTabs} (hmk : BiMakers0 T) (dg : Nat) :
    (ConLecheX86.F2.Prove.F10.ResetIds.mkNAnonVC (frV T)).Meets dg (Kraken.Labels.label! "st_mk_nanon") :=
  ConLecheX86.Compose.Bridge.B11.meets_any
    (mkVC_fw_sub (fw := [2]) (fw' := []) (fun _ h => by simp at h)
      (mkVC_frV hmk.nanon
        (frKeep_one (fun _ => .n .anonymous) (fun _ _ => rfl)
          (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))))
    dg

theorem mk_lzero_frV {T : BiTabs} (hmk : BiMakers0 T) (dg : Nat) :
    (ConLecheX86.F2.Prove.F10.ResetIds.mkLZeroVC (frV T)).Meets dg (Kraken.Labels.label! "st_mk_lzero") :=
  ConLecheX86.Compose.Bridge.B11.meets_any
    (mkVC_fw_sub (fw := [2]) (fw' := []) (fun _ h => by simp at h)
      (mkVC_frV hmk.lzero
        (frKeep_one (fun _ => .l .zero) (fun _ _ => rfl)
          (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))))
    dg

end ConLecheX86.F2.Compose.Supply.PartFront
