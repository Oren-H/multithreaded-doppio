import ConLecheX86.F2.FlushCone.Cap16.PromoteMemoT
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoMakers
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (WalkCells)

namespace ConLecheX86.F2.Prove.Cap16

variable [XHost]

/-- **A maker over `V` is a maker over `memT V`**, when its model is one `internC2`. -/
theorem mkVC_mem {V : Tables2} {src : Store} {gen : BitVec 32} {wb : BitVec 64}
    {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop}
    (hmodel : ∀ st t h st', model st t = some (h, st') → ∃ v, st.internC2 v = some (h, st'))
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 (memT V src gen wb) need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  rintro ⟨st, img, vi, ws⟩ t _ _ ⟨hso, ⟨hvo, hlen, hst, hmem⟩, hneed⟩ ⟨hsa, ⟨hva, hwa⟩, hea⟩ _
  refine ⟨⟨st, img, vi⟩, WalkCells t.noMem.regs.r14.toBitVec gen wb ws, ?_, ⟨hso, hvo, hneed⟩, ⟨hsa, hva, hea⟩, ?_,
    fun _ _ => trivial, fun _ _ he => he⟩
  · show StoreCells2 _ _ img ∗ (V.cells _ vi ∗ WalkCells _ gen wb ws) ∗ E _ ⊢
      (StoreCells2 _ _ img ∗ V.cells _ vi ∗ E _) ∗ WalkCells _ gen wb ws
    exact Entails.of_eq (by ac_rfl)
  · intro s
    show _ ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img × List (BitVec 64), _
    simp only [mkVC2, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmod, hso', hvo', hva', hgr, hfr⟩ => ?_
    obtain ⟨v, hint⟩ := hmodel _ _ _ _ hmod
    have hmem' := hmem.mono fun _ _ he => PromoEnt.internC2 hso.wf hint he
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right (vi', ws) ?_))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hmod, hso', ⟨hvo', hlen, hst, hmem'⟩, ⟨hva', hwa⟩, hgr, hfr⟩)
    show (StoreCells2 _ _ img' ∗ V.cells _ vi' ∗ E _) ∗ WalkCells _ gen wb ws ⊢
      StoreCells2 _ _ img' ∗ (V.cells _ vi' ∗ WalkCells _ gen wb ws) ∗ E _
    exact Entails.of_eq (by ac_rfl)

/-- **The makers `cap_promote_go` calls, over the family with the memo**, from the makers over `V`. -/
theorem Makers.mem {V : Tables2} (h : Makers V) (src : Store) (gen : BitVec 32) (wb : BitVec 64) :
    Makers (memT V src gen wb) where
  nanon := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.nanon
  lzero := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.lzero
  app := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.app
  lam := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.lam
  pi := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.pi
  bvar := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.bvar
  fvar := mkVC_mem (fun _ t _ _ hm => ⟨.e (.fvar t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat),
    (Store.internC2_fixed rfl).trans (ConLecheX86.Link.mkFVar2_ok hm).2⟩) h.fvar
  sort := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.sort
  const := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.const
  letE := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.letE
  proj := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.proj
  natLit := fun lr => mkVC_mem (fun _ _ _ _ hm => ⟨_, hm⟩) (h.natLit lr)
  strLit := fun lr => mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) (h.strLit lr)
  byteLit := fun lr => mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) (h.byteLit lr)
  lsucc := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.lsucc
  lmax := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.lmax
  limax := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.limax
  lparam := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.lparam
  nstr := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.nstr
  nnum := mkVC_mem (fun _ _ _ _ hm => ⟨_, (Store.internC2_fixed rfl).trans hm⟩) h.nnum
  llist := fun hs => mkVC_mem (fun _ _ _ _ hm => ⟨.ls _, hm⟩) (h.llist hs)
  bignat := fun lr ls => mkVC_mem (fun _ _ _ _ hm => ⟨_, hm⟩) (h.bignat lr ls)
  internStr := fun y => mkVC_mem (fun _ _ _ _ hm => ⟨.s _, hm⟩) (h.internStr y)
  decl := fun st img vi hv => h.decl st img vi.1 hv.1
  payload := fun st img vi hv => h.payload st img vi.1 hv.1

end ConLecheX86.F2.Prove.Cap16
