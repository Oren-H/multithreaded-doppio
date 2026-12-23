import ConLecheX86.Prove.F10.BiInit.Whole
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.GenKeep
import ConLecheX86.F2.Store.PadKeep2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.BiInit (genAcc_of_eq bvarAcc_of_eq ac_gen_post bi_node_of_decodeN)

namespace ConLecheX86.F2.Prove.F10.BiInit

variable [XHost]

/-! ## The view: store's `storeT2`, with FLAG's keep at unit `h + 5` -/

/-- FLAG keeps `storeT2.ok`: the bvar table and T_GEN's image are not in the arena; `PayloadOK2` does not read unit
`h + 5` of a name node. -/
theorem storeT_flag {st : Store} {img : StoreImg2} {vi : StoreTImg} {h : Handle} {w : BitVec 32}
    (hn : (st.decodeN h).isSome) (hok : StoreImgOK2 st img)
    (hv : BvarOK st vi.bv ∧ GenOKx st vi.gen ∧ PayloadOK2 st img.us) :
    BvarOK st vi.bv ∧ GenOKx st vi.gen ∧ PayloadOK2 st (img.us.set (h + 5) w) := by
  obtain ⟨nv, hnv⟩ := bi_node_of_decodeN hn
  exact ⟨hv.1, hv.2.1, hv.2.2.set_name2_unit hok.wf2 hnv (Or.inr rfl) w⟩

/-- **The whole state's other tables (`storeT2`), with FLAG's keep**, second form. -/
def wholeT : BiTabs where
  V := storeT2
  flag := fun hn hok hv => storeT_flag hn hok hv

/-! ## The lift of a maker's own contract to `mkVC2 storeT2` -/

/-- A T_GEN maker's end (`MakerEnds`) is `mkVC2`'s end. -/
theorem ends_of_maker {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop} (x : MkArgs2 V) {t s : MachineData} {a : Int64} (h : MakerEnds t a s) :
    (mkVC2 V need model fw E eacc).ends x t a s :=
  ⟨h.2.1, h.2.2, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩

/-- **The chunk makers' model keeps the bvar table** (second form): an `internC2` of a node that is not a bvar node
(a hit: the store, or its `padTop2`, whose nodes are the old ones; a miss: `addNode2`). -/
theorem bvarOK_of_internC2 {st st' : Store} {b : BvarImg} (hwf : st.WF) (hb : BvarOK st b) {v : Node}
    (hv : ∀ i, v ≠ .e (.bvar i)) {h : Handle} (hi : st.internC2 v = some (h, st')) : BvarOK st' b := by
  rcases Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact hb
  · exact ⟨hb.len, fun i hi hs => hb.sound i hi hs, fun g i hg => hb.complete g i hg⟩
  · have hX := ConLecheX86.Link.addNode2_ext hwf v
    refine ⟨hb.len, fun i hi hs => hX.node? (hb.sound i hi hs), fun g i hg => ?_⟩
    rw [ConLecheX86.Link.addNode2_node?] at hg
    split at hg
    · exact absurd (Option.some.inj hg) (hv i)
    · exact hb.complete g i hg

/-- **A hot maker's post (second form: the arena and the hot tables; a 12-byte node has no cache unit), framed with
the bvar table's and T_GEN's cells, is `mkVC2 storeT2`'s post** for a node `v` T_GEN does not hold and that is not
a bvar node: both tables are kept (`BvarOK.of_intern2`, `GenOKx.of_intern2_nonGen`, `PayloadOK2.of_intern_nonGen`). -/
theorem hotPost_lift {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {E : MachineData → SepProp}
    {eacc : MachineData → Prop} (x : MkArgs2 storeT2) {v : Node} {t s : MachineData}
    (hm : model x.st t = x.st.intern2 v) (hok : StoreImgOK2 x.st x.img)
    (hvok : BvarOK x.st x.vi.bv ∧ GenOKx x.st x.vi.gen ∧ PayloadOK2 x.st x.img.us)
    (hvg : inGen v = false) (hv : ∀ i, v ≠ .e (.bvar i)) (hacc : BvarAcc x.vi.bv ∧ GenAcc x.vi.gen) {F : SepProp}
    (hF : F = E t) :
    (∃∗ st' : Store, ∃∗ img' : StoreImg2,
      ⌜x.st.intern2 v = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ Grow2 x.img img'⌝ ∗
        StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img') ∗
      ((BvarCells t.regs.r14.toBitVec x.vi.bv ∗ GenCells t.regs.r14.toBitVec x.vi.gen) ∗ F) ⊢
      (mkVC2 storeT2 need model [] E eacc).post x t s := by
  subst hF
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun st' => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun img' => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun ⟨hm', hok', hgr⟩ => ?_
  have hwf := hok.wf
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right x.vi ?_))
  refine Entails.pure_right ⟨hm ▸ hm', hok', ⟨hvok.1.of_intern2 hwf hv hm',
    hvok.2.1.of_intern2_nonGen hwf hvg hm', hvok.2.2.of_intern_nonGen hok hvg hm' hgr⟩, hacc, hgr,
    fun w hw => absurd hw (List.not_mem_nil), Store.PadsOK2.hot_ok hok hvg hv hm' hgr⟩ ?_
  exact Entails.refl _

end ConLecheX86.F2.Prove.F10.BiInit
