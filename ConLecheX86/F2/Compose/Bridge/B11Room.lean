import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Prove.Store.AppKeepGen
import ConLecheX86.F2.Prove.Store.MakersVRC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Compose.Bridge.B11 (meets_any pre_shuffle post_shuffle)
open ConLecheX86.F2.Prove.Store (GenMadeRPost2 mkVRC2 AppKeep)

namespace ConLecheX86.F2.Compose.Bridge.B11

variable [XHost]

/-- **`mkVC_of_genMaker` with T_APP's room.** -/
theorem mkVRC_of_genMaker {V : Tables2} (G : GenPart V) {β : Type} {c : Contract β}
    {need : Store → StoreImg2 → MachineData → Prop} {model : Store → MachineData → Option (Handle × Store)}
    {fw : List Nat} {E : MachineData → SepProp} {eacc : MachineData → Prop}
    (v : MachineData → Node) (mk : Store → StoreImg2 → GenImg → MachineData → β)
    (pad : Store → StoreImg2 → MachineData → MachineData → Nat)
    (hmodel : ∀ st t h st', model st t = some (h, st') → GenMake st (v t) h st')
    (hgen : ∀ t, inGen (v t) = true)
    (hpre : ∀ st img g t, (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗
      GenCells t.regs.r14.toBitVec g) ∗ E t ⊢ c.pre (mk st img g t) t)
    (hargs : ∀ st img g t, GenImgsOK2 st img g → need st img t → c.args (mk st img g t) t)
    (hacc : ∀ st img g t, StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img → GenAcc g → eacc t →
      c.acc (mk st img g t) t)
    (hpost : ∀ st img g t s, c.post (mk st img g t) t s ⊢
      GenMadeRPost2 (model st t) img g fw (pad st img t s) t s ∗ E t)
    (hends : ∀ x t a s, c.ends x t a s → MakerEnds t a s)
    (hpz : ∀ st img (t s : MachineData) st' img', StoreImgOK2 st img →
      model st t = some (s.regs.rax.toBitVec.toNat, st') → Grow2 img img' → Pad02 img img' (pad st img t s) →
      Store.PadsOK2 st img.us → Store.PadsOK2 st' img'.us)
    {d : Nat} {e : Int64} (hm : c.Meets d e) :
    (mkVRC2 V need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs' hacc' _
  obtain ⟨hso, hvok, hneed⟩ := hargs'
  obtain ⟨hsa, hva, hea⟩ := hacc'
  obtain ⟨hgo, hpo⟩ := G.ok hvok
  refine ⟨mk y.st y.img (G.gen y.vi) t.noMem, G.fr t.noMem.regs.r14.toBitVec y.vi, ?_,
    hargs _ _ _ _ ⟨hso, hgo, hpo⟩ hneed, hacc _ _ _ _ hsa (G.acc hva) hea, ?_, fun _ _ => trivial, ?_⟩
  · show StoreCells2 _ _ y.img ∗ V.cells _ y.vi ∗ E t.noMem ⊢ _
    refine entails_trans (sepConj_mono_right (sepConj_mono_left (G.cells _ y.vi))) ?_
    rw [pre_shuffle]
    exact sepConj_mono_left (hpre _ _ _ _)
  · intro s
    refine entails_trans (sepConj_mono_left (hpost _ _ _ _ s)) ?_
    dsimp only [mkVRC2, mkVC2]
    simp only [GenMadeRPost2, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun g' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun ⟨hint, hso', hgo', hpo', hgr, hgb, hgl, hfr, hpad, hak⟩ => ?_
    refine entails_trans ?_ (sepExists_intro st')
    refine entails_trans ?_ (sepExists_intro img')
    refine entails_trans ?_ (sepExists_intro (G.upd y.vi g'))
    refine entails_trans ?_ (pure_intro ⟨hint, hso',
      G.made hvok hso (hgen _) (hmodel _ _ _ _ hint) hso' hgo' hpo' hgr hgb hgl (hpz _ _ _ _ _ _ hso hint hgr hpad),
      G.upd_acc hva hgb hgl, hgr, hfr,
      hpz _ _ _ _ _ _ hso hint hgr hpad, hak⟩)
    refine sepConj_mono_right ?_
    rw [post_shuffle]
    exact sepConj_mono_left (G.upd_cells _ _ _)
  · intro a s he
    obtain ⟨⟨_, h14, h15, hdf, hk⟩, ha, hsp⟩ := hends _ _ _ _ he
    exact ⟨ha, hsp, h14, h15, hdf, hk⟩

/-- **`st_mk_nstr`** in the tables' form with T_APP's room, at every reservation. -/
theorem mkNStrVRC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.mkNStrRC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkNStrVRC V).Meets d e := by
  refine mkVRC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.mkNStrRC)
    (fun t => .n (.str t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (fun _ _ _ _ _ _ hok e hg hp => Store.PadsOK2.intern2_ok hok e hg hp)
    (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2, rfl, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_nnum`** in the tables' form with T_APP's room, at every reservation. -/
theorem mkNNumVRC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.mkNNumRC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkNNumVRC V).Meets d e := by
  refine mkVRC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.mkNNumRC)
    (fun t => .n (.num t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (fun _ _ _ _ _ _ hok hm hg hp => Store.PadsOK2.intern2_ok hok hm hg hp)
    (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn, rfl, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_const`** in the tables' form with T_APP's room, at every reservation. -/
theorem mkConstVRC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.mkConstRC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkConstVRC V).Meets d e := by
  refine mkVRC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.mkConstRC)
    (fun t => .e (.const t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (padsZero_fixed fun _ _ _ _ hi => hi) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2.1, hn.2.2, rfl, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_intern_str`** in the tables' form with T_APP's room, at every reservation and string `x`. -/
theorem internStrVRC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.internStrRC.Meets 0 e)
    {d : Nat} (x : String) : (ConLecheX86.F2.Prove.Store.internStrVRC V x).Meets d e := by
  refine mkVRC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.internStrRC)
    (fun _ => .s x)
    (fun st img g _ => ⟨st, img, g, x, (utf8Bytes x).map UInt8.toBitVec⟩)
    (fun _ img _ _ => placeU img.top (.s x))
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) ?_ (meets_any h d)
  · intro _ _ _ _ hi; exact GenMake.of_internC2 hi
  · intro _; rfl
  · intro _ _ _ _; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, rfl, hn⟩
  · intro _ _ _ _ hs hg he; exact ⟨hs, hg, he⟩
  · intro _ _ _ _ _; exact entails_refl _
  · intro st img t s st' img' hok hm hg hpad
    exact Store.PadsOK2.internC2_ok hok rfl hm hg hpad

end ConLecheX86.F2.Compose.Bridge.B11
