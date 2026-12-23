import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Store.PadsN2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Compose.Bridge.B11 (meets_any)

namespace ConLecheX86.F2.Compose.Bridge.B11

variable [XHost]

/-! ## The level and name makers (T_GEN nodes, fixed kinds) -/

/-- **`st_mk_lsucc`** in the tables form, second form, at every reservation. -/
theorem mkLSuccVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC)
    (fun t => .l (.succ t.regs.rdi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat⟩) (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (fun _ _ _ _ _ _ hok hm hg hp => Store.PadsOK2.intern2_ok hok hm hg hp) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_lmax`** in the tables form, second form, at every reservation. -/
theorem mkLMaxVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC)
    (fun t => .l (.max t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (fun _ _ _ _ _ _ hok hm hg hp => Store.PadsOK2.intern2_ok hok hm hg hp) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2, rfl, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_limax`** in the tables form, second form, at every reservation. -/
theorem mkLIMaxVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC)
    (fun t => .l (.imax t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (fun _ _ _ _ _ _ hok hm hg hp => Store.PadsOK2.intern2_ok hok hm hg hp) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2, rfl, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_lparam`** in the tables form, second form, at every reservation. -/
theorem mkLParamVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkLParamVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC)
    (fun t => .l (.param t.regs.rdi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat⟩) (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (fun _ _ _ _ _ _ hok hm hg hp => Store.PadsOK2.intern2_ok hok hm hg hp) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_nnum`** in the tables form, second form, at every reservation. -/
theorem mkNNumVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkNNum.mkNNumC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkNNumVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkNNum.mkNNumC)
    (fun t => .n (.num t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (fun _ _ _ _ _ _ hok hm hg hp => Store.PadsOK2.intern2_ok hok hm hg hp) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn, rfl, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-! ## `st_mk_bvar` (a bvar node: the bvar table's part of the view) -/

structure BvarPart (V : Tables2) where
  /-- The bvar table's image inside an image of the view. -/
  bv : V.Img → BvarImg
  /-- The view's other cells. -/
  fr : BitVec 64 → V.Img → SepProp
  cells : ∀ S i, V.cells S i ⊢ BvarCells S (bv i) ∗ fr S i
  ok : ∀ {st img i}, V.ok st img i → BvarOK st (bv i)
  acc : ∀ {S i}, V.acc S i → BvarAcc (bv i)
  /-- The image with the bvar table replaced. -/
  upd : V.Img → BvarImg → V.Img
  upd_cells : ∀ S i b, BvarCells S b ∗ fr S i ⊢ V.cells S (upd i b)
  made : ∀ {st st' : Store} {img img' : StoreImg2} {i : V.Img} {k : Nat} {h : Handle} {b' : BvarImg},
    V.ok st img i → StoreImgOK2 st img → st.mkBVar2 k = some (h, st') → StoreImgOK2 st' img' →
    BvarOK st' b' → b'.base = (bv i).base → Grow2 img img' →
    (ConLecheX86.Model.Store.PadsOK2 st img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us) →
    V.ok st' img' (upd i b')
  upd_acc : ∀ {S i b}, V.acc S i → b.base = (bv i).base → V.acc S (upd i b)

/-- **The bvar part of the whole store's tables** (`storeT2`: the bvar table and T_GEN), second form: T_GEN is the
frame; a bvar node is no T_GEN node, so T_GEN's view and the payload units are kept. -/
def bvarPartT : BvarPart storeT2 where
  bv i := i.bv
  fr S i := GenCells S i.gen
  cells S i := entails_refl _
  ok h := h.1
  acc h := h.1
  upd i b := { i with bv := b }
  upd_cells S i b := entails_refl _
  made {st st' img img' i k h b'} hok hso hint _ hb' _ hgr _ :=
    ⟨hb', hok.2.1.of_intern2_nonGen hso.wf rfl hint, PayloadOK2.of_intern_nonGen hok.2.2 hso rfl hint hgr⟩
  upd_acc {S i b} hacc hbb := by
    refine ⟨?_, hacc.2⟩
    show WrOK b.base (4 * 65536)
    rw [hbb]
    exact hacc.1

/-- **`st_mk_bvar`** in the tables form, second form, at every reservation, at every view with a bvar part. -/
theorem mkBVarVC_of_native {V : Tables2} (Bp : BvarPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets d e := by
  refine Contract.Meets.refine (meets_any h d) ?_
  intro y t _ _ hargs' hacc' _
  obtain ⟨hso, hvok, -⟩ := hargs'
  obtain ⟨hsa, hva, -⟩ := hacc'
  refine ⟨⟨y.st, y.img, Bp.bv y.vi, t.noMem.regs.rdi.toBitVec.toNat⟩, Bp.fr t.noMem.regs.r14.toBitVec y.vi, ?_,
    ⟨hso, Bp.ok hvok, rfl⟩, ⟨hsa, Bp.acc hva⟩, ?_, fun _ _ => trivial, ?_⟩
  · show StoreCells2 _ _ y.img ∗ V.cells _ y.vi ∗ emp ⊢ _
    rw [sepConj_emp]
    refine entails_trans (sepConj_mono_right (Bp.cells _ y.vi)) ?_
    rw [← sepConj_assoc]
    exact entails_refl _
  · intro s
    dsimp only [ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC, ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
    simp only [sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun b' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun ⟨hint, hso', hb', hgr, hbb, hfr, hpad⟩ => ?_
    have hpz := Store.PadsOK2.intern2_ok hso hint hgr hpad
    have hfw : ∀ w ∈ [2], Fresh02 y.img img' s.regs.rax.toBitVec.toNat w := by
      intro w hw
      rw [List.mem_singleton] at hw
      subst hw
      exact hfr
    refine entails_trans ?_ (sepExists_intro st')
    refine entails_trans ?_ (sepExists_intro img')
    refine entails_trans ?_ (sepExists_intro (Bp.upd y.vi b'))
    refine entails_trans ?_ (pure_intro ⟨hint, hso', Bp.made hvok hso hint hso' hb' hbb hgr hpz, Bp.upd_acc hva hbb,
      hgr, hfw, hpz⟩)
    refine sepConj_mono_right ?_
    rw [sepConj_emp]
    exact Bp.upd_cells _ _ _
  · intro a s he
    obtain ⟨⟨_, h14, h15, hdf, hk⟩, ha, hsp⟩ := he
    exact ⟨ha, hsp, h14, h15, hdf, hk⟩

/-- **`st_mk_bvar`** at the whole store's view `storeT2`, second form, at every reservation. -/
theorem mkBVarVC_of_native_T {e : Int64} (h : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkBVarVC storeT2).Meets d e :=
  mkBVarVC_of_native bvarPartT h

end ConLecheX86.F2.Compose.Bridge.B11
