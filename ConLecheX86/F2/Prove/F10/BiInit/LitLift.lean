import ConLecheX86.F2.Prove.F10.BiInit.LitT
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.View.RBitsIntern
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.View (intern2_fields internC2_fields)

namespace ConLecheX86.F2.Prove.F10.BiInit

/-- `LitResOK` reads the store's literal flags only. -/
theorem litResOK_of_fields {st st' : Store} {lr : BitVec 64}
    (h : st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes) (hl : LitResOK st lr) :
    LitResOK st' lr := by
  unfold LitResOK at hl ⊢
  rw [h.2.1, h.2.2]; exact hl

/-- **The view `T` with the literal word** `lr`. -/
def litT (T : BiTabs) (lr : BitVec 64) : BiTabs where
  V :=
    { Img := T.V.Img
      cells := fun S vi => T.V.cells S vi ∗ LitCell S lr
      ok := fun st img vi => T.V.ok st img vi ∧ LitResOK st lr
      acc := T.V.acc
      noro := fun S vi => SepProp.NoRO.sepConj (T.V.noro S vi) (SepProp.NoRO.pointsTo64 _ _) }
  flag := fun hn hok hv => ⟨T.flag hn hok hv.1, hv.2⟩

variable [XHost]

/-- **A maker over `T` that keeps the literal flags is a maker over `litT T lr`**: the literal word is a frame. -/
theorem mkVC2_litT {T : BiTabs} (lr : BitVec 64) {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop} {d : Nat} {e : Int64}
    (hk : ∀ st t h st', model st t = some (h, st') → LitResOK st lr → LitResOK st' lr)
    (hm : (mkVC2 T.V need model fw E eacc).Meets d e) :
    (mkVC2 (litT T lr).V need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hv, hl⟩, hneed⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi⟩, LitCell t.noMem.regs.r14.toBitVec lr, ?_, ⟨hso, hv, hneed⟩, hacc, ?_,
    fun _ _ => trivial, fun _ _ he => he⟩
  · show (StoreCells2 _ _ y.img ∗ ((T.V.cells _ y.vi ∗ LitCell _ lr) ∗ E _)) ⊢
      (StoreCells2 _ _ y.img ∗ (T.V.cells _ y.vi ∗ E _)) ∗ LitCell _ lr
    rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_comm (E _) (LitCell _ lr)]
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
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
      (Entails.pure_right ⟨hmod, hso', ⟨hv', hk _ _ _ _ hmod hl⟩, hva', hg, hfr⟩ ?_)))
    show (StoreCells2 _ _ img' ∗ (T.V.cells _ vi' ∗ E _)) ∗ LitCell _ lr ⊢
      StoreCells2 _ _ img' ∗ ((T.V.cells _ vi' ∗ LitCell _ lr) ∗ E _)
    rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_comm (E _) (LitCell _ lr)]
    exact entails_refl _

/-- **`st_mk_natlit` over `litT T lr`**, from its contract with the literal word as an extra cell. Its argument is a
64-bit value, so its model is the find-first `mkNatLit2`. -/
theorem natlit_litT {T : BiTabs} {lr : BitVec 64} {d : Nat} {e : Int64}
    (hm : (ConLecheX86.F2.Prove.Store.mkNatLitVC T.V lr).Meets d e) :
    (mkVC2 (litT T lr).V (fun _ _ _ => True)
      (fun st t => st.mkNatLit2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)) [2]).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hv, hl⟩, -⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi⟩, emp, ?_, ⟨hso, hv, hl⟩, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · show (StoreCells2 _ _ y.img ∗ ((T.V.cells _ y.vi ∗ LitCell _ lr) ∗ emp)) ⊢
      (StoreCells2 _ _ y.img ∗ (T.V.cells _ y.vi ∗ LitCell _ lr)) ∗ emp
    rw [sepConj_emp, sepConj_emp]
    exact entails_refl _
  · intro s
    rw [sepConj_emp]
    simp only [mkVC2, ConLecheX86.F2.Prove.Store.mkNatLitVC]
    refine sepExists_elim fun st' => ?_
    refine sepExists_elim fun img' => ?_
    refine sepExists_elim fun vi' => ?_
    refine pure_elim fun ⟨hmod, hso', hv', hva', hg, hfr⟩ => ?_
    rw [Store.mkNatLitC2_small (BitVec.isLt _)] at hmod
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
      (Entails.pure_right ⟨hmod, hso', ⟨hv', litResOK_of_fields (intern2_fields hmod) hl⟩, hva', hg, hfr⟩ ?_)))
    show StoreCells2 _ _ img' ∗ (T.V.cells _ vi' ∗ LitCell _ lr) ⊢
      StoreCells2 _ _ img' ∗ ((T.V.cells _ vi' ∗ LitCell _ lr) ∗ emp)
    rw [sepConj_emp]
    exact entails_refl _

/-- **The makers over `litT T lr`**, from the makers over `T` and `st_mk_natlit`'s contract with the literal word. -/
theorem biMakers_litT {T : BiTabs} (lr : BitVec 64) (h : BiMakers0 T)
    (hn : (ConLecheX86.F2.Prove.Store.mkNatLitVC T.V lr).Meets 0 (Kraken.Labels.label! "st_mk_natlit")) :
    BiMakers (litT T lr) where
  str := fun x bs => mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (internC2_fields e)) (h.str x bs)
  nanon := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.nanon
  nstr := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.nstr
  lzero := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.lzero
  lsucc := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.lsucc
  lmax := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.lmax
  lparam := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.lparam
  llist := fun us => mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (internC2_fields e)) (h.llist us)
  sort := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.sort
  const := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.const
  bvar := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.bvar
  fvar := mkVC2_litT lr (fun _ _ _ _ e => by
    unfold Store.mkFVar2 at e
    split at e
    · exact litResOK_of_fields (intern2_fields e)
    · cases e) h.fvar
  app := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.app
  lam := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.lam
  pi := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.pi
  proj := mkVC2_litT lr (fun _ _ _ _ e => litResOK_of_fields (intern2_fields e)) h.proj
  natlit := natlit_litT hn

/-- The ghost of a call at `T`, at the view with the literal word. -/
def Args.lit {T : BiTabs} (x : Args T) (lr : BitVec 64) : Args (litT T lr) :=
  { st := x.st, img := x.img, vi := x.vi, hs := x.hs, bt := x.bt, bf := x.bf, ws := x.ws, bs := x.bs, H0 := x.H0,
    fl0 := x.fl0, g0 := x.g0 }

omit [XHost] in
private theorem ent_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ entails_refl _

omit [XHost] in
private theorem lit_out (a b l r : SepProp) : (a ∗ (b ∗ l)) ∗ r = ((a ∗ b) ∗ r) ∗ l := by
  rw [← sepConj_assoc a b l, sepConj_assoc (a ∗ b) l r, sepConj_comm l r, ← sepConj_assoc]

/-- The cells of a call at `litT T lr` are those at `T` and the literal word. -/
theorem biCells_litT (T : BiTabs) (lr : BitVec 64) (B S : BitVec 64) (img : StoreImg2) (vi : T.V.Img)
    (hs : List (BitVec 32)) (bt bf : BitVec 64) (ws : List (BitVec 64)) (bs : List UInt8) :
    BiCells (litT T lr) B S img vi hs bt bf ws bs = BiCells T B S img vi hs bt bf ws bs ∗ LitCell S lr := by
  exact lit_out _ _ _ _

/-- **`bi_init` with the literal word**, from `bi_init` at the view that holds the word. -/
theorem biInitLitC_of {T : BiTabs} {lr : BitVec 64} {d : Nat} {e : Int64}
    (hm : (biInitC (litT T lr)).Meets d e) : (biInitLitC T lr).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro x t _ _ hargs hacc _
  obtain ⟨⟨h1, h2, h3⟩, hl⟩ := hargs
  refine ⟨x.lit lr, emp, ?_, ⟨h1, ⟨h2, hl⟩, h3⟩, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · rw [sepConj_emp]
    show BiCells T _ _ x.img x.vi x.hs x.bt x.bf x.ws x.bs ∗ LitCell _ lr ⊢
      BiCells (litT T lr) _ _ x.img x.vi x.hs x.bt x.bf x.ws x.bs
    exact ent_of_eq (biCells_litT T lr _ _ x.img x.vi x.hs x.bt x.bf x.ws x.bs).symm
  · intro s
    rw [sepConj_emp]
    simp only [biInitC, biInitLitC]
    refine sepExists_elim fun rN => ?_
    refine sepExists_elim fun img' => ?_
    refine sepExists_elim fun vi' => ?_
    refine sepExists_elim fun hs' => ?_
    refine pure_elim fun ⟨p1, p2, p3, p4⟩ => ?_
    rw [sepExists_sepConj]
    refine Entails.sepExists_right rN ?_
    rw [sepExists_sepConj]
    refine Entails.sepExists_right img' ?_
    rw [sepExists_sepConj]
    refine Entails.sepExists_right vi' ?_
    rw [sepExists_sepConj]
    refine Entails.sepExists_right hs' ?_
    rw [sepConj_assoc]
    refine Entails.pure_right ⟨p1, p2, p3.1, p4⟩ ?_
    exact ent_of_eq (biCells_litT T lr _ _ img' vi' hs' _ _ x.ws x.bs)

end ConLecheX86.F2.Prove.F10.BiInit
