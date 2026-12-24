import ConLecheX86.Hand.Prove.F5c.ILPXTop2Cuts
import X86WP.Heap.LendContract
import ConLecheX86.Prove.F5c.LPLend

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (LPLists ULoc u32Of StackCells StackFit WalkCells)
open ConLecheX86.F2.Prove.F5c (LPArgs LPMem LPPre LPAcc)
open ConLecheX86.F2.Prove.F5c.ILPTop (lpMem_eq)
open ConLecheX86.Hand.Lx (GXArgs ilpAskC LxTCells TblCells LxShape LxDec lxImg gxGo slOf)

namespace ConLecheX86.Hand.Prove.F5c.ILPXTop2

variable [XHost]

/-- What the caller passes to `inst_lparams_ask` besides the lent lists: the base word and the table, `LPMem`
without the lists. -/
def gxQ {V : Tables2} (x : GXArgs V) (t : MachineData) : SepProp :=
  LxTCells t.regs.r14.toBitVec x.lxb x.tws ∗ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ (LimitCell t.regs.r14.toBitVec x.lim ∗
      (WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ StackCells x.lo t.regs.rsp.toBitVec))))

/-- What the caller keeps of `inst_lparams_ask`'s post: the post without the lists. -/
def gxQ' {V : Tables2} (x : GXArgs V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ tws' : List (BitVec 64),
    ⌜gxGo (slOf x.key) x.key x.L.ksL x.L.vsL t.regs.rdi.toBitVec.toNat
          { st := x.st, lx := lxImg x.L.xb x.tws x.L.xws } =
        some (s.regs.rax.toBitVec.toNat, { st := st', lx := lxImg x.L.xb tws' x.L.xws }) ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      LxShape st' x.L.xb tws' x.L.xws ∧ LxDec st' (lxImg x.L.xb tws' x.L.xws)⌝ ∗
    (LxTCells t.regs.r14.toBitVec x.lxb tws' ∗ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
      (V.cells t.regs.r14.toBitVec vi' ∗ (LimitCell t.regs.r14.toBitVec x.lim ∗
        (WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ StackCells x.lo t.regs.rsp.toBitVec)))))

/-- What the caller owns of the lists: the extra word list and the lists' own cells (`ULoc.own`). -/
def gxOwn {V : Tables2} (x : GXArgs V) : SepProp := (x.L.xb ↦₆₄* x.L.xws) ∗ (x.L.ks.own ∗ x.L.vs.own)

/-- **`inst_lparams_ask` with its lists owned by the caller** (`gxOwn`) and lent read-only. -/
def gxOwnC (V : Tables2) : Contract (GXArgs V) :=
  lendC (ilpAskC V) (fun x _ => gxOwn x) gxQ gxQ'

theorem gxOwn_pre (V : Tables2) (x : GXArgs V) (t : MachineData) :
    (gxOwnC V).pre x t = (gxOwn x ∗ gxQ x t) := rfl

theorem gxOwn_post (V : Tables2) (x : GXArgs V) (t s : MachineData) :
    (gxOwnC V).post x t s = (gxOwn x ∗ gxQ' x t s) := rfl

omit [XHost] in
theorem words32_noRO' (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem words32s_noRO' (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem gxQ'_noRO {V : Tables2} (x : GXArgs V) (t s : MachineData) : SepProp.NoRO (gxQ' x t s) := by
  simp only [gxQ', LxTCells, TblCells, StoreCells2, HotCellsApp2, HotCells, LimitCell, WalkCells, StackCells]
  repeat (first
    | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsTo32 _ _
    | exact SepProp.NoRO.pointsToWords64 _ _ | exact words32_noRO' _ _ | exact words32s_noRO' _ _
    | exact SepProp.NoRO.memRegion _ _
    | exact SepProp.NoRO.pure _ | exact V.noro _ _
    | refine SepProp.NoRO.sepConj ?_ ?_ | refine SepProp.NoRO.sepExists fun _ => ?_)

omit [XHost] in
theorem lend_in6 {L A B C D E G : SepProp} :
    L ∗ (A ∗ (B ∗ (C ∗ (D ∗ (E ∗ G))))) ⊢ A ∗ (B ∗ (C ∗ (L ∗ (D ∗ (E ∗ G))))) := by
  rw [sepConj_left_comm L A, sepConj_left_comm L B, sepConj_left_comm L C]; exact entails_refl _

omit [XHost] in
theorem lend_out6 {P A B L D E G : SepProp} :
    P ∗ (A ∗ (B ∗ (L ∗ (D ∗ (E ∗ G))))) ⊢ (P ∗ (A ∗ (B ∗ (D ∗ (E ∗ G))))) ∗ anyHeap := by
  rw [sepConj_left_comm B L, sepConj_left_comm A L, sepConj_left_comm P L, sepConj_comm L]
  exact sepConj_mono_right (entails_anyHeap L)

/-- `inst_lparams_ask`'s contract with the lists lent (`meets_lend`, `LPLend.lends_lists`). -/
theorem gxOwn_meets {V : Tables2} {d : Nat} {e : Int64} (h : (ilpAskC V).Meets d e) :
    (gxOwnC V).Meets d e := by
  unfold gxOwnC
  refine meets_lend h _ (fun x _ => x.L.cells) gxQ gxQ' (fun x _ => ConLecheX86.Prove.F5c.LPLend.lends_lists x.L)
    (fun x t => ?_) (fun x t s => ?_) gxQ'_noRO
  · show _ ⊢ LxTCells _ _ _ ∗ LPMem _ _ _ _ _ _ _ _
    rw [lpMem_eq]; exact lend_in6
  · simp only [ilpAskC, gxQ', LPMem, sepExists_sepConj]
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    rw [sepConj_assoc]
    exact sepConj_mono_right lend_out6

/-- An existential of the kept post beside the owned lists, opened in a `wpS` whose memory has `A` in front. -/
theorem wpS_openO {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A O F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ ((O ∗ P a) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((O ∗ (∃∗ a, P a)) ∗ F))) := by
  rw [sepConj_sepExists O]
  exact ConLecheX86.Prove.F5c.ILPTop.wpS_open1 h

/-- A pure fact of the kept post beside the owned lists, taken out in a `wpS`. -/
theorem wpS_pureO {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A O C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ ((O ∗ C) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((O ∗ (⌜φ⌝ ∗ C)) ∗ F))) := by
  rw [sepConj_left_comm O]
  exact ConLecheX86.Prove.F5c.ILPTop.wpS_pure1 h

end ConLecheX86.Hand.Prove.F5c.ILPXTop2
