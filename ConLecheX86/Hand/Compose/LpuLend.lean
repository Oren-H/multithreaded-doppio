import ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP
import ConLecheX86.Hand.Prove.Lpu2.TopSpec
import ConLecheX86.Hand.Compose.LpuKept

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.Walk (aWords StampsLe LiveFrom)
open ConLecheX86.Hand.Kept
open ConLecheX86.Hand.Prove.Lpu (RCells tOff tWords)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells)
open ConLecheX86.Hand.Prove.Lpu2.Top (RInv2 TArgs2 TCells2 allLPU2)
open ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP (NQ ncells_eq)

open ConLecheX86.Hand.Kept (FrLater.Img FrLater.cells FrLater.Holds)

namespace ConLecheX86.Hand.Compose.LpuLend

/-! ## 1. The cells but the list, and what the caller keeps -/

/-- `allLPU2`'s cells but the list: `allLPN`'s (`AllLP.NQ`), the table and the second dictionary with the side
table, the list of the questions asked later. -/
def NQU (x : TArgs2) (S B : BitVec 64) (gen : BitVec 32) (aws : List (BitVec 64)) (D : List Handle)
    (dw : List (BitVec 32)) (ws : List (BitVec 64)) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) (q : FrLater.Img) (rsp : BitVec 64) : SepProp :=
  NQ x.n S B gen aws rsp ∗ (RCells (S + rOff) D dw ws ∗ (R2Cells (S + rOff) D2 dw2 ws2 ∗ FrLater.cells S q))

theorem tcells_eq (x : TArgs2) (S B La : BitVec 64) (gen : BitVec 32) (aws : List (BitVec 64)) (D : List Handle)
    (dw : List (BitVec 32)) (ws : List (BitVec 64)) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) (q : FrLater.Img) (rsp : BitVec 64) :
    TCells2 x.n S B La gen aws D dw ws D2 dw2 ws2 q rsp =
      (ConLecheX86.Prove.F9.pointsToWords32RO La x.n.pv ∗ NQU x S B gen aws D dw ws D2 dw2 ws2 q rsp) := by
  unfold TCells2 TCells NQU
  rw [ncells_eq, sepConj_assoc, sepConj_assoc]

/-- What the caller keeps of `allLPU2`'s post: the new generation, walk words and tables, every cell but the
list. -/
def keepQU (x : TArgs2) (t : MachineData) : SepProp :=
  ∃∗ gen' : BitVec 32, ∃∗ aws' : List (BitVec 64), ∃∗ D' : List Handle, ∃∗ dw' : List (BitVec 32),
    ∃∗ ws' : List (BitVec 64), ∃∗ D2' : List Handle, ∃∗ dw2' : List (BitVec 32), ∃∗ ws2' : List (BitVec 64),
    ∃∗ q' : FrLater.Img,
    ⌜(aws'.length = aWords ∧ StampsLe gen' aws' ∧
        ∀ k, k < 16 → k ≠ ConLecheX86.Prove.F9.Lp.lpKind → LiveFrom k x.n.gen x.n.aws gen' aws') ∧
      x.D <+: D' ∧ x.D2 <+: D2' ∧ RInv x.n.st D' dw' ws' ∧ RInv2 x.n.st D' D2' dw2' ws2' ∧ FrLater.Holds x.n.st q'⌝ ∗
    NQU x t.regs.r14.toBitVec t.regs.r15.toBitVec gen' aws' D' dw' ws' D2' dw2' ws2' q' t.regs.rsp.toBitVec

theorem nq_noRO (x : ConLecheX86.F2.Prove.F9.Lp.NArgs) (S B : BitVec 64) (gen : BitVec 32)
    (aws : List (BitVec 64)) (rsp : BitVec 64) : SepProp.NoRO (NQ x S B gen aws rsp) := by
  unfold NQ
  exact (FrLpu.words32_noro _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsTo32 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
      ((SepProp.NoRO.pointsToWords64 _ _).sepConj (SepProp.NoRO.memRegion _ _)))))

theorem rcells_noRO (R : BitVec 64) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) :
    SepProp.NoRO (RCells R D dw ws) := by
  unfold RCells
  exact (FrLpu.words32_noro _ _).sepConj ((SepProp.NoRO.pointsTo32 _ _).sepConj
    (SepProp.NoRO.pointsToWords64 _ _))

theorem r2cells_noRO (R : BitVec 64) (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) :
    SepProp.NoRO (R2Cells R D2 dw2 ws2) := by
  unfold R2Cells
  exact (FrLpu.words32_noro _ _).sepConj ((SepProp.NoRO.pointsTo32 _ _).sepConj
    (SepProp.NoRO.pointsToWords64 _ _))

theorem keepQU_noRO (x : TArgs2) (t : MachineData) : SepProp.NoRO (keepQU x t) := by
  unfold keepQU NQU
  exact SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      (SepProp.NoRO.pure _).sepConj ((nq_noRO _ _ _ _ _ _).sepConj
        ((rcells_noRO _ _ _ _).sepConj ((r2cells_noRO _ _ _ _).sepConj (FrLater.cells_noro _ _))))

/-- The native's nine existentials and the pure part at the return, eliminated. -/
theorem post_elim9 {A F Q : SepProp}
    {ψ : BitVec 32 → List (BitVec 64) → List Handle → List (BitVec 32) → List (BitVec 64) → List Handle →
      List (BitVec 32) → List (BitVec 64) → FrLater.Img → Prop}
    {N : BitVec 32 → List (BitVec 64) → List Handle → List (BitVec 32) → List (BitVec 64) → List Handle →
      List (BitVec 32) → List (BitVec 64) → FrLater.Img → SepProp}
    (h : ∀ g a D dw ws D2 dw2 ws2 q, ψ g a D dw ws D2 dw2 ws2 q → (A ∗ N g a D dw ws D2 dw2 ws2 q) ∗ F ⊢ Q) :
    (A ∗ (∃∗ g, ∃∗ a, ∃∗ D, ∃∗ dw, ∃∗ ws, ∃∗ D2, ∃∗ dw2, ∃∗ ws2, ∃∗ q,
      ⌜ψ g a D dw ws D2 dw2 ws2 q⌝ ∗ N g a D dw ws D2 dw2 ws2 q)) ∗ F ⊢ Q := by
  rw [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim fun g => ?_
  rw [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim fun a => ?_
  rw [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim fun D => ?_
  rw [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim fun dw => ?_
  rw [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim fun ws => ?_
  rw [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim fun D2 => ?_
  rw [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim fun dw2 => ?_
  rw [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim fun ws2 => ?_
  rw [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim fun q => ?_
  rw [sepConj_pure_left_comm, sepConj_assoc]
  exact pure_elim (h g a D dw ws D2 dw2 ws2 q)

/-! ## 2. The lending contract -/

section Lend

variable [XHost] {l : Int64}

/-- **The lending contract**: `allLPU2` with the list held exclusively as u32 cells at the call and at the
return. -/
def lpLU : Contract TArgs2 :=
  lendC allLPU2 (fun x t => X86WP.Heap.pointsToWords32 t.regs.rdi.toBitVec x.n.pv)
    (fun x t => NQU x t.regs.r14.toBitVec t.regs.r15.toBitVec x.n.gen x.n.aws x.D x.dw x.ws x.D2 x.dw2 x.ws2 x.q
      t.regs.rsp.toBitVec)
    (fun x t _ => keepQU x t)

/-- **`all_lparams_defined` meets `lpLU`** when it meets `allLPU2` (the list lent read-only). -/
theorem lpLU_meets (h : allLPU2.Meets 0 l) : lpLU.Meets 0 l :=
  meets_lend h (fun x t => X86WP.Heap.pointsToWords32 t.regs.rdi.toBitVec x.n.pv)
    (fun x t => ConLecheX86.Prove.F9.pointsToWords32RO t.regs.rdi.toBitVec x.n.pv)
    (fun x t => NQU x t.regs.r14.toBitVec t.regs.r15.toBitVec x.n.gen x.n.aws x.D x.dw x.ws x.D2 x.dw2 x.ws2 x.q
      t.regs.rsp.toBitVec)
    (fun x t _ => keepQU x t) (fun _ _ => ConLecheX86.Prove.F9.Pin.lends_words32 _ _)
    (fun x t => Entails.of_eq (tcells_eq x _ _ _ _ _ _ _ _ _ _ _ _ _).symm)
    (fun x t _ => by
      show (∃∗ gen' : BitVec 32, ∃∗ aws' : List (BitVec 64), ∃∗ D' : List Handle, ∃∗ dw' : List (BitVec 32),
          ∃∗ ws' : List (BitVec 64), ∃∗ D2' : List Handle, ∃∗ dw2' : List (BitVec 32), ∃∗ ws2' : List (BitVec 64),
          ∃∗ q' : FrLater.Img,
          ⌜(aws'.length = aWords ∧ StampsLe gen' aws' ∧
              ∀ k, k < 16 → k ≠ ConLecheX86.Prove.F9.Lp.lpKind → LiveFrom k x.n.gen x.n.aws gen' aws') ∧
            x.D <+: D' ∧ x.D2 <+: D2' ∧ RInv x.n.st D' dw' ws' ∧ RInv2 x.n.st D' D2' dw2' ws2' ∧ FrLater.Holds x.n.st q'⌝ ∗
          TCells2 x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec gen' aws' D' dw' ws' D2' dw2' ws2' q'
            t.regs.rsp.toBitVec) ⊢ keepQU x t ∗ anyHeap
      refine sepExists_elim fun gen' => sepExists_elim fun aws' => sepExists_elim fun D' =>
        sepExists_elim fun dw' => sepExists_elim fun ws' => sepExists_elim fun D2' =>
        sepExists_elim fun dw2' => sepExists_elim fun ws2' => sepExists_elim fun q' => ?_
      rw [tcells_eq]
      refine pure_elim fun hφ => ?_
      refine entails_trans (Entails.of_eq (sepConj_comm _ _)) (sepConj_mono ?_ (entails_anyHeap _))
      refine entails_trans ?_ (sepExists_intro gen')
      refine entails_trans ?_ (sepExists_intro aws')
      refine entails_trans ?_ (sepExists_intro D')
      refine entails_trans ?_ (sepExists_intro dw')
      refine entails_trans ?_ (sepExists_intro ws')
      refine entails_trans ?_ (sepExists_intro D2')
      refine entails_trans ?_ (sepExists_intro dw2')
      refine entails_trans ?_ (sepExists_intro ws2')
      refine entails_trans ?_ (sepExists_intro q')
      exact pure_intro hφ)
    (fun x t _ => keepQU_noRO x t)

end Lend

/-! ## 3. The arms' layout after the call -/

section Layout

variable [XHost] {L2 : ConLecheX86.Model.Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)

/-- The layout `g` with the walk's new generation and words and the table's tenant's new image. -/
def gU (g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O) (gen' : BitVec 32) (aws' : List (BitVec 64))
    (f : FrLpu.Img) : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O :=
  { g with w := { g.w with kept := ConLecheX86.Hand.Compose.LpuKept.keptU g.w.kept gen' aws' f } }

/-- **It is a growth of the same state**, when the new walk words have the old length and the new image is in
the tenant's place. -/
theorem growsW_U (σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2) (g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O)
    (gen' : BitVec 32) (aws' : List (BitVec 64)) (f : FrLpu.Img)
    (hl : aws'.length = g.w.kept.walk.length) (hs : FrLpu.Same g.w.kept.mem.fr.lpu f) :
    ConLecheX86.F2.Prove.F9.IfaceWhole.GrowsW O σ g σ (gU O g gen' aws' f) :=
  ⟨ConLecheX86.Model.Store.Ext.refl _, List.prefix_refl _, rfl, rfl,
    ConLecheX86.Prove.F9.Arms.Whole.envGeom_refl _, Nat.le_refl _,
    fun _ _ => rfl, List.prefix_refl _, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ConLecheX86.Hand.Compose.LpuKept.memSame_U hs⟩, rfl, rfl, rfl,
    ConLecheX86.F2.Prove.F9.IfaceWhole.newAtW_refl O g,
    O.grows_refl σ g.o, ConLecheX86.F2.Prove.F9.IfaceWhole.hotGeomW_refl _,
    ConLecheX86.F2.Prove.F9.IfaceWhole.fireNewW_of_off_eq O rfl,
    fun _ _ _ => rfl⟩

end Layout

end ConLecheX86.Hand.Compose.LpuLend
