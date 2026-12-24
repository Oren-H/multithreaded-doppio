import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.F9.ArmsBase2
import X86WP.Heap.LendContract
import X86WP.Mech.Conseq
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

/-! ## Read-write cells only -/

theorem storeWords32_noRO (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact (SepProp.NoRO.pointsTo32 _ _).sepConj (ih _)

theorem heapWords32_noRO (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact (SepProp.NoRO.pointsTo32 _ _).sepConj (ih _)

theorem storeCells_noRO (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  unfold StoreCells2 HotCellsLam2 HotCellsPi2 HotCellsApp2
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsTo32 _ _ | exact storeWords32_noRO _ _ | exact heapWords32_noRO _ _ | refine SepProp.NoRO.sepConj ?_ ?_)

theorem envCells_noRO (S : BitVec 64) (e : EnvImg) : SepProp.NoRO (EnvCells S e) := by
  unfold EnvCells
  refine (SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsToWords64 _ _).sepConj ((SepProp.NoRO.pointsToWords64 _ _).sepConj
    ((SepProp.NoRO.pointsToWords64 _ _).sepConj (SepProp.NoRO.pointsToWords64 _ _)))))))))))

theorem walkArea_noRO (S : BitVec 64) (gen : BitVec 32) (wb : BitVec 64) (ws : List (BitVec 64)) :
    SepProp.NoRO (WalkArea S gen wb ws) := by
  unfold WalkArea
  exact (SepProp.NoRO.pointsTo32 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    (SepProp.NoRO.pointsToWords64 _ _))

/-- **The concrete cells are read-write only** when the other tables' cells are. -/
theorem qcells_noRO {T : Tables2} (hT : ∀ S vi, SepProp.NoRO (T.cells S vi)) (x : QX T) :
    SepProp.NoRO (QCells x) := by
  unfold QCells
  refine (storeCells_noRO _ _ _).sepConj ((hT _ _).sepConj ((envCells_noRO _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((heapWords32_noRO _ _).sepConj ((walkArea_noRO _ _ _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    (by rw [ConLecheX86.F2.Prove.F9.PinsC.memoCells_eq]; exact (ConLecheX86.F2.Prove.Walk.Wn.numCells_noro _ _).sepConj (SepProp.NoRO.memRegion _ _)))))))))

variable [XHost]

/-! ## A check that borrows the caller's cells read-only -/

/-- What a check's caller hands over besides the lent cells: the concrete cells and the stack area. -/
def qPass {T : Tables2} {α : Type} (c : QArgs T α) (t : MachineData) : SepProp :=
  QCells c.x ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat)

/-- What a check's caller keeps of its post: the cells after the check and the stack area (the lent cells dropped). -/
def qKeep {T : Tables2} {α : Type} (c : QArgs T α) (t : MachineData) : SepProp :=
  ∃∗ x' : QX T, ⌜CheckStep c.x x' ∧ QRep x'⌝ ∗
    (QCells x' ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat))

/-- **A `qC` check called with the caller's own cells `Own`, lent read-only as its extra cells.** -/
abbrev qLC {T : Tables2} {α : Type} (sig : QSig T α) (m : QX T → α → Option Bool) (Own : QArgs T α → SepProp) :
    Contract (QArgs T α) :=
  lendC (qC sig m) (fun c _ => Own c) qPass (fun c t _ => qKeep c t)

omit [XHost] in
theorem qKeep_noRO {T : Tables2} (hT : ∀ S vi, SepProp.NoRO (T.cells S vi)) {α : Type} (c : QArgs T α)
    (t : MachineData) : SepProp.NoRO (qKeep c t) :=
  SepProp.NoRO.sepExists fun x' =>
    (SepProp.NoRO.pure _).sepConj ((qcells_noRO hT x').sepConj (SepProp.NoRO.memRegion _ _))

/-- **Lending to a check** (`X86WP.Heap.meets_lend`): the owned cells `Own c` come back on the same heap. -/
theorem qC_lend {T : Tables2} {α : Type} {sig : QSig T α} {m : QX T → α → Option Bool} {d : Nat} {l : Int64}
    (hc : (qC sig m).Meets d l) (hT : ∀ S vi, SepProp.NoRO (T.cells S vi))
    (Own : QArgs T α → SepProp) (hl : ∀ c, Lends (Own c) (sig.xcells c.a)) :
    (qLC sig m Own).Meets d l :=
  meets_lend hc (fun c _ => Own c) (fun c _ => sig.xcells c.a) qPass (fun c t _ => qKeep c t)
    (fun c _ => hl c)
    (fun c t => Entails.of_eq (by unfold qPass qC; ac_rfl))
    (fun c t s => by
      show (∃∗ x' : QX T, ⌜CheckStep c.x x' ∧ QRep x'⌝ ∗
          (QCells x' ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat))) ⊢
        qKeep c t ∗ anyHeap
      unfold qKeep
      refine Lend.post_sepExists (fun x' => ?_)
      refine entails_trans (Entails.of_eq (by ac_rfl)) (Lend.post_keep_left _ (sig.xcells c.a)))
    (fun c t _ => qKeep_noRO hT c t)

/-! ## A lent check called from the arms' view -/

variable (A : ArmsI)

/-! ## The cells lent: a statement record of the caller's frame, the type-pin words of an op block -/

omit [XHost] in
theorem lends_words32 (a : BitVec 64) (vs : List (BitVec 32)) :
    Lends (X86WP.Heap.pointsToWords32 a vs) (ConLecheX86.Prove.F9.pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => exact Lends.emp
  | cons v vs ih => exact Lends.sepConj (Lends.pointsTo32 a v) (ih _)

omit [XHost] in
theorem lends_dc (a : DCArgs) : Lends (ConLecheX86.Prove.F9.PinsC.C16.DCOwn a) (DCCells a) :=
  Lends.sepConj (Lends.pointsTo32 _ _) (Lends.sepConj (lends_words32 _ _) (Lends.pointsTo32 _ _))

omit [XHost] in
theorem addr8 (W : BitVec 64) (i j : Nat) :
    W + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * j) = W + BitVec.ofNat 64 (8 * (i + j)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; lia

omit [XHost] in
theorem lends_dt (W : BitVec 64) (recs : List (BitVec 64)) (b m : Nat) (ps : List (BitVec 64))
    (hb : b + 12 + ps.length ≤ recs.length) (hm : recs.getD (b + 2) 0 = BitVec.ofNat 64 m)
    (hps : ps = (recs.drop (b + 12)).take ps.length) :
    Lends (W ↦₆₄* recs) (DTCells ⟨W + BitVec.ofNat 64 (8 * b), m, ps⟩) := by
  have hb2 : b + 2 < recs.length := by lia
  have e : recs = recs.take (b + 2) ++ (recs[b + 2] :: ((recs.drop (b + 3)).take 9 ++
      (ps ++ recs.drop (b + 12 + ps.length)))) := by
    conv => lhs; rw [← List.take_append_drop (b + 2) recs]
    congr 1
    rw [List.drop_eq_getElem_cons hb2]
    congr 1
    conv => lhs; rw [← List.take_append_drop 9 (recs.drop (b + 3))]
    congr 1
    rw [List.drop_drop, show b + 3 + 9 = b + 12 by lia]
    conv => lhs; rw [← List.take_append_drop ps.length (recs.drop (b + 12))]
    rw [← hps, List.drop_drop]
  have l1 : (recs.take (b + 2)).length = b + 2 := by rw [List.length_take]; lia
  have l2 : ((recs.drop (b + 3)).take 9).length = 9 := by rw [List.length_take, List.length_drop]; lia
  have hv : recs[b + 2] = BitVec.ofNat 64 m := by
    rw [← hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb2, Option.getD_some]
  have ew : (W ↦₆₄* recs) = (W ↦₆₄* recs.take (b + 2)) ∗
      ((W + BitVec.ofNat 64 (8 * b) + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗
      ((W + BitVec.ofNat 64 (8 * (b + 3))) ↦₆₄* (recs.drop (b + 3)).take 9) ∗
      ((W + BitVec.ofNat 64 (8 * b) + 96#64) ↦₆₄* ps) ∗
      ((W + BitVec.ofNat 64 (8 * (b + 12)) + BitVec.ofNat 64 (8 * ps.length)) ↦₆₄*
        recs.drop (b + 12 + ps.length)) := by
    conv => lhs; rw [e]
    rw [ConLecheX86.WordArrays.pointsToWords64_append, pointsToWords64_cons,
      ConLecheX86.WordArrays.pointsToWords64_append, ConLecheX86.WordArrays.pointsToWords64_append, l1, l2, hv]
    have a1 : W + BitVec.ofNat 64 (8 * (b + 2)) = W + BitVec.ofNat 64 (8 * b) + 16#64 := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl, addr8]
    have a2 : W + BitVec.ofNat 64 (8 * (b + 2)) + 8#64 = W + BitVec.ofNat 64 (8 * (b + 3)) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl, addr8]
    have a3 : W + BitVec.ofNat 64 (8 * (b + 3)) + BitVec.ofNat 64 (8 * 9) = W + BitVec.ofNat 64 (8 * b) + 96#64 := by
      rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 (8 * 12) from rfl, addr8, addr8]
    have a4 : W + BitVec.ofNat 64 (8 * b) + 96#64 = W + BitVec.ofNat 64 (8 * (b + 12)) := by
      rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 (8 * 12) from rfl, addr8]
    rw [a2, a3, ← a1, a4]
  rw [ew]
  refine Lends.mono (Lends.sepConj (Lends.keep _) (Lends.sepConj (Lends.pointsTo64 _ _)
    (Lends.sepConj (Lends.keep _) (Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.keep _))))) ?_
  unfold DTCells
  rw [emp_sepConj, sepConj_left_comm, emp_sepConj, sepConj_emp]
  exact entails_refl _

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG
