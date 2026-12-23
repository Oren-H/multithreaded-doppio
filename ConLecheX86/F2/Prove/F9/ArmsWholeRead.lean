import ConLecheX86.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M4a.BasisExt
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F9.ArmsWholeSat
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.IfaceWhole (AccW ext_node_isSome)
open ConLecheX86.Prove.View hiding WholeImg WholeCells WholeRep WholeAcc WholeLaws wholeKView wEnvCells wEnvOK
  wEnvAcc wEnv wT wTGeom KeptW keptCellsW keptAccW keptGeomW KeptOKW keptOKW
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.Store (StoreCells2 StoreImgOK2)
open ConLecheX86.Model.Layout (W_END W_ARENA)

namespace ConLecheX86.F2.Prove.F9.Arms.Whole
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

/-- The cold parts of the checker. -/
noncomputable abbrev KW (L2 : Lim2) : ColdI (CW L2) := theColdF2 (CW L2) (thePinArmsF2 (CW L2))

end ConLecheX86.F2.Prove.F9.Arms.Whole

namespace ConLecheX86.F2.Prove.F9.Arms.WholeRead
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

open ConLecheX86.F2.Prove.F9.Arms.Whole

variable [XHost] {L2 : Lim2} (O : Outer L2)

/-! ## The H area -/

omit [XHost] in
/-- The two definitions of a list of u32 cells are the same. -/
theorem words32_eq : ∀ (a : BitVec 64) (vs : List (BitVec 32)),
    ConLecheX86.Prove.Store.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a vs
  | _, [] => rfl
  | a, v :: vs => by
    rw [ConLecheX86.Prove.Store.pointsToWords32, X86WP.Heap.pointsToWords32, words32_eq (a + 4#64) vs]

/-- **`harea` at the whole view, under the H area's meaning** (`hOKW`, WholeRep's fourth conjunct) and its length
inside the work region. -/
theorem harea_of (S B : BitVec 64) (σ : St L2) (g : DG O)
    (hH : hOKW (fvW σ) σ.rs.store g.w.hs) (hlen : 8192 + 4 * g.w.hs.length ≤ W_END) :
    ∃ (hs : List (BitVec 32)) (F : SepProp), VW O S B σ g = (((S + 8192#64) ↦₃₂* hs) ∗ F) ∧
      HOK (fvW σ).wk hs ∧ (AccW S B → RdOK (S + 8192#64) (4 * hs.length)) := by
  refine ⟨g.w.hs, StoreCells2 B S g.w.img ∗ wT.cells S g.w.tv ∗ wEnvCells S B g.w.env ∗ keptCellsW S B g.w.kept ∗
    RestW O S B σ g, ?_, (by first | exact hH.wk | exact hH), ?_⟩
  · rw [v_whole]
    simp only [ConLecheX86.F2.Prove.View.WholeCells, words32_eq]
    ac_rfl
  · intro hA
    exact (RdOK.of_wr hA.1).sub 8192 _ hlen

/-! ## The header word of a live node -/

/-- The closedness test's saturated case: at `RANGE_SAT` (the header's range field
65535) the answer of `closedH` is the negation of the walk `has_loose_bvar_in(0, 2^32 - 1, h)` (`hlb` of
`armsWhole`). A fact of the model's store alone, not of the cells. -/
def SatHlb (st : Store) (h : Handle) : Prop :=
  satLbr ≤ st.lbr h → closedH st h = some (!(looseBVarInS st (2 ^ 32 - 1) h 0).getD true)

theorem hdr_of (S B : BitVec 64) (σ : St L2) (g : DG O) (h : Handle)
    (hI : StoreImgOK2 σ.rs.store g.w.img) (hl : LiveW σ h) (hsat : SatHlb σ.rs.store h) :
    ∃ (u : BitVec 32) (F : SepProp), VW O S B σ g = (((B + BitVec.ofNat 64 (4 * h)) ↦₃₂ u) ∗ F) ∧
      HdrOK (KW L2) (fun st h => (looseBVarInS st (2 ^ 32 - 1) h 0).getD true) σ.rs.store h (u.setWidth 64) ∧
      (AccW S B → RdOK (B + BitVec.ofNat 64 (4 * h)) 4) := by
  obtain ⟨hlv, hl32⟩ := hl
  obtain ⟨ent, hent⟩ : ∃ ent, σ.rs.store.nodes[h]? = some ent := by
    cases hn : σ.rs.store.nodes[h]? with
    | none => simp [Store.node?, hn] at hlv
    | some ent => exact ⟨ent, rfl⟩
  obtain ⟨_, hsp⟩ := hI.wf2.span h ent hent
  have hl32' : h < 4294967296 := hl32
  have hwd := Node.units_pos ent.node
  have htl := hI.wf2.top_le
  have hlen : h < g.w.img.us.length := by
    rw [hI.arena.len]
    exact (fun (a b c d : Nat) (h1 : a + b ≤ c) (h2 : c ≤ d) (h3 : 0 < b) => (by omega : a < d)) _ _ _ _ hsp htl hwd
  have hH := (hI.arena.node h ent hent).1
  have hlbr : σ.rs.store.lbr h = ent.hdr.lbr := by simp [Store.lbr, Store.hdrD, Store.hdr?, hent]
  have hfv : σ.rs.store.hasFV h = ent.hdr.fv := by simp [Store.hasFV, Store.hdrD, Store.hdr?, hent]
  have hrange : rangeOf ((g.w.img.us.getD h 0#32).setWidth 64) = ent.hdr.lbr := hH.lbr
  have hr16 : rangeOf ((g.w.img.us.getD h 0#32).setWidth 64) < 2 ^ 16 := Nat.mod_lt _ (by decide)
  refine ⟨g.w.img.us.getD h 0#32,
    (((B ↦₃₂* g.w.img.us.take h) ∗ ((B + BitVec.ofNat 64 (4 * h) + 4#64) ↦₃₂* g.w.img.us.drop (h + 1))) ∗
      ((S + 72#64) ↦₆₄ BitVec.ofNat 64 g.w.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 g.w.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (g.w.img.limit - 3)) ∗
      ConLecheX86.Prove.Store.HotCellsApp2 S g.w.img.tapp ∗
      ConLecheX86.Prove.Store.HotCellsLam2 S g.w.img.tlam ∗
      ConLecheX86.Prove.Store.HotCellsPi2 S g.w.img.tpi) ∗
      wT.cells S g.w.tv ∗ wEnvCells S B g.w.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
      keptCellsW S B g.w.kept ∗ RestW O S B σ g, ?_, ⟨?_, ?_, ?_, ?_, isLamH_tag hent hH.tag⟩, ?_⟩
  · rw [v_whole]
    simp only [ConLecheX86.F2.Prove.View.WholeCells, StoreCells2]
    rw [X86WP.Heap.WordList.words32_cell B g.w.img.us h hlen]
    ac_rfl
  · intro h0
    show closedH σ.rs.store h = some true
    unfold closedH
    rw [hlbr, ← hrange, h0]
    simp [satLbr]
  · intro h1 h2
    show closedH σ.rs.store h = some false
    unfold closedH
    rw [hlbr, ← hrange]
    have : rangeOf ((g.w.img.us.getD h 0#32).setWidth 64) < satLbr := by simp only [satLbr]; omega
    simp only [this, ite_true, Option.some.injEq, beq_eq_false_iff_ne, ne_eq]
    omega
  · intro h3
    exact hsat (by rw [hlbr, ← hrange, h3]; simp [satLbr])
  · show σ.rs.store.hasFV h = true ↔ _
    rw [hfv]
    have e := hH.fv
    simp only [ConLecheX86.Prove.Store.fld] at e
    rw [← e]
    simp [ConLecheX86.Prove.Store.hdrAt]
  · rintro ⟨hW, hB⟩
    refine RdOK.within_wr hW ?_
    have e : B + BitVec.ofNat 64 (4 * h) - S = BitVec.ofNat 64 W_ARENA + BitVec.ofNat 64 (4 * h) := by
      rw [hB, BitVec.add_assoc, bv_add_sub_cancel_left]
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [W_ARENA, W_END]
    exact (fun (x : Nat) (hx : x < 4294967296) =>
      (by omega : (137438953472 % 2 ^ 64 + 4 * x % 2 ^ 64) % 2 ^ 64 + 4 ≤ 283467841536)) h hl32'

/-! ## Word 2 of a live name node -/

theorem nflag_of (S B : BitVec 64) (σ : St L2) (g : DG O) (n : Handle)
    (hI : StoreImgOK2 σ.rs.store g.w.img) (hn : ∃ v, σ.rs.store.node? n = some (.n v)) (hn32 : n < 2 ^ 32)
    (hF : NFlagOK σ.wk n (ConLecheX86.Prove.Store.u64At g.w.img.us (n + 4))) :
    ∃ (w : BitVec 64) (F : SepProp), VW O S B σ g = (((B + BitVec.ofNat 64 (4 * n + 16)) ↦₆₄ w) ∗ F) ∧
      NFlagOK (fvW σ).wk n w ∧ (AccW S B → RdOK (B + BitVec.ofNat 64 (4 * n + 16)) 8) := by
  obtain ⟨v, hv⟩ := hn
  obtain ⟨ent, hent, hnode⟩ : ∃ ent, σ.rs.store.nodes[n]? = some ent ∧ ent.node = .n v := by
    cases hm : σ.rs.store.nodes[n]? with
    | none => simp [Store.node?, hm] at hv
    | some ent => simp [Store.node?, hm] at hv; exact ⟨ent, rfl, hv⟩
  obtain ⟨_, hsp⟩ := hI.wf2.span n ent hent
  have hw6 : 6 ≤ ent.node.units := by
    rw [hnode]; cases v <;> simp [Node.units, Node.small, Node.words]
  have htl := hI.wf2.top_le
  have hn32' : n < 4294967296 := hn32
  have hlen : n + 4 + 1 < g.w.img.us.length := by
    rw [hI.arena.len]
    exact (fun (a b c d : Nat) (h1 : a + b ≤ c) (h2 : c ≤ d) (h3 : 6 ≤ b) => (by omega : a + 4 + 1 < d)) _ _ _ _ hsp htl hw6
  have e4 : 4 * (n + 4) = 4 * n + 16 := (fun (x : Nat) => (by omega : 4 * (x + 4) = 4 * x + 16)) n
  refine ⟨ConLecheX86.Prove.Store.u64At g.w.img.us (n + 4),
    (((B ↦₃₂* g.w.img.us.take (n + 4)) ∗
        ((B + BitVec.ofNat 64 (4 * n + 16) + 8#64) ↦₃₂* g.w.img.us.drop (n + 4 + 2))) ∗
      ((S + 72#64) ↦₆₄ BitVec.ofNat 64 g.w.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 g.w.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (g.w.img.limit - 3)) ∗
      ConLecheX86.Prove.Store.HotCellsApp2 S g.w.img.tapp ∗
      ConLecheX86.Prove.Store.HotCellsLam2 S g.w.img.tlam ∗
      ConLecheX86.Prove.Store.HotCellsPi2 S g.w.img.tpi) ∗
      wT.cells S g.w.tv ∗ wEnvCells S B g.w.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
      keptCellsW S B g.w.kept ∗ RestW O S B σ g, ?_, hF, ?_⟩
  · rw [v_whole]
    simp only [ConLecheX86.F2.Prove.View.WholeCells, StoreCells2]
    rw [ConLecheX86.Prove.Store.WordsU.words32_pair B g.w.img.us (n + 4) hlen, e4]
    ac_rfl
  · rintro ⟨hW, hB⟩
    refine RdOK.within_wr hW ?_
    have e : B + BitVec.ofNat 64 (4 * n + 16) - S = BitVec.ofNat 64 W_ARENA + BitVec.ofNat 64 (4 * n + 16) := by
      rw [hB, BitVec.add_assoc, bv_add_sub_cancel_left]
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [W_ARENA, W_END]
    exact (fun (x : Nat) (hx : x < 4294967296) =>
      (by omega : (137438953472 % 2 ^ 64 + (4 * x + 16) % 2 ^ 64) % 2 ^ 64 + 8 ≤ 283467841536)) n hn32'

/-! ## In the fields' own terms: from a memory that holds the view -/

/-- The view's pure part (`InvW`), read off a memory that holds the view (`inv_ofW`). -/
theorem invW_of_sat {S B : BitVec 64} {σ : St L2} {g : DG O}
    (hm : ∃ (m : Mem 64) (R : SepProp), Satisfies (VW O S B σ g ∗ R) m) : InvW O σ g := by
  obtain ⟨m, R, h⟩ := hm
  exact inv_ofW O S B σ g m R h

omit [XHost] in
/-- **`SatHlb` holds** on a well-formed store at a node that decodes (`closedH_sat`). -/
theorem satHlb_of {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeE h).isSome = true) : SatHlb st h :=
  ConLecheX86.Prove.F9.Arms.WholeSat.closedH_sat hwf hd

/-- **`harea`** at the whole view. -/
theorem harea_W (S B : BitVec 64) (σ : St L2) (g : DG O)
    (hm : ∃ (m : Mem 64) (R : SepProp), Satisfies (VW O S B σ g ∗ R) m) :
    ∃ (hs : List (BitVec 32)) (F : SepProp), VW O S B σ g = (((S + 8192#64) ↦₃₂* hs) ∗ F) ∧
      HOK (fvW σ).wk hs ∧ (AccW S B → RdOK (S + 8192#64) (4 * hs.length)) := by
  have hI := invW_of_sat O hm
  exact harea_of O S B σ g hI.1.2.2.2.1 hI.2

/-- **`hdr`** at the whole view. -/
theorem hdr_W (S B : BitVec 64) (σ : St L2) (g : DG O) (h : Handle)
    (hl : LiveW σ h ∧ (σ.rs.store.decodeE h).isSome = true)
    (hm : ∃ (m : Mem 64) (R : SepProp), Satisfies (VW O S B σ g ∗ R) m) :
    ∃ (u : BitVec 32) (F : SepProp), VW O S B σ g = (((B + BitVec.ofNat 64 (4 * h)) ↦₃₂ u) ∗ F) ∧
      HdrOK (KW L2) (fun st h => (looseBVarInS st (2 ^ 32 - 1) h 0).getD true) σ.rs.store h (u.setWidth 64) ∧
      (AccW S B → RdOK (B + BitVec.ofNat 64 (4 * h)) 4) := by
  have hI := (invW_of_sat O hm).1.1
  exact hdr_of O S B σ g h hI hl.1 (satHlb_of hI.wf hl.2)

/-- Word 2 of every name node of the image carries its flag number. -/
theorem flags_of_rep {σ : St L2} {x : ConLecheX86.F2.Prove.View.WholeImg}
    (hR : ConLecheX86.F2.Prove.View.WholeRep L2 (fvW σ) x σ.rs) :
    ∀ n v, σ.rs.store.node? n = some (.n v) → NFlagOK σ.wk n (ConLecheX86.Prove.Store.u64At x.img.us (n + 4)) :=
  fun n v hv => ConLecheX86.F2.Prove.F7.EnvOKW.flags hR.2.2.1 n v hv

/-- **`nflag`** at the whole view. -/
theorem nflag_W (S B : BitVec 64) (σ : St L2) (g : DG O) (n : Handle)
    (hl : LiveW σ n ∧ ∃ v, σ.rs.store.node? n = some (.n v))
    (hm : ∃ (m : Mem 64) (R : SepProp), Satisfies (VW O S B σ g ∗ R) m) :
    ∃ (w : BitVec 64) (F : SepProp), VW O S B σ g = (((B + BitVec.ofNat 64 (4 * n + 16)) ↦₆₄ w) ∗ F) ∧
      NFlagOK (fvW σ).wk n w ∧ (AccW S B → RdOK (B + BitVec.ofNat 64 (4 * n + 16)) 8) := by
  have hR := (invW_of_sat O hm).1
  obtain ⟨v, hv⟩ := hl.2
  exact nflag_of O S B σ g n hR.1 hl.2 hl.1.2 (flags_of_rep hR n v hv)

end ConLecheX86.F2.Prove.F9.Arms.WholeRead
