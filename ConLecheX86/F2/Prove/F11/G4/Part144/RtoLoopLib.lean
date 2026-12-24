import ConLecheX86.F2.Prove.F11.G4.Part144.RecTysOk
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.Tbl.CtModelAux
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.Field
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.Code.P5GenRecTy
import ConLecheX86.F2.Prove.F11.G4.Code.P5RecTysOk
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P5Bridge
import ConLecheX86.F2.Prove.F11.G4.P5Grt
import ConLecheX86.F2.Prove.F11.G4.P5GrtEntry
import ConLecheX86.F2.Prove.F11.G4.P5GrtModel
import ConLecheX86.F2.Prove.F11.G4.P5GrtRuns
import ConLecheX86.F2.Prove.F11.G4.P5GrtTailWIP
import ConLecheX86.F2.Prove.F11.G4.P5Lend
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Model.Ind ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons pointsToWords32RO_nil words32RO_append)

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Loop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

open ConLecheX86.F2.Prove.F11.G4.P5
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits)

/-! ## The header word of a live node and the closedness test -/

theorem live_ent {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v :=
  ConLecheX86.Prove.Store.node?_eq_some (WalkPureAux.node_of_viewE hv)

theorem hdrD_of_ent {st : Store} {h : Handle} {ent : Entry} (he : st.nodes[h]? = some ent) :
    st.hdrD h = ent.hdr := by
  simp [Store.hdrD, Store.hdr?, he]

/-- Bits 16..31 of the header unit of a live node are `st.lbr h`. -/
theorem hdr_lbr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 16 16 = st.lbr h := by
  obtain ⟨ent, he, -⟩ := live_ent hv
  rw [Store.lbr, hdrD_of_ent he]
  exact (hok.arena.node h ent he).1.lbr

theorem live_bounds {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : 1 ≤ h ∧ h + 3 ≤ img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨-, -, h2, -, h4⟩ := live_facts2 hok hv
  exact ⟨Nat.le_of_succ_le h2, ConLecheX86.F2.Prove.F7.viewE_span hok hv, h4⟩

/-- `testl $0xFFFF0000` / `andl $0xFFFF0000` of a header word: the range field, in place. -/
theorem lbr_mask (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 4294901760#32).toNat = ConLecheX86.Prove.Store.fld w 16 16 * 2 ^ 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (4294901760 : Nat) % 2 ^ 32 = (2 ^ 16 - 1) * 2 ^ 16 by decide,
    land_shifted_mask _ 16 16 rfl, fld_mod_low (by decide)]
  rfl

/-- The range field is `0` when the mask finds nothing. -/
theorem lbr_zero_of {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hz : BitVec.setWidth 32 (hdrAt img.us h) &&& 4294901760#32 = 0#32) :
    st.lbr h = 0 := by
  have e : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 16 16 = st.lbr h := hdr_lbr hok hv
  have := congrArg BitVec.toNat hz
  rw [lbr_mask] at this
  simp only [BitVec.toNat_ofNat] at this
  lia

/-- **The closedness test at range `0`**: the model's `looseBVarsBoundedFast coreWalkFuel 0 e` answers `true`, the
state unchanged. -/
theorem lbf_cut0 (T : TierI) {σ : RState} {e : Handle} (hwf : σ.store.WF) (hl : LiveE σ.store e)
    (h0 : σ.store.lbr e = 0) :
    @looseBVarsBoundedFast RState T.I coreWalkFuel 0 e σ = .ok (true, σ) := by
  letI := T.I
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨E, hd⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hwf' : (IndCtx.store σ).WF := by rw [T.store_eq]; exact hwf
  have hl' : LiveE (IndCtx.store σ) e := by rw [T.store_eq]; exact hl
  have hd' : (IndCtx.store σ).decodeE e = some E := by rw [T.store_eq]; exact hd
  have hb := ConLecheX86.Link.lbr_spec hwf hd
  have hs : (0 : Nat) < satLbr := by decide
  have hE : E.bvarBound = 0 := by have := hb.2 (by lia); lia
  have := Tbl.CtModelAux.lbf_run (k := 0) hwf' hl' hd'
  rw [hE] at this
  exact this

/-- **The closedness test through `has_loose_bvar_in(0, 2^32 - 1, e)`**: its answer `false` means the model's
`looseBVarsBoundedFast coreWalkFuel 0 e` answers `true`, and neither changes the state. -/
theorem lbf_hlb (T : TierI) {σ σ' : RState} {e : Handle} (hwf : σ.store.WF) (hl : LiveE σ.store e)
    (h : hasLooseBVarInH 0 (2 ^ 32 - 1) e σ = .ok (false, σ')) :
    σ' = σ ∧ @looseBVarsBoundedFast RState T.I coreWalkFuel 0 e σ = .ok (true, σ) := by
  letI := T.I
  unfold hasLooseBVarInH at h
  rw [if_neg (by decide)] at h
  obtain ⟨h1, h2⟩ := ConLecheX86.Link.pg_readS_ok.mp h
  have h1' : looseBVarInS σ.store (2 ^ 32 - 1) e 0 = some false := h1
  refine ⟨h2, ?_⟩
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨E, hd⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hwf' : (IndCtx.store σ).WF := by rw [T.store_eq]; exact hwf
  have hl' : LiveE (IndCtx.store σ) e := by rw [T.store_eq]; exact hl
  have hd' : (IndCtx.store σ).decodeE e = some E := by rw [T.store_eq]; exact hd
  rw [ConLecheX86.Link.pg_looseBVarInS_spec hwf hd,
    Tbl.CtModelAux.inP_eq (N := 2 ^ 16) (w := 2 ^ 32 - 1) (by decide) E (Tbl.CtModelAux.bvarsLt_of_decode hwf hd) 0]
    at h1'
  have hE : decide (E.bvarBound ≤ 0) = true := by
    cases hq : decide (E.bvarBound ≤ 0)
    · rw [hq] at h1'; simp at h1'
    · rfl
  have := Tbl.CtModelAux.lbf_run (k := 0) hwf' hl' hd'
  rw [hE] at this
  exact this

/-! ## The recursor's level-parameter list in BLOCK, lent read-only -/

/-- The u32 halves of a word list, the low half first. -/
def halves : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | w :: ws => w.extractLsb' 0 32 :: w.extractLsb' 32 32 :: halves ws

theorem halves_length : ∀ ws : List (BitVec 64), (halves ws).length = 2 * ws.length
  | [] => rfl
  | _ :: ws => by simp only [halves, List.length_cons, halves_length ws]; lia

/-- **A read-only 64-bit cell is its two read-only 32-bit halves**. -/
theorem pointsTo64RO_halves (a v : BitVec 64) :
    (a ↦₆₄ᵣ v) = ((a ↦₃₂ᵣ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ᵣ v.extractLsb' 32 32)) := by
  rw [pointsTo64RO_eq, pointsTo32RO_eq, pointsTo32RO_eq]
  have e := pointsToBytesRO_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    lia

/-- A read-only word list is the read-only list of its halves. -/
theorem words64RO_halves : ∀ (a : BitVec 64) (ws : List (BitVec 64)), (a ↦₆₄ᵣ* ws) = (a ↦₃₂ᵣ* halves ws)
  | _, [] => rfl
  | a, w :: ws => by
    rw [pointsToWords64RO_cons, halves, pointsToWords32RO_cons, pointsToWords32RO_cons, pointsTo64RO_halves,
      words64RO_halves (a + 8#64) ws, sepConj_assoc, show a + 4#64 + 4#64 = a + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The halves as numbers: half `j` is `u32At ws 0 j`. -/
theorem halves_getElem : ∀ (ws : List (BitVec 64)) (j : Nat) (hj : j < (halves ws).length),
    ((halves ws)[j]).toNat = ConLecheX86.Prove.F1.Decl.u32At ws 0 j
  | [], j, h => by simp [halves] at h
  | w :: ws, 0, _ => by
    simp [halves, ConLecheX86.Prove.F1.Decl.u32At]
  | w :: ws, 1, _ => by
    simp [halves, ConLecheX86.Prove.F1.Decl.u32At, Nat.shiftRight_eq_div_pow]
  | w :: ws, j + 2, h => by
    have hj : j < (halves ws).length := by simp only [halves, List.length_cons] at h; lia
    have e : (halves (w :: ws))[j + 2] = (halves ws)[j] := by simp only [halves, List.getElem_cons_succ]
    rw [e, halves_getElem ws j hj]
    simp only [ConLecheX86.Prove.F1.Decl.u32At, Nat.zero_add]
    rw [show (j + 2) / 2 = j / 2 + 1 by lia, show (j + 2) % 2 = j % 2 by lia, List.getD_cons_succ]

/-- `u32At` of a window of the words. -/
theorem u32At_window (ws : List (BitVec 64)) (o n j : Nat) (hj : j < 2 * n) :
    ConLecheX86.Prove.F1.Decl.u32At ((ws.drop o).take n) 0 j = ConLecheX86.Prove.F1.Decl.u32At ws o j := by
  simp only [ConLecheX86.Prove.F1.Decl.u32At, Nat.zero_add]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by lia),
    List.getElem?_drop]

theorem u32At_lt (ws : List (BitVec 64)) (o j : Nat) : ConLecheX86.Prove.F1.Decl.u32At ws o j < 2 ^ 32 := by
  unfold ConLecheX86.Prove.F1.Decl.u32At; exact Nat.mod_lt _ (by decide)

/-- **The level-parameter list `lps` of BLOCK at `L`, lent read-only**: with `top ≤ |bw|` (the list's words inside
BLOCK's words), a copy of the count cell and of `HsRO (L + 4) lps`, with the rest `X` of the list's words, comes out
of BLOCK's cells and goes back. -/
theorem blk_lps [XHost] {b : Blk} {L : BitVec 64} {lps : List Handle} (hL : b.LpsL L lps)
    (htop : b.top ≤ b.bw.length) (hacc : b.acc) :
    ∃ X : SepProp, lps.length < 2 ^ 32 ∧ (∀ x ∈ lps, x < 2 ^ 32) ∧ RdOK L (4 * (lps.length + 1)) ∧
      (b.cells ⊢ b.cells ∗ ((L ↦₃₂ᵣ BitVec.ofNat 32 lps.length) ∗ HsRO (L + 4#64) lps ∗ X)) ∧
      (b.cells ∗ ((L ↦₃₂ᵣ BitVec.ofNat 32 lps.length) ∗ HsRO (L + 4#64) lps ∗ X) ⊢ b.cells) := by
  obtain ⟨l, hLeq, hw, h0, hi⟩ := hL
  subst hLeq
  have hnk : lps.length + 1 ≤ 2 * ConLecheX86.Prove.F1.Decl.lpsWords lps.length := by
    unfold ConLecheX86.Prove.F1.Decl.lpsWords; lia
  generalize hn : ConLecheX86.Prove.F1.Decl.lpsWords lps.length = n at hw hnk
  have hln : l + n ≤ b.bw.length := by lia
  generalize hrec : (b.bw.drop l).take n = rec
  have hrl : rec.length = n := by rw [← hrec, List.length_take, List.length_drop]; lia
  have hhl : (halves rec).length = 2 * n := by rw [halves_length, hrl]
  have hk32 : lps.length < 2 ^ 32 := by rw [← h0]; exact u32At_lt _ _ _
  have hx32 : ∀ x ∈ lps, x < 2 ^ 32 := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
    rw [← hi i hi']; exact u32At_lt _ _ _
  have hhv : ∀ j (hj : j < (halves rec).length),
      ((halves rec)[j]).toNat = ConLecheX86.Prove.F1.Decl.u32At b.bw l j := by
    intro j hj
    rw [halves_getElem rec j hj, ← hrec, u32At_window b.bw l n j (by lia)]
  have htake : (halves rec).take (lps.length + 1) = BitVec.ofNat 32 lps.length :: lps.map (BitVec.ofNat 32) := by
    apply List.ext_getElem
    · simp only [List.length_take, hhl, List.length_cons, List.length_map]; lia
    · intro j h1 h2
      have hj : j < (halves rec).length := by simp only [List.length_take] at h1; lia
      rw [List.getElem_take]
      apply BitVec.eq_of_toNat_eq
      rw [hhv j hj]
      cases j with
      | zero => simp only [List.getElem_cons_zero, BitVec.toNat_ofNat]; rw [h0, Nat.mod_eq_of_lt hk32]
      | succ i =>
        have hi' : i < lps.length := by simp only [List.length_cons, List.length_map] at h2; lia
        simp only [List.getElem_cons_succ, List.getElem_map, BitVec.toNat_ofNat]
        rw [hi i hi', Nat.mod_eq_of_lt (hx32 _ (List.getElem_mem hi'))]
  generalize hD : (halves rec).drop (lps.length + 1) = D
  have e1 : halves rec = (BitVec.ofNat 32 lps.length :: lps.map (BitVec.ofNat 32)) ++ D := by
    rw [← htake, ← hD, List.take_append_drop]
  have hcells : ((b.bb + BitVec.ofNat 64 (8 * l)) ↦₆₄ᵣ* rec) =
      ((b.bb + BitVec.ofNat 64 (8 * l)) ↦₃₂ᵣ BitVec.ofNat 32 lps.length) ∗
      ((b.bb + BitVec.ofNat 64 (8 * l) + 4#64) ↦₃₂ᵣ* lps.map (BitVec.ofNat 32)) ∗
      ((b.bb + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 (4 * (lps.length + 1))) ↦₃₂ᵣ* D) := by
    rw [words64RO_halves, e1, words32RO_append, pointsToWords32RO_cons, sepConj_assoc]
    simp only [List.length_cons, List.length_map]
  have hRd : RdOK (b.bb + BitVec.ofNat 64 (8 * l)) (4 * (lps.length + 1)) := by
    refine RdOK.within hacc ?_
    rw [show (b.bb + BitVec.ofNat 64 (8 * l) - b.bb).toNat = (8 * l) % 2 ^ 64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    have := Nat.mod_le (8 * l) (2 ^ 64)
    lia
  have hRd4 : RdOK (b.bb + BitVec.ofNat 64 (8 * l) + 4#64) (4 * lps.length) := by
    refine RdOK.within hRd ?_
    rw [show (b.bb + BitVec.ofNat 64 (8 * l) + 4#64 - (b.bb + BitVec.ofNat 64 (8 * l))).toNat = 4 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    lia
  have hhs : HsRO (b.bb + BitVec.ofNat 64 (8 * l) + 4#64) lps =
      ((b.bb + BitVec.ofNat 64 (8 * l) + 4#64) ↦₃₂ᵣ* lps.map (BitVec.ofNat 32)) := by
    rw [ConLecheX86.Prove.F11.G4.P1.hsRO_eq, pure_sepConj_of_true ⟨hx32, hRd4⟩]
  have hr : rec = (b.bw.drop l).take rec.length := by rw [hrl, hrec]
  refine ⟨(b.bb + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 (4 * (lps.length + 1))) ↦₃₂ᵣ* D,
    hk32, hx32, hRd, ?_, ?_⟩
  · rw [hhs, ← hcells]
    exact chunk_take b.bb b.bw l rec (by lia) hr
  · rw [hhs, ← hcells]
    exact chunk_give b.bb b.bw l rec (by lia) hr

/-- The count cell and `HsRO` of the handles are `LpsRO` (given its pure facts). -/
theorem lpsRO_of [XHost] {L : BitVec 64} {lps : List Handle} (hk : lps.length < 2 ^ 32)
    (hx : ∀ x ∈ lps, x < 2 ^ 32) (hRd : RdOK L (4 * (lps.length + 1))) :
    ((L ↦₃₂ᵣ BitVec.ofNat 32 lps.length) ∗ HsRO (L + 4#64) lps) = LpsRO L lps := by
  have hRd4 : RdOK (L + 4#64) (4 * lps.length) := by
    refine RdOK.within hRd ?_
    rw [show (L + 4#64 - L).toNat = 4 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    lia
  rw [ConLecheX86.Prove.F11.G4.P1.hsRO_eq, pure_sepConj_of_true ⟨hx, hRd4⟩]
  ext h
  unfold LpsRO
  rw [holds_sepExists_iff]
  constructor
  · intro hh
    refine ⟨ConLecheX86.Prove.F11.G4.P1.u32l lps, ?_⟩
    rw [pure_sepConj]
    exact ⟨⟨ConLecheX86.Prove.F11.G4.P1.u32l_toNat hx, hk, hRd⟩, hh⟩
  · rintro ⟨vs, hv⟩
    rw [pure_sepConj] at hv
    obtain ⟨⟨h1, -, -⟩, h3⟩ := hv
    obtain ⟨e, -⟩ := ConLecheX86.Prove.F11.G4.P1.map_toNat_eq h1
    subst e
    exact h3

/-! ## One recursor's model run, from the runs of its parts -/

section Model

variable [I : IndCtx RState]

theorem recTyOk_run (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) (rc : RecShape) (c : Nat)
    (ci : TargetMajor) (gty : Handle) {σ0 σ1 σ2 σ3 σj : RState}
    (hc : g.cls[c]? = some ci)
    (h1 : (rc.tgt == ci.member.getD k) = true)
    (h2 : (rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + ci.nIdx) = true)
    (hg : (classGenRecTyF2 g c : AM RState (Option Handle)) σ0 = .ok (some gty, σ1))
    (hf : (fe.find? rc.cvR.name : AM RState (Option CInfoH)) σ1 = .ok (none, σ2))
    (hl : (litShapeOkF2 (.axiomInfo ⟨rc.cvR.name, rc.cvR.levelParams, gty⟩) : AM RState Bool) σ2 = .ok (true, σ3))
    (hn : nameNodup rc.cvR.levelParams = true)
    (hr : (recTyRest mode fe rc.cvR ⟨rc.cvR.name, rc.cvR.levelParams, gty⟩ : AM RState Unit) σ3 = .ok ((), σj)) :
    (classRecTyOkF2 mode fe g k rc rc.cvR c : AM RState CValH) σ0 = .ok (⟨rc.cvR.name, rc.cvR.levelParams, gty⟩, σj) := by
  unfold recTyRest at hr
  simp only [beq_iff_eq, Bool.and_eq_true] at h1 h2
  simp only [CValH.levelParams] at hn hl hr ⊢
  simp only [classRecTyOkF2, classRecTyCheckF2, constOk_split I, targetMajorAtF2, hc, bind, StateT.bind, Pure.pure,
    StateT.pure, Except.pure, Except.bind, beq_iff_eq, Bool.and_eq_true, h1, h2, ↓reduceIte, and_self, hg, hf, hl,
    hn, Option.isSome_none, Bool.false_eq_true, Bool.not_true, Bool.true_eq_false, Bool.not_false,
    CValH.levelParams] at hr ⊢
  simp only [hr]

end Model

/-! ## An MS opened at one TMAJ -/

theorem addr64_step (b : BitVec 64) (j : Nat) :
    b + 64#64 + BitVec.ofNat 64 (64 * j) = b + BitVec.ofNat 64 (64 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

section RO

variable [XHost]

theorem msRO_split : ∀ (j : Nat) (b : BitVec 64) (ms : List TargetMajor) (hj : j < ms.length),
    msRO b ms = (msRO b (ms.take j) ∗ (TmajRO (b + BitVec.ofNat 64 (64 * j)) ms[j] ∗
      msRO (b + BitVec.ofNat 64 (64 * (j + 1))) (ms.drop (j + 1))))
  | 0, b, M :: ms, _ => by
    simp only [msRO, List.take_zero, emp_sepConj, List.getElem_cons_zero, List.drop_succ_cons,
      List.drop_zero]
    congr 1
    · congr 1; exact (BitVec.add_zero b).symm
  | j + 1, b, M :: ms, hj => by
    rw [msRO, msRO_split j (b + 64#64) ms (by simpa using hj)]
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, msRO, addr64_step]
    rw [sepConj_assoc]

def groTmajHole (a : BitVec 64) (g : ClassGen) (q : GGhost) (c : Nat) : SepProp :=
  ⌜GOK g q.gw ∧ RdOK a 64 ∧ q.rd.slots = g.slots ∧ RdFits q.rd q.Ps ∧ RdOK (gRD q.gw) 24 ∧
      RdOK q.SA (24 * q.rd.slots.length)⌝ ∗ (a ↦₆₄ᵣ* q.gw) ∗
    HsRO (gParams q.gw) g.params ∗
    (msRO (gMS q.gw) (g.cls.take c) ∗
      msRO (gMS q.gw + BitVec.ofNat 64 (64 * (c + 1))) (g.cls.drop (c + 1))) ∗
    HsRO (gFormers q.gw) g.formerTys ∗ RdRO (gRD q.gw) q.rd g.cls.length q.SA q.RC q.Ps ∗
    CtorsRO (gCtors q.gw) g.ctors ∗ HsRO (gPre q.gw) g.pre

/-- **A G opened at the class record of class `c`**: the TMAJ beside the rest of the G (an equality). -/
theorem gro_tmaj_split {a : BitVec 64} {g : ClassGen} {q : GGhost} {c : Nat} (hc : c < g.cls.length) :
    GRO a g q = (TmajRO (gMS q.gw + BitVec.ofNat 64 (64 * c)) g.cls[c] ∗ groTmajHole a g q c) := by
  unfold GRO GROw groTmajHole
  rw [msRO_split c (gMS q.gw) g.cls hc]
  ac_rfl

end RO

end ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Loop
