import ConLecheX86.F2.Prove.F9.PinsB.LitShapeForms
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShape
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB

/-- The first row whose name slot holds the handle is the first row with its name. -/
theorem look_table {st : Store} {hs : List (BitVec 32)} {n : Nat} {N : Name} (hwf : st.WF)
    (hn : st.decodeN n = some N) : ∀ (tbl : List ShapeV),
    (∀ s ∈ tbl, st.decodeN (hs.getD s.s.n 0#32).toNat = some s.N) →
    look hs n (tbl.map (·.s)) = (tbl.find? (fun s => s.N == N)).map (·.s)
  | [], _ => rfl
  | s :: l, h => by
    have hs1 := h s (List.mem_cons_self ..)
    have ih := look_table hwf hn l (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
    have e : (s.N = N) ↔ n = (hs.getD s.s.n 0#32).toNat := by
      constructor
      · intro he; rw [he] at hs1; exact decodeN_inj hwf hn hs1
      · intro he; rw [← he, hn] at hs1; exact (Option.some.inj hs1).symm
    show (if n = (hs.getD s.s.n 0#32).toNat then some s.s else look hs n (l.map (·.s))) = _
    by_cases hc : s.N = N
    · rw [List.find?_cons_of_pos (by simpa using hc), ite_eq_left (e.mp hc)]; rfl
    · rw [List.find?_cons_of_neg (by simpa using hc), ite_eq_right (fun hh => hc (e.mpr hh)), ih]

/-- A fixed shape on handles: no level parameter and one handle compare. -/
theorem k0_handles {st : Store} {cv : CValH} {v : ConstantVal} (hwf : st.WF) (hv : st.decCV cv = some v)
    {h : Handle} {E : Expr} (hE : st.decodeE h = some E) :
    k0 v E = (decide (cv.lps.length = 0) && decide (cv.type = h)) := by
  have hd := decCV_iff.mp hv
  have e1 : v.levelParams.length = cv.lps.length := mapM_some_length hd.2.1
  have e2 : v.type = E ↔ cv.type = h := by
    constructor
    · intro he; have h1 := hd.2.2; rw [he] at h1; exact decodeE_inj hwf h1 hE
    · intro he; have h1 := hd.2.2; rw [he, hE] at h1; exact (Option.some.inj h1).symm
  unfold k0
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.isEmpty_iff_length_eq_zero, beq_iff_eq, decide_eq_true_eq, e1, e2]

/-- A shape at one level parameter on handles: the lockstep compare with the pin at `u := param p`. -/
theorem k1_handles {st : Store} {cv : CValH} {v : ConstantVal} (hv : st.decCV cv = some v) (E : Expr) :
    k1 uN v E = (decide (cv.lps.length = 1) &&
      st.pinEqE cv.type (ConLecheX86.F2.Prove.F9.PinEq.subE [uN] v.levelParams E)) := by
  have hd := decCV_iff.mp hv
  have e1 : v.levelParams.length = cv.lps.length := mapM_some_length hd.2.1
  unfold k1
  rcases hl : v.levelParams with _ | ⟨p, _ | ⟨q, l⟩⟩
  · rw [hl] at e1; simp [← e1]
  · rw [hl] at e1
    simp only [← e1, List.length_singleton, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, beq_iff_eq, pinEqE_iff _ hd.2.2]
    exact Iff.rfl
  · rw [hl] at e1; simp [← e1]

/-- **The answer on handles is the table's check.** -/
theorem litShapeM_table {st : Store} {hs : List (BitVec 32)} {cv : CValH} {v : ConstantVal} (hwf : st.WF)
    (hv : st.decCV cv = some v) {tbl : List ShapeV} (hrows : tbl.map (·.s) = shapes)
    (hN : ∀ s ∈ tbl, st.decodeN (hs.getD s.s.n 0#32).toNat = some s.N)
    (hE : ∀ s ∈ tbl, st.decodeE (hs.getD s.s.t 0#32).toNat = some s.E) :
    litShapeM st hs cv = some (shapeOkV uN tbl v) := by
  have hd := decCV_iff.mp hv
  have hl := look_table hwf hd.1 tbl hN
  rw [hrows] at hl
  unfold shapeOkV
  cases hf : tbl.find? (fun s => s.N == v.name) with
  | none => rw [hf] at hl; exact litShapeM_none hl
  | some s =>
    rw [hf] at hl
    have hEs := hE s (List.mem_of_find?_eq_some hf)
    obtain ⟨⟨n, t, u⟩, N, E⟩ := s
    cases u with
    | false =>
      rw [litShapeM_k0 ⟨n, hl⟩]
      exact congrArg some (k0_handles hwf hv hEs).symm
    | true =>
      rw [litShapeM_k1 ⟨n, hl⟩, k1M_eq hEs hd.2.1]
      exact congrArg some (k1_handles hv E).symm

/-- **`SlotsTie`** from the slots of the pinned table and con-leche's `litShapeOk` as the table's check. -/
theorem slotsTie_of {tbl : List ShapeV} (hrows : tbl.map (·.s) = shapes) (h80 : gN gH 80 = some uN)
    (hslots : ∀ s ∈ tbl, gN gH s.s.n = some s.N ∧ gE gH s.s.t = some s.E)
    (hL : ∀ v, litShapeOk (.axiomInfo v) = shapeOkV uN tbl v)
    (hcl : (tbl.all fun s => !s.E.hasFvar) = true := by rfl) : SlotsTie := by
  intro st hs cv hwf hp ⟨v, hv⟩
  have hN : ∀ s ∈ tbl, st.decodeN (hs.getD s.s.n 0#32).toNat = some s.N := fun s h => hp.name (hslots s h).1
  have hE : ∀ s ∈ tbl, st.decodeE (hs.getD s.s.t 0#32).toNat = some s.E := fun s h =>
    hp.expr (hslots s h).2 (by simpa using List.all_eq_true.mp hcl s h)
  refine ⟨⟨hp.1, hp.name h80, fun i hi => ?_⟩, ?_⟩
  · have hm : ∃ s ∈ shapes, s.t = i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨s, hsm, rfl⟩ := hm
    rw [← hrows, List.mem_map] at hsm
    obtain ⟨sv, hsv, rfl⟩ := hsm
    exact ⟨sv.E, hE sv hsv⟩
  · rw [litShapeM_table hwf hv hrows hN hE, litShapeOkH_eq hv, hL v]

end ConLecheX86.F2.Prove.F9.PinsB.LitShape
