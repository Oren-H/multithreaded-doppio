-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockBase2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Tag2

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32)

namespace ConLecheX86.F2.Prove.F11.Blk.RbCut
open_if_ns ConLecheX86.Prove.F11.Blk.RbCut ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## E1: the block's records -/

section E1

variable {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH}

/-- The counts of the header word at `o`. -/
abbrev hT (bw : List (BitVec 64)) (o : Nat) : Nat := (bw.getD o 0#64).toNat % 2 ^ 16
abbrev hC (bw : List (BitVec 64)) (o : Nat) : Nat := (bw.getD o 0#64).toNat / 2 ^ 16 % 2 ^ 16
abbrev hR (bw : List (BitVec 64)) (o : Nat) : Nat := (bw.getD o 0#64).toNat / 2 ^ 32 % 2 ^ 16

namespace RbmAux

open F1.Decl (ciKind MemberAt MembersAt membersWords ciWords)

/-- The record makers of the three kinds. -/
def tI (p : CValH × IndCapsH) : CInfoH := .indInfo p.1 p.2
def cI (p : CValH × Nat × Nat × Handle) : CInfoH := .ctorInfo p.1 p.2.1 p.2.2.1 p.2.2.2
def rI (r : CValH × Nat × Nat × Bool × List RecRuleH) : CInfoH :=
  .recInfo r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
def pr (c : CValH × Nat × Nat × Handle) : CValH × Nat × Nat := (c.1, c.2.1, c.2.2.1)

/-- Their inverses (a default at another kind). -/
def gT : CInfoH → CValH × IndCapsH
  | .indInfo cv caps => (cv, caps)
  | _ => default
def gC : CInfoH → CValH × Nat × Nat × Handle
  | .ctorInfo cv nP nF T => (cv, nP, nF, T)
  | _ => default
def gR : CInfoH → CValH × Nat × Nat × Bool × List RecRuleH
  | .recInfo cv a b k rs => (cv, a, b, k, rs)
  | _ => default

theorem tI_gT {x : CInfoH} (h : ciKind x = 1) : tI (gT x) = x := by
  cases x <;> simp_all [ciKind, tI, gT]
theorem cI_gC {x : CInfoH} (h : ciKind x = 2) : cI (gC x) = x := by
  cases x <;> simp_all [ciKind, cI, gC]
theorem rI_gR {x : CInfoH} (h : ciKind x = 3) : rI (gR x) = x := by
  cases x <;> simp_all [ciKind, rI, gR]

theorem map_back {α : Type} {l : List CInfoH} {g : CInfoH → α} {f : α → CInfoH} (hfg : ∀ x ∈ l, f (g x) = x) :
    (l.map g).map f = l := by
  rw [List.map_map]
  exact (List.map_congr_left (fun x hx => hfg x hx)).trans (List.map_id l)

theorem splitRecs_map : ∀ (C : List (CValH × Nat × Nat × Bool × List RecRuleH)),
    blockSplitRecs (C.map rI) = some C
  | [] => rfl
  | ⟨a, b, c, d, e⟩ :: C => by
    simp only [List.map_cons, rI, blockSplitRecs, splitRecs_map C]

theorem splitCtors_map : ∀ (B : List (CValH × Nat × Nat × Handle)) (C : List (CValH × Nat × Nat × Bool × List RecRuleH)),
    blockSplitCtors (B.map cI ++ C.map rI) = some (B.map pr, C)
  | [], [] => rfl
  | [], r :: C => by
    have := splitRecs_map (r :: C)
    simp only [List.map_nil, List.nil_append, List.map_cons] at this ⊢
    rw [blockSplitCtors, this]
    intro _ _ _ _ _ h; simp [rI] at h
  | ⟨a, b, c, d⟩ :: B, C => by
    simp only [List.map_cons, List.cons_append, cI, blockSplitCtors, splitCtors_map B C, pr]

theorem split_map : ∀ (A : List (CValH × IndCapsH)) (B : List (CValH × Nat × Nat × Handle))
    (C : List (CValH × Nat × Nat × Bool × List RecRuleH)),
    blockSplit (A.map tI ++ B.map cI ++ C.map rI) = some (A.map Prod.fst, B.map pr, C)
  | [], B, C => by
    have := splitCtors_map B C
    simp only [List.map_nil, List.nil_append] at this ⊢
    rw [blockSplit, this]
    intro _ _ _ h
    cases B with
    | nil => cases C with
      | nil => simp at h
      | cons r C => simp [rI] at h
    | cons c B => simp [cI] at h
  | ⟨a, b⟩ :: A, B, C => by
    simp only [List.map_cons, List.cons_append, tI, blockSplit, List.append_assoc]
    have := split_map A B C
    simp only [List.append_assoc] at this
    rw [this]

theorem flagRecs_map : ∀ (A : List (CValH × IndCapsH)) (B : List (CValH × Nat × Nat × Handle))
    (C : List (CValH × Nat × Nat × Bool × List RecRuleH)),
    blockFlagRecs (A.map tI ++ B.map cI ++ C.map rI) = A.map (·.2.flags)
  | [], [], [] => rfl
  | [], [], r :: C => by simp only [List.map_nil, List.nil_append, List.map_cons, rI, blockFlagRecs]
  | [], c :: B, C => by simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, cI, blockFlagRecs]
  | ⟨a, b⟩ :: A, B, C => by
    simp only [List.map_cons, List.cons_append, tI, blockFlagRecs, List.append_assoc]
    have := flagRecs_map A B C
    simp only [List.append_assoc] at this
    rw [this]

theorem membersAt_append {ws : List (BitVec 64)} {top : Nat} : ∀ {p : Nat} {l1 l2 : List CInfoH},
    MembersAt ws top p (l1 ++ l2) → MembersAt ws top p l1 ∧ MembersAt ws top (p + membersWords l1) l2
  | p, [], l2, h => ⟨trivial, by simpa [membersWords] using h⟩
  | p, m :: ms, l2, h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := membersAt_append h2
    refine ⟨⟨h1, h3⟩, ?_⟩
    simp only [membersWords, ← Nat.add_assoc]
    exact h4

theorem membersAt_T {ws : List (BitVec 64)} {top : Nat} : ∀ {p : Nat} {A : List (CValH × IndCapsH)},
    MembersAt ws top p (A.map tI) → ∀ m (hm : m < A.length), MemberAt ws top (p + 4 * m) (tI A[m])
  | p, [], _, m, hm => absurd hm (Nat.not_lt_zero _)
  | p, a :: A, h, 0, _ => h.1
  | p, a :: A, h, m + 1, hm => by
    have := membersAt_T h.2 m (by simpa using hm)
    rw [show p + 4 * (m + 1) = p + ciWords (tI a) + 4 * m by simp [ciWords, tI]; omega]
    exact this

theorem membersAt_C {ws : List (BitVec 64)} {top : Nat} : ∀ {p : Nat} {B : List (CValH × Nat × Nat × Handle)},
    MembersAt ws top p (B.map cI) → ∀ m (hm : m < B.length), MemberAt ws top (p + 4 * m) (cI B[m])
  | p, [], _, m, hm => absurd hm (Nat.not_lt_zero _)
  | p, a :: A, h, 0, _ => h.1
  | p, a :: A, h, m + 1, hm => by
    have := membersAt_C h.2 m (by simpa using hm)
    rw [show p + 4 * (m + 1) = p + ciWords (cI a) + 4 * m by simp [ciWords, cI]; omega]
    exact this

theorem membersAt_R {ws : List (BitVec 64)} {top : Nat} : ∀ {p : Nat}
    {C : List (CValH × Nat × Nat × Bool × List RecRuleH)},
    MembersAt ws top p (C.map rI) → ∀ m (hm : m < C.length),
      MemberAt ws top (p + ((C.take m).map fun r => 4 + 2 * r.2.2.2.2.length).sum) (rI C[m])
  | p, [], _, m, hm => absurd hm (Nat.not_lt_zero _)
  | p, a :: A, h, 0, _ => by simpa using h.1
  | p, a :: A, h, m + 1, hm => by
    have := membersAt_R h.2 m (by simpa using hm)
    rw [show p + ((List.take (m + 1) (a :: A)).map fun r => 4 + 2 * r.2.2.2.2.length).sum =
      p + ciWords (rI a) + ((A.take m).map fun r => 4 + 2 * r.2.2.2.2.length).sum by
        simp [ciWords, rI, List.take_succ_cons, List.map_cons, List.sum_cons]; omega]
    exact this

theorem membersWords_append : ∀ (l1 l2 : List CInfoH), membersWords (l1 ++ l2) = membersWords l1 + membersWords l2
  | [], l2 => by simp [membersWords]
  | m :: ms, l2 => by simp only [List.cons_append, membersWords, membersWords_append ms l2]; omega

theorem membersWords_T : ∀ (A : List (CValH × IndCapsH)), membersWords (A.map tI) = 4 * A.length
  | [] => rfl
  | a :: A => by simp only [List.map_cons, membersWords, membersWords_T A, ciWords, tI, List.length_cons]; omega

theorem membersWords_C : ∀ (B : List (CValH × Nat × Nat × Handle)), membersWords (B.map cI) = 4 * B.length
  | [] => rfl
  | a :: A => by simp only [List.map_cons, membersWords, membersWords_C A, ciWords, cI, List.length_cons]; omega

/-- **The decomposition of a decoded BLOCK entry**: `nT` TYPE records, `nC` CTOR records, `nR` REC records. -/
theorem decomp {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH} (h : F1.Decl.BlockAt bw top o block) :
    ∃ (A : List (CValH × IndCapsH)) (B : List (CValH × Nat × Nat × Handle))
      (C : List (CValH × Nat × Nat × Bool × List RecRuleH)),
      block = A.map tI ++ B.map cI ++ C.map rI ∧ A.length = hT bw o ∧ B.length = hC bw o ∧
        C.length = hR bw o ∧ MembersAt bw top (o + 1) block := by
  obtain ⟨nT, nC, nR, h1, h2, h3, hlen, hw, hk, -, hm⟩ := h
  have hT' : hT bw o = nT := by simp only [hT, hw]; omega
  have hC' : hC bw o = nC := by simp only [hC, hw]; omega
  have hR' : hR bw o = nR := by simp only [hR, hw]; omega
  have e1 : block = block.take nT ++ (block.drop nT).take nC ++ block.drop (nT + nC) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  refine ⟨(block.take nT).map gT, ((block.drop nT).take nC).map gC, (block.drop (nT + nC)).map gR, ?_, ?_, ?_, ?_, hm⟩
  · rw [map_back, map_back, map_back]
    · exact e1
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      apply rI_gR
      simp only [List.getElem_drop, List.length_drop] at hi ⊢
      rw [hk _ (by omega)]
      simp only [show ¬ (nT + nC + i < nT) by omega, show ¬ (nT + nC + i < nT + nC) by omega, ite_false]
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      apply cI_gC
      simp only [List.getElem_take, List.getElem_drop, List.length_drop, List.length_take] at hi ⊢
      rw [hk _ (by omega)]
      simp only [show ¬ (nT + i < nT) by omega, show (nT + i < nT + nC) by omega, ite_false, ite_true]
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      apply tI_gT
      simp only [List.getElem_take, List.length_take] at hi ⊢
      rw [hk _ (by omega)]
      simp only [show (i < nT) by omega, ite_true]
  · simp only [List.length_map, List.length_take]; omega
  · simp only [List.length_map, List.length_take, List.length_drop]; omega
  · simp only [List.length_map, List.length_drop]; omega

theorem parts_eq (A : List (CValH × IndCapsH)) (B : List (CValH × Nat × Nat × Handle))
    (C : List (CValH × Nat × Nat × Bool × List RecRuleH)) :
    parts (A.map tI ++ B.map cI ++ C.map rI) = (A.map Prod.fst, B.map pr, C) := by
  simp only [parts, split_map, Option.getD_some]

end RbmAux

open RbmAux

theorem split_some (h : F1.Decl.BlockAt bw top o block) : blockSplit block = some (parts block) := by
  obtain ⟨A, B, C, rfl, -⟩ := decomp h
  rw [parts_eq, split_map]

theorem parts_len (h : F1.Decl.BlockAt bw top o block) :
    (parts block).1.length = hT bw o ∧ (parts block).2.1.length = hC bw o ∧
      (parts block).2.2.length = hR bw o := by
  obtain ⟨A, B, C, rfl, hA, hB, hC, -⟩ := decomp h
  rw [parts_eq]
  simp only [List.length_map]
  exact ⟨hA, hB, hC⟩

theorem flagRecs_len (h : F1.Decl.BlockAt bw top o block) : (blockFlagRecs block).length = hT bw o := by
  obtain ⟨A, B, C, rfl, hA, -⟩ := decomp h
  rw [flagRecs_map, List.length_map, hA]

/-- TYPE record `m` at word `o + 1 + 4 m`. -/
theorem type_at (h : F1.Decl.BlockAt bw top o block) {m : Nat} {cv : CValH} (hm : (parts block).1[m]? = some cv) :
    ∃ caps, F1.Decl.MemberAt bw top (o + 1 + 4 * m) (.indInfo cv caps) ∧ tyFlags block m = caps.flags := by
  obtain ⟨A, B, C, rfl, hA, -, -, hM⟩ := decomp h
  rw [parts_eq] at hm
  simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff] at hm
  obtain ⟨a, ⟨hmA, rfl⟩, rfl⟩ := hm
  refine ⟨A[m].2, ?_, ?_⟩
  · have := membersAt_T (membersAt_append (membersAt_append hM).1).1 m hmA
    exact this
  · simp only [tyFlags, flagRecs_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hmA,
      Option.map_some, Option.getD_some]

/-- CTOR record `j` at word `o + 1 + 4 nT + 4 j`. -/
theorem ctor_at (h : F1.Decl.BlockAt bw top o block) {j : Nat} {c : CValH × Nat × Nat}
    (hj : (parts block).2.1[j]? = some c) :
    ∃ T', F1.Decl.MemberAt bw top (o + 1 + 4 * hT bw o + 4 * j) (.ctorInfo c.1 c.2.1 c.2.2 T') := by
  obtain ⟨A, B, C, rfl, hA, -, -, hM⟩ := decomp h
  rw [parts_eq] at hj
  simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff] at hj
  obtain ⟨a, ⟨hjB, rfl⟩, rfl⟩ := hj
  refine ⟨B[j].2.2.2, ?_⟩
  have h1 := (membersAt_append hM).1
  have h2 := membersAt_C (membersAt_append h1).2 j hjB
  rw [membersWords_T, hA] at h2
  exact h2

/-- REC record `j` at word `o + recW ..`. -/
theorem rec_at (h : F1.Decl.BlockAt bw top o block) {j : Nat} {r : CValH × Nat × Nat × Bool × List RecRuleH}
    (hj : (parts block).2.2[j]? = some r) :
    F1.Decl.MemberAt bw top (o + recW (parts block).2.2 (hT bw o) (hC bw o) j)
      (.recInfo r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) := by
  obtain ⟨A, B, C, rfl, hA, hB, -, hM⟩ := decomp h
  rw [parts_eq] at hj ⊢
  simp only [List.getElem?_eq_some_iff] at hj
  obtain ⟨hjC, rfl⟩ := hj
  have h2 := membersAt_R (membersAt_append hM).2 j hjC
  rw [membersWords_append, membersWords_T, membersWords_C] at h2
  have hpos : o + recW C (hT bw o) (hC bw o) j = o + 1 + (4 * A.length + 4 * B.length) +
      ((C.take j).map fun r => 4 + 2 * r.2.2.2.2.length).sum := by
    simp only [recW, hA, hB]; omega
  dsimp only
  rw [hpos]; exact h2

/-- The words of REC records (`ciWords` of each). -/
theorem membersWords_R : ∀ (C : List (CValH × Nat × Nat × Bool × List RecRuleH)),
    F1.Decl.membersWords (C.map rI) = (C.map fun r => 4 + 2 * r.2.2.2.2.length).sum
  | [] => rfl
  | r :: C => by
    simp only [List.map_cons, F1.Decl.membersWords, membersWords_R C, F1.Decl.ciWords, rI, List.sum_cons]

/-- A prefix sum and the next element stay within the sum. -/
theorem sum_take_add_getElem_le : ∀ (l : List Nat) (n : Nat) (h : n < l.length), (l.take n).sum + l[n] ≤ l.sum
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, _ => by
    simp only [List.take_zero, List.sum_nil, List.getElem_cons_zero, List.sum_cons]
    omega
  | a :: l, n + 1, h => by
    have := sum_take_add_getElem_le l n (by simp at h; omega)
    simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
    omega

theorem rec_end (h : F1.Decl.BlockAt bw top o block) {j : Nat} {r : CValH × Nat × Nat × Bool × List RecRuleH}
    (hj : (parts block).2.2[j]? = some r) :
    o + recW (parts block).2.2 (hT bw o) (hC bw o) j + 4 + 2 * r.2.2.2.2.length ≤ top := by
  have h' := h
  obtain ⟨_, _, _, -, -, -, -, -, -, htop, -⟩ := h'
  obtain ⟨A, B, C, rfl, hA, hB, -, -⟩ := decomp h
  rw [parts_eq] at hj ⊢
  simp only [List.getElem?_eq_some_iff] at hj
  obtain ⟨hjC, rfl⟩ := hj
  rw [membersWords_append, membersWords_append, membersWords_T, membersWords_C, membersWords_R] at htop
  have hs := sum_take_add_getElem_le (C.map fun r => 4 + 2 * r.2.2.2.2.length) j (by simp [hjC])
  simp only [← List.map_take, List.getElem_map] at hs
  simp only [recW, ← hA, ← hB]
  omega

/-- Every member of the parts is a record of the block (for the liveness facts). -/
theorem mem_type (h : F1.Decl.BlockAt bw top o block) {cv : CValH} (hc : cv ∈ (parts block).1) :
    ∃ c ∈ block, c.cv = cv := by
  obtain ⟨A, B, C, rfl, -⟩ := decomp h
  rw [parts_eq] at hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  exact ⟨tI a, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩)))), rfl⟩

theorem mem_ctor (h : F1.Decl.BlockAt bw top o block) {c : CValH × Nat × Nat} (hc : c ∈ (parts block).2.1) :
    ∃ d ∈ block, d.cv = c.1 := by
  obtain ⟨A, B, C, rfl, -⟩ := decomp h
  rw [parts_eq] at hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  exact ⟨cI a, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩)))), rfl⟩

theorem mem_rec (h : F1.Decl.BlockAt bw top o block) {r : CValH × Nat × Nat × Bool × List RecRuleH}
    (hr : r ∈ (parts block).2.2) :
    ∃ d ∈ block, d.cv = r.1 ∧ recRules d = r.2.2.2.2 := by
  obtain ⟨A, B, C, rfl, -⟩ := decomp h
  rw [parts_eq] at hr
  exact ⟨rI r, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩)), rfl, rfl⟩

end E1

/-! ## The flags -/

namespace RbmAux

theorem mapM_id_isSome {α : Type} : ∀ (l : List (Option α)), (l.mapM id).isSome = l.all Option.isSome
  | [] => rfl
  | none :: l => by simp [List.mapM_cons]
  | some a :: l => by
    have := mapM_id_isSome l
    simp only [List.mapM_cons, id, List.all_cons, Option.isSome_some, Bool.true_and] at this ⊢
    cases h : l.mapM id with
    | none => rw [h] at this; simp [← this]
    | some fl => rw [h] at this; simp [← this]

theorem mapM_id_get {α : Type} : ∀ {l : List (Option α)} {fl : List α}, l.mapM id = some fl →
    fl.length = l.length ∧ ∀ t (ht : t < fl.length), l.getD t none = some fl[t]
  | [], fl, h => by
    simp only [List.mapM_nil] at h
    cases h; exact ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | none :: l, fl, h => by simp [List.mapM_cons] at h
  | some a :: l, fl, h => by
    simp only [List.mapM_cons, id] at h
    cases h' : l.mapM id with
    | none => rw [h'] at h; simp at h
    | some fl' =>
      rw [h'] at h
      cases h
      obtain ⟨h1, h2⟩ := mapM_id_get h'
      refine ⟨by simp [h1], fun t ht => ?_⟩
      cases t with
      | zero => rfl
      | succ t => simpa using h2 t (by simpa using ht)

end RbmAux

theorem flagsOf_isSome (block : List CInfoH) :
    (blockFlagsOf block).isSome = (blockFlagRecs block).all Option.isSome := by
  exact RbmAux.mapM_id_isSome _

theorem presUpTo_all {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH}
    (h : F1.Decl.BlockAt bw top o block) : presUpTo block (hT bw o) = (blockFlagsOf block).isSome := by
  rw [flagsOf_isSome, presUpTo, ← flagRecs_len h, List.take_length]

theorem flagsOf_get {block : List CInfoH} {fl : List ConLeche.IndFlags} (h : blockFlagsOf block = some fl) :
    fl.length = (blockFlagRecs block).length ∧ ∀ t (ht : t < fl.length), tyFlags block t = some fl[t] := by
  exact RbmAux.mapM_id_get h

theorem flagBits_bits {f : ConLeche.IndFlags} {w : BitVec 64}
    (hw : w.toNat = F1.Decl.flagBits (some f)) : Drv.FlagsBits f (BitVec.setWidth 32 w) := by
  obtain ⟨a, b, c, d, e⟩ := f
  simp only [Drv.FlagsBits, BitVec.getLsbD_setWidth]
  simp only [BitVec.getLsbD, hw, F1.Decl.flagBits]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

namespace RbmAux

section Rd

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
theorem bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ}
    {b : β} (h : (x >>= f) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

omit [IndCtx σ] in
theorem bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α}
    (h : x s = .ok (a, s₁)) : (x >>= f) s = f a s₁ := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e, h]; rfl

omit [IndCtx σ] in
theorem bind_err {α β : Type} {x : AM σ α} {f : α → AM σ β} {s : σ} {e : Exit}
    (h : x s = .error e) : (x >>= f) s = .error e := by
  have e' : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e', h]; rfl

omit [IndCtx σ] in
theorem pure_ok {α : Type} {a b : α} {s s' : σ}
    (h : (Pure.pure a : AM σ α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- The tag a node view gives (`tagOf`'s answer). -/
def tagV : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .natLit _ => .lit | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem tagOf_eq (h : Handle) (s : σ) :
    (Ind.tagOf h : AM σ ETag) s = (match (IndCtx.store s).viewE? h with
      | some v => (Pure.pure (tagV v) : AM σ ETag)
      | none => failDanglingE) s := by
  show (match (IndCtx.store s).viewE? h with
    | some (.bvar _) => Pure.pure .bvar
    | some (.fvar _ _) => Pure.pure .fvar
    | some (.sort _) => Pure.pure .sort
    | some (.const _ _) => Pure.pure .const
    | some (.app _ _) => Pure.pure .app
    | some (.lam _ _) => Pure.pure .lam
    | some (.forallE _ _) => Pure.pure .forallE
    | some (.letE _ _ _) => Pure.pure .letE
    | some (.natLit _) | some (.strLit _) => Pure.pure .lit
    | some (.proj _ _ _) => Pure.pure .proj
    | none => failDanglingE : AM σ ETag) s = _
  rcases (IndCtx.store s).viewE? h with _ | v
  · rfl
  · cases v <;> rfl

/-- `tagOf` answers on a live node, the state kept; on an extension of the store it answers the same. -/
theorem tagOf_fwd {h : Handle} {s s' s₁ : σ} {t : ETag} (hx : (IndCtx.store s).Ext (IndCtx.store s'))
    (ht : (Ind.tagOf h : AM σ ETag) s = .ok (t, s₁)) :
    ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = tagV v ∧ s₁ = s ∧
      (Ind.tagOf h : AM σ ETag) s' = .ok (t, s') := by
  rw [tagOf_eq] at ht
  rcases hv : (IndCtx.store s).viewE? h with _ | v
  · rw [hv] at ht; exact nomatch ht
  · rw [hv] at ht
    obtain ⟨rfl, rfl⟩ := pure_ok ht
    refine ⟨v, rfl, rfl, rfl, ?_⟩
    rw [tagOf_eq, hx.viewE? hv]; rfl

theorem viewApp_run' {h f a : Handle} {s : σ} (hv : (IndCtx.store s).viewE? h = some (.app f a)) :
    (viewApp h : AM σ (Option (Handle × Handle))) s = .ok (some (f, a), s) := by
  show (match (IndCtx.store s).viewE? h with
    | some (.app f a) => Pure.pure (some (f, a)) | _ => Pure.pure none : AM σ _) s = _
  rw [hv]; rfl

theorem viewBind_run' {h d b : Handle} {s : σ} (hv : (IndCtx.store s).viewE? h = some (.forallE d b)) :
    (viewBind h : AM σ (Option (Handle × Handle))) s = .ok (some (d, b), s) := by
  show (match (IndCtx.store s).viewE? h with
    | some (.lam t b) | some (.forallE t b) => Pure.pure (some (t, b))
    | _ => Pure.pure none : AM σ _) s = _
  rw [hv]; rfl

theorem viewConst_run' {h n us : Handle} {s : σ} (hv : (IndCtx.store s).viewE? h = some (.const n us)) :
    (viewConst h : AM σ (Option (Handle × Handle))) s = .ok (some (n, us), s) := by
  show (match (IndCtx.store s).viewE? h with
    | some (.const n us) => Pure.pure (some (n, us)) | _ => Pure.pure none : AM σ _) s = _
  rw [hv]; rfl

theorem getAppFn_succ' (fuel : Nat) (h : Handle) :
    (getAppFn (fuel + 1) h : AM σ Handle) = (Ind.tagOf h >>= fun t => if t == ETag.app then
      (viewApp h >>= fun o => match o with
        | none => failDanglingE
        | some (f, _) => getAppFn fuel f) else Pure.pure h) := rfl

/-- **`getAppFn` reads only**: a run that succeeds keeps the state, and on an extension of the store it answers the
same. -/
theorem getAppFn_fwd : ∀ (fuel : Nat) {h r : Handle} {s s' s₁ : σ},
    (IndCtx.store s).Ext (IndCtx.store s') → (getAppFn fuel h : AM σ Handle) s = .ok (r, s₁) →
    s₁ = s ∧ (getAppFn fuel h : AM σ Handle) s' = .ok (r, s')
  | 0, _, _, _, _, _, _, hr => nomatch hr
  | fuel + 1, h, r, s, s', s₁, hx, hr => by
    rw [getAppFn_succ'] at hr ⊢
    obtain ⟨t, s₂, ht, hk⟩ := bind_ok hr
    obtain ⟨v, hv, rfl, rfl, ht'⟩ := tagOf_fwd hx ht
    rw [bind_run ht']
    by_cases hap : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := hap
      simp only [tagV, beq_self_eq_true, ite_true] at hk ⊢
      rw [bind_run (viewApp_run' hv)] at hk
      rw [bind_run (viewApp_run' (hx.viewE? hv))]
      dsimp only at hk ⊢
      exact getAppFn_fwd fuel hx hk
    · have hne : (tagV v == ETag.app) = false := by
        cases v <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hap
      simp only [hne, Bool.false_eq_true, ite_false] at hk ⊢
      obtain ⟨rfl, rfl⟩ := pure_ok hk
      exact ⟨rfl, rfl⟩

theorem stripPis_succ' (k : Nat) (h : Handle) :
    (stripPis (k + 1) h : AM σ (Option (List Handle × Handle))) = (Ind.tagOf h >>= fun t =>
      if t == ETag.forallE then
        (viewBind h >>= fun o => match o with
          | none => failDanglingE
          | some (ty, b) => stripPis k b >>= fun r => match r with
            | some p => Pure.pure (some (ty :: p.1, p.2))
            | none => Pure.pure none)
      else Pure.pure none) := rfl

/-- **`stripPis` reads only**. -/
theorem stripPis_fwd : ∀ (k : Nat) {h : Handle} {r : Option (List Handle × Handle)} {s s' s₁ : σ},
    (IndCtx.store s).Ext (IndCtx.store s') → (stripPis k h : AM σ _) s = .ok (r, s₁) →
    s₁ = s ∧ (stripPis k h : AM σ _) s' = .ok (r, s')
  | 0, _, _, _, _, _, _, hr => by
    obtain ⟨rfl, rfl⟩ := pure_ok hr
    exact ⟨rfl, rfl⟩
  | k + 1, h, r, s, s', s₁, hx, hr => by
    rw [stripPis_succ'] at hr ⊢
    obtain ⟨t, s₂, ht, hk⟩ := bind_ok hr
    obtain ⟨v, hv, rfl, rfl, ht'⟩ := tagOf_fwd hx ht
    rw [bind_run ht']
    by_cases hpi : ∃ d b, v = .forallE d b
    · obtain ⟨d, b, rfl⟩ := hpi
      simp only [tagV, beq_self_eq_true, ite_true] at hk ⊢
      rw [bind_run (viewBind_run' hv)] at hk
      rw [bind_run (viewBind_run' (hx.viewE? hv))]
      dsimp only at hk ⊢
      obtain ⟨r₂, s₃, hr₂, hk₂⟩ := bind_ok hk
      obtain ⟨rfl, hr₂'⟩ := stripPis_fwd k hx hr₂
      rw [bind_run hr₂']
      rcases r₂ with _ | p
      · obtain ⟨rfl, rfl⟩ := pure_ok hk₂; exact ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := pure_ok hk₂; exact ⟨rfl, rfl⟩
    · have hne : (tagV v == ETag.forallE) = false := by
        cases v <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hpi
      simp only [hne, Bool.false_eq_true, ite_false] at hk ⊢
      obtain ⟨rfl, rfl⟩ := pure_ok hk
      exact ⟨rfl, rfl⟩

theorem recTargetOf_eq' (names : List Handle) (mI : Nat) (ty : Handle) :
    (recTargetOf names mI ty : AM σ Nat) = (stripPis mI ty >>= fun r => match r with
      | none => Pure.pure names.length
      | some q => Ind.tagOf q.2 >>= fun t => if t == ETag.forallE then
          (viewBind q.2 >>= fun o => match o with
            | none => failDanglingE
            | some (dom, _) => getAppFn coreWalkFuel dom >>= fun hd => Ind.tagOf hd >>= fun t2 =>
                if t2 == ETag.const then (viewConst hd >>= fun o2 => match o2 with
                  | none => failDanglingE
                  | some (n, _) => match names.findIdx? (· == n) with
                    | some t => Pure.pure t
                    | none => Pure.pure names.length)
                else Pure.pure names.length)
        else Pure.pure names.length) := rfl

end Rd

end RbmAux

/-! ## The sort part and the elimination part of `readBlockShape`, as functions -/

section Parts

open RbmAux

variable {σ : Type} [IndCtx σ]

set_option hygiene false in
/-- The tail of `readBlockShape` after the sort part (the zero level, the comparison, the parameter levels, the
groups, the recursors, the elimination part), at the hypotheses of `readBlock_run`. -/
local macro "rb_rest" : tactic => `(tactic| (
  rw [bind_run hz, bind_run heq, bind_run hpl, bind_run hg, bind_run hrs']
  try dsimp only at hel ⊢
  rcases hL : cvR0.levelParams with _ | ⟨elim, relps⟩
  · rw [hL] at hel
    try dsimp only at hel ⊢
    rcases han : (internNNodeF2 NodeN.anonymous : AM σ Handle) s4 with e | ⟨anon, s4'⟩
    · rw [bind_err han] at hel; cases hel
    rw [bind_run han] at hel ⊢
    cases hel
    rcases eq with _ | _ | _ <;> rfl
  · rw [hL] at hel
    try dsimp only at hel ⊢
    by_cases hc : (relps == cvT0.levelParams && !cvT0.levelParams.contains elim) = true
    · simp only [hc, ↓reduceIte] at hel ⊢
      try dsimp only at hel ⊢
      cases hel
      rcases eq with _ | _ | _ <;> rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hel ⊢
      try dsimp only at hel ⊢
      rcases han : (internNNodeF2 NodeN.anonymous : AM σ Handle) s4 with e | ⟨anon, s4'⟩
      · rw [bind_err han] at hel; cases hel
      rw [bind_run han] at hel ⊢
      cases hel
      rcases eq with _ | _ | _ <;> rfl))

/-- **E3 / E5: the model's run in the text's order.** The split; the counts (state kept); the three `.all` tests;
the sort part (`s0 → s1`), `zeroLevel` (`s1 → s2`), `lvlEq?` (`s2 → s3`), `paramLevels` (`s3 → s4`), the groups and
the recursors (pure readers at `s4`), the elimination part (`s4 → s5`): `readBlock` answers the shape with the
block's flags.
H2: the image of `readBlockShape` is the site form `readBlockShapeMkF2` (models' H2-RENAME row),
whose level list is `paramLevelsMkF2`. -/
theorem readBlock_run {nPd : Nat} {block : List CInfoH} {cvT0 : CValH} {cvTs' : List CValH}
    {cs : List (CValH × Nat × Nat)} {r0 : CValH × Nat × Nat × Bool × List RecRuleH}
    {rs' : List (CValH × Nat × Nat × Bool × List RecRuleH)}
    (hsplit : blockSplit block = some (cvT0 :: cvTs', cs, r0 :: rs'))
    {ns : List Nat} {s0 s1 s2 s3 s4 s5 : σ} {sv z lvls : Handle} {eq : Option Bool}
    {groups : List (List (CValH × Nat))} {recsL : List RecShape} {shape : BlockShape}
    (hmc : blockMemberCounts nPd (cvT0 :: cvTs').length cs.length ((cvT0 :: cvTs').map (·.name)) (r0 :: rs') 0
      (cvT0 :: cvTs') s0 = .ok (.ok ns, s0))
    (htl : (cvT0 :: cvTs').all (fun c => c.levelParams == cvT0.levelParams) = true)
    (hcp : cs.all (fun c => c.2.1 == nPd) = true)
    (hcl : cs.all (fun c => c.1.levelParams == cvT0.levelParams) = true)
    (hsort : (mSort nPd (ns.headD 0) cvT0.type : AM σ Handle) s0 = .ok (sv, s1))
    (hz : (zeroLevelF2 : AM σ Handle) s1 = .ok (z, s2))
    (heq : (lvlEq? sv z : AM σ (Option Bool)) s2 = .ok (eq, s3))
    (hpl : (paramLevelsMkF2 cvT0.levelParams : AM σ Handle) s3 = .ok (lvls, s4))
    (hg : (blockGroups ((cvT0 :: cvTs').map (·.name)) lvls nPd (cvT0 :: cvTs').length
      (cs.map fun c => (c.1, c.2.2)) : AM σ _) s4 = .ok (groups, s4))
    (hrs : (mRecs ((cvT0 :: cvTs').map (·.name)) (r0 :: rs') : AM σ _) s4 = .ok (recsL, s4))
    (hel : (mElim cvT0.levelParams r0.1.levelParams
      ((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩) recsL nPd sv (ipOf eq) :
        AM σ BlockShape) s4 = .ok (shape, s5)) :
    (readBlockF2 nPd block : AM σ _) s0 = .ok (.ok { shape with flags := blockFlagsOf block }, s5) := by
  obtain ⟨cvR0, a1, a2, a3, a4⟩ := r0
  have hsh : (readBlockShapeMkF2 nPd block : AM σ _) s0 = .ok (.ok shape, s5) := by
    unfold readBlockShapeMkF2
    rw [hsplit]
    dsimp only
    rw [bind_run hmc]
    dsimp only
    simp only [htl, hcp, hcl, Bool.not_true, Bool.false_eq_true, ite_false]
    unfold mSort at hsort
    rcases hst : (stripPis (nPd + ns.headD 0) cvT0.type : AM σ _) s0 with e | ⟨r, s0'⟩
    · rw [bind_err hst] at hsort; cases hsort
    rw [bind_run hst] at hsort ⊢
    have hrs' := hrs
    unfold mRecs at hrs'
    unfold mElim at hel
    rcases r with _ | q
    rotate_left
    · dsimp only at hsort ⊢
      rcases hvw : (view q.2 : AM σ NodeE) s0' with e | ⟨v, s0''⟩
      · rw [bind_err hvw] at hsort; cases hsort
      rw [bind_run hvw] at hsort ⊢
      cases v
      all_goals (try dsimp only at hsort ⊢)
      all_goals (rw [bind_run hsort]; rb_rest)
    dsimp only at hsort ⊢
    rw [bind_run hsort]
    rb_rest
  unfold readBlockF2
  rw [bind_run hsh]
  rfl

end Parts

/-! ## E2: `recTargetOf` reads only -/

set_option linter.unusedVariables false in
/-- **E2.** `recTargetOf` on a well-formed store reads nodes only: on an extension of the store (both well formed,
the type a live node) it gives the same answer and keeps the state. -/
theorem recTargetOf_ext {σ : Type} [IndCtx σ] {names : List Handle} {mI : Nat} {ty : Handle} {s s' : σ} {r : Nat}
    (hwf : (IndCtx.store s).WF) (hwf' : (IndCtx.store s').WF) (hx : (IndCtx.store s).Ext (IndCtx.store s'))
    (hty : ((IndCtx.store s).viewE? ty).isSome)
    (h : (recTargetOf names mI ty : AM σ Nat) s = .ok (r, s)) :
    (recTargetOf names mI ty : AM σ Nat) s' = .ok (r, s') := by
  open RbmAux in
  rw [recTargetOf_eq'] at h ⊢
  obtain ⟨r₀, s₁, h₁, hk⟩ := bind_ok h
  obtain ⟨rfl, h₁'⟩ := stripPis_fwd mI hx h₁
  rw [bind_run h₁']
  rcases r₀ with _ | q
  · obtain ⟨rfl, -⟩ := pure_ok hk; rfl
  · dsimp only at hk ⊢
    obtain ⟨t, s₂, ht, hk₂⟩ := bind_ok hk
    obtain ⟨v, hv, rfl, rfl, ht'⟩ := tagOf_fwd hx ht
    rw [bind_run ht']
    by_cases hpi : ∃ d b, v = .forallE d b
    · obtain ⟨d, b, rfl⟩ := hpi
      simp only [tagV, beq_self_eq_true, ite_true] at hk₂ ⊢
      rw [bind_run (viewBind_run' hv)] at hk₂
      rw [bind_run (viewBind_run' (hx.viewE? hv))]
      dsimp only at hk₂ ⊢
      obtain ⟨hd, s₃, hh, hk₃⟩ := bind_ok hk₂
      obtain ⟨rfl, hh'⟩ := getAppFn_fwd _ hx hh
      rw [bind_run hh']
      obtain ⟨t₂, s₄, ht₂, hk₄⟩ := bind_ok hk₃
      obtain ⟨w, hw, rfl, rfl, ht₂'⟩ := tagOf_fwd hx ht₂
      rw [bind_run ht₂']
      by_cases hc : ∃ n us, w = .const n us
      · obtain ⟨n, us, rfl⟩ := hc
        simp only [tagV, beq_self_eq_true, ite_true] at hk₄ ⊢
        rw [bind_run (viewConst_run' hw)] at hk₄
        rw [bind_run (viewConst_run' (hx.viewE? hw))]
        dsimp only at hk₄ ⊢
        rcases hf : names.findIdx? (· == n) with _ | i
        · simp only [hf] at hk₄ ⊢
          obtain ⟨rfl, -⟩ := pure_ok hk₄; rfl
        · simp only [hf] at hk₄ ⊢
          obtain ⟨rfl, -⟩ := pure_ok hk₄; rfl
      · have hne : (tagV w == ETag.const) = false := by
          cases w <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hc
        simp only [hne, Bool.false_eq_true, ite_false] at hk₄ ⊢
        obtain ⟨rfl, -⟩ := pure_ok hk₄; rfl
    · have hne : (tagV v == ETag.forallE) = false := by
        cases v <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hpi
      simp only [hne, Bool.false_eq_true, ite_false] at hk₂ ⊢
      obtain ⟨rfl, -⟩ := pure_ok hk₂; rfl

/-! ## The sort word, handles, levels -/

namespace RbmAux

/-- The level of a sort node of a well-formed store is a level node. -/
theorem sort_level' {st : Store} {h u : Handle} (hwf : st.WF) (hv : st.viewE? h = some (.sort u)) :
    (st.viewL? u).isSome := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  have hd' : ((st.decodeL u).map ConLeche.Expr.sort).isSome := hd
  rw [Option.isSome_map] at hd'
  rw [Store.decodeL.eq_def] at hd'
  cases hc : st.viewL? u with
  | none => rw [hc] at hd'; simp at hd'
  | some _ => rfl

end RbmAux

/-- **The sort read from the arena**: at a live expression node `h` of a store the
units `us` stand for, the tag byte (`us[h] % 256`, the header's unit) is 3 iff the node is a sort, and then unit
`h + 2` (the low half of the sort's word 1, `u64At us (h + 2)`) is its level. -/
theorem sort_word {st : Store} {us : List (BitVec 32)} {h : Handle} {v : NodeE}
    (hwf : st.WF) (hA : ArenaOK2 st us) (hv : st.viewE? h = some v) :
    ((us.getD h 0#32).toNat % 256 = 3 ↔ ∃ u, v = .sort u) ∧
      ∀ u, v = .sort u → (us.getD (h + 2) 0#32).toNat = u := by
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  have htag := hA.tag_byte hent
  have hfld := (hA.node h ent hent).2
  rw [hnode] at htag hfld
  refine ⟨?_, ?_⟩
  · have e : (us.getD h 0) = (us.getD h 0#32) := rfl
    rw [← e, htag]
    cases v <;> simp [ConLecheX86.Prove.Store.tagOf]
  · rintro u rfl
    have hu := RbmAux.sort_level' hwf hv
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hu
    have hb := (handle_bounds hwf (ConLecheX86.Link.node?_of_viewL hw)).2
    simp only [FieldsOK2] at hfld
    have hn := congrArg BitVec.toNat hfld
    rw [pack_toNat hb (by decide)] at hn
    unfold u64At at hn
    rw [BitVec.toNat_append_eq_mul_add] at hn
    have h0 := (us.getD (h + 2) 0).isLt
    have e : (us.getD (h + 2) 0#32) = (us.getD (h + 2) 0) := rfl
    rw [e]
    simp only [Handle] at hb ⊢
    omega

/-- `view` of a live node answers it. -/
theorem view_run {σ : Type} [IndCtx σ] {s : σ} {h : Handle} {v : NodeE}
    (hv : (IndCtx.store s).viewE? h = some v) : (view h : AM σ NodeE) s = .ok (v, s) := by
  show (match (IndCtx.store s).viewE? h with
    | some v => Pure.pure v
    | none => fail (.internal "arena: dangling expression handle") : AM σ NodeE) s = _
  rw [hv]; rfl

end ConLecheX86.F2.Prove.F11.Blk.RbCut
