import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F11.NestState
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Pilot.WordArrays
import X86WP.Heap.Region
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.GroupCtorsP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The model, one container at a time -/

abbrev ngc (T : TierI) (fe : EnvV) (nPc : Nat) (cs : List Handle) (out : List (CValH × Nat)) :
    RM (List (CValH × Nat)) :=
  @nestGroupCtors RState T.I fe nPc cs out

/-- A container whose answer passes the test: the model goes on with its constructors appended. -/
theorem ngc_cons {T : TierI} {fe : EnvV} {nPc : Nat} {c : Handle} {cs : List Handle}
    {out : List (CValH × Nat)} {σ σ' : RState} {nPc2 : Nat} {ctors : List (CValH × Nat)}
    (h : @nestContainer RState T.I fe c σ = .ok (some (nPc2, ctors), σ'))
    (hok : (nPc2 == nPc || ctors.length == 0) = true) :
    ngc T fe nPc (c :: cs) out σ = ngc T fe nPc cs (out ++ ctors) σ' := by
  show (do
    match ← @nestContainer RState T.I fe c with
    | none => fail nestNonValid
    | some (nPc2, ctors) =>
      if !(nPc2 == nPc || ctors.length == 0) then
        fail (.invalid "nested positivity: number of parameters mismatch in inductive datatype declaration (a container's group)")
      else @nestGroupCtors RState T.I fe nPc cs (out ++ ctors)) σ = _
  simp only [bind, StateT.bind, h, Except.bind, hok, Bool.not_true]
  rfl

def Done (T : TierI) (fe : EnvV) (nPc : Nat) (names : List Handle) (σ0 : RState) (i : Nat)
    (out : List (CValH × Nat)) (σi : RState) : Prop :=
  ∀ v σ', ngc T fe nPc (names.drop i) out σi = .ok (v, σ') → ngc T fe nPc names [] σ0 = .ok (v, σ')

theorem Done.zero (T : TierI) (fe : EnvV) (nPc : Nat) (names : List Handle) (σ0 : RState) :
    Done T fe nPc names σ0 0 [] σ0 := fun _ _ h => h

theorem Done.step {T : TierI} {fe : EnvV} {nPc : Nat} {names : List Handle} {σ0 σi σj : RState} {i : Nat}
    {out : List (CValH × Nat)} {nPc2 : Nat} {ctors : List (CValH × Nat)} (hi : i < names.length)
    (hd : Done T fe nPc names σ0 i out σi)
    (hc : @nestContainer RState T.I fe names[i] σi = .ok (some (nPc2, ctors), σj))
    (hok : (nPc2 == nPc || ctors.length == 0) = true) :
    Done T fe nPc names σ0 (i + 1) (out ++ ctors) σj := by
  intro v σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hi, ngc_cons hc hok]
  exact h

theorem Done.last {T : TierI} {fe : EnvV} {nPc : Nat} {names : List Handle} {σ0 σn : RState}
    {out : List (CValH × Nat)} (hd : Done T fe nPc names σ0 names.length out σn) :
    ngc T fe nPc names [] σ0 = .ok (out, σn) :=
  hd out σn (by rw [List.drop_length]; rfl)

/-! ## The CS words of a concatenation -/

theorem lo32_append_right (w1 w2 : List (BitVec 64)) (k : Nat) :
    lo32 (w1 ++ w2) (w1.length + k) = lo32 w2 k := by
  simp only [lo32, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem hi32_append_right (w1 w2 : List (BitVec 64)) (k : Nat) :
    hi32 (w1 ++ w2) (w1.length + k) = hi32 w2 k := by
  simp only [hi32, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem lo32_append_left {w1 : List (BitVec 64)} (w2 : List (BitVec 64)) {k : Nat} (hk : k < w1.length) :
    lo32 (w1 ++ w2) k = lo32 w1 k := by
  simp only [lo32, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem hi32_append_left {w1 : List (BitVec 64)} (w2 : List (BitVec 64)) {k : Nat} (hk : k < w1.length) :
    hi32 (w1 ++ w2) k = hi32 w1 k := by
  simp only [hi32, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem getD_append_right (w1 w2 : List (BitVec 64)) (k : Nat) :
    (w1 ++ w2).getD (w1.length + k) 0#64 = w2.getD k 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem getD_append_left {w1 : List (BitVec 64)} (w2 : List (BitVec 64)) {k : Nat} (hk : k < w1.length) :
    (w1 ++ w2).getD k 0#64 = w1.getD k 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem CsRep.nil : CsRep [] [] := ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

theorem CsRep.append {c1 c2 : List (CValH × Nat)} {w1 w2 : List (BitVec 64)} (h1 : CsRep c1 w1)
    (h2 : CsRep c2 w2) : CsRep (c1 ++ c2) (w1 ++ w2) := by
  obtain ⟨hl1, hj1⟩ := h1
  obtain ⟨hl2, hj2⟩ := h2
  refine ⟨by simp [hl1, hl2]; omega, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j c1.length with h | h
  · obtain ⟨a1, a2, a3⟩ := hj1 j h
    rw [List.getElem_append_left h]
    refine ⟨?_, ?_, ?_⟩
    · show (lo32 (w1 ++ w2) (3 * j)).toNat = _; rw [lo32_append_left _ (by omega)]; exact a1
    · show (hi32 (w1 ++ w2) (3 * j)).toNat = _; rw [hi32_append_left _ (by omega)]; exact a2
    · rw [lo32_append_left _ (by omega)]; exact a3
  · have hj' : j - c1.length < c2.length := by simp at hj; omega
    obtain ⟨a1, a2, a3⟩ := hj2 (j - c1.length) hj'
    rw [List.getElem_append_right h]
    have e0 : 3 * j = w1.length + 3 * (j - c1.length) := by omega
    have e1 : 3 * j + 1 = w1.length + (3 * (j - c1.length) + 1) := by omega
    refine ⟨?_, ?_, ?_⟩
    · show (lo32 (w1 ++ w2) (3 * j)).toNat = _; rw [e0, lo32_append_right]; exact a1
    · show (hi32 (w1 ++ w2) (3 * j)).toNat = _; rw [e0, hi32_append_right]; exact a2
    · rw [e1, lo32_append_right]; exact a3

/-- **The LPS places of a concatenation**: where each half's entries' level-parameter
lists lie, the halves' words laid one after the other. The length of the first half's words comes from its
`CsRep` (`3 |c1|`), which is what makes the index of entry `j` of the second half land at `w1.length + (3 j + 2)`. -/
theorem CsLps.append {Loc : BitVec 64 → List Handle → Prop} {c1 c2 : List (CValH × Nat)}
    {w1 w2 : List (BitVec 64)} (hr1 : CsRep c1 w1) (h1 : CsLps Loc c1 w1) (h2 : CsLps Loc c2 w2) :
    CsLps Loc (c1 ++ c2) (w1 ++ w2) := by
  intro j hj
  rcases Nat.lt_or_ge j c1.length with h | h
  · rw [List.getElem_append_left h]
    have := h1 j h
    rwa [show csLps (w1 ++ w2) j = csLps w1 j from by
      simp only [csLps]; rw [getD_append_left _ (by rw [hr1.1]; omega)]]
  · have hj' : j - c1.length < c2.length := by simp at hj; omega
    rw [List.getElem_append_right h]
    have := h2 (j - c1.length) hj'
    rwa [show csLps (w1 ++ w2) j = csLps w2 (j - c1.length) from by
      simp only [csLps]
      rw [show 3 * j + 2 = w1.length + (3 * (j - c1.length) + 2) by rw [hr1.1]; omega,
        getD_append_right]]

/-! ## The containers' CTS records in the room: a chain -/

/-- One container's CTS record in the room: at `c` the count and the CS words `cw` of the constructors `cs`, the
room's span ending at `r1`. -/
structure Rc where
  c : BitVec 64
  cs : List (CValH × Nat)
  cw : List (BitVec 64)
  r1 : BitVec 64

def RcCells (lo : BitVec 64) (r : Rc) : SepProp :=
  memRegion lo (r.c.toNat - lo.toNat) ∗ (r.c ↦₆₄* (BitVec.ofNat 64 r.cs.length :: r.cw)) ∗
    memRegion (r.c + BitVec.ofNat 64 (8 + 8 * r.cw.length)) (r.r1.toNat - (r.c.toNat + 8 + 8 * r.cw.length))

def RcOK (Loc : BitVec 64 → List Handle → Prop) (lo : BitVec 64) (r : Rc) : Prop :=
  CsRep r.cs r.cw ∧ CsLps Loc r.cs r.cw ∧ lo.toNat ≤ r.c.toNat ∧
    r.c.toNat + 8 + 8 * r.cw.length ≤ r.r1.toNat

/-- The records one after the other from `lo`. -/
def Chain : BitVec 64 → List Rc → SepProp
  | _, [] => emp
  | lo, r :: rs => RcCells lo r ∗ Chain r.r1 rs

/-- The end of the chain. -/
def ctop : BitVec 64 → List Rc → BitVec 64
  | lo, [] => lo
  | _, r :: rs => ctop r.r1 rs

/-- The chain's facts. -/
def ChainOK (Loc : BitVec 64 → List Handle → Prop) : BitVec 64 → List Rc → Prop
  | _, [] => True
  | lo, r :: rs => RcOK Loc lo r ∧ ChainOK Loc r.r1 rs

variable {Loc : BitVec 64 → List Handle → Prop}

theorem chain_append (lo : BitVec 64) (rs : List Rc) (r : Rc) :
    Chain lo (rs ++ [r]) = Chain lo rs ∗ RcCells (ctop lo rs) r := by
  induction rs generalizing lo with
  | nil => simp only [List.nil_append, Chain, ctop, sepConj_emp, emp_sepConj]
  | cons q rs ih => simp only [List.cons_append, Chain, ctop, ih, sepConj_assoc]

theorem ctop_append (lo : BitVec 64) (rs : List Rc) (r : Rc) : ctop lo (rs ++ [r]) = r.r1 := by
  induction rs generalizing lo with
  | nil => rfl
  | cons q rs ih => exact ih _

theorem chainOK_append {lo : BitVec 64} {rs : List Rc} {r : Rc} (h : ChainOK Loc lo rs) (hr : RcOK Loc (ctop lo rs) r) :
    ChainOK Loc lo (rs ++ [r]) := by
  induction rs generalizing lo with
  | nil => exact ⟨hr, trivial⟩
  | cons q rs ih => exact ⟨h.1, ih h.2 hr⟩

theorem chainOK_take {lo : BitVec 64} {rs : List Rc} (h : ChainOK Loc lo rs) (i : Nat) : ChainOK Loc lo (rs.take i) := by
  induction rs generalizing lo i with
  | nil => simp [ChainOK]
  | cons q rs ih =>
    cases i with
    | zero => trivial
    | succ i => exact ⟨h.1, ih h.2 i⟩

theorem chainOK_drop {lo : BitVec 64} {rs : List Rc} (h : ChainOK Loc lo rs) (i : Nat) :
    ChainOK Loc (ctop lo (rs.take i)) (rs.drop i) := by
  induction rs generalizing lo i with
  | nil => simp [ChainOK]
  | cons q rs ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih h.2 i

/-- The words of the records, in order. -/
def cwAll (rs : List Rc) : List (BitVec 64) := (rs.map (·.cw)).flatten

/-- The constructors of the records, in order. -/
def csAll (rs : List Rc) : List (CValH × Nat) := (rs.map (·.cs)).flatten

theorem cwAll_append (rs : List Rc) (r : Rc) : cwAll (rs ++ [r]) = cwAll rs ++ r.cw := by
  simp [cwAll]

theorem csAll_append (rs : List Rc) (r : Rc) : csAll (rs ++ [r]) = csAll rs ++ r.cs := by
  simp [csAll]

theorem chain_rep {lo : BitVec 64} {rs : List Rc} (h : ChainOK Loc lo rs) : CsRep (csAll rs) (cwAll rs) := by
  induction rs generalizing lo with
  | nil => exact CsRep.nil
  | cons q rs ih =>
    have := CsRep.append h.1.1 (ih h.2)
    simpa [csAll, cwAll] using this

theorem chain_lps {lo : BitVec 64} {rs : List Rc} (h : ChainOK Loc lo rs) :
    CsLps Loc (csAll rs) (cwAll rs) := by
  induction rs generalizing lo with
  | nil => exact fun _ hj => absurd hj (Nat.not_lt_zero _)
  | cons q rs ih =>
    have := CsLps.append (Loc := Loc) h.1.1 h.1.2.1 (ih h.2)
    simpa [csAll, cwAll] using this

/-- The chain's span holds its words: `lo + 8 |rs| + 8 |cwAll| ≤ ctop`. -/
theorem chain_size {lo : BitVec 64} {rs : List Rc} (h : ChainOK Loc lo rs) :
    lo.toNat + 8 * rs.length + 8 * (cwAll rs).length ≤ (ctop lo rs).toNat := by
  induction rs generalizing lo with
  | nil => simp [ctop, cwAll]
  | cons q rs ih =>
    have := ih h.2
    have h1 := h.1.2.2
    simp only [cwAll, List.map_cons, List.flatten_cons, List.length_append, List.length_cons, ctop] at this ⊢
    omega

theorem cwAll_length {lo : BitVec 64} {rs : List Rc} (h : ChainOK Loc lo rs) :
    (cwAll rs).length = 3 * (csAll rs).length := (chain_rep h).1

/-! ## Words and regions -/

theorem words_cells (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄* ws) ⊢ cells a ws.length := by
  induction ws generalizing a with
  | nil => exact entails_refl _
  | cons w ws ih =>
    rw [pointsToWords64_cons, List.length_cons, cells_succ]
    exact Entails.sepExists_right w (sepConj_mono_right (ih _))

theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  rw [memRegion_cells a _ h]; exact words_cells a ws

theorem cells_words (a : BitVec 64) (k : Nat) :
    cells a k ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  induction k generalizing a with
  | zero =>
    rw [cells_zero]
    refine Entails.sepExists_right [] ?_
    rw [pointsToWords64_nil]
    exact SepProp.pure_intro rfl
  | succ k ih =>
    rw [cells_succ]
    intro h ⟨v, hv⟩
    obtain ⟨h1, h2, hd, hu, hp1, hp2⟩ := hv
    obtain ⟨ws, hws⟩ := ih _ h2 hp2
    dsimp only at hws
    rw [pure_sepConj] at hws
    refine ⟨v :: ws, ?_⟩
    show (⌜(v :: ws).length = k + 1⌝ ∗ (a ↦₆₄* (v :: ws))).holds h
    rw [pure_sepConj, pointsToWords64_cons]
    exact ⟨by simp [hws.1], h1, h2, hd, hu, hp1, hws.2⟩

theorem region_words (a : BitVec 64) (k : Nat) (h : 8 * k ≤ 2 ^ 64) :
    memRegion a (8 * k) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  rw [memRegion_cells a _ h]; exact cells_words a k

theorem region_words_eq (a : BitVec 64) (k : Nat) (h : 8 * k ≤ 2 ^ 64) :
    memRegion a (8 * k) = ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  refine SepProp.Entails.antisymm (region_words a k h) ?_
  intro hp ⟨ws, hws⟩
  dsimp only at hws
  rw [pure_sepConj] at hws
  have := words_region a ws (by rw [hws.1]; exact h)
  rw [hws.1] at this
  exact this _ hws.2

theorem rcCells_region {lo : BitVec 64} {r : Rc} (h : RcOK Loc lo r) :
    RcCells lo r ⊢ memRegion lo (r.r1.toNat - lo.toNat) := by
  obtain ⟨-, -, h1, h2⟩ := h
  have hr := r.r1.isLt
  unfold RcCells
  have hw := words_region r.c (BitVec.ofNat 64 r.cs.length :: r.cw) (by simp; omega)
  refine entails_trans (sepConj_mono_right (sepConj_mono_left hw)) ?_
  have hc8 : (r.c + BitVec.ofNat 64 (8 + 8 * r.cw.length)).toNat = r.c.toNat + 8 + 8 * r.cw.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := 8 + 8 * r.cw.length) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  simp only [List.length_cons]
  rw [show 8 * (r.cw.length + 1) = (r.c + BitVec.ofNat 64 (8 + 8 * r.cw.length)).toNat - r.c.toNat by omega,
    show r.r1.toNat - (r.c.toNat + 8 + 8 * r.cw.length) =
      r.r1.toNat - (r.c + BitVec.ofNat 64 (8 + 8 * r.cw.length)).toNat by omega,
    junk_join' (by omega) (by omega), junk_join' (by omega) (by omega)]
  exact entails_refl _
where
  junk_join' {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
      (memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat)) = memRegion a (c.toNat - a.toNat) := by
    have := c.isLt
    have e : c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) := by omega
    rw [e, memRegion_split _ _ _ (by omega)]
    congr 2
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := b.isLt; omega

/-- Two adjacent spans of the room are one. -/
theorem junk_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    (memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat)) = memRegion a (c.toNat - a.toNat) :=
  rcCells_region.junk_join' h1 h2

theorem chain_le {lo : BitVec 64} {rs : List Rc} (h : ChainOK Loc lo rs) : lo.toNat ≤ (ctop lo rs).toNat := by
  have := chain_size h; omega

/-- The chain's bytes are any bytes. -/
theorem chain_region {lo : BitVec 64} {rs : List Rc} (h : ChainOK Loc lo rs) :
    Chain lo rs ⊢ memRegion lo ((ctop lo rs).toNat - lo.toNat) := by
  induction rs generalizing lo with
  | nil => simp only [Chain, ctop, Nat.sub_self, memRegion_zero]; exact entails_refl _
  | cons q rs ih =>
    simp only [Chain, ctop]
    have hq := h.1
    have h1 : lo.toNat ≤ q.r1.toNat := by have := hq.2.2.2; have := hq.2.2.1; omega
    have h2 := chain_le h.2
    refine entails_trans (sepConj_mono (rcCells_region hq) (ih h.2)) ?_
    rw [junk_join h1 h2]
    exact entails_refl _

theorem wordsRO_cell (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (a ↦₆₄ᵣ* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ ws.getD j 0#64) ∗
      ((a ↦₆₄ᵣ* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄ᵣ* ws.drop (j + 1))) := by
  rw [ConLecheX86.WordArrays.wordsRO_split a ws j hj, ConLecheX86.WordArrays.ofNat_mul8, sepConj_left_comm]

theorem addr_idx' {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 8 = 0) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; omega

/-- A load of any width at the start of a word of a read-only word list (the value: the word's low bits). -/
@[xside] theorem MemRd.of_words64RO_in_low {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    {w : Width} (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD (off / 8) 0#64).setWidth w.bits) := by
  rw [addr_idx' hk hal]
  rw [wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts64RO_low h

/-! ## The records one at a time (the copy loop) -/

/-- The record `i` (a default past the end). -/
def rcAt (rs : List Rc) (i : Nat) : Rc := rs.getD i ⟨0#64, [], [], 0#64⟩

theorem rcAt_eq {rs : List Rc} {i : Nat} (h : i < rs.length) : rcAt rs i = rs[i] := by
  simp [rcAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem drop_rcAt {rs : List Rc} {i : Nat} (h : i < rs.length) : rs.drop i = rcAt rs i :: rs.drop (i + 1) := by
  rw [rcAt_eq h]; exact List.drop_eq_getElem_cons h

theorem take_rcAt {rs : List Rc} {i : Nat} (h : i < rs.length) : rs.take (i + 1) = rs.take i ++ [rcAt rs i] := by
  rw [rcAt_eq h]; exact List.take_succ_eq_append_getElem h

theorem ctop_take_drop (lo : BitVec 64) (rs : List Rc) (i : Nat) :
    ctop lo rs = ctop (ctop lo (rs.take i)) (rs.drop i) := by
  induction rs generalizing lo i with
  | nil => simp [ctop]
  | cons q rs ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [List.take_succ_cons, List.drop_succ_cons, ctop]; exact ih _ _

theorem cwAll_take_drop (rs : List Rc) (i : Nat) : cwAll rs = cwAll (rs.take i) ++ cwAll (rs.drop i) := by
  simp only [cwAll]
  rw [← List.flatten_append, ← List.map_append, List.take_append_drop]

theorem rcOK_at {lo : BitVec 64} {rs : List Rc} {i : Nat} (hc : ChainOK Loc lo rs) (h : i < rs.length) :
    RcOK Loc (ctop lo (rs.take i)) (rcAt rs i) := by
  have := chainOK_drop hc i
  rw [drop_rcAt h] at this
  exact this.1

theorem ctop_take_succ (lo : BitVec 64) {rs : List Rc} {i : Nat} (h : i < rs.length) :
    ctop lo (rs.take (i + 1)) = (rcAt rs i).r1 := by
  rw [take_rcAt h, ctop_append]

theorem r1_le_ctop {lo : BitVec 64} {rs : List Rc} {i : Nat} (hc : ChainOK Loc lo rs) (h : i < rs.length) :
    (rcAt rs i).r1.toNat ≤ (ctop lo rs).toNat := by
  have hd := chainOK_drop hc (i + 1)
  have := chain_le hd
  rw [← ctop_take_drop, ctop_take_succ lo h] at this
  exact this

theorem cwAll_take_succ {rs : List Rc} {i : Nat} (h : i < rs.length) :
    cwAll (rs.take (i + 1)) = cwAll (rs.take i) ++ (rcAt rs i).cw := by
  rw [take_rcAt h, cwAll_append]

theorem chain_take_succ (lo : BitVec 64) {rs : List Rc} {i : Nat} (h : i < rs.length) :
    Chain lo (rs.take (i + 1)) = Chain lo (rs.take i) ∗ RcCells (ctop lo (rs.take i)) (rcAt rs i) := by
  rw [take_rcAt h, chain_append]

theorem cwAll_take_le (rs : List Rc) {i : Nat} (h : i < rs.length) :
    (cwAll (rs.take i)).length + (rcAt rs i).cw.length ≤ (cwAll rs).length := by
  have e := congrArg List.length (cwAll_take_drop rs (i + 1))
  rw [cwAll_take_succ h, List.length_append, List.length_append] at e
  omega

/-! ## The answer given back -/

section
variable [XHost]

/-- The GRP's cells with their facts: `GrpRO` again. -/
theorem grpRO_intro {G : BitVec 64} {grp : List (Handle × Handle)} {ws : List (BitVec 64)}
    (h : ws.length = grp.length ∧
      (∀ i (hi : i < grp.length), (lo32 ws i).toNat = (grp[i]).1 ∧ (hi32 ws i).toNat = (grp[i]).2) ∧
      RdOK G (8 * (grp.length + 1)) ∧ 8 * (grp.length + 1) ≤ 2 ^ 64) :
    ((G ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗ ((G + 8#64) ↦₆₄ᵣ* ws)) ⊢ GrpRO G grp :=
  Entails.sepExists_right ws (pure_intro h)

end

/-- `A`, the chain and the result record `R` (count word, then the entries' words): the CTS answer, with `A` and the
chain as the junk below `R`. -/
theorem ctsOut_intro {lo A8 Rt rt' : BitVec 64} {aw : List (BitVec 64)} {rs : List Rc}
    (hc : ChainOK Loc A8 rs) (hA : A8.toNat = lo.toNat + 8 * aw.length) (hAw : 8 * aw.length ≤ 2 ^ 64)
    (hRt : ctop A8 rs = Rt) (hrt' : Rt.toNat + 8 + 8 * (cwAll rs).length = rt'.toNat) :
    ((lo ↦₆₄* aw) ∗ Chain A8 rs ∗ (Rt ↦₆₄ BitVec.ofNat 64 (csAll rs).length) ∗ ((Rt + 8#64) ↦₆₄* cwAll rs)) ⊢
      ConLecheX86.F2.Prove.F11.Nest.CtsOut Loc lo rt' Rt (csAll rs) := by
  have hle := chain_le hc
  rw [hRt] at hle
  refine Entails.sepExists_right (cwAll rs) ?_
  refine entails_trans ?_ (pure_intro ⟨chain_rep hc, chain_lps hc, by omega, by omega⟩)
  rw [show rt'.toNat - (Rt.toNat + 8 + 8 * (cwAll rs).length) = 0 by omega, memRegion_zero, sepConj_emp,
    pointsToWords64_cons]
  have h1 : lo.toNat ≤ A8.toNat := by omega
  have hw := words_region lo aw hAw
  have hch := chain_region hc
  rw [hRt] at hch
  refine entails_trans ?_ (sepConj_mono_left (Entails.of_eq (junk_join h1 hle)))
  rw [show A8.toNat - lo.toNat = 8 * aw.length by omega] at *
  rw [← sepConj_assoc]
  exact sepConj_mono_left (sepConj_mono hw hch)

end ConLecheX86.F2.Prove.F11.Nest.GroupCtorsP
