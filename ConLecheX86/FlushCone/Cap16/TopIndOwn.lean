import ConLecheX86.FlushCone.Cap16.TopIndStep
import ConLecheX86.FlushCone.Cap16.ListFrame
import ConLecheX86.FlushCone.Cap16.RecFrame
import ConLecheX86.FlushCone.Cap16.PromoteRun

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  tableAt c5Of tableWords ListAt FireAt RuleAt)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopIndCtors

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopInd ConLecheX86.Prove.Cap16.TopValue

variable [X86WP.XHost]

/-- A `u32` of a word list is one of its halves. -/
theorem u32At_halves (ws : List (BitVec 64)) (p m : Nat) :
    u32At ws p m = ((halves ws).getD (2 * p + m) 0).toNat := by
  unfold u32At
  rw [getD_halves ws (p + m / 2)]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [h, Nat.mul_zero, fld_lo, show 2 * (p + m / 2) = 2 * p + m by omega]
  · rw [h, Nat.mul_one, fld_hi, show 2 * (p + m / 2) + 1 = 2 * p + m by omega]

/-- An empty write changes no word. -/
theorem setHalves_nil_getD (ws : List (BitVec 64)) (j : Nat) (hj : j ≤ 2 * ws.length) (q : Nat) :
    (setHalves ws j []).getD q 0 = ws.getD q 0 := by
  rw [getD_halves (setHalves ws j []) q, getD_halves ws q,
    halves_getD_out ws j [] (by simpa using hj) (2 * q + 1) (by simp only [List.length_nil]; omega),
    halves_getD_out ws j [] (by simpa using hj) (2 * q) (by simp only [List.length_nil]; omega)]

theorem inTile_zero {ws : List (BitVec 64)} {o p n : Nat} (h : InTile ws o p n) (hp : p = 0) : n ≤ 1 := by
  rcases h with h | ⟨_, h⟩ | ⟨h, _⟩ <;> omega

theorem apart_of {a b : TRun} (hR : RunsApart a b) (ha : a.w = true) (hn : a.n ≠ 0) (hp : a.p ≠ 0)
    (hb0 : b.p = 0 → b.n ≤ 1) {q : Nat} (hq : InRun b.p b.n q) : q < a.p ∨ a.p + a.n ≤ q := by
  obtain ⟨q1, q2⟩ := hq
  rcases hR with ⟨h1, _⟩ | h | h | h | h | h | h
  · rw [ha] at h1; exact absurd h1 (by decide)
  · exact absurd h hn
  · omega
  · exact absurd h hp
  · have := hb0 h; omega
  · omega
  · omega

theorem apart_lps {p n : Nat} {b : TRun} (hR : RunsApart (listRun p n) b) (hn : n ≠ 0) (hp : p ≠ 0)
    (hb0 : b.p = 0 → b.n ≤ 1) {q : Nat} (hq : InRun b.p b.n q) : q < p ∨ p + listWords n ≤ q :=
  apart_of hR (by simp [listRun, hn]) (by simp only [listRun, listWords]; omega) hp hb0 hq

/-- The table read with one row, read with another: the row gives only the name and the level list. -/
theorem tableAt_with (ws : List (BitVec 64)) (p : Nat) (r r0 : CInfoH) :
    tableAt ws p r = { tableAt ws p r0 with structName := r.cv.name, levelParams := r.cv.lps } := rfl

theorem tableAt_swap {ws ws' : List (BitVec 64)} {p p' : Nat} {r : CInfoH} (r' : CInfoH)
    (h : tableAt ws p r = tableAt ws' p' r) : tableAt ws p r' = tableAt ws' p' r' := by
  rw [tableAt_with ws p r' r, tableAt_with ws' p' r' r, h]

/-! ## Part A. An IND's two lists, generic in the half of word 4 -/

def indList (caps : IndCapsH) (m : Nat) : List Handle := if m = 0 then caps.all else caps.ctors

theorem u32At_w4 (ws : List (BitVec 64)) (o m : Nat) (hm : m < 2) :
    u32At ws (o + 4) m = fld (ws.getD (o + 4) 0) (32 * m) 32 := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · rfl
  · rfl

/-- **The list at half `m` of word 4 of an IND record**, as `KindAt` has it. -/
theorem ind_listAt {ws : List (BitVec 64)} {lim o : Nat} {v : CValH} {caps : IndCapsH}
    (hk : KindAt ws lim o (.indInfo v caps)) {m : Nat} (hm : m < 2) :
    ListAt ws lim (u32At ws (o + 4) m) (indList caps m) := by
  simp only [KindAt] at hk
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exact hk.2.2.2.2.2.2.1
  · exact hk.2.2.2.2.2.2.2

/-- **The tile place of the list at half `m`**, as `KTails` has it. -/
theorem ind_inTile {ws : List (BitVec 64)} {o : Nat} {v : CValH} {caps : IndCapsH}
    (kt : KTails ws o (.indInfo v caps)) {m : Nat} (hm : m < 2) :
    InTile ws o (u32At ws (o + 4) m) (listWords (indList caps m).length) := by
  simp only [KTails] at kt
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exact kt.1
  · exact kt.2.1

/-- The handles `listHs` reads never run past ENV's words when the list's word is inside them. -/
theorem listHs_bound (ews : List (BitVec 64)) (off : Nat) (h : off < ews.length) :
    2 * off + 1 + (listHs ews off).length ≤ 2 * ews.length := by
  unfold listHs
  simp only [List.extract_eq_drop_take, List.length_take, List.length_drop, length_halves]
  omega

/-- **The count bound of a counted list**. -/
theorem count_bound {ews : List (BitVec 64)} {lim off : Nat} {L : List Nat} (hL : ListAt ews lim off L)
    (hl : lim ≤ ews.length) : 2 * off + 1 + u32At ews off 0 ≤ 2 * ews.length := by
  obtain ⟨h1, h2, -⟩ := hL
  unfold listWords at h1
  rw [h2]; omega

/-- **The run bound of a counted list**: the halves a list call writes, from `2 off + 1`, `hs'.length` of
them, lie inside ENV's words. -/
theorem run_bound_of_listAt {ews : List (BitVec 64)} {lim off : Nat} {L : List Nat} (hL : ListAt ews lim off L)
    (hl : lim ≤ ews.length) {hs' : List (BitVec 32)} (hlen : hs'.length = (listHs ews off).length) :
    2 * off + 1 + hs'.length ≤ 2 * ews.length := by
  have h1 := hL.1
  unfold listWords at h1
  rw [hlen]
  exact listHs_bound ews off (by omega)

/-- **The list read back**: the handles `listHs` reads at a `ListAt` are the list's. -/
theorem listHs_map {ews : List (BitVec 64)} {lim off : Nat} {L : List Nat} (hL : ListAt ews lim off L)
    (hl : lim ≤ ews.length) : (listHs ews off).map (·.toNat) = L := by
  have hb := count_bound hL hl
  obtain ⟨h1, h2, h3⟩ := hL
  have hlen : (listHs ews off).length = L.length := by
    unfold listHs
    simp only [List.extract_eq_drop_take, List.length_take, List.length_drop, length_halves, h2]
    omega
  apply List.ext_getElem (by rw [List.length_map, hlen])
  intro k hk1 hk2
  have hlt : 2 * off + 1 + k < (halves ews).length := by rw [length_halves]; omega
  rw [List.getElem_map, ← h3 k hk2, u32At_halves, show 2 * off + (k + 1) = 2 * off + 1 + k by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [listHs, List.extract_eq_drop_take, List.getElem_take, List.getElem_drop]

/-- The IND's capabilities with the list at half `m` replaced. -/
def setList (caps : IndCapsH) (m : Nat) (L : List Handle) : IndCapsH :=
  if m = 0 then { caps with all := L } else { caps with ctors := L }

theorem runsApart_symm {a b : TRun} (h : RunsApart a b) : RunsApart b a := by
  unfold RunsApart at h ⊢
  rcases h with ⟨h1, h2⟩ | h | h | h | h | h | h
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

theorem ind_apart {ws : List (BitVec 64)} {o : Nat} {v : CValH} {caps : IndCapsH}
    (hta : TailsApart ws o (.indInfo v caps)) {m : Nat} (hm : m < 2) :
    RunsApart (listRun (u32At ws (o + 4) m) (indList caps m).length)
        (listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length) ∧
      RunsApart (listRun (u32At ws (o + 4) m) (indList caps m).length)
        (listRun (u32At ws (o + 4) (1 - m)) (indList caps (1 - m)).length) ∧
      RunsApart (listRun (u32At ws (o + 4) m) (indList caps m).length)
        ⟨c5Of ws o, if c5Of ws o = 0 then 0 else tableWords (fld (ws.getD (c5Of ws o) 0) 32 32), true⟩ := by
  have hta' : List.Pairwise RunsApart
      [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length,
        listRun (fld (ws.getD (o + 4) 0) 0 32) caps.all.length,
        listRun (fld (ws.getD (o + 4) 0) 32 32) caps.ctors.length,
        ⟨c5Of ws o, if c5Of ws o = 0 then 0 else tableWords (fld (ws.getD (c5Of ws o) 0) 32 32), true⟩] := hta
  obtain ⟨h0, hta1⟩ := List.pairwise_cons.mp hta'
  obtain ⟨h1, hta2⟩ := List.pairwise_cons.mp hta1
  obtain ⟨h2, -⟩ := List.pairwise_cons.mp hta2
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exact ⟨runsApart_symm (h0 (listRun (fld (ws.getD (o + 4) 0) 0 32) caps.all.length) (by simp)),
      h1 (listRun (fld (ws.getD (o + 4) 0) 32 32) caps.ctors.length) (by simp),
      h1 ⟨c5Of ws o, if c5Of ws o = 0 then 0 else tableWords (fld (ws.getD (c5Of ws o) 0) 32 32), true⟩
        (by simp)⟩
  · exact ⟨runsApart_symm (h0 (listRun (fld (ws.getD (o + 4) 0) 32 32) caps.ctors.length) (by simp)),
      runsApart_symm (h1 (listRun (fld (ws.getD (o + 4) 0) 32 32) caps.ctors.length) (by simp)),
      h2 ⟨c5Of ws o, if c5Of ws o = 0 then 0 else tableWords (fld (ws.getD (c5Of ws o) 0) 32 32), true⟩
        (by simp)⟩

theorem inTile_congr {ws ws' : List (BitVec 64)} {o : Nat} (h : crecSize ws' o = crecSize ws o) (p n : Nat) :
    InTile ws' o p n = InTile ws o p n := by
  unfold InTile; rw [h]

structure OwnWrite (ews ws' : List (BitVec 64)) (et i : Nat) (v : CValH) (caps' : IndCapsH) : Prop where
  len : ws'.length = ews.length
  hdr : ∀ d, d < 6 → ws'.getD (i + d) 0 = ews.getD (i + d) 0
  out : ∀ q, q < i ∨ i + crecSize ews i ≤ q → ws'.getD q 0 = ews.getD q 0
  w0 : WAgree ews ws' 0 1
  size : crecSize ws' i = crecSize ews i
  kind : kindOf ws' i = kindOf ews i
  c5 : c5Of ws' i = c5Of ews i
  tab : c5Of ews i ≠ 0 →
    WAgree ews ws' (c5Of ews i) (c5Of ews i + tableWords (fld (ews.getD (c5Of ews i) 0) 32 32))
  crec : CRecOK ws' et i (.indInfo v caps')
  tails : TailsIn ws' i (.indInfo v caps')

/-- **The own-row group** (generic in the half `m`): an IND record at `i` whose list at half `m` of word 4
is rewritten to `hs'` (as many handles as it had) keeps its header, its other runs and its table words, and
stands for the row with that list replaced. ENV's word 0 holds 0 (`Inv.word0`), so a non-empty list is not at
word 0. -/
theorem own_write {ews : List (BitVec 64)} {et i : Nat} {v : CValH} {caps : IndCapsH} {m : Nat} (hm : m < 2)
    (hcrec : CRecOK ews et i (.indInfo v caps)) (htl : TailsIn ews i (.indInfo v caps))
    (hw0 : u32At ews 0 0 = 0) (hle : et ≤ ews.length) {off : Nat} (hoff : u32At ews (i + 4) m = off)
    {hs' : List (BitVec 32)} (hlen : hs'.length = (indList caps m).length) :
    OwnWrite ews (setHalves ews (2 * off + 1) hs') et i v (setList caps m (hs'.map (·.toNat))) := by
  have hLA := ind_listAt hcrec.2.2.2.2 hm
  rw [hoff] at hLA
  have hcnt := hLA.2.1
  have hb := count_bound hLA hle
  have hj : 2 * off + 1 + hs'.length ≤ 2 * ews.length := by omega
  have hwo : ∀ q, (indList caps m).length = 0 ∨ q < off ∨ off + listWords (indList caps m).length ≤ q →
      (setHalves ews (2 * off + 1) hs').getD q 0 = ews.getD q 0 := by
    intro q hq
    rcases hq with h0 | hq
    · have hnil : hs' = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact setHalves_nil_getD _ _ (by simpa using hj) q
    · exact getD_setHalves_out _ _ _ hj q (by unfold listWords at hq; omega)
  have hoff0 : (indList caps m).length ≠ 0 → off ≠ 0 := by
    intro hn h0; rw [h0] at hcnt; omega
  have hIT0 := ind_inTile htl.2.2.1 hm
  have hIT := hIT0
  rw [hoff] at hIT
  have h6p : (indList caps m).length ≠ 0 →
      i + 6 ≤ off ∧ off + listWords (indList caps m).length ≤ i + crecSize ews i := by
    intro hn
    rcases hIT with h | ⟨h, _⟩ | h
    · unfold listWords at h; omega
    · exact absurd h (hoff0 hn)
    · exact h
  have hhdr : ∀ d, d < 6 → (setHalves ews (2 * off + 1) hs').getD (i + d) 0 = ews.getD (i + d) 0 := by
    intro d hd
    apply hwo
    by_cases hn : (indList caps m).length = 0
    · exact Or.inl hn
    · have := h6p hn; right; left; omega
  have hout : ∀ q, q < i ∨ i + crecSize ews i ≤ q →
      (setHalves ews (2 * off + 1) hs').getD q 0 = ews.getD q 0 := by
    intro q hq
    apply hwo
    by_cases hn : (indList caps m).length = 0
    · exact Or.inl hn
    · have := h6p hn; right; omega
  have hw0' : WAgree ews (setHalves ews (2 * off + 1) hs') 0 1 := by
    intro q h1 h2
    apply hwo
    by_cases hn : (indList caps m).length = 0
    · exact Or.inl hn
    · have := h6p hn; right; left; omega
  have hh0 : (setHalves ews (2 * off + 1) hs').getD i 0 = ews.getD i 0 := by
    have := hhdr 0 (by omega); simp only [Nat.add_zero] at this; exact this
  have hsz : crecSize (setHalves ews (2 * off + 1) hs') i = crecSize ews i := by unfold crecSize; rw [hh0]
  have hkd : kindOf (setHalves ews (2 * off + 1) hs') i = kindOf ews i := by unfold kindOf; rw [hh0]
  have hc5 : c5Of (setHalves ews (2 * off + 1) hs') i = c5Of ews i := by unfold c5Of; rw [hhdr 5 (by omega)]
  obtain ⟨aL, aO, aT⟩ := ind_apart htl.2.2.2 hm
  rw [hoff] at aL aO aT
  have hap : ∀ (b : TRun), RunsApart (listRun off (indList caps m).length) b → (b.p = 0 → b.n ≤ 1) →
      WAgree ews (setHalves ews (2 * off + 1) hs') b.p (b.p + b.n) := by
    intro b hR hb0 q h1 h2
    apply hwo
    by_cases hn : (indList caps m).length = 0
    · exact Or.inl hn
    · exact Or.inr (apart_lps hR hn (hoff0 hn) hb0 ⟨h1, h2⟩)
  have hlps : WAgree ews (setHalves ews (2 * off + 1) hs') (fld (ews.getD (i + 1) 0) 32 32)
      (fld (ews.getD (i + 1) 0) 32 32 + listWords v.lps.length) :=
    hap _ aL (fun h => inTile_zero htl.2.1 h)
  have hIT' := ind_inTile htl.2.2.1 (m := 1 - m) (by omega)
  have hoth : WAgree ews (setHalves ews (2 * off + 1) hs') (u32At ews (i + 4) (1 - m))
      (u32At ews (i + 4) (1 - m) + listWords (indList caps (1 - m)).length) :=
    hap _ aO (fun h => inTile_zero hIT' h)
  have htab : c5Of ews i ≠ 0 → WAgree ews (setHalves ews (2 * off + 1) hs') (c5Of ews i)
      (c5Of ews i + tableWords (fld (ews.getD (c5Of ews i) 0) 32 32)) := by
    intro h5
    rw [if_neg h5] at aT
    exact hap _ aT (fun h => absurd h h5)
  have hnew : ListAt (setHalves ews (2 * off + 1) hs') et off (hs'.map (·.toNat)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_map, hlen]; exact hLA.1
    · rw [List.length_map, hlen, u32At_setHalves_out ews _ hs' hj off 0 (by omega) (Or.inl (by omega))]
      exact hcnt
    · intro k hk
      have hk' : k < hs'.length := by simpa using hk
      rw [u32At_halves, show 2 * off + (k + 1) = 2 * off + 1 + k by omega,
        halves_getD_in _ _ _ hj k hk', List.getElem_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk', Option.getD_some]
  have hothL : ListAt (setHalves ews (2 * off + 1) hs') et (u32At ews (i + 4) (1 - m)) (indList caps (1 - m)) :=
    ListAt.frame (ind_listAt hcrec.2.2.2.2 (m := 1 - m) (by omega)) hoth
  have hlen' := length_setHalves ews (2 * off + 1) hs' hj
  have hlenL : (hs'.map (·.toNat)).length = (indList caps m).length := by rw [List.length_map, hlen]
  have hh1 := hhdr 1 (by omega)
  have hh2 := hhdr 2 (by omega)
  have hh3 := hhdr 3 (by omega)
  have hh4 := hhdr 4 (by omega)
  have htr : ∀ (ws' : List (BitVec 64)), c5Of ws' i = c5Of ews i →
      (c5Of ews i ≠ 0 → ws'.getD (c5Of ews i) 0 = ews.getD (c5Of ews i) 0) →
      (if c5Of ws' i = 0 then 0 else tableWords (fld (ws'.getD (c5Of ws' i) 0) 32 32)) =
        (if c5Of ews i = 0 then 0 else tableWords (fld (ews.getD (c5Of ews i) 0) 32 32)) := by
    intro ws' e5 ew
    rw [e5]
    by_cases h5 : c5Of ews i = 0
    · rw [if_pos h5, if_pos h5]
    · rw [if_neg h5, if_neg h5, ew h5]
  have htw : c5Of ews i ≠ 0 →
      (setHalves ews (2 * off + 1) hs').getD (c5Of ews i) 0 = ews.getD (c5Of ews i) 0 :=
    fun h5 => htab h5 (c5Of ews i) (Nat.le_refl _) (by unfold tableWords; omega)
  have hk := hcrec.2.2.2.2
  simp only [KindAt] at hk
  obtain ⟨k0, k1, k2, k3, k4, k5, -, -⟩ := hk
  have kt := htl.2.2.1
  simp only [KTails] at kt
  obtain ⟨-, -, t3⟩ := kt
  generalize hW : setHalves ews (2 * off + 1) hs' = ws' at hhdr hout hw0' hh0 hsz hkd hc5 hlps hoth htab hnew hothL hlen' hh1 hh2 hh3 hh4 htw ⊢
  have ht3 : c5Of ws' i ≠ 0 → InTile ws' i (c5Of ws' i) (tableWords (fld (ws'.getD (c5Of ws' i) 0) 32 32)) := by
    intro h5; rw [hc5] at h5 ⊢; rw [htw h5, inTile_congr hsz]; exact t3 h5
  have htr' := htr ws' hc5 htw
  refine ⟨hlen', hhdr, hout, hw0', hsz, hkd, hc5, htab, ?_, ?_⟩
  ·
    refine ⟨hcrec.1, ?_, ?_, ?_, ?_⟩
    · rw [hh1]; exact hcrec.2.1
    · rw [hh1]; exact ListAt.frame hcrec.2.2.1 hlps
    · rw [hh2]; exact hcrec.2.2.2.1
    · simp only [KindAt]
      rw [hh0, hh3, hh4]
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · subst hoff; exact ⟨k0, k1, k2, k3, k4, k5, hnew, hothL⟩
      · subst hoff; exact ⟨k0, k1, k2, k3, k4, k5, hothL, hnew⟩
  ·
    refine ⟨by rw [hsz]; exact htl.1, by rw [hh1, inTile_congr hsz]; exact htl.2.1, ?_, ?_⟩
    · simp only [KTails]
      rw [hh4]
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · refine ⟨?_, ?_, ht3⟩
        · have e : (setList caps 0 (hs'.map (·.toNat))).all.length = caps.all.length := hlenL
          rw [e, inTile_congr hsz]; exact hIT0
        · rw [inTile_congr hsz]; exact hIT'
      · refine ⟨?_, ?_, ht3⟩
        · rw [inTile_congr hsz]; exact hIT'
        · have e : (setList caps 1 (hs'.map (·.toNat))).ctors.length = caps.ctors.length := hlenL
          rw [e, inTile_congr hsz]; exact hIT0
    · have e : tailRuns ws' i (.indInfo v (setList caps m (hs'.map (·.toNat)))) =
          tailRuns ews i (.indInfo v caps) := by
        simp only [tailRuns]
        rw [hh1, hh4, htr', hc5]
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · have e : (setList caps 0 (hs'.map (·.toNat))).all.length = caps.all.length := hlenL
          rw [e]; rfl
        · have e : (setList caps 1 (hs'.map (·.toNat))).ctors.length = caps.ctors.length := hlenL
          rw [e]; rfl
      unfold TailsApart; rw [e]; exact htl.2.2.2

/-! ## Part C. The tables equation for one row, and the phases inside the arm -/

theorem tableOfK_row {V V' : EnvV} {ws ws' : List (BitVec 64)} {off : List Nat} {k o : Nat}
    {c c' : CInfoH} (hc : V.base.consts[k]? = some c) (hc' : V'.base.consts[k]? = some c') (ho : off[k]? = some o)
    (hkd : kindOf ws' o = kindOf ws o) (h5 : c5Of ws' o = c5Of ws o)
    (htab : kindOf ws o = 4 → c5Of ws o ≠ 0 → tableAt ws' (c5Of ws o) c' = tableAt ws (c5Of ws o) c) :
    tableOfK V' ws' off k = tableOfK V ws off k := by
  unfold tableOfK
  rw [hc, hc', ho]
  simp only
  rw [hkd, h5]
  by_cases hif : kindOf ws o = 4 ∧ c5Of ws o ≠ 0
  · rw [if_pos hif, if_pos hif, htab hif.1 hif.2]
  · rw [if_neg hif, if_neg hif]

/-- The table reads the row only at its `CValH` (the name and the level list). -/
theorem tableAt_cv {ws : List (BitVec 64)} {p : Nat} {r r0 : CInfoH} (h : r.cv = r0.cv) :
    tableAt ws p r = tableAt ws p r0 := by
  unfold tableAt; rw [h]

/-- `AtCtors`'s phase does not rename the whole row (a CTOR's inductive handle is kept). -/
theorem not_isMapH_curCtors : ¬ IsMapH curCtors := by
  intro h
  have e := h (fun _ => 1) (.ctorInfo default 0 0 0)
  simp [curCtors, mapCv, CInfoH.mapH] at e

/-- `AtAll`'s phase does not either. -/
theorem not_isMapH_curAll : ¬ IsMapH curAll := by
  intro h
  have e := h (fun _ => 1) (.ctorInfo default 0 0 0)
  simp [curAll, mapCv, CInfoH.mapH] at e

end ConLecheX86.Prove.Cap16.TopIndCtors
