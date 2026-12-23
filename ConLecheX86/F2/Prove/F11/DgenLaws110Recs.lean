import ConLecheX86.F2.Prove.F11.DgenLaws110
import ConLecheX86.F2.Prove.F11.DgenMade
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenCtorsLink
import ConLecheX86.F2.Prove.F11.DgenCuts
import ConLecheX86.F2.Prove.F11.DgenInst
import ConLecheX86.F2.Prove.F11.DgenLive
import ConLecheX86.F2.Prove.F11.DgenModel
import ConLecheX86.F2.Prove.F11.DgenRMcCc
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NCallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

/-- The records `rs`, owned. -/
def gl_recs : List (BitVec 64 × List (BitVec 64)) → SepProp
  | [] => emp
  | r :: rs => (r.1 ↦₆₄* r.2) ∗ gl_recs rs

/-- The room `[a, b)` around the records `rs`: `RoomRecs`' facts and its regions between them. -/
def gl_gaps : BitVec 64 → BitVec 64 → List (BitVec 64 × List (BitVec 64)) → SepProp
  | a, b, [] => memRegion a (b.toNat - a.toNat)
  | a, b, r :: rs => ⌜a.toNat ≤ r.1.toNat ∧ r.1.toNat + 8 * r.2.length ≤ b.toNat⌝ ∗
      memRegion a (r.1.toNat - a.toNat) ∗ gl_gaps (r.1 + BitVec.ofNat 64 (8 * r.2.length)) b rs

theorem gl_roomRecs_eq : ∀ (a b : BitVec 64) (rs : List (BitVec 64 × List (BitVec 64))),
    G4T.ClassesCtors.RoomRecs a b rs = gl_gaps a b rs ∗ gl_recs rs
  | a, b, [] => by simp only [G4T.ClassesCtors.RoomRecs, gl_gaps, gl_recs, sepConj_emp]
  | a, b, r :: rs => by
    rw [G4T.ClassesCtors.RoomRecs, gl_gaps, gl_recs, gl_roomRecs_eq _ b rs]
    simp only [sepConj_assoc]
    rw [sepConj_left_comm (r.1 ↦₆₄* r.2)]

theorem gl_recs_append : ∀ (l1 l2 : List (BitVec 64 × List (BitVec 64))),
    gl_recs (l1 ++ l2) = gl_recs l1 ∗ gl_recs l2
  | [], l2 => by simp only [List.nil_append, gl_recs, emp_sepConj]
  | r :: l1, l2 => by rw [List.cons_append, gl_recs, gl_recs, gl_recs_append l1 l2, sepConj_assoc]

theorem gl_recs_perm {l1 l2 : List (BitVec 64 × List (BitVec 64))} (h : l1.Perm l2) :
    gl_recs l1 = gl_recs l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [gl_recs, gl_recs, ih]
  | swap x y l => simp only [gl_recs]; rw [sepConj_left_comm]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- Distinct members of `rs` are a permutation's front. -/
theorem gl_perm_front {α : Type} [DecidableEq α] : ∀ (xs rs : List α), xs.Nodup → (∀ x ∈ xs, x ∈ rs) →
    ∃ rest, rs.Perm (xs ++ rest)
  | [], rs, _, _ => ⟨rs, List.Perm.refl _⟩
  | x :: xs, rs, hn, hs => by
    have hx : x ∈ rs := hs x (by simp)
    rw [List.nodup_cons] at hn
    obtain ⟨rest, hr⟩ := gl_perm_front xs (rs.erase x) hn.2 (fun y hy =>
      (List.mem_erase_of_ne (by rintro rfl; exact hn.1 hy)).2 (hs y (by simp [hy])))
    exact ⟨rest, (List.perm_cons_erase hx).trans (hr.cons x)⟩

/-- A choice of one witness for each index. -/
theorem gl_choose_list {α : Type} (n : Nat) (P : Nat → List α → Prop) (h : ∀ i, i < n → ∃ x, P i x) :
    ∃ xs : List (List α), xs.length = n ∧ ∀ i, i < n → P i (xs.getD i []) := by
  refine ⟨List.ofFn (fun i : Fin n => Classical.choose (h i.1 i.2)), by simp, fun i hi => ?_⟩
  have e : (List.ofFn (fun i : Fin n => Classical.choose (h i.1 i.2))).getD i [] =
      Classical.choose (h i hi) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hi]
  rw [e]
  exact Classical.choose_spec (h i hi)

theorem gl_pure_holds {φ : Prop} {h : Heap} (hh : (⌜φ⌝ : SepProp).holds h) : φ := hh.2

/-- **The records lie in the room**: every record of `rs` starts at or above `a` and ends at or below `b`. -/
theorem gl_roomRecs_bounds : ∀ (a b : BitVec 64) (rs : List (BitVec 64 × List (BitVec 64))) (h : Heap),
    (G4T.ClassesCtors.RoomRecs a b rs).holds h → ∀ r ∈ rs, a.toNat ≤ r.1.toNat ∧ r.1.toNat + 8 * r.2.length ≤ b.toNat
  | a, b, [], _, _, r, hr => by simp at hr
  | a, b, q :: rs, h, hh, r, hr => by
    unfold G4T.ClassesCtors.RoomRecs at hh
    obtain ⟨h1, h2, -, -, hp, h3⟩ := hh
    obtain ⟨hlo, hhi⟩ := gl_pure_holds hp
    obtain ⟨-, h4, -, -, -, h5⟩ := h3
    obtain ⟨-, h6, -, -, -, h7⟩ := h5
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hlo, hhi⟩
    · obtain ⟨l1, l2⟩ := gl_roomRecs_bounds _ b rs h6 h7 r hr
      have e : (q.1 + BitVec.ofNat 64 (8 * q.2.length)).toNat = q.1.toNat + 8 * q.2.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : b.toNat < 2 ^ 64 := b.isLt
        rw [Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
      rw [e] at l1
      exact ⟨by omega, l2⟩

theorem gl_RwAt_w64 (a w : BitVec 64) (ws : List (BitVec 64)) : gl_RwAt (a ↦₆₄* (w :: ws)) a := by
  rw [pointsToWords64_cons]
  exact gl_RwAt_sep_left (gl_RwAt_pt64 a w)

/-- **One record per address**: two records of `rs` at the same address, both non-empty, are the same. -/
theorem gl_roomRecs_same {a b : BitVec 64} {rs : List (BitVec 64 × List (BitVec 64))} {h : Heap}
    (hh : (G4T.ClassesCtors.RoomRecs a b rs).holds h) {r1 r2 : BitVec 64 × List (BitVec 64)} (h1 : r1 ∈ rs) (h2 : r2 ∈ rs)
    (he : r1.1 = r2.1) (n1 : r1.2 ≠ []) (n2 : r2.2 ≠ []) : r1 = r2 := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨rest, hp⟩ := gl_perm_front [r1, r2] rs (by simp [hne]) (by simp [h1, h2])
  rw [gl_roomRecs_eq, gl_recs_perm hp] at hh
  obtain ⟨-, hr, -, -, -, hrs⟩ := hh
  simp only [List.cons_append, List.nil_append, gl_recs] at hrs
  obtain ⟨x1, y1⟩ := r1
  obtain ⟨x2, y2⟩ := r2
  obtain ⟨w1, ws1, e1⟩ := List.exists_cons_of_ne_nil n1
  obtain ⟨w2, ws2, e2⟩ := List.exists_cons_of_ne_nil n2
  simp only at he e1 e2 hrs
  subst he e1 e2
  exact gl_rw_rw_nogo (gl_RwAt_w64 _ _ _) (gl_RwAt_sep_left (gl_RwAt_w64 _ _ _)) hr hrs

/-- **The CTORS address is no CCTL address** when the room starts at or above `64 |yss|`. -/
theorem gl_ctors_notMem {a b C : BitVec 64} {rs : List (BitVec 64 × List (BitVec 64))} {h : Heap}
    (hh : (G4T.ClassesCtors.RoomRecs a b rs).holds h) {yss : List (List ClassCtor)} {cw : List (BitVec 64)}
    (hC : (C, cw) ∈ rs) (hlen : cw.length = yss.length)
    (hall : ∀ c (hc : c < yss.length), ∃ lw, (cw.getD c 0#64, lw) ∈ rs ∧ G4T.ClassesCtors.CctlOK rs yss[c] lw)
    (hlo : 64 * yss.length ≤ a.toNat) : C ∉ cw := by
  intro hm
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hm
  have hcy : c < yss.length := hlen ▸ hc
  obtain ⟨lw, hlw, hok⟩ := hall c hcy
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at hlw
  have hlwn : lw ≠ [] := by
    intro e; have h1 := hok.1; rw [e, List.length_nil] at h1; omega
  have hcwn : cw ≠ [] := List.ne_nil_of_mem hm
  have e := gl_roomRecs_same hh hC hlw rfl hcwn hlwn
  simp only [Prod.mk.injEq, true_and] at e
  have h0 : 0 < yss.length := by omega
  obtain ⟨lw0, hlw0, -⟩ := hall 0 h0
  have hw0 : cw.getD 0 0#64 = BitVec.ofNat 64 yss[c].length := by rw [e]; exact hok.2.1
  have hb := (gl_roomRecs_bounds a b rs h hh _ hlw0).1
  simp only at hb
  rw [hw0, BitVec.toNat_ofNat] at hb
  have hl1 : cw.length = 1 + 3 * yss[c].length := by rw [e]; exact hok.1
  have : yss[c].length % 2 ^ 64 ≤ yss[c].length := Nat.mod_le _ _
  omega

/-- The CCTLs' words after their count words. -/
def gl_tails : List (BitVec 64) → List (List (BitVec 64)) → SepProp
  | c :: cs, lw :: lws => ((c + 8#64) ↦₆₄* lw.tail) ∗ gl_tails cs lws
  | _, _ => emp

theorem gl_recs_zip : ∀ (cs : List (BitVec 64)) (lws : List (List (BitVec 64))) (xss : List (List ClassCtor)),
    cs.length = xss.length → lws.length = xss.length →
    (∀ i (hi : i < xss.length), (lws.getD i []).head? = some (BitVec.ofNat 64 xss[i].length)) →
    gl_recs (cs.zip lws) = ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs cs xss ∗ gl_tails cs lws
  | [], _, _, _, _, _ => by simp [gl_recs, ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs, gl_tails]
  | _ :: _, [], _, h1, h2, _ => by simp at h1 h2; omega
  | _ :: _, _ :: _, [], h1, _, _ => by simp at h1
  | c :: cs, lw :: lws, xs :: xss, h1, h2, hh => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    have h0 := hh 0 (by simp)
    simp only [List.getD_cons_zero, List.getElem_cons_zero] at h0
    obtain ⟨tl, rfl⟩ : ∃ tl, lw = BitVec.ofNat 64 xs.length :: tl := by
      cases lw with
      | nil => simp at h0
      | cons w tl => simp at h0; exact ⟨tl, by rw [h0]⟩
    have ih := gl_recs_zip cs lws xss h1 h2 (fun i hi => by
      have := hh (i + 1) (by simp; omega); simpa using this)
    rw [List.zip_cons_cons, gl_recs, ih]
    simp only [ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs, gl_tails, List.tail_cons, pointsToWords64_cons, sepConj_assoc]
    rw [sepConj_left_comm ((c + 8#64) ↦₆₄* tl)]

theorem gl_nodup_zip {α β : Type} : ∀ (l1 : List α) (l2 : List β), l1.Nodup → (l1.zip l2).Nodup
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: xs, y :: ys, hn => by
    rw [List.nodup_cons] at hn
    rw [List.zip_cons_cons, List.nodup_cons]
    exact ⟨fun hm => hn.1 (List.of_mem_zip hm).1, gl_nodup_zip xs ys hn.2⟩

/-- **The split at a heap**: the CTORS words `cw` at `C`, the count words, and the rest `J`, the facts `ccMade` and
`ctRest` ask (`cw` the CTORS words, every CCTL in the room). -/
theorem gl_roomRecs_split {a b C : BitVec 64} {rs : List (BitVec 64 × List (BitVec 64))}
    {yss : List (List ClassCtor)} (hca : G4T.ClassesCtors.CtorsAt rs yss C) (hlo : 64 * yss.length ≤ a.toNat) :
    G4T.ClassesCtors.RoomRecs a b rs ⊢ ∃∗ cw : List (BitVec 64), ∃∗ J : SepProp,
      ⌜cw.length = yss.length ∧ (C, cw) ∈ rs ∧ a.toNat ≤ C.toNat ∧ C.toNat + 8 * cw.length ≤ b.toNat ∧
        (∀ c ∈ cw, a.toNat ≤ c.toNat ∧ c.toNat + 8 ≤ b.toNat) ∧
        ((C ↦₆₄* cw) ∗ ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs cw yss ∗ J ⊢ G4T.ClassesCtors.RoomRecs a b rs)⌝ ∗
      ((C ↦₆₄* cw) ∗ ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs cw yss ∗ J) := by
  intro h hh
  obtain ⟨cw, hC, hlen, hall, hnd⟩ := hca
  have hCn := gl_ctors_notMem hh hC hlen hall hlo
  obtain ⟨lws, hlws, hlw⟩ := gl_choose_list yss.length
    (fun c lw => (cw.getD c 0#64, lw) ∈ rs ∧ G4T.ClassesCtors.CctlOK rs yss[c]! lw) (fun c hc => by
      obtain ⟨lw, h1, h2⟩ := hall c hc
      exact ⟨lw, h1, by rw [getElem!_pos yss c hc]; exact h2⟩)
  have hmem : ∀ i (hi : i < yss.length), (cw.getD i 0#64, lws.getD i []) ∈ rs := fun i hi => (hlw i hi).1
  have hhead : ∀ i (hi : i < yss.length), (lws.getD i []).head? = some (BitVec.ofNat 64 yss[i].length) := by
    intro i hi
    obtain ⟨-, hok⟩ := hlw i hi
    rw [getElem!_pos yss i hi] at hok
    obtain ⟨hl, h0⟩ := hok.1, hok.2.1
    cases e : lws.getD i [] with
    | nil => rw [e, List.length_nil] at hl; omega
    | cons w tl => rw [e] at h0; simpa using h0
  have hnd2 : ((C, cw) :: cw.zip lws).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun hm => hCn (List.of_mem_zip hm).1, gl_nodup_zip cw lws (List.nodup_cons.mp hnd).2⟩
  have hsub : ∀ x ∈ (C, cw) :: cw.zip lws, x ∈ rs := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hC
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi1 : i < cw.length := by simp at hi; omega
      have hi2 : i < lws.length := by simp at hi; omega
      have := hmem i (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at this
      simpa [List.getElem_zip] using this
  obtain ⟨rest, hp⟩ := gl_perm_front _ rs hnd2 hsub
  have eR : G4T.ClassesCtors.RoomRecs a b rs = (C ↦₆₄* cw) ∗ ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs cw yss ∗
      (gl_gaps a b rs ∗ gl_tails cw lws ∗ gl_recs rest) := by
    rw [gl_roomRecs_eq, gl_recs_perm hp, List.cons_append, gl_recs, gl_recs_append,
      gl_recs_zip cw lws yss hlen (by omega) hhead]
    simp only [sepConj_assoc]
    rw [sepConj_left_comm (gl_gaps a b rs) (C ↦₆₄* cw), sepConj_left_comm (gl_gaps a b rs)]
  have hbd := gl_roomRecs_bounds a b rs h hh
  have hcb : ∀ c ∈ cw, a.toNat ≤ c.toNat ∧ c.toNat + 8 ≤ b.toNat := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hiy : i < yss.length := hlen ▸ hi
    have hm := hmem i hiy
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hm
    obtain ⟨l1, l2⟩ := hbd _ hm
    have hne : (lws.getD i []).length ≥ 1 := by
      have := hhead i hiy
      cases e : lws.getD i [] with
      | nil => rw [e] at this; simp at this
      | cons _ _ => simp
    exact ⟨l1, by simp only at l2; omega⟩
  obtain ⟨l1, l2⟩ := hbd _ hC
  refine ⟨cw, gl_gaps a b rs ∗ gl_tails cw lws ∗ gl_recs rest, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨⟨hlen, hC, l1, l2, hcb, fun h' hh' => by rw [eR]; exact hh'⟩, by rw [← eR]; exact hh⟩

end ConLecheX86.F2.Prove.F11.Dgen
