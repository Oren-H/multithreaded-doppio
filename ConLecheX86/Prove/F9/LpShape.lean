import ConLecheX86.Prove.F9.LpCuts
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.Prove.F10.B3Read

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F9.Lp

/-- The nodes whose first child the text calls at `lp_go__miss` (tags 3, 5, 6, 7, 8, 17, 18, 19). -/
def K1 : Node → Prop
  | .e (.app ..) | .e (.lam ..) | .e (.forallE ..) | .e (.letE ..) | .e (.sort _) | .l (.succ _) | .l (.max ..)
  | .l (.imax ..) => True
  | _ => False

/-- The nodes whose second child the text calls at `lp_go__second` (tags 2, 4, 5, 6, 7, 8, 11, 18, 19). -/
def K2 : Node → Prop
  | .e (.app ..) | .e (.lam ..) | .e (.forallE ..) | .e (.letE ..) | .e (.const ..) | .e (.fvar ..) | .e (.proj ..)
  | .l (.max ..) | .l (.imax ..) => True
  | _ => False

/-- The nodes with one child, which the text marks after the first child (`sort`, `succ`: tags 3, 17). -/
def isOne : Node → Bool
  | .e (.sort _) | .l (.succ _) => true
  | _ => false

/-- A `let` (tag 8): the text reads a third child. -/
def isLet : Node → Bool
  | .e (.letE ..) => true
  | _ => false

theorem andA_true (b : Option Bool) : andA (some true) b = b := rfl

/-- `and then true` is the first answer. -/
theorem andA_some_true (a : Option Bool) : andA a (some true) = a := by
  rcases a with _ | _ | _ <;> rfl

/-! ## Helpers: the field halves are below `2 ^ 32` (no unfolding of another module's definitions) -/

/-- A constant's name handle is below the node (`decodeE`'s `below`). -/
private theorem const_name_lt {st : Store} (hwf : st.WF) {h n us : Handle}
    (hv : st.node? h = some (.e (.const n us))) : n < h := by
  have hve : st.viewE? h = some (.const n us) := viewE_of_node hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hve)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hve] at hE'
  obtain ⟨N, US, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hE'
  obtain ⟨nh, ush, hv2, hn, -, -, -⟩ := ConLecheX86.Link.decodeE_const_inv hE
  rw [hve] at hv2
  cases hv2
  exact hn

/-- A projection's structure-name handle is below the node. -/
private theorem proj_name_lt {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat}
    (hv : st.node? h = some (.e (.proj sn i e))) : sn < h := by
  have hve : st.viewE? h = some (.proj sn i e) := viewE_of_node hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hve)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hve] at hE'
  obtain ⟨N, PE, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hE'
  obtain ⟨nh, eh, hv2, hn, -, -, -⟩ := ConLecheX86.Link.decodeE_proj_inv hE
  rw [hve] at hv2
  cases hv2
  exact hn

/-- An fvar's index fits in 32 bits (`Node.fits`). -/
private theorem fvar_idx_lt {st : Store} (hwf : st.WF) {h i ty : Handle}
    (hv : st.node? h = some (.e (.fvar i ty))) : i < 2 ^ 32 := by
  obtain ⟨ent, hent, he⟩ := node?_eq_some hv
  have hf := hwf.fits h ent hent
  rw [he] at hf
  exact of_decide_eq_true hf

/-! ## The arms by tag -/

theorem isOne_eq (v : Node) : isOne v = (tagOf v == 3 || tagOf v == 17) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> rfl

theorem isLet_eq (v : Node) : isLet v = (tagOf v == 8) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> rfl

/-! ## The children the text reads -/

theorem kid1_read {st : Store} {ws : List (BitVec 64)} (hwf : st.WF) (har : ArenaOK st ws) {h : Handle} {v : Node}
    (hv : st.node? h = some v) (hk : K1 v) :
    (ws.getD (h + 1) 0#64).setWidth 32 = BitVec.ofNat 32 (kid1 v) ∧ kid1 v < h := by
  have hb := handle_bounds hwf hv
  rcases v with ((_|_|u|_|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|⟨t, w, b⟩|_|_|_)|(_|u|⟨u, w⟩|⟨u, w⟩|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hk | skip
  ·
    obtain ⟨hu, -⟩ := kidE_sort hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack u 0 := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans hu hb.2) (by decide)).1, hu⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidE_app hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack f a := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).1, h1⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidE_lam hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack t b := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).1, h1⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidE_forallE hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack t b := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).1, h1⟩
  ·
    obtain ⟨h1, h2, -, -, -, -⟩ := kidE_letE hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack t w ∧ ws.getD (h + 3) 0#64 = pack b 0 := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).1, h1⟩
  ·
    obtain ⟨hu, -⟩ := kidL_succ hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack u 0 := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans hu hb.2) (by decide)).1, hu⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidL_max hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack u w := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).1, h1⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidL_imax hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack u w := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).1, h1⟩

theorem kid2_read {st : Store} {ws : List (BitVec 64)} (hwf : st.WF) (har : ArenaOK st ws) {h : Handle} {v : Node}
    (hv : st.node? h = some v) (hk : K2 v) :
    ((ws.getD (h + 1) 0#64) >>> 32).setWidth 32 = BitVec.ofNat 32 (kid2 v) ∧ kid2 v < h := by
  have hb := handle_bounds hwf hv
  rcases v with ((_|⟨i, ty⟩|_|⟨n, us⟩|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|⟨t, w, b⟩|_|_|⟨sn, i, e⟩)|(_|_|⟨u, w⟩|⟨u, w⟩|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hk | skip
  ·
    obtain ⟨h2, -⟩ := kidE_fvar hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack i ty := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (fvar_idx_lt hwf hv) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h2, -⟩ := kidE_const hwf hv
    have h1 := const_name_lt hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack n us := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidE_app hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack f a := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidE_lam hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack t b := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidE_forallE hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack t b := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h1, h2, -, -, -, -⟩ := kidE_letE hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack t w ∧ ws.getD (h + 3) 0#64 = pack b 0 := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h2, -⟩ := kidE_proj hwf hv
    have h1 := proj_name_lt hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack sn e ∧ ws.getD (h + 3) 0#64 = BitVec.ofNat 64 i := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidL_max hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack u w := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidL_imax hwf hv
    have hf : ws.getD (h + 1) 0#64 = pack u w := F10.B3.rd_fields har hv
    exact ⟨(lo_hi_of_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩

theorem kid3_read {st : Store} {ws : List (BitVec 64)} (hwf : st.WF) (har : ArenaOK st ws) {h : Handle} {v : Node}
    (hv : st.node? h = some v) (hk : isLet v = true) :
    (ws.getD (h + 3) 0#64).setWidth 32 = BitVec.ofNat 32 (kid3 v) ∧ kid3 v < h := by
  have hb := handle_bounds hwf hv
  rcases v with ((_|_|_|_|_|_|_|⟨t, w, b⟩|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact Bool.noConfusion hk | skip
  obtain ⟨-, -, h3, -, -, -⟩ := kidE_letE hwf hv
  have hf : ws.getD (h + 1) 0#64 = pack t w ∧ ws.getD (h + 3) 0#64 = pack b 0 := F10.B3.rd_fields har hv
  exact ⟨(lo_hi_of_pack hf.2 (Nat.lt_trans h3 hb.2) (by decide)).1, h3⟩

theorem kid1_kind {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) (hk : K1 v) :
    ∃ w, st.node? (kid1 v) = some w ∧ LpKind w := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hk | exact kids_kind hwf hv _ (List.Mem.head _)

theorem kid2_kind {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) (hk : K2 v) :
    ∃ w, st.node? (kid2 v) = some w ∧ LpKind w := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first
    | exact False.elim hk
    | exact kids_kind hwf hv _ (List.Mem.head _)
    | exact kids_kind hwf hv _ (List.Mem.tail _ (List.Mem.head _))

theorem kid3_kind {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v)
    (hk : isLet v = true) : ∃ w, st.node? (kid3 v) = some w ∧ LpKind w := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first
    | exact Bool.noConfusion hk
    | exact kids_kind hwf hv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-! ## The answer, split the way the text runs -/

theorem step_k1 {st : Store} {P : List Handle} {ans : Handle → Option Bool} (hspec : LpSpec st P ans) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hlp : st.hasLP h = true) (hk : K1 v) :
    ans h = andA (ans (kid1 v)) (if isOne v then some true else rest2 ans v) := by
  have hkd : LpKind v := by
    rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
      first | exact True.intro | exact False.elim hk
  rw [hspec h v hv hkd, hlp]
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hk | rfl | exact (andA_some_true _).symm

theorem step_k2 {st : Store} {P : List Handle} {ans : Handle → Option Bool} (hspec : LpSpec st P ans) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hlp : st.hasLP h = true)
    (ht : tagOf v = 4 ∨ tagOf v = 2 ∨ tagOf v = 11) : ans h = rest2 ans v := by
  rcases ht with ht | ht | ht
  · obtain ⟨_, _, rfl⟩ := tag4 ht
    rw [hspec h _ hv True.intro, hlp]
    rfl
  · obtain ⟨_, _, rfl⟩ := tag2 ht
    rw [hspec h _ hv True.intro, hlp]
    rfl
  · obtain ⟨_, _, _, rfl⟩ := tag11 ht
    rw [hspec h _ hv True.intro, hlp]
    rfl

theorem rest2_eq (ans : Handle → Option Bool) (v : Node) :
    rest2 ans v = andA (ans (kid2 v)) (if isLet v then ans (kid3 v) else some true) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | rfl | exact (andA_some_true _).symm

/-! ## Level lists -/

theorem ls_step {st : Store} {P : List Handle} {ans : Handle → Option Bool} (hspec : LpSpec st P ans) {h : Handle}
    {us : List Handle} (hv : st.node? h = some (.ls us)) (hlp : st.hasLP h = true) : ans h = allA ans us := by
  rw [hspec h _ hv True.intro, hlp]
  rfl

/-! ## The area after a callee -/

end ConLecheX86.Prove.F9.Lp
