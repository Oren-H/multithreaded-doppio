import ConLecheX86.F2.Prove.F9.LpCuts
import ConLecheX86.Prove.F9.LpShape
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (andA LpKind allA stepA LpSpec PsOK names lpKind LpP kid1 kid2 kid3 rest2 K1 K2
  isOne isLet kidE_sort kidE_app kidE_lam kidE_forallE kidE_letE kidE_fvar kidE_const kidE_proj kidL_succ kidL_max
  kidL_imax ls_kids ls_kids_l)

namespace ConLecheX86.F2.Prove.F9.Lp
open_if_ns ConLecheX86.Prove.F9.Lp

/-! ## Helpers: the field halves are below `2 ^ 32` -/

/-- A constant's name handle is below the node (`decodeE`'s `below`). -/
theorem const_name_lt {st : Store} (hwf : st.WF) {h n us : Handle}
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
theorem proj_name_lt {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat}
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
theorem fvar_idx_lt {st : Store} (hwf : st.WF) {h i ty : Handle}
    (hv : st.node? h = some (.e (.fvar i ty))) : i < 2 ^ 32 := by
  obtain ⟨ent, hent, he⟩ := node?_eq_some hv
  have hf := hwf.fits h ent hent
  rw [he] at hf
  exact of_decide_eq_true hf

/-- A level list's length fits in 32 bits (`Node.fits`). -/
theorem ls_len_lt {st : Store} (hwf : st.WF) {h : Handle} {us : List Handle}
    (hv : st.node? h = some (.ls us)) : us.length < 2 ^ 32 := by
  obtain ⟨ent, hent, he⟩ := node?_eq_some hv
  have hf := hwf.fits h ent hent
  rw [he] at hf
  exact of_decide_eq_true hf

theorem rd_fields2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : FieldsOK2 us h v := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  exact (har.node h ent hent).2

/-! ## The arms by tag -/

theorem k1_of_tag {v : Node} (hc : Compound v) (h21 : tagOf v ≠ 21) (h4 : tagOf v ≠ 4) (h2 : tagOf v ≠ 2)
    (h11 : tagOf v ≠ 11) : K1 v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    first
    | exact True.intro
    | exact False.elim hc
    | exact (h21 rfl).elim
    | exact (h4 rfl).elim
    | exact (h2 rfl).elim
    | exact (h11 rfl).elim

/-! ## The children the text reads -/

/-- **The first child** (`movl 8(%r15,%rbp,4),%edi` at `lp_go__miss`): unit `h + 2`, the low half of word 1. -/
theorem kid1_read {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) (hc : Compound v) (hk : K1 v) :
    us.getD (h + 2) 0#32 = BitVec.ofNat 32 (kid1 v) ∧ kid1 v < h := by
  have hb := handle_bounds hwf hv
  rcases v with ((_|_|u|_|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|⟨t, w, b⟩|_|_|_)|(_|u|⟨u, w⟩|⟨u, w⟩|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hk | exact False.elim hc | skip
  ·
    obtain ⟨hu, -⟩ := kidE_sort hwf hv
    have hf : u64At us (h + 2) = pack u 0 := rd_fields2 har hv
    exact ⟨(u64At_pack hf (Nat.lt_trans hu hb.2) (by decide)).1, hu⟩
  ·
    obtain ⟨h1, h2, -, -, -, -⟩ := kidE_letE hwf hv
    have hf : u64At us (h + 2) = pack t w ∧ u64At us (h + 6) = pack b 0 := rd_fields2 har hv
    exact ⟨(u64At_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).1, h1⟩
  ·
    obtain ⟨hu, -⟩ := kidL_succ hwf hv
    have hf : u64At us (h + 2) = pack u 0 := rd_fields2 har hv
    exact ⟨(u64At_pack hf (Nat.lt_trans hu hb.2) (by decide)).1, hu⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidL_max hwf hv
    have hf : u64At us (h + 2) = pack u w := rd_fields2 har hv
    exact ⟨(u64At_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).1, h1⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidL_imax hwf hv
    have hf : u64At us (h + 2) = pack u w := rd_fields2 har hv
    exact ⟨(u64At_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).1, h1⟩

/-- **The second child** (`movl 12(%r15,%rbp,4),%edi` at `lp_go__second`): unit `h + 3`, the high half of
word 1. -/
theorem kid2_read {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) (hc : Compound v) (hk : K2 v) :
    us.getD (h + 3) 0#32 = BitVec.ofNat 32 (kid2 v) ∧ kid2 v < h := by
  have hb := handle_bounds hwf hv
  rcases v with ((_|⟨i, ty⟩|_|⟨n, us'⟩|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|⟨t, w, b⟩|_|_|⟨sn, i, e⟩)|(_|_|⟨u, w⟩|⟨u, w⟩|_)|_|
    (_|_|_)|_)
  all_goals first | exact False.elim hk | exact False.elim hc | skip
  ·
    obtain ⟨h2, -⟩ := kidE_fvar hwf hv
    have hf : u64At us (h + 2) = pack i ty := rd_fields2 har hv
    exact ⟨(u64At_pack hf (fvar_idx_lt hwf hv) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h2, -⟩ := kidE_const hwf hv
    have h1 := const_name_lt hwf hv
    have hf : u64At us (h + 2) = pack n us' := rd_fields2 har hv
    exact ⟨(u64At_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h1, h2, -, -, -, -⟩ := kidE_letE hwf hv
    have hf : u64At us (h + 2) = pack t w ∧ u64At us (h + 6) = pack b 0 := rd_fields2 har hv
    exact ⟨(u64At_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h2, -⟩ := kidE_proj hwf hv
    have h1 := proj_name_lt hwf hv
    have hf : u64At us (h + 2) = pack sn e ∧ u64At us (h + 6) = BitVec.ofNat 64 i := rd_fields2 har hv
    exact ⟨(u64At_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidL_max hwf hv
    have hf : u64At us (h + 2) = pack u w := rd_fields2 har hv
    exact ⟨(u64At_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩
  ·
    obtain ⟨h1, h2, -, -⟩ := kidL_imax hwf hv
    have hf : u64At us (h + 2) = pack u w := rd_fields2 har hv
    exact ⟨(u64At_pack hf (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩

/-- **A `let`'s body** (`movl 24(%r15,%rbp,4),%edi`): unit `h + 6`, the low half of word 3. -/
theorem kid3_read {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) (hk : isLet v = true) :
    us.getD (h + 6) 0#32 = BitVec.ofNat 32 (kid3 v) ∧ kid3 v < h := by
  have hb := handle_bounds hwf hv
  rcases v with ((_|_|_|_|_|_|_|⟨t, w, b⟩|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact Bool.noConfusion hk | skip
  obtain ⟨-, -, h3, -, -, -⟩ := kidE_letE hwf hv
  have hf : u64At us (h + 2) = pack t w ∧ u64At us (h + 6) = pack b 0 := rd_fields2 har hv
  exact ⟨(u64At_pack hf.2 (Nat.lt_trans h3 hb.2) (by decide)).1, h3⟩

theorem kid1_read3 {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hc : Compound3 v) :
    us.getD (h + 1) 0#32 = BitVec.ofNat 32 (kid1 v) ∧ kid1 v < h := by
  rcases v with ((_|_|_|_|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hc | skip
  · exact ⟨(rd_fields2 har hv).1, (kidE_app hwf hv).1⟩
  · exact ⟨(rd_fields2 har hv).1, (kidE_lam hwf hv).1⟩
  · exact ⟨(rd_fields2 har hv).1, (kidE_forallE hwf hv).1⟩

theorem kid2_read3 {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hc : Compound3 v) :
    us.getD (h + 2) 0#32 = BitVec.ofNat 32 (kid2 v) ∧ kid2 v < h := by
  rcases v with ((_|_|_|_|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hc | skip
  · exact ⟨(rd_fields2 har hv).2, (kidE_app hwf hv).2.1⟩
  · exact ⟨(rd_fields2 har hv).2, (kidE_lam hwf hv).2.1⟩
  · exact ⟨(rd_fields2 har hv).2, (kidE_forallE hwf hv).2.1⟩

theorem k1_of_c3 {v : Node} (hc : Compound3 v) : K1 v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> first | exact False.elim hc | exact True.intro

theorem k2_of_c3 {v : Node} (hc : Compound3 v) : K2 v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> first | exact False.elim hc | exact True.intro

/-- A 12-byte node's answer: both children. -/
theorem step_c3 {st : Store} {P : List Handle} {ans : Handle → Option Bool} (hspec : LpSpec st P ans) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hlp : st.hasLP h = true) (hc : Compound3 v) :
    ans h = andA (ans (kid1 v)) (ans (kid2 v)) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hc | skip
  all_goals (rw [hspec h _ hv True.intro, hlp]; rfl)

theorem ls_len {st : Store} {us' : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us') {h : Handle}
    {us : List Handle} (hv : st.node? h = some (.ls us)) :
    u64At us' (h + 2) = BitVec.ofNat 64 us.length ∧ us.length < 2 ^ 32 := by
  have hf : u64At us' (h + 2) = BitVec.ofNat 64 us.length ∧
      ∀ i (hi : i < us.length), (us'.getD (h + 4 + i) 0).toNat = us[i] := rd_fields2 har hv
  exact ⟨hf.1, ls_len_lt hwf hv⟩

theorem ls_kid {st : Store} {us' : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us') {h : Handle}
    {us : List Handle} (hv : st.node? h = some (.ls us)) {i : Nat} (hi : i < us.length) :
    us'.getD (h + 4 + i) 0#32 = BitVec.ofNat 32 us[i] ∧ us[i] < h ∧ ∃ w, st.node? us[i] = some w ∧ LpKind w := by
  obtain ⟨hlt, -⟩ := ls_kids hwf hv i hi
  obtain ⟨l, hl⟩ := ls_kids_l hwf hv i hi
  refine ⟨?_, hlt, .l l, hl, True.intro⟩
  have hf : u64At us' (h + 2) = BitVec.ofNat 64 us.length ∧
      ∀ i (hi : i < us.length), (us'.getD (h + 4 + i) 0).toNat = us[i] := rd_fields2 har hv
  apply BitVec.eq_of_toNat_eq
  rw [show (0#32 : BitVec 32) = 0 from rfl, hf.2 i hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := (us'.getD (h + 4 + i) 0).isLt
  rw [hf.2 i hi] at this
  exact this

/-! ## The area after a callee -/

theorem AOK.trans {ans : Handle → Option Bool} {x : LArgs} {aws aws' : List (BitVec 64)} (hok : AOK ans x aws)
    (hl : aws'.length = aWords) (hm : MemoOK (LpP ans) lpKind x.gen aws') (hs : StampsLe x.gen aws')
    (hlive : ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.gen aws x.gen aws') : AOK ans x aws' := by
  exact ⟨hl, hm, hs, fun k hk hne => (hok.2.2.2 k hk hne).trans (hlive k hk hne)⟩

end ConLecheX86.F2.Prove.F9.Lp
