import ConLecheX86.Prove.F9.UcShape
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (andA kidE_fvar kidE_app kidE_lam kidE_forallE kidE_letE kidE_proj)

namespace ConLecheX86.F2.Prove.F9.Uc
open_if_ns ConLecheX86.Prove.F9.Uc

def Compound2 : Node → Prop
  | .e (.fvar ..) | .e (.letE ..) | .e (.proj ..) => True
  | _ => False

def Compound3 : Node → Prop
  | .e (.app ..) | .e (.lam ..) | .e (.forallE ..) => True
  | _ => False

theorem Compound2.compound {v : Node} (h : Compound2 v) : ConLecheX86.Prove.F9.Uc.Compound v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    first | exact True.intro | exact False.elim h

theorem Compound3.compound {v : Node} (h : Compound3 v) : ConLecheX86.Prove.F9.Uc.Compound v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    first | exact True.intro | exact False.elim h

theorem compound2_of_tag {v : Node} {k : Nat} (h : tagOf v = k) (hk : k = 2 ∨ k = 8 ∨ k = 11) : Compound2 v := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf, Compound2] at hk ⊢

theorem compound3_of_tag {v : Node} {k : Nat} (h : tagOf v = k) (hk : k = 5 ∨ k = 6 ∨ k = 7) : Compound3 v := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf, Compound3] at hk ⊢

theorem isLet_of_tag {v : Node} (hc : Compound2 v) (h2 : tagOf v ≠ 2) (h11 : tagOf v ≠ 11) : isLet v = true := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    first | rfl | exact False.elim hc | exact (h2 rfl).elim | exact (h11 rfl).elim

theorem k1_of_let {v : Node} (h : isLet v = true) : ConLecheX86.Prove.F9.Uc.K1 v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    first | exact True.intro | exact Bool.noConfusion h

theorem compound2_units {v : Node} (hc : Compound2 v) : v.units = 2 * v.words := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> first | exact False.elim hc | rfl

/-- The words of a node of `uc_go__compound`: at least three, four for a `let`. -/
theorem compound2_words {v : Node} (hc : Compound2 v) : 3 ≤ v.words := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    first | exact False.elim hc | exact Nat.le_refl _ | exact Nat.le_succ _ | decide

theorem let_words {v : Node} (hk : isLet v = true) : 4 ≤ v.words := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    first | exact Bool.noConfusion hk | exact Nat.le_refl _ | decide

/-- A 12-byte node's answer is the `andA` of its two children (`uc_go__m3`). -/
theorem step_c3 {st : Store} {md : Nat} {ans : Handle → Option Bool} (hspec : UcSpec st md ans) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hc : Compound3 v) : ans h = andA (ans (kid1 v)) (ans (kid2 v)) := by
  rw [hspec h v hv]
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> first | exact False.elim hc | rfl

/-! ## 2. The reads, in units -/

theorem rd_fields2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : FieldsOK2 us h v := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  exact (har.node h ent hent).2

/-- The tag byte of a live node's header unit (the low byte of unit `h`). -/
theorem rd_tag2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 (tagOf v) := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have ht := har.tag_byte hent
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hlt := ConLecheX86.Prove.F10.B3.rd_tagOf_lt ent.node
  exact ht.trans (Nat.mod_eq_of_lt (by omega)).symm

theorem tag_of {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) {k : Nat} (hk : k < 256)
    (ht : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 k) : tagOf v = k :=
  ConLecheX86.Prove.F9.Lp.tag_eq ((rd_tag2 har hv).symm.trans ht) hk

/-- A live node lies in the arena units, from unit 2; the arena has at most `2 ^ 32` units (from `WF2` and
`ArenaOK2` alone). -/
theorem rd_live2 {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle}
    {v : Node} (hv : st.node? h = some v) :
    2 ≤ h ∧ h + v.units ≤ us.length ∧ 3 ≤ v.units ∧ us.length ≤ 2 ^ 32 := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have h1 := hwf.span h ent hent
  have h2 := hwf.top_le
  have h3 := hwf.cap_le
  have h4 := har.len
  have h5 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; omega
  simp only [Handle] at *
  omega

/-- **A `let`'s type** (`uc_go__miss`, `movl 8(%r15,%rbp,4),%edi`): unit `h + 2`. -/
theorem kid1_rd {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) (hk : isLet v = true) :
    us.getD (h + 2) 0#32 = BitVec.ofNat 32 (kid1 v) ∧ kid1 v < h := by
  have hb := handle_bounds hwf hv
  rcases v with ((_|_|_|_|_|_|_|⟨t, w, b⟩|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact Bool.noConfusion hk | skip
  obtain ⟨h1, h2, -, -, -, -⟩ := kidE_letE hwf hv
  have hf : u64At us (h + 2) = pack t w ∧ u64At us (h + 6) = pack b 0 := rd_fields2 har hv
  exact ⟨(u64At_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).1, h1⟩

/-- **The second child** (`uc_go__second`, `movl 12(%r15,%rbp,4),%edi`): unit `h + 3` (`fvar`, `letE`, `proj`). -/
theorem kid2_rd {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) (hc : Compound2 v) :
    us.getD (h + 3) 0#32 = BitVec.ofNat 32 (kid2 v) ∧ kid2 v < h := by
  have hb := handle_bounds hwf hv
  rcases v with ((_|⟨i, ty⟩|_|_|_|_|_|⟨t, w, b⟩|_|_|⟨sn, i, e⟩)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hc | skip
  · obtain ⟨h2, -⟩ := kidE_fvar hwf hv
    have hf : u64At us (h + 2) = pack i ty := rd_fields2 har hv
    have hi : i < 2 ^ 32 := by
      obtain ⟨ent, hent, he⟩ := node?_eq_some hv
      have hfit := hwf.fits h ent hent
      rw [he] at hfit
      exact of_decide_eq_true hfit
    exact ⟨(u64At_pack hf hi (Nat.lt_trans h2 hb.2)).2, h2⟩
  · obtain ⟨h1, h2, -, -, -, -⟩ := kidE_letE hwf hv
    have hf : u64At us (h + 2) = pack t w ∧ u64At us (h + 6) = pack b 0 := rd_fields2 har hv
    exact ⟨(u64At_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩
  · obtain ⟨h2, -⟩ := kidE_proj hwf hv
    have h1 := proj_name_lt hwf hv
    have hf : u64At us (h + 2) = pack sn e ∧ u64At us (h + 6) = BitVec.ofNat 64 i := rd_fields2 har hv
    exact ⟨(u64At_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2⟩

/-- **A `let`'s body** (`movl 24(%r15,%rbp,4),%edi`): unit `h + 6`. -/
theorem kid3_rd {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) (hk : isLet v = true) :
    us.getD (h + 6) 0#32 = BitVec.ofNat 32 (kid3 v) ∧ kid3 v < h := by
  have hb := handle_bounds hwf hv
  rcases v with ((_|_|_|_|_|_|_|⟨t, w, b⟩|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact Bool.noConfusion hk | skip
  obtain ⟨-, -, h3, -, -, -⟩ := kidE_letE hwf hv
  have hf : u64At us (h + 2) = pack t w ∧ u64At us (h + 6) = pack b 0 := rd_fields2 har hv
  exact ⟨(u64At_pack hf.2 (Nat.lt_trans h3 hb.2) (by decide)).1, h3⟩

/-- **A `proj`'s structure name** (`uc_go__proj`, `cmpl %r13d, 8(%r15,%rbp,4)`): unit `h + 2`. -/
theorem projName_rd {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h sn e : Handle}
    {i : Nat} (hv : st.node? h = some (.e (.proj sn i e))) :
    us.getD (h + 2) 0#32 = BitVec.ofNat 32 sn ∧ sn < h := by
  have hb := handle_bounds hwf hv
  have hsn := proj_name_lt hwf hv
  obtain ⟨he, -⟩ := kidE_proj hwf hv
  have hf : u64At us (h + 2) = pack sn e ∧ u64At us (h + 6) = BitVec.ofNat 64 i := rd_fields2 har hv
  exact ⟨(u64At_pack hf.1 (Nat.lt_trans hsn hb.2) (Nat.lt_trans he hb.2)).1, hsn⟩

/-- **The first child of a 12-byte node** (`uc_go__m3`, `movl 4(%r15,%rbp,4),%edi`): unit `h + 1`. -/
theorem kid1_rd3 {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) (hc : Compound3 v) :
    us.getD (h + 1) 0#32 = BitVec.ofNat 32 (kid1 v) ∧ kid1 v < h := by
  rcases v with ((_|_|_|_|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hc | skip
  · exact ⟨(rd_fields2 har hv).1, (kidE_app hwf hv).1⟩
  · exact ⟨(rd_fields2 har hv).1, (kidE_lam hwf hv).1⟩
  · exact ⟨(rd_fields2 har hv).1, (kidE_forallE hwf hv).1⟩

/-- **The second child of a 12-byte node** (`uc_go__m3`, `movl 8(%r15,%rbp,4),%edi`): unit `h + 2`. -/
theorem kid2_rd3 {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) (hc : Compound3 v) :
    us.getD (h + 2) 0#32 = BitVec.ofNat 32 (kid2 v) ∧ kid2 v < h := by
  rcases v with ((_|_|_|_|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hc | skip
  · exact ⟨(rd_fields2 har hv).2, (kidE_app hwf hv).2.1⟩
  · exact ⟨(rd_fields2 har hv).2, (kidE_lam hwf hv).2.1⟩
  · exact ⟨(rd_fields2 har hv).2, (kidE_forallE hwf hv).2.1⟩

/-- The children of a 12-byte node are expression nodes. -/
theorem kids3_nodeE {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v)
    (hc : Compound3 v) :
    (∃ w, st.node? (kid1 v) = some (.e w)) ∧ ∃ w, st.node? (kid2 v) = some (.e w) :=
  ⟨kid1_nodeE hwf hv (by
    rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
      first | exact True.intro | exact False.elim hc),
   kid2_nodeE hwf hv hc.compound⟩

end ConLecheX86.F2.Prove.F9.Uc
