import ConLecheX86.F2.Again.UnresolveC
import ConLecheX86.F2.Again.Unresolve.Byte
import ConLecheX86.F2.Flush.Rehash.Write2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.FrPost.FrontMarked ConLecheX86.F2.Flush.Rehash

namespace ConLecheX86.F2.Again.Unresolve

/-- What the caller promises, without the machine. -/
structure Args (x : UrArgs) : Prop where
  wf : x.st.WF2
  arena : ArenaOK2 x.st x.us0
  pay : PayloadOK2 x.st x.us0
  tiled : TiledTo2 x.st x.us0 x.P
  top : x.P = x.st.top
  fits : x.st.top ≤ x.us0.length
  small : x.us0.length ≤ 2 ^ 32
  marks : FrontMarks x.st
  zero : HalvesZero x.st x.us0
  same : SameBut x.st x.P x.us0 x.us

/-- The table of the bound variables holds the ones below `a`, each at its number. -/
structure TabTo (st : Store) (a : Nat) (bv : List (BitVec 32)) : Prop where
  len : bv.length = 65536
  sound : ∀ i, i < 65536 → (bv.getD i 0).toNat ≠ 0 → st.node? (bv.getD i 0).toNat = some (.e (.bvar i))
  complete : ∀ (h : Handle) (i : Nat), h < a → st.node? h = some (.e (.bvar i)) → (bv.getD i 0).toNat = h

/-- **The invariant at the unit `a`.** -/
structure Inv (x : UrArgs) (a : Nat) (us bv : List (BitVec 32)) : Prop where
  len : us.length = x.us0.length
  lo : ∀ j, j < a → us.getD j 0 = x.us0.getD j 0
  hi : ∀ j, a ≤ j → us.getD j 0 = x.us.getD j 0
  tiles : Tiles2 x.st x.us0 a x.P
  below : ∀ (q : Handle) (e : Entry), x.st.nodes[q]? = some e → (q : Nat) < a → (q : Nat) + e.node.units ≤ a
  tab : TabTo x.st a bv

/-- **The state before the header's byte is written**: an expression's node stands at `a`, its other units and the table are done. -/
structure Mid (x : UrArgs) (a u : Nat) (us bv : List (BitVec 32)) : Prop where
  len : us.length = x.us0.length
  lo : ∀ j, j < a → us.getD j 0 = x.us0.getD j 0
  hdr : us.getD a 0 &&& 0xFFFF00FF#32 = x.us0.getD a 0 &&& 0xFFFF00FF#32
  inn : ∀ j, a < j → j < a + u → us.getD j 0 = x.us0.getD j 0
  hi : ∀ j, a + u ≤ j → us.getD j 0 = x.us.getD j 0
  tiles : Tiles2 x.st x.us0 (a + u) x.P
  below : ∀ (q : Handle) (e : Entry), x.st.nodes[q]? = some e → (q : Nat) < a + u → (q : Nat) + e.node.units ≤ a + u
  tab : TabTo x.st (a + u) bv
  pos : 1 ≤ u

/-! ## What the fold may write lies inside a node, behind its header -/

theorem mayIn {v : Node} {h j : Nat} (hm : FoldMay v h j) : h + 4 ≤ j ∧ j < h + v.units := by
  cases v with
  | e n =>
    rcases hm with ⟨hs, hj⟩ | ⟨⟨c, us, rfl⟩, hj⟩
    · have := units_ge_six_e hs; omega
    · have := units_const c us; omega
  | l l => have := units_l l; have hj : j = h + 4 := hm; omega
  | n n => have := units_name n; have hj : j = h + 4 := hm; omega
  | ls us => exact hm.elim
  | s y => exact hm.elim
  | bs y => exact hm.elim

/-! ## The invariant at the start -/

theorem Inv.start {x : UrArgs} (hx : Args x) (h2 : ∀ j, j < 2 → x.us.getD j 0 = x.us0.getD j 0) : Inv x 2 x.us (List.replicate 65536 0#32) where
  len := hx.same.len
  lo := h2
  hi := fun _ _ => rfl
  tiles := hx.tiled
  below := fun q e he hq => by have := (hx.wf.span q e he).1; ((try simp only [Handle] at *); omega)
  tab :=
    { len := List.length_replicate ..
      sound := fun i hi hne => by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hne; simp [hi] at hne
      complete := fun h i hlt hn => by
        obtain ⟨e, he, -⟩ := node?_eq_some hn
        have := (hx.wf.span h e he).1
        ((try simp only [Handle] at *); omega) }

/-- Units 0 and 1 belong to no node, so the fold has not written them. -/
theorem same01 {x : UrArgs} (hx : Args x) (j : Nat) (hj : j < 2) : x.us.getD j 0 = x.us0.getD j 0 := by
  have ht : 2 ≤ x.P := Tiles2.le hx.tiled
  refine hx.same.rest j (by omega) (fun n hn => ?_) (fun h v hv hm => ?_)
  · obtain ⟨e, he, -⟩ := node?_eq_some hn
    have := (hx.wf.span j e he).1
    ((try simp only [Handle] at *); omega)
  · obtain ⟨e, he, -⟩ := node?_eq_some hv
    have := (hx.wf.span h e he).1
    have := (mayIn hm).1
    ((try simp only [Handle] at *); omega)

section Step
variable {x : UrArgs} (hx : Args x) {a : Nat} {us bv : List (BitVec 32)} (hi : Inv x a us bv)
include hx hi

theorem Inv.le : a ≤ x.P := Tiles2.le hi.tiles

/-! ## What is read at a node -/

/-- The node at `a` lies inside the reading. -/
theorem Inv.span {v : Node} (hlt : a < x.P) (hv : x.st.node? a = some v) : a + v.units ≤ x.P ∧ Tiles2 x.st x.us0 (a + v.units) x.P := by
  obtain ⟨e, he, rfl⟩ := node?_eq_some hv
  have := Tiles2.at_node hi.tiles hlt he
  exact ⟨Tiles2.le this, this⟩

/-- A unit of the node at `a` that is not its header and that the fold may not write is as it was behind the reading. -/
theorem Inv.own {v : Node} (hlt : a < x.P) (hv : x.st.node? a = some v) {j : Nat} (h1 : a ≤ j) (h2 : j < a + v.units) (hE : j = a → ∀ n, v ≠ .e n) (hm : ¬ FoldMay v a j) :
    us.getD j 0 = x.us0.getD j 0 := by
  obtain ⟨hsp, -⟩ := hi.span hx hlt hv
  obtain ⟨e, he, hev⟩ := node?_eq_some hv
  rw [hi.hi j h1]
  refine hx.same.rest j (by omega) (fun n hn => ?_) (fun h w hw hmw => ?_)
  · obtain ⟨e', he', hev'⟩ := node?_eq_some hn
    by_cases hj : j = a
    · subst hj
      rw [hv] at hn
      exact hE rfl n (Option.some.inj hn)
    · have := hx.wf.apart a e j e' he he' (by ((try simp only [Handle] at *); omega))
      rw [hev] at this
      ((try simp only [Handle] at *); omega)
  · obtain ⟨e', he', hev'⟩ := node?_eq_some hw
    obtain ⟨m1, m2⟩ := mayIn hmw
    rcases Nat.lt_trichotomy h a with o | o | o
    · have := hi.below h e' he' o
      rw [hev'] at this
      ((try simp only [Handle] at *); omega)
    · have : (h : Nat) = a := o
      rw [this, hv] at hw
      cases hw
      rw [this] at hmw
      exact hm hmw
    · have := hx.wf.apart a e h e' he he' o
      rw [hev] at this
      ((try simp only [Handle] at *); omega)

/-- The header at `a` keeps the bytes that the fold may not write. -/
theorem Inv.mask {v : Node} (hlt : a < x.P) (hv : x.st.node? a = some v) : us.getD a 0 &&& 0xFFFF00FF#32 = x.us0.getD a 0 &&& 0xFFFF00FF#32 := by
  cases v with
  | e n => rw [hi.hi a (Nat.le_refl a)]; exact hx.same.hdr a n hv hlt
  | _ =>
    rw [hi.own hx hlt hv (Nat.le_refl a) (by have := Node.units_pos; first | exact Nat.lt_add_of_pos_right (this _)) (fun _ n h => by cases h)
      (fun h => by have := (mayIn h).1; omega)]

/-- The tag byte at a node. -/
theorem Inv.tag {v : Node} (hlt : a < x.P) (hv : x.st.node? a = some v) : (us.getD a 0).toNat % 256 = tagOf v := by
  obtain ⟨e, he, rfl⟩ := node?_eq_some hv
  rw [tag_of_mask (hi.mask hx hlt hv)]
  have := (hx.arena.node a e he).1.tag
  rw [fld_unit] at this
  simpa using this

/-- The tag byte at a pad. -/
theorem Inv.tag_pad (hlt : a < x.P) (hn : x.st.nodes[a]? = none) : us.getD a 0 = x.us0.getD a 0 ∧ (us.getD a 0).toNat % 256 = 0 := by
  obtain ⟨-, h0, -⟩ := Tiles2.at_pad hi.tiles hlt hn
  have h1 : us.getD a 0 = x.us0.getD a 0 := by
    rw [hi.hi a (Nat.le_refl a)]
    refine hx.same.rest a hlt (fun n hv => ?_) (fun h w hw hmw => ?_)
    · obtain ⟨e, he, -⟩ := node?_eq_some hv; rw [hn] at he; cases he
    · obtain ⟨e', he', hev'⟩ := node?_eq_some hw
      obtain ⟨m1, m2⟩ := mayIn hmw
      have := hi.below h e' he' (by ((try simp only [Handle] at *); omega))
      rw [hev'] at this
      ((try simp only [Handle] at *); omega)
  exact ⟨h1, by rw [h1]; exact h0⟩

/-- The fields of the node at `a`, read on the units behind the reading. -/
theorem Inv.fields {v : Node} (hv : x.st.node? a = some v) : FieldsOK2 x.us0 a v := by
  obtain ⟨e, he, rfl⟩ := node?_eq_some hv
  exact (hx.arena.node a e he).2

/-- A child of the node at `a` lies below it, so its header is the one behind the reading. -/
theorem Inv.kid {v : Node} (hv : x.st.node? a = some v) {c : Nat} (hc : c ∈ v.kids) : c < a ∧ us.getD c 0 = x.us0.getD c 0 := by
  have : c < a := (hx.wf.toWF).kids_lt hv c hc
  exact ⟨this, hi.lo c this⟩

/-! ## The steps -/

/-- The table is as far as `b` when no bound variable stands between. -/
theorem Inv.tab_to {v : Node} (hlt : a < x.P) (hv : x.st.node? a = some v) (hb : ∀ i, v ≠ .e (.bvar i)) : TabTo x.st (a + v.units) bv := by
  obtain ⟨e, he, hev⟩ := node?_eq_some hv
  refine ⟨hi.tab.len, hi.tab.sound, fun h i hh hn => ?_⟩
  obtain ⟨e', he', -⟩ := node?_eq_some hn
  rcases Nat.lt_trichotomy h a with o | o | o
  · exact hi.tab.complete h i o hn
  · have : (h : Nat) = a := o
    rw [this, hv] at hn
    exact absurd (Option.some.inj hn) (hb i)
  · have := hx.wf.apart a e h e' he he' o
    rw [hev] at this
    ((try simp only [Handle] at *); omega)

/-- The table with the bound variable at `a` entered. -/
theorem Inv.tab_bvar {i : Nat} (hlt : a < x.P) (hv : x.st.node? a = some (.e (.bvar i))) (hi16 : i < 65536) : TabTo x.st (a + 6) (bv.set i (BitVec.ofNat 32 a)) := by
  obtain ⟨e, he, hev⟩ := node?_eq_some hv
  have ha : a < 2 ^ 32 := by have := hx.top; have := hx.fits; have := hx.small; omega
  have hlen := hi.tab.len
  have hself : ((bv.set i (BitVec.ofNat 32 a)).getD i 0).toNat = a := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt ha
  have hne : ∀ j, j ≠ i → (bv.set i (BitVec.ofNat 32 a)).getD j 0 = bv.getD j 0 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj), ← List.getD_eq_getElem?_getD]
  refine ⟨by rw [List.length_set]; exact hlen, fun j hj hs => ?_, fun h j hh hn => ?_⟩
  · by_cases e : j = i
    · rw [e, hself]; exact hv
    · rw [hne j e] at hs ⊢; exact hi.tab.sound j hj hs
  · obtain ⟨e', he', -⟩ := node?_eq_some hn
    by_cases o : (h : Nat) = a
    · rw [o, hv] at hn
      cases hn
      rw [hself, o]
    · have hj : j ≠ i := fun hji => by
        rw [hji] at hn
        exact o (Option.some.inj (((hx.wf.index _ _).mpr hn).symm.trans ((hx.wf.index _ _).mpr hv)))
      rw [hne j hj]
      rcases Nat.lt_trichotomy h a with o' | o' | o'
      · exact hi.tab.complete h j o' hn
      · exact absurd o' o
      · have := hx.wf.apart a e h e' he he' o'
        rw [hev] at this
        have h6 : (Node.e (.bvar i)).units = 6 := rfl
        rw [h6] at this
        ((try simp only [Handle] at *); omega)

theorem Inv.below_to {v : Node} (hv : x.st.node? a = some v) : ∀ (q : Handle) (e : Entry), x.st.nodes[q]? = some e → (q : Nat) < a + v.units → (q : Nat) + e.node.units ≤ a + v.units := by
  obtain ⟨e, he, hev⟩ := node?_eq_some hv
  intro q e' he' hq
  rcases Nat.lt_trichotomy q a with o | o | o
  · have := hi.below q e' he' o; ((try simp only [Handle] at *); omega)
  · have o' : (q : Nat) = a := o
    rw [o', he] at he'
    cases he'
    rw [o', hev]; exact Nat.le_refl _
  · have := hx.wf.apart a e q e' he he' o
    rw [hev] at this
    ((try simp only [Handle] at *); omega)

/-- **An expression's node: the halves are zero, the table is entered**; the header still waits. -/
theorem Inv.mid {n : NodeE} (hlt : a < x.P) (hv : x.st.node? a = some (.e n)) {us' bv' : List (BitVec 32)} (hlen : us'.length = us.length)
    (hkeep : ∀ j, ¬ FoldMay (.e n) a j → us'.getD j 0 = us.getD j 0) (hz : ∀ j, FoldMay (.e n) a j → us'.getD j 0 = 0)
    (htab : TabTo x.st (a + (Node.e n).units) bv') : Mid x a (Node.e n).units us' bv' where
  len := hlen.trans hi.len
  lo := fun j hj => (hkeep j fun h => by have := (mayIn h).1; omega).trans (hi.lo j hj)
  hdr := by rw [hkeep a fun h => by have := (mayIn h).1; omega]; exact hi.mask hx hlt hv
  inn := fun j h1 h2 => by
    by_cases hm : FoldMay (.e n) a j
    · rw [hz j hm, hx.zero a _ hv j hm]
    · rw [hkeep j hm]; exact hi.own hx hlt hv (by omega) h2 (fun h => by omega) hm
  hi := fun j hj => (hkeep j fun h => by have := (mayIn h).2; omega).trans (hi.hi j (by omega))
  tiles := (hi.span hx hlt hv).2
  below := hi.below_to hx hv
  tab := htab
  pos := Node.units_pos _

/-- **A node that is no expression**: what the fold may write is zero again, the rest was never written. -/
theorem Inv.other {v : Node} (hlt : a < x.P) (hv : x.st.node? a = some v) (hE : ∀ n, v ≠ .e n) {us' : List (BitVec 32)} (hlen : us'.length = us.length)
    (hkeep : ∀ j, ¬ FoldMay v a j → us'.getD j 0 = us.getD j 0) (hz : ∀ j, FoldMay v a j → us'.getD j 0 = 0) : Inv x (a + v.units) us' bv where
  len := hlen.trans hi.len
  lo := fun j hj => by
    by_cases hm : FoldMay v a j
    · rw [hz j hm, hx.zero a _ hv j hm]
    · rw [hkeep j hm]
      by_cases o : j < a
      · exact hi.lo j o
      · exact hi.own hx hlt hv (by omega) hj (fun _ => hE) hm
  hi := fun j hj => (hkeep j fun h => by have := (mayIn h).2; omega).trans (hi.hi j (by omega))
  tiles := (hi.span hx hlt hv).2
  below := hi.below_to hx hv
  tab := hi.tab_to hx hlt hv fun i => hE _

/-- **A pad**: one unit on. -/
theorem Inv.pad (hlt : a < x.P) (hn : x.st.nodes[a]? = none) : Inv x (a + 1) us bv where
  len := hi.len
  lo := fun j hj => by
    by_cases o : j = a
    · rw [o]; exact (hi.tag_pad hx hlt hn).1
    · exact hi.lo j (by omega)
  hi := fun j hj => hi.hi j (by omega)
  tiles := (Tiles2.at_pad hi.tiles hlt hn).2.2
  below := fun q e he hq => by
    by_cases o : (q : Nat) = a
    · rw [o, hn] at he; cases he
    · have := hi.below q e he (by ((try simp only [Handle] at *); omega)); ((try simp only [Handle] at *); omega)
  tab := ⟨hi.tab.len, hi.tab.sound, fun h i hh hv => by
    by_cases o : (h : Nat) = a
    · obtain ⟨e, he, -⟩ := node?_eq_some hv; rw [o, hn] at he; cases he
    · exact hi.tab.complete h i (by ((try simp only [Handle] at *); omega)) hv⟩

end Step

/-- **The header's byte is written**: when it is the byte of behind the reading, the node is done. -/
theorem Mid.put {x : UrArgs} {a u : Nat} {us bv : List (BitVec 32)} (hm : Mid x a u us bv) (ha : a < us.length) (v : BitVec 8) (hv : v.toNat = b1 (x.us0.getD a 0)) :
    Inv x (a + u) (us.set a (putU (us.getD a 0#32) 1 .W8 v)) bv where
  len := by rw [List.length_set]; exact hm.len
  lo := fun j hj => by
    by_cases o : j = a
    · subst o
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self ha, Option.getD_some]
      exact byte_ext hm.hdr v hv
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm o), ← List.getD_eq_getElem?_getD]
      by_cases o' : j < a
      · exact hm.lo j o'
      · exact hm.inn j (by omega) hj
  hi := fun j hj => by
    have := hm.pos
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact hm.hi j hj
  tiles := hm.tiles
  below := hm.below
  tab := hm.tab

/-- **At the end the invariant is the contract's post.** -/
theorem Inv.done {x : UrArgs} (hx : Args x) {us bv : List (BitVec 32)} (hi : Inv x x.P us bv) :
    us.length = x.us0.length ∧ (∀ j, j < x.P → us.getD j 0 = x.us0.getD j 0) ∧ (∀ j, x.P ≤ j → us.getD j 0 = x.us.getD j 0) ∧ BvarOK x.st ⟨x.tb, bv⟩ :=
  ⟨hi.len, hi.lo, hi.hi, hi.tab.len, hi.tab.sound, fun h i hn => hi.tab.complete h i (by
    obtain ⟨e, he, -⟩ := node?_eq_some hn
    have h1 := hx.wf.span h e he
    have h2 := Node.units_pos e.node
    have h3 := hx.top
    ((try simp only [Handle] at *); omega)) hn⟩

end ConLecheX86.F2.Again.Unresolve
