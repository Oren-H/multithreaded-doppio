import ConLecheX86.F2.Prove.F1.MaskNames
import ConLecheX86.Prove.F1.DeclView

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Hand.Lp (kidsU)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclAt RecAt LpsAt CVAt BlkKeep ownBit setRec lpsWords u32At)

namespace ConLecheX86.F2.Prove.F1.Masks

variable {st st' : Store} {n h : Handle} {v : Node}

/-! ## The nodes up to a term's node -/

/-- An expression, a level or a level list that decodes. -/
def LpDec (st : Store) (h : Handle) : Prop := (st.decodeE h).isSome ∨ (st.decodeL h).isSome ∨ (st.decodeLs h).isSome

theorem LpDec.node (hd : LpDec st h) : ∃ w, st.node? h = some w := by
  rcases hd with hd | hd | hd
  · obtain ⟨w, hw, -⟩ := node_e hd; exact ⟨w, hw⟩
  · obtain ⟨w, hw, -⟩ := node_l hd; exact ⟨w, hw⟩
  · obtain ⟨w, hw, -⟩ := node_ls hd; exact ⟨w, hw⟩

/-- **The children of a term that decodes lie below it and decode.** -/
theorem LpDec.kid (hd : LpDec st h) (hn : st.node? h = some v) : ∀ c ∈ kidsU v, c < h ∧ LpDec st c := by
  rcases hd with hd | hd | hd
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨w, hv⟩ := ConLecheX86.Link.dE_view he
    rw [node?_of_viewE hv] at hn; cases hn
    rw [Store.decodeE.eq_def, hv] at hd
    cases w
    case strLit x => intro c hc; cases hc
    all_goals
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, opt3_isSome, below_isSome, Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [kidsU, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, LpDec, hd, true_or, or_true, and_self]
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨w, hv⟩ := ConLecheX86.Link.dL_view he
    rw [node?_of_viewL hv] at hn; cases hn
    rw [Store.decodeL.eq_def, hv] at hd
    cases w <;>
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, below_isSome, Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [kidsU, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, LpDec, hd, true_or, or_true, and_self]
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨w, hv, -⟩ := ConLecheX86.Link.dLs_view he
    rw [node?_of_viewLs hv] at hn; cases hn
    unfold Store.decodeLs at hd
    rw [hv] at hd
    simp only [isSome_ite_none, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, decodeLList_isSome] at hd
    exact fun c hc => ⟨hd.1 c hc, .inr (.inl (hd.2 c hc))⟩

/-- **The nodes up to `h` stay: a term up to `h` gets no new name.** -/
theorem NameIn.keep (hs : ∀ x, x ≤ h → (st.node? x).isSome → st'.node? x = st.node? x) {c : Handle} (h' : NameIn st' n c) : c ≤ h → LpDec st c → NameIn st n c := by
  induction h' with
  | param hn =>
    intro hc hd
    obtain ⟨w, hw⟩ := hd.node
    rw [hs _ hc (by rw [hw]; rfl)] at hn
    exact .param hn
  | kid hn hk _ ih =>
    intro hc hd
    obtain ⟨w, hw⟩ := hd.node
    rw [hs _ hc (by rw [hw]; rfl)] at hn
    obtain ⟨hlt, hd'⟩ := hd.kid hn _ hk
    exact .kid hn hk (ih (Nat.le_trans (Nat.le_of_lt hlt) hc) hd')

/-- **`OwnNames` stays where the nodes up to the term's stay.** -/
theorem OwnNames.keep {P : List Handle} (h' : OwnNames st P h) (hd : (st.decodeE h).isSome) (hs : ∀ x, x ≤ h → (st.node? x).isSome → st'.node? x = st.node? x) : OwnNames st' P h :=
  fun n hn => h' n (hn.keep hs (Nat.le_refl _) (.inl hd))

/-! ## The claim of one record -/

/-- **What the names bit claims of a decoded record.** -/
def OwnRec (st : Store) : DeclH → Prop
  | .defnDecl cv v _ => OwnNames st cv.lps cv.type ∧ OwnNames st cv.lps v
  | .thmDecl cv v => OwnNames st cv.lps cv.type ∧ OwnNames st cv.lps v
  | .opaqueDecl cv v => OwnNames st cv.lps cv.type ∧ OwnNames st cv.lps v
  | _ => True

/-- The two terms of which it speaks. -/
def valRoots : DeclH → List Handle
  | .defnDecl cv v _ => [cv.type, v]
  | .thmDecl cv v => [cv.type, v]
  | .opaqueDecl cv v => [cv.type, v]
  | _ => []

/-- In a record that decodes they decode. -/
theorem valRoots_dec {r : DeclH} (hd : (st.decD r).isSome) : ∀ h ∈ valRoots r, (st.decodeE h).isSome := by
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hd
  have key : ∀ {α : Type} {cv : CValH} {x : Handle} {f : ConLeche.ConstantVal → ConLeche.Expr → α} {D : α},
      ((st.decCV cv).bind fun a => (st.decodeE x).bind fun b => some (f a b)) = some D → ∀ h ∈ [cv.type, x], (st.decodeE h).isSome := by
    intro α cv x f D hD h hh
    rw [Option.bind_eq_some_iff] at hD
    obtain ⟨a, ha, hD⟩ := hD
    rw [Option.bind_eq_some_iff] at hD
    obtain ⟨b, hb, -⟩ := hD
    have e : st.decCV cv = (st.decodeN cv.name).bind fun x => (st.decNs cv.lps).bind fun y => (st.decodeE cv.type).bind fun z => some ⟨x, y, z⟩ := rfl
    rw [e, Option.bind_eq_some_iff] at ha
    obtain ⟨_, -, ha⟩ := ha
    rw [Option.bind_eq_some_iff] at ha
    obtain ⟨_, -, ha⟩ := ha
    rw [Option.bind_eq_some_iff] at ha
    obtain ⟨t, ht, -⟩ := ha
    rcases List.mem_cons.mp hh with rfl | hh
    · rw [ht]; rfl
    · rw [List.mem_singleton.mp hh, hb]; rfl
  cases r with
  | defnDecl cv x hint => exact key (f := fun a b => ConLeche.Declaration.defnDecl a b hint) hD
  | thmDecl cv x => exact key (f := fun a b => ConLeche.Declaration.thmDecl a b) hD
  | opaqueDecl cv x => exact key (f := fun a b => ConLeche.Declaration.opaqueDecl a b) hD
  | _ => intro h hh; cases hh

theorem OwnRec.keep {r : DeclH} (h : OwnRec st r) (hd : ∀ h ∈ valRoots r, (st.decodeE h).isSome)
    (hs : ∀ h ∈ valRoots r, ∀ x, x ≤ h → (st.node? x).isSome → st'.node? x = st.node? x) : OwnRec st' r := by
  cases r with
  | defnDecl cv x hint => exact ⟨h.1.keep (hd _ (by simp [valRoots])) (hs _ (by simp [valRoots])), h.2.keep (hd _ (by simp [valRoots])) (hs _ (by simp [valRoots]))⟩
  | thmDecl cv x => exact ⟨h.1.keep (hd _ (by simp [valRoots])) (hs _ (by simp [valRoots])), h.2.keep (hd _ (by simp [valRoots])) (hs _ (by simp [valRoots]))⟩
  | opaqueDecl cv x => exact ⟨h.1.keep (hd _ (by simp [valRoots])) (hs _ (by simp [valRoots])), h.2.keep (hd _ (by simp [valRoots])) (hs _ (by simp [valRoots]))⟩
  | _ => trivial

/-- **The store has grown.** -/
theorem OwnRec.grows {r : DeclH} (h : OwnRec st r) (hd : (st.decD r).isSome) (hX : Ext st st') : OwnRec st' r :=
  h.keep (valRoots_dec hd) fun _ _ x _ hx => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hx
    rw [hw]; exact hX.node? hw

theorem OwnRec.below {r : DeclH} {p : Nat} (h : OwnRec st r) (hd : (st.decD r).isSome) (hb : ∀ h ∈ valRoots r, h < p) (hn : ∀ x, x < p → st'.node? x = st.node? x) : OwnRec st' r :=
  h.keep (valRoots_dec hd) fun y hy x hx _ => hn x (Nat.lt_of_le_of_lt hx (hb y hy))

/-- **A step that keeps every node** (the tier's). -/
theorem OwnRec.same {r : DeclH} (h : OwnRec st r) (hd : (st.decD r).isSome) (hn : ∀ x, st'.node? x = st.node? x) : OwnRec st' r :=
  h.keep (valRoots_dec hd) fun _ _ x _ _ => hn x

/-! ## The clause over DECL's words -/

def OwnAtW (st : Store) (ws : List (BitVec 64)) (top : Nat) (w0 w1 w2 : BitVec 64) : Prop :=
  ownBit w0 = 1 → w0.toNat % 256 ≠ 6 → ∃ l, LpsAt ws top (w1.toNat / 2 ^ 32) l ∧ ((st.decodeE (w2.toNat % 2 ^ 32)).isSome ∧ OwnNames st l (w2.toNat % 2 ^ 32)) ∧
    (st.decodeE (w2.toNat / 2 ^ 32)).isSome ∧ OwnNames st l (w2.toNat / 2 ^ 32)

/-- **The clause for every record of DECL.** -/
def OwnW (st : Store) (d : DeclImg) : Prop :=
  ∀ k, k < d.n → OwnAtW st d.bw d.top (d.dw.getD (4 * k) 0#64) (d.dw.getD (4 * k + 1) 0#64) (d.dw.getD (4 * k + 2) 0#64)

/-- A place of BLOCK holds one list. -/
theorem lpsAt_unique {ws : List (BitVec 64)} {top o : Nat} {l l' : List Handle} (h : LpsAt ws top o l) (h' : LpsAt ws top o l') : l = l' := by
  have e : l.length = l'.length := h.2.1.symm.trans h'.2.1
  exact List.ext_getElem e fun i h1 h2 => (h.2.2 i h1).symm.trans (h'.2.2 i h2)

/-- **The words and the decoded record.** -/
theorem OwnAtW.rec {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 w3 : BitVec 64} {r : DeclH} (h : OwnAtW st ws top w0 w1 w2) (hr : DeclAt ws top w0 w1 w2 w3 r) (hb : ownBit w0 = 1) :
    OwnRec st r := by
  have ht := hr.tag
  have key : ∀ {cv : CValH} {v : Handle}, w0.toNat % 256 ≠ 6 → CVAt ws top w1 (w2.toNat % 2 ^ 32) cv → w2.toNat / 2 ^ 32 = v → OwnNames st cv.lps cv.type ∧ OwnNames st cv.lps v := by
    rintro cv v h6 ⟨-, hl', ht⟩ hv
    obtain ⟨l, hl, ⟨-, h1⟩, -, h2⟩ := h hb h6
    rw [← ht, ← hv, lpsAt_unique hl' hl]
    exact ⟨h1, h2⟩
  cases r with
  | defnDecl cv v hint => exact key (by rw [ht]; exact (by decide : (2 : Nat) ≠ 6)) hr.2.1 hr.2.2.1
  | thmDecl cv v => exact key (by rw [ht]; exact (by decide : (3 : Nat) ≠ 6)) hr.2.1 hr.2.2.1
  | opaqueDecl cv v => exact key (by rw [ht]; exact (by decide : (4 : Nat) ≠ 6)) hr.2.1 hr.2.2.1
  | _ => trivial

/-- **Record `k`**: the bit in its word gives the claim. -/
theorem OwnW.rec {d : DeclImg} {k : Nat} {r : DeclH} (h : OwnW st d) (hk : k < d.n) (hr : RecAt d.dw d.bw d.top k r) (hb : ownBit (d.dw.getD (4 * k) 0#64) = 1) : OwnRec st r :=
  (h k hk).rec hr hb

theorem OwnAtW.grows {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 : BitVec 64} (h : OwnAtW st ws top w0 w1 w2) (hX : Ext st st') : OwnAtW st' ws top w0 w1 w2 := fun hb h6 => by
  obtain ⟨l, hl, ⟨d1, h1⟩, d2, h2⟩ := h hb h6
  have hs : ∀ y x, x ≤ y → (st.node? x).isSome → st'.node? x = st.node? x := fun _ x _ hx => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hx
    rw [hw]; exact hX.node? hw
  exact ⟨l, hl, ⟨isSome_decodeE_ext hX d1, h1.keep d1 (hs _)⟩, isSome_decodeE_ext hX d2, h2.keep d2 (hs _)⟩

/-- **The store has grown.** -/
theorem OwnW.grows {d : DeclImg} (h : OwnW st d) (hX : Ext st st') : OwnW st' d := fun k hk => (h k hk).grows hX

theorem OwnAtW.blk {ws ws' : List (BitVec 64)} {top top' : Nat} {w0 w1 w2 : BitVec 64} (h : OwnAtW st ws top w0 w1 w2) (hk : BlkKeep ws ws' top) (hle : top ≤ top') :
    OwnAtW st ws' top' w0 w1 w2 := fun hb h6 => by
  obtain ⟨l, hl, h'⟩ := h hb h6
  exact ⟨l, hl.keep hk hle, h'⟩

/-- A word without the bit: nothing to show. -/
theorem OwnAtW.none {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 : BitVec 64} (h : ownBit w0 = 0) : OwnAtW st ws top w0 w1 w2 := fun hb => by rw [h] at hb; cases hb

/-- An inductive block's record: nothing to show. -/
theorem OwnAtW.ind {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 : BitVec 64} (h : w0.toNat % 256 = 6) : OwnAtW st ws top w0 w1 w2 := fun _ h6 => absurd h h6

/-- No record yet. -/
theorem OwnW.empty {d : DeclImg} (h : d.n = 0) : OwnW st d := fun k hk => by rw [h] at hk; exact absurd hk (Nat.not_lt_zero k)

theorem OwnW.push {d : DeclImg} (h : OwnW st d) (hlen : 4 * d.n + 3 < d.dw.length) {ws' : List (BitVec 64)} {top' : Nat} (hk : BlkKeep d.bw ws' d.top) (hle : d.top ≤ top')
    {w0 w1 w2 w3 : BitVec 64} (hw : OwnAtW st ws' top' w0 w1 w2) : OwnW st { d with dw := setRec d.dw d.n w0 w1 w2 w3, n := d.n + 1, bw := ws', top := top' } := by
  intro k hk'
  rcases Nat.lt_or_ge k d.n with hlt | hge
  · show OwnAtW st ws' top' ((setRec d.dw d.n w0 w1 w2 w3).getD (4 * k) 0#64) ((setRec d.dw d.n w0 w1 w2 w3).getD (4 * k + 1) 0#64)
      ((setRec d.dw d.n w0 w1 w2 w3).getD (4 * k + 2) 0#64)
    rw [ConLecheX86.Prove.F1.Decl.setRec_getD_old _ _ _ _ (by omega), ConLecheX86.Prove.F1.Decl.setRec_getD_old _ _ _ _ (by omega), ConLecheX86.Prove.F1.Decl.setRec_getD_old _ _ _ _ (by omega)]
    exact (h k hlt).blk hk hle
  · obtain rfl : k = d.n := Nat.le_antisymm (Nat.lt_succ_iff.mp hk') hge
    obtain ⟨e0, e1, e2, -⟩ := ConLecheX86.Prove.F1.Decl.setRec_getD_new (dw := d.dw) (n := d.n) w0 w1 w2 w3 hlen
    show OwnAtW st ws' top' ((setRec d.dw d.n w0 w1 w2 w3).getD (4 * d.n) 0#64) ((setRec d.dw d.n w0 w1 w2 w3).getD (4 * d.n + 1) 0#64)
      ((setRec d.dw d.n w0 w1 w2 w3).getD (4 * d.n + 2) 0#64)
    rw [e0, e1, e2]; exact hw

end ConLecheX86.F2.Prove.F1.Masks
