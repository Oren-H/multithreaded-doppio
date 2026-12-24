-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M1.Store

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## The order -/

theorem _root_.ConLecheX86.Model.Store.Ext.refl (st : Store) : Ext st st :=
  ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩

theorem _root_.ConLecheX86.Model.Store.Ext.trans {a b c : Store} (h₁ : Ext a b) (h₂ : Ext b c) :
    Ext a c :=
  ⟨fun h e x => h₂.nodes h e (h₁.nodes h e x), Nat.le_trans h₁.top h₂.top, h₂.cap.trans h₁.cap, h₂.ctx.trans h₁.ctx⟩

theorem opt2_eq_some {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β} {c : γ} :
    opt2 f a b = some c ↔ ∃ x y, a = some x ∧ b = some y ∧ f x y = c := by
  cases a <;> cases b <;> simp [opt2]

theorem opt3_eq_some {α β γ δ : Type} {f : α → β → γ → δ} {a : Option α} {b : Option β}
    {c : Option γ} {d : δ} :
    opt3 f a b c = some d ↔ ∃ x y z, a = some x ∧ b = some y ∧ c = some z ∧ f x y z = d := by
  cases a <;> cases b <;> cases c <;> simp [opt3]

theorem below_eq_some {α : Type} {h c : Handle} {o : Option α} {x : α} :
    below h c o = some x ↔ c < h ∧ o = some x := by
  unfold below; by_cases hc : c < h <;> simp [hc]

/-! ## Byte strings -/

/-- Bytes read as a string exactly when they are that string's UTF-8 bytes. -/
theorem fromUTF8?_eq_some {b : ByteArray} {s : String} :
    String.fromUTF8? b = some s ↔ b = s.toUTF8 := by
  unfold String.fromUTF8?
  constructor
  · intro h
    split at h
    · cases h; rfl
    · cases h
  · rintro rfl
    rw [dite_eq_left (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)]; rfl

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s :=
  fromUTF8?_eq_some.2 rfl

/-- The STRING node of a string's bytes is the string's. -/
theorem bytesNode_toUTF8 (s : String) : bytesNode s.toUTF8 = .s s := by
  unfold bytesNode
  rw [dite_eq_left (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)]; rfl

/-- The two forms of a STRING node. -/
theorem bytesNode_cases (b : ByteArray) :
    (∃ s : String, b = s.toUTF8 ∧ bytesNode b = .s s) ∨ (¬ b.IsValidUTF8 ∧ bytesNode b = .bs b) := by
  unfold bytesNode
  split
  · exact .inl ⟨_, rfl, rfl⟩
  · exact .inr ⟨‹_›, rfl⟩

theorem bytesNode_words (b : ByteArray) : (bytesNode b).words = 2 + (b.size + 7) / 8 := by
  rcases bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

theorem bytesNode_fits (b : ByteArray) : (bytesNode b).fits = decide (b.size < 2 ^ 32) := by
  rcases bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨hv, h⟩ <;> rw [h]
  · rfl
  · simp only [Node.fits, ByteArray.validateUTF8_eq_false_iff.2 hv, Bool.not_false, Bool.and_true]

theorem bytesNode_inj {b b' : ByteArray} (h : bytesNode b = bytesNode b') : b = b' := by
  rcases bytesNode_cases b with ⟨s, rfl, e⟩ | ⟨-, e⟩ <;>
    rcases bytesNode_cases b' with ⟨s', rfl, e'⟩ | ⟨-, e'⟩ <;>
    rw [e, e'] at h <;> cases h <;> rfl

theorem litKid_of_lt {w : Nat} (h : w < byteMark) : litKid w = w := ite_eq_left h
theorem litKid_of_le {w : Nat} (h : byteMark ≤ w) : litKid w = w - byteMark :=
  ite_eq_right (Nat.not_lt.2 h)
theorem litKid_add (s : Nat) : litKid (s + byteMark) = s := by
  rw [litKid_of_le (Nat.le_add_left ..), Nat.add_sub_cancel]

/-- The simp set that turns a decode equation into its parts. -/
macro "m1_parts" " at " d:ident : tactic => `(tactic| (
  simp only [opt2_eq_some, opt3_eq_some, below_eq_some, Option.map_eq_some_iff,
    Option.some.injEq, reduceCtorEq, and_false, exists_false, false_and,
    Expr.bvar.injEq, Expr.fvar.injEq, Expr.sort.injEq, Expr.const.injEq, Expr.app.injEq,
    Expr.lam.injEq, Expr.forallE.injEq, Expr.letE.injEq, Expr.lit.injEq, Expr.proj.injEq,
    Literal.natVal.injEq, Literal.strVal.injEq, Literal.byteArrayVal.injEq, Level.succ.injEq, Level.max.injEq,
    Level.imax.injEq, Level.param.injEq, Name.str.injEq, Name.num.injEq] at $d:ident))

macro "m1_inv" " at " d:ident : tactic => `(tactic| (
  split at $d:ident <;> (repeat' split at $d:ident) <;> m1_parts at $d:ident))

theorem decodeE_bvar_inv {st : Store} {h : Handle} {i : Nat}
    (hd : st.decodeE h = some (.bvar i)) : st.viewE? h = some (.bvar i) := by
  rw [decodeE.eq_def] at hd; m1_inv at hd
  all_goals (subst_vars; assumption)

theorem decodeE_fvar_inv {st : Store} {h : Handle} {idx : Nat} {ety : Expr}
    (hd : st.decodeE h = some (.fvar idx ety)) :
    ∃ i ty, idx = numIn st.ctx h i ∧ st.viewE? h = some (.fvar i ty) ∧ ty < h ∧ st.decodeE ty = some ety := by
  rw [decodeE.eq_def] at hd; m1_inv at hd
  all_goals (obtain ⟨x, hx, rfl, rfl⟩ := hd; exact ⟨_, _, rfl, ‹_›, ‹_›, hx⟩)

theorem decodeE_sort_inv {st : Store} {h : Handle} {u : Level}
    (hd : st.decodeE h = some (.sort u)) :
    ∃ uh, st.viewE? h = some (.sort uh) ∧ uh < h ∧ st.decodeL uh = some u := by
  rw [decodeE.eq_def] at hd; m1_inv at hd
  all_goals (obtain ⟨x, ⟨hl, hx⟩, rfl⟩ := hd; exact ⟨_, ‹_›, hl, hx⟩)

theorem decodeE_const_inv {st : Store} {h : Handle} {n : Name} {us : List Level}
    (hd : st.decodeE h = some (.const n us)) :
    ∃ nh ush, st.viewE? h = some (.const nh ush) ∧ nh < h ∧ ush < h ∧
      st.decodeN nh = some n ∧ st.decodeLs ush = some us := by
  rw [decodeE.eq_def] at hd; m1_inv at hd
  all_goals (obtain ⟨x, y, ⟨h1, hx⟩, ⟨h2, hy⟩, rfl, rfl⟩ := hd; exact ⟨_, _, ‹_›, h1, h2, hx, hy⟩)

theorem decodeE_app_inv {st : Store} {h : Handle} {ef ea : Expr}
    (hd : st.decodeE h = some (.app ef ea)) :
    ∃ f a, st.viewE? h = some (.app f a) ∧ f < h ∧ a < h ∧
      st.decodeE f = some ef ∧ st.decodeE a = some ea := by
  rw [decodeE.eq_def] at hd; m1_inv at hd
  all_goals (obtain ⟨x, y, hx, hy, rfl, rfl⟩ := hd; exact ⟨_, _, ‹_›, ‹_›, ‹_›, hx, hy⟩)

theorem decodeE_lam_inv {st : Store} {h : Handle} {et eb : Expr}
    (hd : st.decodeE h = some (.lam et eb)) :
    ∃ ty b, st.viewE? h = some (.lam ty b) ∧ ty < h ∧ b < h ∧
      st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  rw [decodeE.eq_def] at hd; m1_inv at hd
  all_goals (obtain ⟨x, y, hx, hy, rfl, rfl⟩ := hd; exact ⟨_, _, ‹_›, ‹_›, ‹_›, hx, hy⟩)

theorem decodeE_forallE_inv {st : Store} {h : Handle} {et eb : Expr}
    (hd : st.decodeE h = some (.forallE et eb)) :
    ∃ ty b, st.viewE? h = some (.forallE ty b) ∧ ty < h ∧ b < h ∧
      st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  rw [decodeE.eq_def] at hd; m1_inv at hd
  all_goals (obtain ⟨x, y, hx, hy, rfl, rfl⟩ := hd; exact ⟨_, _, ‹_›, ‹_›, ‹_›, hx, hy⟩)

theorem decodeE_letE_inv {st : Store} {h : Handle} {et ev eb : Expr}
    (hd : st.decodeE h = some (.letE et ev eb)) :
    ∃ ty v b, st.viewE? h = some (.letE ty v b) ∧ ty < h ∧ v < h ∧ b < h ∧
      st.decodeE ty = some et ∧ st.decodeE v = some ev ∧ st.decodeE b = some eb := by
  rw [decodeE.eq_def] at hd; m1_inv at hd
  all_goals (obtain ⟨x, y, z, hx, hy, hz, rfl, rfl, rfl⟩ := hd
             exact ⟨_, _, _, ‹_›, ‹_›, ‹_›, ‹_›, hx, hy, hz⟩)

theorem decodeE_natLit_inv {st : Store} {h : Handle} {v : Nat}
    (hd : st.decodeE h = some (.lit (.natVal v))) : st.viewE? h = some (.natLit v) := by
  rw [decodeE.eq_def] at hd; m1_inv at hd
  all_goals (subst_vars; assumption)

theorem decodeE_strLit_inv {st : Store} {h : Handle} {x : String}
    (hd : st.decodeE h = some (.lit (.strVal x))) :
    ∃ sh, st.viewE? h = some (.strLit sh) ∧ sh < h ∧ st.decodeS sh = some x := by
  rw [decodeE.eq_def] at hd; m1_inv at hd
  all_goals (obtain ⟨y, ⟨hl, hy⟩, rfl⟩ := hd; exact ⟨_, ‹_›, hl, hy⟩)

/-- The word of a string literal's node carries no mark. -/
theorem decodeE_strLit_lt {st : Store} {h : Handle} {x : String} {w : Nat}
    (hd : st.decodeE h = some (.lit (.strVal x))) (hv : st.viewE? h = some (.strLit w)) :
    w < byteMark := by
  rw [decodeE.eq_def, hv] at hd
  simp only at hd
  split at hd
  · assumption
  · m1_parts at hd

theorem decodeE_byteLit_inv {st : Store} {h : Handle} {b : ByteArray}
    (hd : st.decodeE h = some (.lit (.byteArrayVal b))) :
    ∃ w, st.viewE? h = some (.strLit w) ∧ byteMark ≤ w ∧ litKid w < h ∧
      st.decodeB (litKid w) = some b := by
  rw [decodeE.eq_def] at hd; m1_inv at hd
  all_goals
    obtain ⟨y, ⟨hl, hy⟩, rfl⟩ := hd
    rename_i w hv hw
    have hw := Nat.not_lt.1 hw
    exact ⟨w, hv, hw, by rw [litKid_of_le hw]; exact hl, by rw [litKid_of_le hw]; exact hy⟩

theorem decodeE_proj_inv {st : Store} {h : Handle} {n : Name} {i : Nat} {e : Expr}
    (hd : st.decodeE h = some (.proj n i e)) :
    ∃ nh eh, st.viewE? h = some (.proj nh i eh) ∧ nh < h ∧ eh < h ∧
      st.decodeN nh = some n ∧ st.decodeE eh = some e := by
  rw [decodeE.eq_def] at hd; m1_inv at hd
  all_goals (obtain ⟨x, y, ⟨h1, hx⟩, hy, rfl, rfl, rfl⟩ := hd; exact ⟨_, _, ‹_›, h1, ‹_›, hx, hy⟩)

theorem decodeL_inv {st : Store} {h : Handle} {u : Level} (hd : st.decodeL h = some u) :
    match u with
    | .zero => st.viewL? h = some .zero
    | .succ u' => ∃ a, st.viewL? h = some (.succ a) ∧ a < h ∧ st.decodeL a = some u'
    | .max u₁ u₂ => ∃ a b, st.viewL? h = some (.max a b) ∧ a < h ∧ b < h ∧
        st.decodeL a = some u₁ ∧ st.decodeL b = some u₂
    | .imax u₁ u₂ => ∃ a b, st.viewL? h = some (.imax a b) ∧ a < h ∧ b < h ∧
        st.decodeL a = some u₁ ∧ st.decodeL b = some u₂
    | .param n => ∃ nh, st.viewL? h = some (.param nh) ∧ nh < h ∧ st.decodeN nh = some n := by
  rw [decodeL.eq_def] at hd
  cases u <;> m1_inv at hd
  all_goals first
    | (subst_vars; assumption)
    | (obtain ⟨x, hx, rfl⟩ := hd; exact ⟨_, ‹_›, ‹_›, hx⟩)
    | (obtain ⟨x, y, hx, hy, rfl, rfl⟩ := hd; exact ⟨_, _, ‹_›, ‹_›, ‹_›, hx, hy⟩)
    | (obtain ⟨x, ⟨hl, hx⟩, rfl⟩ := hd; exact ⟨_, ‹_›, hl, hx⟩)

theorem decodeLs_inv {st : Store} {h : Handle} {us : List Level}
    (hd : st.decodeLs h = some us) :
    ∃ hs, st.viewLs? h = some hs ∧ (∀ u ∈ hs, u < h) ∧ st.decodeLList hs = some us := by
  unfold decodeLs at hd
  split at hd
  · rename_i hs hv
    split at hd
    · rename_i hall
      exact ⟨hs, hv, fun u hu => by simpa using List.all_eq_true.1 hall u hu, hd⟩
    · cases hd
  · cases hd

theorem decodeN_inv {st : Store} {h : Handle} {n : Name} (hd : st.decodeN h = some n) :
    match n with
    | .anonymous => st.viewN? h = some .anonymous
    | .str p x => ∃ ph xh, st.viewN? h = some (.str ph xh) ∧ ph < h ∧ xh < h ∧
        st.decodeN ph = some p ∧ st.decodeS xh = some x
    | .num p k => ∃ ph, st.viewN? h = some (.num ph k) ∧ ph < h ∧ st.decodeN ph = some p := by
  rw [decodeN.eq_def] at hd
  cases n <;> m1_inv at hd
  all_goals first
    | (subst_vars; assumption)
    | (obtain ⟨x, y, hx, ⟨h2, hy⟩, rfl, rfl⟩ := hd; exact ⟨_, _, ‹_›, ‹_›, h2, hx, hy⟩)
    | (obtain ⟨x, hx, rfl, rfl⟩ := hd; exact ⟨_, ‹_›, ‹_›, hx⟩)

/-! ## Views carry over to an extension -/

theorem _root_.ConLecheX86.Model.Store.Ext.node? {st st' : Store} (hx : Ext st st') {h : Handle}
    {v : Node} (hv : st.node? h = some v) : st'.node? h = some v := by
  simp only [Store.node?, Option.map_eq_some_iff] at hv ⊢
  obtain ⟨ent, he, rfl⟩ := hv
  exact ⟨ent, hx.nodes h ent he, rfl⟩

theorem _root_.ConLecheX86.Model.Store.Ext.viewE? {st st' : Store} (hx : Ext st st') {h : Handle}
    {v : NodeE} (hv : st.viewE? h = some v) : st'.viewE? h = some v := by
  unfold Store.viewE? at hv ⊢; split at hv
  · rename_i w hn; rw [hx.node? hn]; exact hv
  · cases hv

theorem _root_.ConLecheX86.Model.Store.Ext.viewL? {st st' : Store} (hx : Ext st st') {h : Handle}
    {v : NodeL} (hv : st.viewL? h = some v) : st'.viewL? h = some v := by
  unfold Store.viewL? at hv ⊢; split at hv
  · rename_i w hn; rw [hx.node? hn]; exact hv
  · cases hv

theorem _root_.ConLecheX86.Model.Store.Ext.viewLs? {st st' : Store} (hx : Ext st st') {h : Handle}
    {v : List Handle} (hv : st.viewLs? h = some v) : st'.viewLs? h = some v := by
  unfold Store.viewLs? at hv ⊢; split at hv
  · rename_i w hn; rw [hx.node? hn]; exact hv
  · cases hv

theorem _root_.ConLecheX86.Model.Store.Ext.viewN? {st st' : Store} (hx : Ext st st') {h : Handle}
    {v : NodeN} (hv : st.viewN? h = some v) : st'.viewN? h = some v := by
  unfold Store.viewN? at hv ⊢; split at hv
  · rename_i w hn; rw [hx.node? hn]; exact hv
  · cases hv

theorem _root_.ConLecheX86.Model.Store.Ext.viewS? {st st' : Store} (hx : Ext st st') {h : Handle}
    {v : String} (hv : st.viewS? h = some v) : st'.viewS? h = some v := by
  unfold Store.viewS? at hv ⊢; split at hv
  · rename_i w hn; rw [hx.node? hn]; exact hv
  · cases hv

theorem _root_.ConLecheX86.Model.Store.Ext.viewB? {st st' : Store} (hx : Ext st st') {h : Handle}
    {v : ByteArray} (hv : st.viewB? h = some v) : st'.viewB? h = some v := by
  unfold Store.viewB? at hv ⊢; split at hv
  · rename_i w hn; rw [hx.node? hn]; exact hv
  · rename_i w hn; rw [hx.node? hn]; exact hv
  · cases hv

/-! ## Introductions (no hypothesis): a view and the children's decodes give the decode -/

theorem decodeE_intro {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    match v with
    | .bvar i => st.decodeE h = some (.bvar i)
    | .fvar idx ty => ∀ {et}, ty < h → st.decodeE ty = some et → st.decodeE h = some (.fvar (numIn st.ctx h idx) et)
    | .sort u => ∀ {lu}, u < h → st.decodeL u = some lu → st.decodeE h = some (.sort lu)
    | .const n us => ∀ {nn lus}, n < h → us < h → st.decodeN n = some nn →
        st.decodeLs us = some lus → st.decodeE h = some (.const nn lus)
    | .app f a => ∀ {ef ea}, f < h → a < h → st.decodeE f = some ef → st.decodeE a = some ea →
        st.decodeE h = some (.app ef ea)
    | .lam ty b => ∀ {et eb}, ty < h → b < h → st.decodeE ty = some et → st.decodeE b = some eb →
        st.decodeE h = some (.lam et eb)
    | .forallE ty b => ∀ {et eb}, ty < h → b < h → st.decodeE ty = some et →
        st.decodeE b = some eb → st.decodeE h = some (.forallE et eb)
    | .letE ty w b => ∀ {et ew eb}, ty < h → w < h → b < h → st.decodeE ty = some et →
        st.decodeE w = some ew → st.decodeE b = some eb → st.decodeE h = some (.letE et ew eb)
    | .natLit n => st.decodeE h = some (.lit (.natVal n))
    | .strLit x => (∀ {s}, x < byteMark → x < h → st.decodeS x = some s →
          st.decodeE h = some (.lit (.strVal s))) ∧
        ∀ {b}, byteMark ≤ x → litKid x < h → st.decodeB (litKid x) = some b →
          st.decodeE h = some (.lit (.byteArrayVal b))
    | .proj sn i e => ∀ {nn ee}, sn < h → e < h → st.decodeN sn = some nn →
        st.decodeE e = some ee → st.decodeE h = some (.proj nn i ee) := by
  cases v
  case strLit x =>
    simp only
    refine ⟨fun hm hl hs => ?_, fun hm hl hb => ?_⟩ <;> rw [decodeE.eq_def, hv]
    · simp [below, hm, hl, hs]
    · rw [litKid_of_le hm] at hl hb
      simp [below, Nat.not_lt.2 hm, hl, hb]
  all_goals
    simp only <;> intros <;> rw [decodeE.eq_def, hv] <;>
      simp [below, opt2, opt3, *]

theorem decodeL_intro {st : Store} {h : Handle} {v : NodeL} (hv : st.viewL? h = some v) :
    match v with
    | .zero => st.decodeL h = some .zero
    | .succ u => ∀ {lu}, u < h → st.decodeL u = some lu → st.decodeL h = some (.succ lu)
    | .max u w => ∀ {lu lw}, u < h → w < h → st.decodeL u = some lu → st.decodeL w = some lw →
        st.decodeL h = some (.max lu lw)
    | .imax u w => ∀ {lu lw}, u < h → w < h → st.decodeL u = some lu → st.decodeL w = some lw →
        st.decodeL h = some (.imax lu lw)
    | .param n => ∀ {nn}, n < h → st.decodeN n = some nn → st.decodeL h = some (.param nn) := by
  cases v <;> simp only <;> intros <;> rw [decodeL.eq_def, hv] <;>
    simp [below, opt2, *]

theorem decodeN_intro {st : Store} {h : Handle} {v : NodeN} (hv : st.viewN? h = some v) :
    match v with
    | .anonymous => st.decodeN h = some .anonymous
    | .str p x => ∀ {np s}, p < h → x < h → st.decodeN p = some np → st.decodeS x = some s →
        st.decodeN h = some (.str np s)
    | .num p k => ∀ {np}, p < h → st.decodeN p = some np → st.decodeN h = some (.num np k) := by
  cases v <;> simp only <;> intros <;> rw [decodeN.eq_def, hv] <;>
    simp [below, opt2, *]

theorem decodeLs_intro {st : Store} {h : Handle} {hs : List Handle} (hv : st.viewLs? h = some hs)
    (hlt : ∀ u ∈ hs, u < h) {us : List Level} (hd : st.decodeLList hs = some us) :
    st.decodeLs h = some us := by
  unfold decodeLs; rw [hv]
  have hall : (hs.all fun u => decide (u < h)) = true :=
    List.all_eq_true.2 (fun u hu => by simpa using hlt u hu)
  simp only [hall, ↓reduceIte]; exact hd

/-! ## Monotonicity of decode -/

theorem decodeS_ext {st st' : Store} (hx : Ext st st') {h : Handle} {x : String}
    (hd : st.decodeS h = some x) : st'.decodeS h = some x := hx.viewS? hd

theorem decodeB_ext {st st' : Store} (hx : Ext st st') {h : Handle} {b : ByteArray}
    (hd : st.decodeB h = some b) : st'.decodeB h = some b := hx.viewB? hd

theorem decodeN_ext {st st' : Store} (hx : Ext st st') {h : Handle} {n : Name}
    (hd : st.decodeN h = some n) : st'.decodeN h = some n := by
  induction n generalizing h with
  | anonymous => exact (decodeN_intro (v := .anonymous) (hx.viewN? (decodeN_inv hd)))
  | str p x ih =>
    obtain ⟨ph, xh, hv, h1, h2, hp, hs⟩ := decodeN_inv hd
    exact decodeN_intro (hx.viewN? hv) h1 h2 (ih hp) (decodeS_ext hx hs)
  | num p k ih =>
    obtain ⟨ph, hv, h1, hp⟩ := decodeN_inv hd
    exact decodeN_intro (hx.viewN? hv) h1 (ih hp)

theorem decodeL_ext {st st' : Store} (hx : Ext st st') {h : Handle} {u : Level}
    (hd : st.decodeL h = some u) : st'.decodeL h = some u := by
  induction u generalizing h with
  | zero => exact (decodeL_intro (v := .zero) (hx.viewL? (decodeL_inv hd)))
  | succ u ih =>
    obtain ⟨a, hv, h1, ha⟩ := decodeL_inv hd
    exact decodeL_intro (hx.viewL? hv) h1 (ih ha)
  | max u w ihu ihw =>
    obtain ⟨a, b, hv, h1, h2, ha, hb⟩ := decodeL_inv hd
    exact decodeL_intro (hx.viewL? hv) h1 h2 (ihu ha) (ihw hb)
  | imax u w ihu ihw =>
    obtain ⟨a, b, hv, h1, h2, ha, hb⟩ := decodeL_inv hd
    exact decodeL_intro (hx.viewL? hv) h1 h2 (ihu ha) (ihw hb)
  | param n =>
    obtain ⟨nh, hv, h1, hn⟩ := decodeL_inv hd
    exact decodeL_intro (hx.viewL? hv) h1 (decodeN_ext hx hn)

theorem decodeLList_ext {st st' : Store} (hx : Ext st st') :
    ∀ {hs : List Handle} {us : List Level}, st.decodeLList hs = some us →
      st'.decodeLList hs = some us
  | [], _, hd => hd
  | u :: hs, us, hd => by
    unfold decodeLList at hd ⊢
    obtain ⟨a, b, ha, hb, rfl⟩ := opt2_eq_some.1 hd
    exact opt2_eq_some.2 ⟨a, b, decodeL_ext hx ha, decodeLList_ext hx hb, rfl⟩

theorem decodeLs_ext {st st' : Store} (hx : Ext st st') {h : Handle} {us : List Level}
    (hd : st.decodeLs h = some us) : st'.decodeLs h = some us := by
  obtain ⟨hs, hv, hlt, hl⟩ := decodeLs_inv hd
  exact decodeLs_intro (hx.viewLs? hv) hlt (decodeLList_ext hx hl)

theorem decodeE_ext {st st' : Store} (hx : Ext st st') {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) : st'.decodeE h = some e := by
  induction e generalizing h with
  | bvar i => exact decodeE_intro (v := .bvar i) (hx.viewE? (decodeE_bvar_inv hd))
  | fvar idx ty ih =>
    obtain ⟨i, t, rfl, hv, h1, ht⟩ := decodeE_fvar_inv hd
    rw [← hx.ctx]
    exact decodeE_intro (hx.viewE? hv) h1 (ih ht)
  | sort u =>
    obtain ⟨uh, hv, h1, hu⟩ := decodeE_sort_inv hd
    exact decodeE_intro (hx.viewE? hv) h1 (decodeL_ext hx hu)
  | const n us =>
    obtain ⟨nh, ush, hv, h1, h2, hn, hu⟩ := decodeE_const_inv hd
    exact decodeE_intro (hx.viewE? hv) h1 h2 (decodeN_ext hx hn) (decodeLs_ext hx hu)
  | app f a ihf iha =>
    obtain ⟨fh, ah, hv, h1, h2, hf, ha⟩ := decodeE_app_inv hd
    exact decodeE_intro (hx.viewE? hv) h1 h2 (ihf hf) (iha ha)
  | lam t b iht ihb =>
    obtain ⟨th, bh, hv, h1, h2, ht, hb⟩ := decodeE_lam_inv hd
    exact decodeE_intro (hx.viewE? hv) h1 h2 (iht ht) (ihb hb)
  | forallE t b iht ihb =>
    obtain ⟨th, bh, hv, h1, h2, ht, hb⟩ := decodeE_forallE_inv hd
    exact decodeE_intro (hx.viewE? hv) h1 h2 (iht ht) (ihb hb)
  | letE t w b iht ihw ihb =>
    obtain ⟨th, wh, bh, hv, h1, h2, h3, ht, hw, hb⟩ := decodeE_letE_inv hd
    exact decodeE_intro (hx.viewE? hv) h1 h2 h3 (iht ht) (ihw hw) (ihb hb)
  | lit l =>
    cases l with
    | natVal n => exact decodeE_intro (v := .natLit n) (hx.viewE? (decodeE_natLit_inv hd))
    | strVal s =>
      obtain ⟨sh, hv, h1, hs⟩ := decodeE_strLit_inv hd
      exact (decodeE_intro (hx.viewE? hv)).1 (decodeE_strLit_lt hd hv) h1 (decodeS_ext hx hs)
    | byteArrayVal b =>
      obtain ⟨w, hv, hm, h1, hb⟩ := decodeE_byteLit_inv hd
      exact (decodeE_intro (hx.viewE? hv)).2 hm h1 (decodeB_ext hx hb)
  | proj n i e ih =>
    obtain ⟨nh, eh, hv, h1, h2, hn, he⟩ := decodeE_proj_inv hd
    exact decodeE_intro (hx.viewE? hv) h1 h2 (decodeN_ext hx hn) (ih he)

theorem decodeLit_ext {st st' : Store} (hx : Ext st st') {h : Handle} {l : Literal}
    (hd : st.decodeLit h = some l) : st'.decodeLit h = some l := by
  unfold decodeLit at hd ⊢
  split at hd
  · rename_i l' he; rw [decodeE_ext hx he]; exact hd
  · cases hd

/-! ## Under `WF`: every view decodes, and the decode unfolds without the order checks -/

theorem node?_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    st.node? h = some (.e v) := by
  unfold Store.viewE? at hv; split at hv
  · rename_i w hn; cases hv; exact hn
  · cases hv

theorem node?_of_viewL {st : Store} {h : Handle} {v : NodeL} (hv : st.viewL? h = some v) :
    st.node? h = some (.l v) := by
  unfold Store.viewL? at hv; split at hv
  · rename_i w hn; cases hv; exact hn
  · cases hv

theorem node?_of_viewLs {st : Store} {h : Handle} {v : List Handle} (hv : st.viewLs? h = some v) :
    st.node? h = some (.ls v) := by
  unfold Store.viewLs? at hv; split at hv
  · rename_i w hn; cases hv; exact hn
  · cases hv

theorem node?_of_viewN {st : Store} {h : Handle} {v : NodeN} (hv : st.viewN? h = some v) :
    st.node? h = some (.n v) := by
  unfold Store.viewN? at hv; split at hv
  · rename_i w hn; cases hv; exact hn
  · cases hv

theorem node?_of_viewS {st : Store} {h : Handle} {v : String} (hv : st.viewS? h = some v) :
    st.node? h = some (.s v) := by
  unfold Store.viewS? at hv; split at hv
  · rename_i w hn; cases hv; exact hn
  · cases hv

/-- A STRING node that reads as bytes is the node of these bytes. -/
theorem node?_of_viewB {st : Store} (hwf : st.WF) {h : Handle} {b : ByteArray}
    (hv : st.viewB? h = some b) : st.node? h = some (bytesNode b) := by
  unfold Store.viewB? at hv; split at hv
  · rename_i x hn; cases hv; rw [bytesNode_toUTF8]; exact hn
  · rename_i b' hn; cases hv
    have hf : (Node.bs b).fits = true := by
      simp only [Store.node?, Option.map_eq_some_iff] at hn
      obtain ⟨ent, he, h⟩ := hn
      rw [← h]; exact hwf.fits _ ent he
    simp only [Node.fits, Bool.and_eq_true, Bool.not_eq_true', ByteArray.validateUTF8_eq_false_iff] at hf
    rcases bytesNode_cases b with ⟨s, rfl, -⟩ | ⟨-, h⟩
    · exact absurd s.isValidUTF8 hf.2
    · rw [h]; exact hn
  · cases hv

/-- A string's node read as bytes gives the string's UTF-8 bytes. -/
theorem decodeB_of_decodeS {st : Store} {h : Handle} {x : String} (hd : st.decodeS h = some x) :
    st.decodeB h = some x.toUTF8 := by
  unfold Store.decodeB Store.viewB?; rw [node?_of_viewS hd]

theorem _root_.ConLecheX86.Model.Store.WF.decodes_node {st : Store} (hwf : st.WF) {h : Handle} {v : Node}
    (hn : st.node? h = some v) : st.Decodes h v := by
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, rfl⟩ := hn
  exact hwf.decodes h ent he

theorem decodeE_isSome_of_view {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : (st.decodeE h).isSome :=
  hwf.decodes_node (node?_of_viewE hv)

theorem decodeL_isSome_of_view {st : Store} (hwf : st.WF) {h : Handle} {v : NodeL}
    (hv : st.viewL? h = some v) : (st.decodeL h).isSome :=
  hwf.decodes_node (node?_of_viewL hv)

theorem decodeLs_isSome_of_view {st : Store} (hwf : st.WF) {h : Handle} {hs : List Handle}
    (hv : st.viewLs? h = some hs) : (st.decodeLs h).isSome :=
  hwf.decodes_node (node?_of_viewLs hv)

theorem decodeN_isSome_of_view {st : Store} (hwf : st.WF) {h : Handle} {v : NodeN}
    (hv : st.viewN? h = some v) : (st.decodeN h).isSome :=
  hwf.decodes_node (node?_of_viewN hv)

theorem below_of_isSome {α : Type} {h c : Handle} {o : Option α} (hs : (below h c o).isSome) :
    c < h ∧ below h c o = o := by
  unfold below at hs ⊢; by_cases hc : c < h <;> simp_all

theorem decodeE_of_view {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) :
    st.decodeE h = match v with
      | .bvar i => some (.bvar i)
      | .fvar idx ty => (st.decodeE ty).map (.fvar (numIn st.ctx h idx))
      | .sort u => (st.decodeL u).map .sort
      | .const n us => opt2 Expr.const (st.decodeN n) (st.decodeLs us)
      | .app f a => opt2 Expr.app (st.decodeE f) (st.decodeE a)
      | .lam ty b => opt2 Expr.lam (st.decodeE ty) (st.decodeE b)
      | .forallE ty b => opt2 Expr.forallE (st.decodeE ty) (st.decodeE b)
      | .letE ty w b => opt3 Expr.letE (st.decodeE ty) (st.decodeE w) (st.decodeE b)
      | .natLit n => some (.lit (.natVal n))
      | .strLit x =>
        if x < byteMark then (st.decodeS x).map (fun s => .lit (.strVal s))
        else (st.decodeB (x - byteMark)).map (fun b => .lit (.byteArrayVal b))
      | .proj sn i e => opt2 (fun n x => Expr.proj n i x) (st.decodeN sn) (st.decodeE e) := by
  have hs := decodeE_isSome_of_view hwf hv
  rw [decodeE.eq_def, hv] at hs
  cases v <;> simp only <;> rw [decodeE.eq_def, hv] <;> simp only [below] at hs ⊢
  all_goals (repeat' (split <;> try (simp_all [opt2, opt3]; done)))
  all_goals (first | rfl | simp_all [opt2, opt3])

/-- Under `WF` a literal node over bytes decodes to a literal that is no `Nat`. -/
theorem decodeE_strLit_lit {st : Store} (hwf : st.WF) {h : Handle} {w : Nat}
    (hv : st.viewE? h = some (.strLit w)) :
    ∃ l, st.decodeE h = some (.lit l) ∧ ∀ n, l ≠ .natVal n := by
  have hs := decodeE_isSome_of_view hwf hv
  rw [decodeE_of_view hwf hv] at hs ⊢
  simp only at hs ⊢
  split at hs
  · rename_i hm
    rw [ite_eq_left hm]
    cases hx : st.decodeS w with
    | none => rw [hx] at hs; cases hs
    | some x => exact ⟨_, rfl, fun n h => by cases h⟩
  · rename_i hm
    rw [ite_eq_right hm]
    cases hx : st.decodeB (w - byteMark) with
    | none => rw [hx] at hs; cases hs
    | some x => exact ⟨_, rfl, fun n h => by cases h⟩

end ConLecheX86.Link
