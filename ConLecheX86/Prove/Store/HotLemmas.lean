import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

namespace HotImg

theorem walk_lt (t : HotImg) (x d : Nat) : t.walk x d < t.n := by
  unfold walk n
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem walk_succ (t : HotImg) (x d : Nat) : t.walk x (d + 1) = (t.walk x d + 1) % t.n := by
  unfold walk
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem home_lt (t : HotImg) (k : BitVec 64) (h1 : 1 ≤ t.lg) (h2 : t.lg ≤ 56) : t.home k < t.n := by
  unfold home n
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  have e : t.lg + (64 - t.lg) = 64 := by omega
  rw [e]
  exact BitVec.isLt _

theorem put_n (t : HotImg) (i h : Nat) : (t.put i h).n = t.n := rfl
theorem put_walk (t : HotImg) (i h : Nat) : (t.put i h).walk = t.walk := rfl
theorem put_home (t : HotImg) (i h : Nat) : (t.put i h).home = t.home := rfl

theorem put_slot_self (t : HotImg) {i h : Nat} (hi : i < t.slots.length) (hh : h < 2 ^ 32) :
    (t.put i h).slot i = h := by
  unfold slot put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some,
    BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hh

theorem put_slot_ne (t : HotImg) {i j h : Nat} (hij : j ≠ i) : (t.put i h).slot j = t.slot j := by
  unfold slot put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hij)]

end HotImg

/-! ## Counting occupied slots -/

/-- Turning one `false` of a predicate into `true` adds one to the count over `range n`. -/
theorem filter_range_update {p q : Nat → Bool} {j : Nat} (hp : p j = false) (hq : q j = true)
    (hpq : ∀ i, i ≠ j → q i = p i) : ∀ n, j < n →
    ((List.range n).filter q).length = ((List.range n).filter p).length + 1 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hj
    rw [List.range_succ, List.filter_append, List.filter_append, List.length_append,
      List.length_append]
    by_cases hjn : j < n
    · rw [ih hjn]
      have e : q n = p n := hpq n (by omega)
      simp only [List.filter_cons, List.filter_nil, e]
      omega
    · have hjn' : j = n := by omega
      subst hjn'
      have hfil : (List.range j).filter q = (List.range j).filter p := by
        apply List.filter_congr
        intro x hx
        rw [List.mem_range] at hx
        exact hpq x (by omega)
      rw [hfil]
      simp [hp, hq]

/-- If every slot below `n` is occupied, the count is `n`. -/
theorem filter_range_all {p : Nat → Bool} {n : Nat} (h : ∀ i, i < n → p i = true) :
    ((List.range n).filter p).length = n := by
  rw [List.filter_eq_self.mpr]
  · exact List.length_range
  · intro a ha
    rw [List.mem_range] at ha
    exact h a ha

/-! ## Options, views and decodes -/

theorem isSome_opt2 {α β γ : Type} {f : α → β → γ} {x : Option α} {y : Option β}
    (h : (opt2 f x y).isSome = true) : x.isSome = true ∧ y.isSome = true := by
  cases x <;> cases y <;> simp_all [opt2]

theorem viewE?_some {st : Store} {h : Handle} {v : NodeE} :
    st.viewE? h = some v ↔ st.node? h = some (.e v) := by
  unfold Store.viewE?
  cases st.node? h with
  | none => simp
  | some w => cases w <;> simp

variable {keyOf : Node → Option (BitVec 64)} {st : Store} {t : HotImg} {ws : List (BitVec 64)}

/-- An empty slot is reachable from every slot. -/
theorem HotOK.exists_empty (ht : HotOK keyOf st t) (x : Nat) :
    ∃ de, de < t.n ∧ t.slot (t.walk x de) = 0 := by
  have hn : 0 < t.n := Nat.two_pow_pos _
  obtain ⟨i, hi, hk⟩ : ∃ i, i < t.n ∧ t.slot i = 0 := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ i, i < t.n → (t.slot i != 0) = true := by
      intro i hi
      have : t.slot i ≠ 0 := fun h0 => hno ⟨i, hi, h0⟩
      simpa using this
    have hocc : t.occ = t.n := filter_range_all hall
    have h1 := ht.count
    have h2 := ht.limit
    have h3 := ht.limit_lt
    omega
  refine ⟨(i + t.n - x % t.n) % t.n, Nat.mod_lt _ hn, ?_⟩
  unfold HotImg.walk
  rw [Nat.add_mod_mod]
  have e : x + (i + t.n - x % t.n) = i + t.n * (x / t.n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod x t.n
    have := Nat.mod_lt x hn
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  exact hk

/-- The children of a live app node are below `2^32`. -/
theorem app_kids_lt (hwf : st.WF) {h f a : Nat} (hv : st.node? h = some (.e (.app f a))) :
    1 ≤ f ∧ f < 2 ^ 32 ∧ 1 ≤ a ∧ a < 2 ^ 32 := by
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hv
  have hd := hwf.decodes h ent hent
  rw [hnode] at hd
  have hview : st.viewE? h = some (.app f a) := viewE?_some.mpr hv
  simp only [Store.Decodes] at hd
  rw [Store.decodeE, hview] at hd
  simp only at hd
  have hb := handle_bounds hwf hv
  simp only [Handle] at hb
  by_cases hf : f < h
  · by_cases ha : a < h
    · rw [dite_eq_left hf, dite_eq_left ha] at hd
      obtain ⟨hfs, has⟩ := isSome_opt2 hd
      obtain ⟨vf, hvf⟩ := live_of_decodeE hfs
      obtain ⟨va, hva⟩ := live_of_decodeE has
      have h1 := handle_bounds hwf hvf
      have h2 := handle_bounds hwf hva
      simp only [Handle] at h1 h2
      omega
    · rw [dite_eq_left hf, dite_eq_right ha] at hd; simp at hd
  · rw [dite_eq_right hf] at hd; simp at hd

theorem keyApp_eq_some {v : Node} {k : BitVec 64} (h : keyApp v = some k) :
    ∃ f a, v = .e (.app f a) ∧ pack f a = k := by
  rcases v with ((_|_|_|_|⟨f, a⟩|_|_|_|_|_|_)|_|_|_|_)
  all_goals first
    | exact ⟨f, a, rfl, by simpa [keyApp] using h⟩
    | simp [keyApp] at h

theorem keyApp_isSome {v : Node} (h : (keyApp v).isSome = true) : ∃ f a, v = .e (.app f a) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨f, a, hv, -⟩ := keyApp_eq_some hk
  exact ⟨f, a, hv⟩

/-- A hit: an occupied slot whose node's word 1 is the key `pack f a` names the app node `app f a`. -/
theorem HotOK.hit_app (hwf : st.WF) (har : ArenaOK st ws) (ht : HotOK keyApp st t) {i : Nat} (hi : i < t.n)
    (hs : t.slot i ≠ 0) {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32)
    (hk : ws.getD (t.slot i + 1) 0 = pack f a) :
    st.node? (t.slot i) = some (.e (.app f a)) := by
  obtain ⟨v, hv, hk'⟩ := ht.sound i hi hs
  obtain ⟨f', a', rfl⟩ := keyApp_isSome hk'
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hv
  have hF := (har.node _ ent hent).2
  rw [hnode] at hF
  simp only [FieldsOK] at hF
  rw [hk] at hF
  obtain ⟨-, hf2, -, ha2⟩ := app_kids_lt hwf hv
  obtain ⟨rfl, rfl⟩ := pack_inj hf ha hf2 ha2 hF
  exact hv

/-- A miss: the probe from the key's home met only occupied slots whose node's word 1 is another key, then an
empty slot. Then no live node is `app f a`. -/
theorem HotOK.miss_app (hwf : st.WF) (har : ArenaOK st ws) (ht : HotOK keyApp st t) {f a : Nat}
    {d0 : Nat} (hd0 : d0 < t.n) (hz : t.slot (t.walk (t.home (pack f a)) d0) = 0)
    (hne : ∀ e, e < d0 → ws.getD (t.slot (t.walk (t.home (pack f a)) e) + 1) 0 ≠ pack f a) :
    ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a) := by
  intro h v hv hk
  obtain ⟨d, _, hsl, hpre⟩ := ht.complete h v _ hv hk
  obtain ⟨f', a', rfl, hk'⟩ := keyApp_eq_some hk
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hv
  have hF := (har.node _ ent hent).2
  rw [hnode] at hF
  simp only [FieldsOK] at hF
  have hb := handle_bounds hwf hv
  simp only [Handle] at hb hsl
  rcases Nat.lt_trichotomy d d0 with hlt | heq | hgt
  · apply hne d hlt
    rw [hsl, hF, hk']
  · subst heq
    rw [hsl] at hz
    omega
  · exact hpre d0 hgt hz

/-- T_APP after the miss path: the empty slot the probe reached holds the new node `st.top`. -/
theorem HotOK.put_app (hwf : st.WF) (ht : HotOK keyApp st t) {f a : Nat}
    (hmiss : ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a))
    {st' : Store} (hst' : st'.nodes = st.nodes.insert st.top ⟨.e (.app f a), hdrOf st (.e (.app f a))⟩)
    (htop : st.top < 2 ^ 32)
    {d0 : Nat} (hd0 : d0 < t.n) (hz : t.slot (t.walk (t.home (pack f a)) d0) = 0)
    (hnz : ∀ e, e < d0 → t.slot (t.walk (t.home (pack f a)) e) ≠ 0) (hlim : t.count < t.limit) :
    HotOK keyApp st' (t.put (t.walk (t.home (pack f a)) d0) st.top) := by
  obtain ⟨j, hj⟩ : ∃ j, j = t.walk (t.home (pack f a)) d0 := ⟨_, rfl⟩
  rw [← hj] at hz ⊢
  have hjn : j < t.n := by rw [hj]; exact HotImg.walk_lt _ _ _
  have hlen := ht.len
  have hjl : j < t.slots.length := by rw [hlen]; exact hjn
  have htop1 := hwf.top_pos
  have hself : (t.put j st.top).slot j = st.top := t.put_slot_self hjl htop
  have hnode' : ∀ h, st'.node? h = if h = st.top then some (.e (.app f a)) else st.node? h := by
    intro h
    unfold Store.node?
    rw [nodes_insert hst']
    split <;> rfl
  have hkeep : ∀ m, t.slot m ≠ 0 → (t.put j st.top).slot m ≠ 0 := by
    intro m hm
    by_cases hmj : m = j
    · subst hmj; rw [hself]; omega
    · rw [t.put_slot_ne hmj]; exact hm
  refine ⟨ht.lg_pos, ht.lg_le, ?_, ?_, ?_, ht.limit_lt, ?_, ?_⟩
  · show (t.slots.set j _).length = t.n
    rw [List.length_set]; exact hlen
  · show t.count + 1 = ((List.range t.n).filter (fun i => (t.put j st.top).slot i != 0)).length
    rw [ht.count]
    symm
    apply filter_range_update (j := j)
    · simp [hz]
    · simp only [hself, bne_iff_ne, ne_eq]; omega
    · intro i hij
      rw [t.put_slot_ne hij]
    · exact hjn
  · show t.count + 1 ≤ t.limit
    omega
  · intro i hi hs
    by_cases hij : i = j
    · subst hij
      rw [hself]
      refine ⟨.e (.app f a), ?_, rfl⟩
      rw [hnode', ite_eq_left rfl]
    · rw [t.put_slot_ne hij] at hs ⊢
      obtain ⟨v, hv, hk⟩ := ht.sound i hi hs
      refine ⟨v, ?_, hk⟩
      obtain ⟨ent, hent, -⟩ := node?_eq_some hv
      rw [hnode', ite_eq_right (Nat.ne_of_lt (lt_top_of_nodes hwf hent))]
      exact hv
  · intro h v k hv hk
    rw [hnode'] at hv
    rw [HotImg.put_walk, HotImg.put_home]
    by_cases hh : h = st.top
    · rw [ite_eq_left hh] at hv
      obtain rfl := Option.some.inj hv
      have hk' : pack f a = k := Option.some.inj hk
      subst hk'
      refine ⟨d0, hd0, ?_, ?_⟩
      · rw [← hj, hself, hh]
      · intro e he
        exact hkeep _ (hnz e he)
    · rw [ite_eq_right hh] at hv
      obtain ⟨d, hd, hsl, hpre⟩ := ht.complete h v k hv hk
      have hb := handle_bounds hwf hv
      simp only [Handle] at hb hsl
      have hne : t.walk (t.home k) d ≠ j := by
        intro e
        rw [e, hz] at hsl
        omega
      refine ⟨d, hd, ?_, ?_⟩
      · rw [t.put_slot_ne hne]; exact hsl
      · intro e he
        exact hkeep _ (hpre e he)

/-- A hot table of another kind is kept when one node outside its kind is added and old nodes are kept. -/
theorem HotOK.add_other (ht : HotOK keyOf st t) {st' : Store}
    (hold : ∀ h v, st.node? h = some v → st'.node? h = some v)
    (hnew : ∀ h v, st'.node? h = some v → st.node? h = some v ∨ keyOf v = none) :
    HotOK keyOf st' t := by
  refine ⟨ht.lg_pos, ht.lg_le, ht.len, ht.count, ht.limit, ht.limit_lt, ?_, ?_⟩
  · intro i hi hs
    obtain ⟨v, hv, hk⟩ := ht.sound i hi hs
    exact ⟨v, hold _ _ hv, hk⟩
  · intro h v k hv hk
    rcases hnew h v hv with hv' | hn
    · exact ht.complete h v k hv' hk
    · rw [hn] at hk; exact absurd hk (by simp)

/-! ## The whole image, both outcomes -/

/-- The miss path's image: three arena words written at the old top, the top word advanced, one T_APP slot. -/
def missImg (img : StoreImg) (f a j : Nat) (w : BitVec 64) : StoreImg :=
  { img with
    ws := ((img.ws.set (img.top + 1) (pack f a)).set (img.top + 2) 0).set img.top w
    top := img.top + 3
    tapp := img.tapp.put j img.top }

theorem Grow.refl (img : StoreImg) : Grow img img := by
  exact ⟨rfl, fun _ _ => rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Grow.miss (img : StoreImg) (f a j : Nat) (w : BitVec 64) : Grow img (missImg img f a j w) := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [missImg, List.length_set]
  · intro m hm
    show (((img.ws.set (img.top + 1) (pack f a)).set (img.top + 2) 0).set img.top w).getD m 0 =
      img.ws.getD m 0
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
  · show img.top ≤ img.top + 3
    omega

/-- The image after the miss path stands for the store `mkApp` returns. -/
theorem StoreImgOK.miss_app {img : StoreImg} (hok : StoreImgOK st img) {f a : Nat}
    (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome)
    (hmiss : ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a))
    (hroom : st.top + 3 ≤ st.cap)
    {d0 : Nat} (hd0 : d0 < img.tapp.n) (hz : img.tapp.slot (img.tapp.walk (img.tapp.home (pack f a)) d0) = 0)
    (hnz : ∀ e, e < d0 → img.tapp.slot (img.tapp.walk (img.tapp.home (pack f a)) e) ≠ 0)
    (hlim : img.tapp.count < img.tapp.limit)
    {w : BitVec 64} (hw : HdrOK w (.e (.app f a)) (hdrOf st (.e (.app f a))) (st.resOf (.e (.app f a)))) :
    ∃ st', st.mkApp f a = some (st.top, st') ∧
      StoreImgOK st' (missImg img f a (img.tapp.walk (img.tapp.home (pack f a)) d0) w) := by
  have hwf := hok.wf
  obtain ⟨st', hst, hnodes, htop', hcap', hres⟩ := mkApp_miss_of_res hwf hmiss hroom
  obtain ⟨hwf', hX, -, -⟩ := ConLecheX86.Link.intern_spec (v := .e (.app f a)) hwf ⟨hf, ha⟩ hst
  refine ⟨st', hst, ?_⟩
  have htopimg := hok.top
  have hcap := hwf.cap_le
  have hold : ∀ h v, st.node? h = some v → st'.node? h = some v := fun _ _ hv => hX.node? hv
  have hnode' : ∀ h, st'.node? h = if h = st.top then some (.e (.app f a)) else st.node? h := by
    intro h
    unfold Store.node?
    rw [nodes_insert hnodes]
    split <;> rfl
  have hnew : ∀ (kf : Node → Option (BitVec 64)), kf (.e (.app f a)) = none →
      ∀ h v, st'.node? h = some v → st.node? h = some v ∨ kf v = none := by
    intro kf hkf h v hv
    rw [hnode'] at hv
    split at hv
    · obtain rfl := Option.some.inj hv
      exact Or.inr hkf
    · exact Or.inl hv
  refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ArenaOK _ (((img.ws.set (img.top + 1) (pack f a)).set (img.top + 2) 0).set img.top w)
    rw [htopimg]
    exact ArenaOK.insert_app hwf hok.arena hnodes hcap' hroom hres hw
  · show img.top + 3 = st'.top
    rw [htopimg, htop']
  · show img.limit = st'.cap
    rw [hcap']
    exact hok.limit
  · show HotOK keyApp _ (img.tapp.put _ img.top)
    rw [htopimg]
    exact HotOK.put_app hwf hok.tapp hmiss hnodes (by omega) hd0 hz hnz hlim
  · exact HotOK.add_other hok.tlam hold (hnew keyLam rfl)
  · exact HotOK.add_other hok.tpi hold (hnew keyPi rfl)

/-! ## A made node's cache word (`Fresh0`) -/

/-- A hit returns an old node: `Fresh0` asks nothing of it. -/
theorem Fresh0.of_lt {img img' : StoreImg} {h : Nat} (w : Nat) (hlt : h < img.top) : Fresh0 img img' h w :=
  fun hle => absurd hle (Nat.not_le.mpr hlt)

/-- The miss path writes 0 into word 2 of the node it makes at the old top. -/
theorem Fresh0.missImg {img : StoreImg} (hroom : img.top + 3 ≤ img.ws.length) (f a j : Nat) (w : BitVec 64) :
    Fresh0 img (missImg img f a j w) img.top 2 := fun _ => by
  show (((img.ws.set (img.top + 1) (pack f a)).set (img.top + 2) 0).set img.top w).getD (img.top + 2) 0 = 0
  rw [getD_set_ne (by omega), getD_set_self (by simp only [List.length_set]; omega)]

end ConLecheX86.Prove.Store
