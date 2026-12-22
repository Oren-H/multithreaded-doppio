import ConLecheX86.Prove.Store.Bits

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

/-- The three binary expression nodes with a hot table. -/
inductive Bin | app | lam | pi
  deriving DecidableEq

namespace Bin

/-- The node of kind `bk` with children `x`, `y`. -/
def node : Bin → Nat → Nat → NodeE
  | .app, x, y => .app x y
  | .lam, x, y => .lam x y
  | .pi, x, y => .forallE x y

/-- The key of the kind's table. -/
def key : Bin → Node → Option (BitVec 64)
  | .app => keyApp
  | .lam => keyLam
  | .pi => keyPi

/-- The kind's table in the image. -/
def tbl : Bin → StoreImg → HotImg
  | .app, i => i.tapp
  | .lam, i => i.tlam
  | .pi, i => i.tpi

/-- The image with the kind's table replaced. -/
def setTbl : Bin → StoreImg → HotImg → StoreImg
  | .app, i, t => { i with tapp := t }
  | .lam, i, t => { i with tlam := t }
  | .pi, i, t => { i with tpi := t }

theorem key_node (bk : Bin) (x y : Nat) : bk.key (.e (bk.node x y)) = some (pack x y) := by
  cases bk <;> rfl

theorem key_other {bk bk' : Bin} (h : bk' ≠ bk) (x y : Nat) : bk'.key (.e (bk.node x y)) = none := by
  cases bk <;> cases bk' <;> first | rfl | exact absurd rfl h

theorem key_eq_some (bk : Bin) {v : Node} {k : BitVec 64} (h : bk.key v = some k) :
    ∃ x y, v = .e (bk.node x y) ∧ pack x y = k := by
  cases bk <;>
  rcases v with ((_|_|_|_|⟨x, y⟩|⟨x, y⟩|⟨x, y⟩|_|_|_|_)|_|_|_|_) <;>
  first
    | exact ⟨x, y, rfl, by simpa [key, keyApp, keyLam, keyPi] using h⟩
    | simp [key, keyApp, keyLam, keyPi] at h

theorem key_isSome (bk : Bin) {v : Node} (h : (bk.key v).isSome = true) : ∃ x y, v = .e (bk.node x y) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨x, y, hv, -⟩ := bk.key_eq_some hk
  exact ⟨x, y, hv⟩

theorem fits (bk : Bin) (x y : Nat) : (Node.e (bk.node x y)).fits = true := by cases bk <;> rfl

theorem kidsOK (bk : Bin) {st : Store} {x y : Nat} (hx : (st.decodeE x).isSome) (hy : (st.decodeE y).isSome) :
    st.KidsOK (.e (bk.node x y)) := by
  cases bk <;> exact ⟨hx, hy⟩

end Bin

variable {st : Store}

/-! ## The children of a binary node -/

/-- The children of a live binary node are live handles below `2^32`. -/
theorem bin_kids_lt (bk : Bin) (hwf : st.WF) {h x y : Nat} (hv : st.node? h = some (.e (bk.node x y))) :
    1 ≤ x ∧ x < 2 ^ 32 ∧ 1 ≤ y ∧ y < 2 ^ 32 := by
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hv
  have hd := hwf.decodes h ent hent
  rw [hnode] at hd
  have hview : st.viewE? h = some (bk.node x y) := viewE?_some.mpr hv
  simp only [Store.Decodes] at hd
  rw [Store.decodeE, hview] at hd
  have hb := handle_bounds hwf hv
  simp only [Handle] at hb
  cases bk <;> simp only [Bin.node] at hd <;>
  (by_cases hf : x < h
   · by_cases ha : y < h
     · rw [dite_eq_left hf, dite_eq_left ha] at hd
       obtain ⟨hfs, has⟩ := isSome_opt2 hd
       obtain ⟨vf, hvf⟩ := live_of_decodeE hfs
       obtain ⟨va, hva⟩ := live_of_decodeE has
       have h1 := handle_bounds hwf hvf
       have h2 := handle_bounds hwf hva
       simp only [Handle] at h1 h2
       omega
     · rw [dite_eq_left hf, dite_eq_right ha] at hd; simp at hd
   · rw [dite_eq_right hf] at hd; simp at hd)

/-! ## The model's intern of a binary node -/

theorem bin_index_none (bk : Bin) (hwf : st.WF) {x y : Nat}
    (hmiss : ∀ h v, st.node? h = some v → bk.key v ≠ some (pack x y)) :
    st.index[Node.e (bk.node x y)]? = none := by
  cases hi : st.index[Node.e (bk.node x y)]? with
  | none => rfl
  | some h =>
    have hv := (hwf.index _ _).mp hi
    exact absurd (bk.key_node x y) (hmiss h _ hv)

/-! ## The arena after the miss path -/

/-! ## One hot table: hit, miss, put -/

variable {t : HotImg} {ws : List (BitVec 64)}

theorem HotOK.put_bin (bk : Bin) (hwf : st.WF) (ht : HotOK bk.key st t) {x y : Nat}
    {st' : Store} (hst' : st'.nodes = st.nodes.insert st.top ⟨.e (bk.node x y), hdrOf st (.e (bk.node x y))⟩)
    (htop : st.top < 2 ^ 32)
    {d0 : Nat} (hd0 : d0 < t.n) (hz : t.slot (t.walk (t.home (pack x y)) d0) = 0)
    (hnz : ∀ e, e < d0 → t.slot (t.walk (t.home (pack x y)) e) ≠ 0) (hlim : t.count < t.limit) :
    HotOK bk.key st' (t.put (t.walk (t.home (pack x y)) d0) st.top) := by
  obtain ⟨j, hj⟩ : ∃ j, j = t.walk (t.home (pack x y)) d0 := ⟨_, rfl⟩
  rw [← hj] at hz ⊢
  have hjn : j < t.n := by rw [hj]; exact HotImg.walk_lt _ _ _
  have hlen := ht.len
  have hjl : j < t.slots.length := by rw [hlen]; exact hjn
  have htop1 := hwf.top_pos
  have hself : (t.put j st.top).slot j = st.top := t.put_slot_self hjl htop
  have hnode' : ∀ h, st'.node? h = if h = st.top then some (.e (bk.node x y)) else st.node? h := by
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
      refine ⟨.e (bk.node x y), ?_, by rw [bk.key_node]; rfl⟩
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
      have hk' : pack x y = k := by rw [bk.key_node] at hk; exact Option.some.inj hk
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

/-! ## The whole image after the miss path -/

/-- The miss path's image for kind `bk`: three arena words written at the old top, the top word advanced, one
slot of the kind's table. -/
def missImgBin (bk : Bin) (img : StoreImg) (x y j : Nat) (w : BitVec 64) : StoreImg :=
  { bk.setTbl img ((bk.tbl img).put j img.top) with
    ws := ((img.ws.set (img.top + 1) (pack x y)).set (img.top + 2) 0).set img.top w
    top := img.top + 3 }

/-! ## The header word of a new binder node (lam, forallE) -/

/-- The binder range part of `hdrBin`. -/
def hdrRB (x y : BitVec 32) : BitVec 32 :=
  let p := if y &&& 4294901760#32 = 4294901760#32 then y &&& 4294901760#32
    else if BitVec.ult (y &&& 4294901760#32) 65536#32 = true then y &&& 4294901760#32
    else (y &&& 4294901760#32) - 65536#32
  if BitVec.ult p (x &&& 4294901760#32) = true then x &&& 4294901760#32 else p

theorem hdrP_toNat (y : BitVec 32) :
    (if y &&& 4294901760#32 = 4294901760#32 then y &&& 4294901760#32
      else if BitVec.ult (y &&& 4294901760#32) 65536#32 = true then y &&& 4294901760#32
      else (y &&& 4294901760#32) - 65536#32).toNat = 65536 * lbrPred (y.toNat / 65536 % 65536) := by
  have hM : (4294901760#32).toNat = 4294901760 := by decide
  have ey : (y &&& 4294901760#32).toNat = 65536 * (y.toNat / 65536 % 65536) := by
    rw [BitVec.toNat_and, hM, and_M]
  have hl : y.toNat / 65536 % 65536 < 65536 := Nat.mod_lt _ (by decide)
  generalize y.toNat / 65536 % 65536 = l at ey hl
  unfold lbrPred satLbr
  split
  · rename_i h
    have h' := congrArg BitVec.toNat h
    rw [ey, hM] at h'
    rw [ey, ite_eq_left (by omega : l = 65535)]
    omega
  · rename_i h
    have hne : l ≠ 65535 := by
      intro hl'
      apply h
      apply BitVec.eq_of_toNat_eq
      rw [ey, hM, hl']
    rw [ite_eq_right hne]
    split
    · rename_i h2
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, ey] at h2
      have h65 : (65536#32).toNat = 65536 := by decide
      rw [h65] at h2
      rw [ey]
      omega
    · rename_i h2
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, ey] at h2
      have h65 : (65536#32).toNat = 65536 := by decide
      rw [h65] at h2
      rw [BitVec.toNat_sub, ey, h65]
      omega

theorem hdrRB_toNat (x y : BitVec 32) :
    (hdrRB x y).toNat = 65536 * max (x.toNat / 65536 % 65536) (lbrPred (y.toNat / 65536 % 65536)) := by
  have hM : (4294901760#32).toNat = 4294901760 := by decide
  have ex : (x &&& 4294901760#32).toNat = 65536 * (x.toNat / 65536 % 65536) := by
    rw [BitVec.toNat_and, hM, and_M]
  have ep := hdrP_toNat y
  unfold hdrRB
  dsimp only
  generalize (if y &&& 4294901760#32 = 4294901760#32 then y &&& 4294901760#32
      else if BitVec.ult (y &&& 4294901760#32) 65536#32 = true then y &&& 4294901760#32
      else (y &&& 4294901760#32) - 65536#32) = p at ep ⊢
  split
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, ex, ep] at h
    rw [ex, Nat.max_def]
    split <;> omega
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, ex, ep] at h
    rw [ep, Nat.max_def]
    split <;> omega

theorem lbrPred_lt {l : Nat} (h : l < 65536) : lbrPred l < 65536 := by
  unfold lbrPred satLbr
  split <;> omega

end ConLecheX86.Prove.Store
