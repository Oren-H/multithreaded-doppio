import ConLecheX86.F2.Flush.Rehash.Stage2
import ConLecheX86.F2.Flush.Rehash.Write2
import ConLecheX86.F2.Store.BehindKeep

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-! ## The same nodes under tables that hold anything -/

/-- The same table area: base, size, limit and near places. What the slots and the count word hold is not said. -/
structure SameHot (t0 t : HotImg) : Prop where
  base : t.base = t0.base
  lg : t.lg = t0.lg
  limit : t.limit = t0.limit
  near : t.near = t0.near
  len : t.slots.length = t0.slots.length

/-- The same for T_GEN. -/
structure SameGen (t0 t : GenImg) : Prop where
  base : t.base = t0.base
  lg : t.lg = t0.lg
  limit : t.limit = t0.limit
  flg : t.flg = t0.flg
  len : t.slots.length = t0.slots.length

/-- **The same nodes**: the units below the store's top, the arena's length, top and limit, and the tables' areas are those
of `img0`, `g0`. Nothing is said of the units from the top on or of what the tables hold. -/
structure SameNodes2 (st : Store) (img0 img : StoreImg2) (g0 g : GenImg) : Prop where
  len : img.us.length = img0.us.length
  old : ∀ j, j < st.top → img.us.getD j 0 = img0.us.getD j 0
  top : img.top = img0.top
  limit : img.limit = img0.limit
  tapp : SameHot img0.tapp img.tapp
  tlam : SameHot img0.tlam img.tlam
  tpi : SameHot img0.tpi img.tpi
  tgen : SameGen g0 g
  keep : img.fl = img0.fl ∧ img.old = img0.old

theorem HotGeo.same {t0 t : HotImg} (h : HotGeo t0) (hs : SameHot t0 t) : HotGeo t := by
  have hn : t.n = t0.n := by unfold HotImg.n; rw [hs.lg]
  exact ⟨by rw [hs.lg]; exact h.lg_pos, by rw [hs.lg]; exact h.lg_le31, by rw [hs.len, hn]; exact h.len,
    by rw [hs.limit, hn]; exact h.limit_lt, by rw [hs.near, hn]; exact h.near_le⟩

theorem GenGeo.same {t0 t : GenImg} (h : GenGeo t0) (hs : SameGen t0 t) : GenGeo t := by
  have hn : t.n = t0.n := by unfold GenImg.n; rw [hs.lg]
  exact ⟨by rw [hs.lg]; exact h.lg_le31, by rw [hs.len, hn]; exact h.len, by rw [hs.limit, hn]; exact h.limit_lt,
    by rw [hs.lg]; exact h.lg_ge3, by rw [hs.base]; exact h.al8, by rw [hs.base, hn]; exact h.nowrap,
    by rw [hs.flg]; exact h.flg_ge3, by rw [hs.flg, hs.lg]; exact h.flg_le⟩

theorem ZeroOK2.same {st : Store} {img0 img : StoreImg2} {g0 g : GenImg} (h : ZeroOK2 img0 g0)
    (hs : SameNodes2 st img0 img g0 g) : ZeroOK2 img g where
  lg_app := by rw [hs.tapp.lg]; exact h.lg_app
  lg_lam := by rw [hs.tlam.lg]; exact h.lg_lam
  lg_pi := by rw [hs.tpi.lg]; exact h.lg_pi
  lg_gen := by rw [hs.tgen.lg]; exact h.lg_gen
  al_app := by rw [hs.tapp.base]; exact h.al_app
  al_lam := by rw [hs.tlam.base]; exact h.al_lam
  al_pi := by rw [hs.tpi.base]; exact h.al_pi
  al_gen := by rw [hs.tgen.base]; exact h.al_gen
  wrap_app := by unfold HotImg.n; rw [hs.tapp.base, hs.tapp.lg]; exact h.wrap_app
  wrap_lam := by unfold HotImg.n; rw [hs.tlam.base, hs.tlam.lg]; exact h.wrap_lam
  wrap_pi := by unfold HotImg.n; rw [hs.tpi.base, hs.tpi.lg]; exact h.wrap_pi
  wrap_gen := by unfold GenImg.n; rw [hs.tgen.base, hs.tgen.lg]; exact h.wrap_gen

/-- The arena stands for the store as long as the units below the top do. -/
theorem ArenaOK2.of_below {st : Store} {us us' : List (BitVec 32)} (hwf : st.WF2) (h : ArenaOK2 st us)
    (hlen : us'.length = us.length) (hag : ∀ j, j < st.top → us'.getD j 0 = us.getD j 0) : ArenaOK2 st us' where
  len := hlen.trans h.len
  unit0 := (hag 0 (by have := hwf.top_two; omega)).trans h.unit0
  unit1 := (hag 1 (by have := hwf.top_two; omega)).trans h.unit1
  node := fun q ent hq => by
    have hs := (hwf.span q ent hq).2
    have hp := Node.units_pos ent.node
    rw [hdrAt_congr (hag q (by simp only [Handle] at *; omega))]
    exact ⟨(h.node q ent hq).1,
      FieldsOK2.congr_in (fun c hc => hag (q + c) (by simp only [Handle] at *; omega)) (h.node q ent hq).2⟩
  fvr := fun q ent hq => ArenaOK2.fvr_old hwf.toWF h hag hq

/-- So do the units that T_GEN compares. -/
theorem PayloadOK2.of_below {st : Store} {us us' : List (BitVec 32)} (hwf : st.WF2) (h : PayloadOK2 st us)
    (hag : ∀ j, j < st.top → us'.getD j 0 = us.getD j 0) : PayloadOK2 st us' := by
  have hin : ∀ {q : Handle} {v : Node}, st.node? q = some v → (q : Nat) + v.units ≤ st.top := fun hv =>
    (BehindOK.end_units hwf hv).2
  have hu : ∀ j, j + 2 ≤ st.top → u64At us' j = u64At us j := fun j hj =>
    u64At_congr (hag j (by omega)) (hag (j + 1) (by omega))
  refine ⟨fun q v hv hf => ?_, fun q v hv hvar j hj => ?_, fun q n hv hn => ?_, fun q v hv => ?_⟩
  · have hs := hin hv
    have h4 := units_ge_four (small_false_of_fixed hf)
    rw [hu (q + 2) (by simp only [Handle] at *; omega)]
    refine ⟨(h.fixW2 q v hv hf).1, fun hk => ?_⟩
    have h8 := units_of_key3 hk
    rw [hu (q + 6) (by simp only [Handle] at *; omega)]
    exact (h.fixW2 q v hv hf).2 hk
  · have hs := hin hv
    have hc := chunk_in hvar hj
    rw [hu _ (by simp only [Handle] at *; omega)]
    exact h.key2 q v hv hvar j hj
  · have hs := hin hv
    have h8 := units_big hn
    rw [hu (q + 2) (by simp only [Handle] at *; omega), hu (q + 6) (by simp only [Handle] at *; omega)]
    exact h.bigLink2 q n hv hn
  · have hs := hin hv
    have hp := Node.units_pos v
    rw [hdrAt_congr (hag q (by simp only [Handle] at *; omega))]
    exact h.natBit2 q v hv

/-- The tiling reads the units below its end only. -/
theorem Tiles2.of_below {st : Store} {us us' : List (BitVec 32)} {a b : Nat} (h : Tiles2 st us a b)
    (hag : ∀ j, j < b → us'.getD j 0 = us.getD j 0) : Tiles2 st us' a b := by
  induction h with
  | refl a => exact .refl a
  | node a b ent he _ ih => exact .node a b ent he (ih hag)
  | pad a b hodd hn htag hr ih =>
    exact .pad a b hodd hn (by rw [hag a (by have := Tiles2.le hr; omega)]; exact htag) (ih hag)

/-- **What `cap_rehash` needs, from an image that was right**: the same nodes, the tables with anything in them. -/
theorem NodesOK2.same {st : Store} {img0 img : StoreImg2} {g0 g : GenImg} (h : GenImgsOK2 st img0 g0)
    (hs : SameNodes2 st img0 img g0 g) : NodesOK2 st img g := by
  have h0 := NodesOK2.of_imgs h
  exact ⟨⟨h.1.wf2, ArenaOK2.of_below h.1.wf2 h.1.arena hs.len hs.old, hs.top.trans h.1.top,
      hs.limit.trans h.1.limit, by rw [hs.keep.1, hs.top]; exact h.1.floor,
      fun q v hv hq => by rw [hs.keep.2]; exact h.1.tie q v hv (by rw [← hs.keep.1]; exact hq)⟩,
    ⟨h0.2.1.tapp.same hs.tapp, h0.2.1.tlam.same hs.tlam, h0.2.1.tpi.same hs.tpi, h0.2.1.tgen.same hs.tgen,
      by rw [hs.tapp.near, hs.tapp.limit]; exact h0.2.1.near_app⟩,
    PayloadOK2.of_below h.1.wf2 h.2.2 hs.old⟩

/-! ## The call -/

section Call

variable [XHost]

omit [XHost] in
/-- The store cut at its own top is a cut the contract admits. -/
theorem cutAt_top {st : Store} (hwf : st.WF2) : CutAt st st.top (cutTo st st.top) :=
  cutAt_cutTo2 hwf (fun q e hq _ => (hwf.span q e hq).2) (Nat.le_refl _)
    (Nat.le_trans (by decide) hwf.top_two)

/-- **The contract's `args` for the whole store**, tables, count words and the units from the top on being anything. -/
theorem rehash_again_args {st st' : Store} {img0 img : StoreImg2} {g0 g : GenImg} {sb : Nat} (ra rl rp : BitVec 64)
    (t : MachineData) (h : GenImgsOK2 st img0 g0) (hs : SameNodes2 st img0 img g0 g) (hz : ZeroOK2 img0 g0)
    (ht : TiledTo2 st img0.us st.top) (hsb : st.top ≤ sb) (hsb64 : sb < 2 ^ 64) (hcut : CutAt st st.top st') :
    capRehashC2.args { st := st, st' := st', img := img, g := g, P := st.top, sb := sb, ra := ra, rl := rl, rp := rp } t := by
  obtain ⟨ea, el, ep, eg⟩ := room_of_imgs2 h st.top
  refine ⟨NodesOK2.same h hs, hcut, Tiles2.of_below ht hs.old, hz.same hs, hsb, ?_, hsb64, h.1.wf2.top_two,
    ?_, ?_, ?_, ?_⟩
  · show st.top ≤ img.top
    rw [hs.top, h.1.top]; exact Nat.le_refl _
  · show _ ≤ img.tapp.limit
    rw [hs.tapp.limit]; exact ea
  · show _ ≤ img.tlam.limit
    rw [hs.tlam.limit]; exact el
  · show _ ≤ img.tpi.limit
    rw [hs.tpi.limit]; exact ep
  · show _ ≤ g.limit
    rw [hs.tgen.limit]; exact eg

end Call

/-! ## The arena is left as it was -/

/-- **No cache half holds a scratch handle**: the halves that the text looks at, of every node of the store, lie below the
scratch base `sb`. A half that is 0 does (the base is above the store's top). -/
structure CacheLow2 (st : Store) (sb : Nat) (us : List (BitVec 32)) : Prop where
  /-- both halves of word 2 of an expression node that is not 12 bytes -/
  e2 : ∀ (h : Handle) (n : NodeE), st.node? h = some (.e n) → (Node.e n).small = false →
    (us.getD (h + 4) 0).toNat < sb ∧ (us.getD (h + 5) 0).toNat < sb
  /-- the low half of word 2 of a level node -/
  l2 : ∀ (h : Handle) (l : NodeL), st.node? h = some (.l l) → (us.getD (h + 4) 0).toNat < sb
  /-- both halves of word 3 of a constant -/
  c3 : ∀ (h nm us0 : Handle), st.node? h = some (.e (.const nm us0)) →
    (us.getD (h + 6) 0).toNat < sb ∧ (us.getD (h + 7) 0).toNat < sb

/-- The key words of a chunk are all its words behind the first ones. -/
theorem chunk_words {v : Node} (hv : genVar v = true) : genOff v + 1 + (genKeyWords v).length = v.words := by
  rcases v with ((_|_|_|_|_|_|_|_|n|_|_)|_|us|_|x|b) <;> simp only [genVar, Bool.false_eq_true] at hv
  · simp only [decide_eq_true_eq] at hv
    have : ¬ n < 2 ^ 64 := by omega
    simp only [genOff, genKeyWords, List.length_cons, gen_limbList_length, Node.words, this, ite_false]
    omega
  · simp only [genOff, genKeyWords, List.length_cons, gen_pairs_length, Node.words]
    omega
  · simp only [genOff, genKeyWords, List.length_cons, Node.words]
    rw [gen_chunk8_length _ _ (Nat.le_refl _), gen_utf8Bytes_length]
    omega
  · simp only [genOff, genKeyWords, List.length_cons, Node.words]
    rw [gen_chunk8_length _ _ (Nat.le_refl _), Array.length_toList]
    show _ = 2 + (b.data.size + 7) / 8
    omega

/-- Equal words have equal halves. -/
theorem halves_of_u64At {us us' : List (BitVec 32)} {j : Nat} (h : u64At us' j = u64At us j) :
    us'.getD j 0 = us.getD j 0 ∧ us'.getD (j + 1) 0 = us.getD (j + 1) 0 := by
  unfold u64At at h
  have h1 := congrArg (BitVec.extractLsb' 0 32) h
  have h2 := congrArg (BitVec.extractLsb' 32 32) h
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at h1
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left] at h2
  exact ⟨h1, h2⟩

/-- The low half of a word is its first unit, the high half its second. -/
theorem u64At_halves (us : List (BitVec 32)) (j : Nat) :
    (u64At us j).toNat % 2 ^ 32 = (us.getD j 0).toNat ∧ (u64At us j).toNat / 2 ^ 32 = (us.getD (j + 1) 0).toNat := by
  refine ⟨u64At_low us j, ?_⟩
  unfold u64At
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (us.getD j 0).isLt, Nat.shiftLeft_eq]
  have h1 := (us.getD j 0).isLt
  omega

/-- A word whose two halves lie below the base is kept. -/
theorem WordCutF.keep {sb : Nat} {us us' : List (BitVec 32)} {j : Nat} (h : WordCutF sb (u64At us j) (u64At us' j))
    (h0 : (us.getD j 0).toNat < sb) (h1 : (us.getD (j + 1) 0).toNat < sb) :
    us'.getD j 0 = us.getD j 0 ∧ us'.getD (j + 1) 0 = us.getD (j + 1) 0 := by
  unfold WordCutF HalfCutF at h
  rw [(u64At_halves us j).1, (u64At_halves us j).2, (u64At_halves us' j).1, (u64At_halves us' j).2] at h
  exact ⟨BitVec.eq_of_toNat_eq (h.1.2 h0), BitVec.eq_of_toNat_eq (h.2.2 h1)⟩

/-- The same for the word of which the low half alone is looked at. -/
theorem WordCutFLo.keep {sb : Nat} {us us' : List (BitVec 32)} {j : Nat}
    (h : WordCutFLo sb (u64At us j) (u64At us' j)) (h0 : (us.getD j 0).toNat < sb) :
    us'.getD j 0 = us.getD j 0 ∧ us'.getD (j + 1) 0 = us.getD (j + 1) 0 := by
  unfold WordCutFLo HalfCutF at h
  rw [(u64At_halves us j).1, (u64At_halves us j).2, (u64At_halves us' j).1, (u64At_halves us' j).2] at h
  exact ⟨BitVec.eq_of_toNat_eq (h.1.2 h0), BitVec.eq_of_toNat_eq h.2⟩

/-- **Every unit of a node is kept.** -/
theorem ArenaCut2.node_eq {st : Store} {P sb : Nat} {us us' : List (BitVec 32)} (hA : ArenaCut2 st P sb us us')
    (hl : CacheLow2 st sb us) {h : Handle} {v : Node} (hv : st.node? h = some v) (hP : (h : Nat) + v.units ≤ P) :
    ∀ c, c < v.units → us'.getD (h + c) 0 = us.getD (h + c) 0 := by
  have h0 := hA.hdr h v hv
  cases hsm : v.small with
  | true =>
    have hu : v.units = 3 := by unfold Node.units; rw [hsm]; rfl
    obtain ⟨h1, h2⟩ := hA.kids h v hv hsm
    intro c hc
    rw [hu] at hc
    match c, hc with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
  | false =>
    have h1 := hA.hdrHi h v hv hsm
    obtain ⟨h2, h3⟩ := halves_of_u64At (hA.w1 h v hv hsm)
    have hrest : ∀ c, 4 ≤ c → c < v.units → us'.getD (h + c) 0 = us.getD (h + c) 0 := by
      by_cases hvar : genVar v = true ∧ genOff v = 0
      ·
        intro c h4 hc
        rw [units_not_small hsm, ← chunk_words hvar.1, hvar.2] at hc
        have hk := halves_of_u64At (hA.chunk h v hv hvar.1 ((c - 2) / 2) (by omega))
        rw [hvar.2] at hk
        rcases Nat.mod_two_eq_zero_or_one c with hp | hp
        · rw [show h + 2 * (0 + 1 + (c - 2) / 2) = h + c from
            congrArg (h + ·) (show 2 * (0 + 1 + (c - 2) / 2) = c by omega)] at hk; exact hk.1
        · rw [show h + 2 * (0 + 1 + (c - 2) / 2) + 1 = h + c from
            congrArg (h + ·) (show 2 * (0 + 1 + (c - 2) / 2) + 1 = c by omega)] at hk; exact hk.2
      · have hsix : ∀ {k : Nat}, v.units = 6 → us'.getD (h + 4) 0 = us.getD (h + 4) 0 ∧
            us'.getD (h + 4 + 1) 0 = us.getD (h + 4 + 1) 0 → 4 ≤ k → k < v.units →
            us'.getD (h + k) 0 = us.getD (h + k) 0 := by
          intro k hu h45 h4 hk
          rw [hu] at hk
          rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl
          · exact h45.1
          · exact h45.2
        have height : ∀ {k : Nat}, v.units = 8 → us'.getD (h + 4) 0 = us.getD (h + 4) 0 ∧
            us'.getD (h + 4 + 1) 0 = us.getD (h + 4 + 1) 0 → us'.getD (h + 6) 0 = us.getD (h + 6) 0 ∧
            us'.getD (h + 6 + 1) 0 = us.getD (h + 6 + 1) 0 → 4 ≤ k → k < v.units →
            us'.getD (h + k) 0 = us.getD (h + k) 0 := by
          intro k hu h45 h67 h4 hk
          rw [hu] at hk
          rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl
          · exact h45.1
          · exact h45.2
          · exact h67.1
          · exact h67.2
        have hexp : ∀ n, v = .e n → us'.getD (h + 4) 0 = us.getD (h + 4) 0 ∧
            us'.getD (h + 4 + 1) 0 = us.getD (h + 4 + 1) 0 := by
          intro n hn
          subst hn
          have h6 := units_ge_six_e hsm
          have hlow := hl.e2 h n hv hsm
          exact WordCutF.keep ((hA.nodes h).cache2 n hv hsm (by simp only [Handle] at *; omega)) hlow.1 hlow.2
        intro c h4 hc
        rcases v with (n | l | hs | nm | x | b)
        · have h45 := hexp n rfl
          cases n with
          | const nm us0 =>
            have hlow := hl.c3 h nm us0 hv
            have hu := units_const nm us0
            exact height hu h45 (WordCutF.keep ((hA.nodes h).cache3 nm us0 hv
              (by simp only [Handle] at *; omega)) hlow.1 hlow.2) h4 hc
          | letE t w b => exact height rfl h45 (halves_of_u64At (hA.w3 h _ hv rfl)) h4 hc
          | proj sn i e => exact height rfl h45 (halves_of_u64At (hA.w3 h _ hv rfl)) h4 hc
          | natLit n =>
            by_cases hn : n < 2 ^ 64
            · exact hsix (by simp [Node.units, Node.small, Node.words, hn]) h45 h4 hc
            · have hn' : 2 ^ 64 ≤ n := by omega
              have hvr : genVar (.e (.natLit n)) = true := by simp [genVar, hn']
              have h67 := halves_of_u64At (hA.big h n hv hn')
              by_cases h8 : c < 8
              · rcases (by omega : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) with rfl | rfl | rfl | rfl
                · exact h45.1
                · exact h45.2
                · exact h67.1
                · exact h67.2
              · rw [units_not_small hsm, ← chunk_words hvr] at hc
                have ho : genOff (.e (.natLit n)) = 3 := rfl
                rw [ho] at hc
                have hk := halves_of_u64At (hA.chunk h _ hv hvr ((c - 8) / 2) (by omega))
                rw [ho] at hk
                rcases Nat.mod_two_eq_zero_or_one c with hp | hp
                · rw [show h + 2 * (3 + 1 + (c - 8) / 2) = h + c from
            congrArg (h + ·) (show 2 * (3 + 1 + (c - 8) / 2) = c by omega)] at hk; exact hk.1
                · rw [show h + 2 * (3 + 1 + (c - 8) / 2) + 1 = h + c from
            congrArg (h + ·) (show 2 * (3 + 1 + (c - 8) / 2) + 1 = c by omega)] at hk; exact hk.2
          | app f a => cases hsm
          | lam f a => cases hsm
          | forallE f a => cases hsm
          | bvar i => exact hsix rfl h45 h4 hc
          | fvar i ty => exact hsix rfl h45 h4 hc
          | sort u => exact hsix rfl h45 h4 hc
          | strLit x => exact hsix rfl h45 h4 hc
        · have hu := units_l l
          exact hsix hu (WordCutFLo.keep ((hA.nodes h).cache2lo l hv (by simp only [Handle] at *; omega))
            (hl.l2 h l hv)) h4 hc
        · exact absurd ⟨rfl, rfl⟩ hvar
        · have h45 := halves_of_u64At (hA.decl h nm hv)
          cases nm with
          | anonymous => exact hsix rfl h45 h4 hc
          | str p x => exact hsix rfl h45 h4 hc
          | num p k => exact height rfl h45 (halves_of_u64At (hA.w3 h _ hv rfl)) h4 hc
        · exact absurd ⟨rfl, rfl⟩ hvar
        · exact absurd ⟨rfl, rfl⟩ hvar
    intro c hc
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ 4 ≤ c) with rfl | rfl | rfl | rfl | h4
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact hrest c h4 hc

/-- **The arena is the same list**: every unit of a node by `node_eq`; a pad stands right behind a node of three units,
where the unit is 0 (`BehindOK`), and a 0 stays; the units from the bound on are never written. -/
theorem ArenaCut2.us_eq {st : Store} {sb : Nat} {us us' : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us)
    (hb : BehindOK st us) (ht : TiledTo2 st us st.top) (hsb : st.top ≤ sb) (hl : CacheLow2 st sb us)
    (hA : ArenaCut2 st st.top sb us us') : us' = us := by
  have hzero : ∀ j, j < st.top → us.getD j 0 = 0 → us'.getD j 0 = us.getD j 0 := by
    intro j hj h0
    rcases hA.low j hj with h1 | ⟨-, h2⟩
    · exact BitVec.eq_of_toNat_eq h1
    · rw [h0] at h2
      have := hwf.top_two
      simp at h2; omega
  have key : ∀ {a b : Nat}, Tiles2 st us a b → b = st.top →
      (a % 2 = 1 → ∃ (y : Handle) (w : Node), st.node? y = some w ∧ w.small = true ∧ y + 3 = a) →
      ∀ j, a ≤ j → j < b → us'.getD j 0 = us.getD j 0 := by
    intro a b hab
    induction hab with
    | refl a => intro _ _ j h1 h2; omega
    | node a b ent he hr ih =>
      intro hbt hodd j h1 h2
      have hv : st.node? a = some ent.node := by unfold Store.node?; rw [he]; rfl
      by_cases hj : j < a + ent.node.units
      · have hs := (hwf.span a ent he).2
        have := ArenaCut2.node_eq hA hl hv hs (j - a) (by omega)
        rw [show a + (j - a) = j by omega] at this
        exact this
      · refine ih hbt (fun ho => ?_) j (by omega) h2
        cases hsm : ent.node.small with
        | true =>
          have hu : ent.node.units = 3 := by unfold Node.units; rw [hsm]; rfl
          exact ⟨a, ent.node, hv, hsm, by rw [hu]⟩
        | false =>
          have h1 := hwf.parity a ent he hsm
          have h2 := Node.units_even hsm
          simp only [Handle] at *; omega
    | pad a b ho hn htag hr ih =>
      intro hbt hodd j h1 h2
      by_cases hj : j = a
      · subst hj
        obtain ⟨y, w, hw, hsm, hy⟩ := hodd ho
        have hu : w.units = 3 := by unfold Node.units; rw [hsm]; rfl
        have hlt : y + w.units < st.top := by rw [hu]; simp only [Handle] at *; omega
        rcases hb.lets y w hw (Or.inl hsm) hlt with ⟨w', hw'⟩ | ⟨h0, -⟩
        · rw [hu, hy] at hw'
          unfold Store.node? at hw'
          rw [hn] at hw'
          cases hw'
        · rw [hu, hy] at h0
          exact hzero j (by omega) h0
      · exact ih hbt (fun ho' => by omega) j (by omega) h2
  have hall : ∀ j, us'.getD j 0 = us.getD j 0 := by
    intro j
    have h2 := hwf.top_two
    rcases Nat.lt_or_ge j 2 with hj | hj
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact hzero 0 (by omega) har.unit0
      · exact hzero 1 (by omega) har.unit1
    · rcases Nat.lt_or_ge j st.top with hj' | hj'
      · exact key ht rfl (by omega) j hj hj'
      · exact hA.high j hj'
  apply List.ext_getElem hA.len
  intro j h1 h2
  have := hall j
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at this
  exact this

/-! ## The post -/

/-- A cut at the store's own top keeps every node and adds none. -/
theorem CutAt.node_top {st st' : Store} (hwf : st.WF2) (hc : CutAt st st.top st') (h : Nat) :
    st'.nodes[h]? = st.nodes[h]? := by
  rcases Nat.lt_or_ge h st.top with hh | hh
  · exact hc.nodes_below h hh
  · rw [hc.nodes_above h hh]
    cases hq : st.nodes[h]? with
    | none => rfl
    | some e =>
      have h1 := (hwf.span h e hq).2
      have h2 := Node.units_pos e.node
      simp only [Handle] at *; omega

/-- The unit invariant of a cut at the store's own top. -/
theorem CutAt.wf2_top {st st' : Store} (hwf : st.WF2) (hc : CutAt st st.top st') : st'.WF2 where
  top_two := by rw [hc.top]; exact hwf.top_two
  top_le := by rw [hc.top, hc.cap]; exact hwf.top_le
  cap_le := by rw [hc.cap]; exact hwf.cap_le
  span := fun h ent he => by rw [hc.top]; exact hwf.span h ent ((CutAt.node_top hwf hc h).symm.trans he)
  apart := fun h₁ e₁ h₂ e₂ he₁ he₂ hlt => hwf.apart h₁ e₁ h₂ e₂ ((CutAt.node_top hwf hc h₁).symm.trans he₁)
    ((CutAt.node_top hwf hc h₂).symm.trans he₂) hlt
  parity := fun h ent he hs => hwf.parity h ent ((CutAt.node_top hwf hc h).symm.trans he) hs
  decodes := hc.wf.decodes
  fits := hc.wf.fits
  hdr := hc.wf.hdr
  index := hc.wf.index

/-- **The image is right again.** From an image that was right (`h`), the same nodes under tables that hold anything
(`hs`), no scratch handle in the nodes' cache halves (`hl`), and the contract's post at `P = st.top` (`hpost`, its pure
part word for word): the call has changed no unit; the image it leaves stands for the store itself and for the cut store
that the contract names; and it has only grown from the image that was right. -/
theorem rehash_again_post {st st' : Store} {img0 img img' : StoreImg2} {g0 g g' : GenImg} {sb : Nat}
    (h : GenImgsOK2 st img0 g0) (hs : SameNodes2 st img0 img g0 g) (ht : TiledTo2 st img0.us st.top)
    (hsb : st.top ≤ sb) (hl : CacheLow2 st sb img0.us) (hcut : CutAt st st.top st')
    (hpost : TablesCut2 st' img img' g g' ∧ ArenaCut2 st' st.top sb img.us img'.us ∧ ArenaOK2 st' img'.us ∧
      PayloadOK2 st' img'.us ∧ img'.top = img.top ∧ img'.limit = img.limit) :
    img'.us = img.us ∧ GenImgsOK2 st img' g' ∧ GenImgsOK2 st' img' g' ∧ Grow2 img0 img' := by
  obtain ⟨hT, hA, har', hpay', htop, hlim⟩ := hpost
  have hwf := h.1.wf2
  have hn : ∀ q : Handle, st'.node? q = st.node? q := fun q => by
    unfold Store.node?; rw [CutAt.node_top hwf hcut q]
  have har : ArenaOK2 st img.us := ArenaOK2.of_below hwf h.1.arena hs.len hs.old
  have hbe : BehindOK st img.us := h.1.behind.congr (fun _ => rfl) rfl hs.len hs.old
  have hin : ∀ {q : Handle} {v : Node}, st.node? q = some v → ∀ c, c < v.units →
      img.us.getD (q + c) 0 = img0.us.getD (q + c) 0 := fun hv c hc =>
    hs.old _ (by have := (BehindOK.end_units hwf hv).2; simp only [Handle] at *; omega)
  have hl' : CacheLow2 st sb img.us := by
    refine ⟨fun q n hv hsm => ?_, fun q l hv => ?_, fun q nm us0 hv => ?_⟩
    · have h6 := units_ge_six_e hsm
      rw [hin hv 4 (by omega), hin hv 5 (by omega)]; exact hl.e2 q n hv hsm
    · have h6 := units_l l
      rw [hin hv 4 (by omega)]; exact hl.l2 q l hv
    · have h8 := units_const nm us0
      rw [hin hv 6 (by omega), hin hv 7 (by omega)]; exact hl.c3 q nm us0 hv
  have hus : img'.us = img.us :=
    ArenaCut2.us_eq hwf har hbe (Tiles2.of_below ht hs.old) hsb hl' (hA.congr hn)
  have hbe' : BehindOK st img'.us := by rw [hus]; exact hbe
  have htop' : img'.top = st.top := by rw [htop, hs.top, h.1.top]
  have hlim' : img'.limit = st.cap := by rw [hlim, hs.limit, h.1.limit]
  have hT' : TablesCut2 st img img' g g' := hT.congr hn
  have hk : img'.fl = img0.fl ∧ img'.old = img0.old := ⟨hT.keep.1.trans hs.keep.1, hT.keep.2.trans hs.keep.2⟩
  have hfl : img'.fl ≤ img'.top := by rw [hk.1, htop', ← h.1.top]; exact h.1.floor
  have hti : ∀ (q : Handle) (v : Node), st.node? q = some v → q < img'.fl → img'.old.node? q = some v := fun q v hv hq => by
    rw [hk.2]; exact h.1.tie q v hv (by rw [← hk.1]; exact hq)
  refine ⟨hus, ⟨⟨hwf, by rw [hus]; exact har, htop', hlim', hT'.tapp, hT'.tlam, hT'.tpi, hbe', hfl, hti⟩, hT'.tgen,
      by rw [hus]; exact PayloadOK2.of_below hwf h.2.2 hs.old⟩,
    ⟨⟨CutAt.wf2_top hwf hcut, har', by rw [htop', hcut.top], by rw [hlim', hcut.cap], hT.tapp, hT.tlam, hT.tpi,
      hbe'.congr hn hcut.top rfl (fun _ _ => rfl), hfl, fun q v hv hq => hti q v ((hn q).symm.trans hv) hq⟩, hT.tgen, hpay'⟩, ?_⟩
  exact
    { len := by rw [hus]; exact hs.len
      old := fun j hj => by rw [hus]; exact hs.old j (by rw [← h.1.top]; exact hj)
      top := by rw [htop', h.1.top]; exact Nat.le_refl _
      tabs := ⟨hT.base_app.1.trans hs.tapp.base, hT.base_app.2.trans hs.tapp.lg, hT.base_lam.1.trans hs.tlam.base,
        hT.base_lam.2.trans hs.tlam.lg, hT.base_pi.1.trans hs.tpi.base, hT.base_pi.2.trans hs.tpi.lg⟩
      keep := hk }

end ConLecheX86.F2.Flush.Rehash
