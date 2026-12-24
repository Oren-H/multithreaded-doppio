-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F11.Blk.InstallIBMem
import ConLecheX86.Prove.F11.Blk.InstallIBModel
import ConLecheX86.Prove.F11.Blk.InstallIBFrame
import ConLecheX86.Compose.Bridge.Ovl

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.IIns

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk

/-! ## Helpers -/

/-- Three separating existentials and a pure fact of a memory assertion, opened. -/
theorem cgb_sat_ex3p {α β γ : Type} {φ : α → β → γ → Prop} {A : α → β → γ → SepProp} {mm : Mem 64}
    (h : mm ⊨ (∃∗ x, ∃∗ y, ∃∗ z, ⌜φ x y z⌝ ∗ A x y z)) : ∃ x y z, φ x y z ∧ mm ⊨ A x y z := by
  obtain ⟨x, y, z, hh, hp, hk⟩ := sat_ex3 h
  rw [pure_sepConj] at hp
  exact ⟨x, y, z, hp.1, hh, hp.2, hk⟩

/-- **Two records of the chunks at one address agree on their first word**. -/
theorem cgb_ro_agree0 {R : RO} {a : BitVec 64} {e e' : List (BitVec 64)} (he : InRO R a e)
    (he' : InRO R a e') (h0 : 0 < e.length) (h0' : 0 < e'.length) {F : SepProp} {m : Mem 64}
    (hm : m ⊨ ROCells R ∗ F) : e.getD 0 0#64 = e'.getD 0 0#64 := by
  have hm1 : m ⊨ (a ↦₆₄ᵣ* e) ∗ ((a ↦₆₄ᵣ* e') ∗ (ROCells R ∗ F)) := by
    refine Satisfies.mono ?_ hm
    refine SepProp.entails_trans (sepConj_mono_left (ro_take he)) ?_
    refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take he'))) ?_
    xent
  have hk0 : (a - a).toNat = 0 := by rw [BitVec.sub_self]; rfl
  have r1 := MemRd.of_words64RO_in (P := (a ↦₆₄ᵣ* e) ∗ ((a ↦₆₄ᵣ* e') ∗ (ROCells R ∗ F))) (ws := e) (off := 0)
    (SepProp.entails_refl _) hk0 rfl h0
  have r2 := MemRd.of_words64RO_in (P := (a ↦₆₄ᵣ* e) ∗ ((a ↦₆₄ᵣ* e') ∗ (ROCells R ∗ F))) (ws := e') (off := 0)
    (F := (a ↦₆₄ᵣ* e) ∗ (ROCells R ∗ F)) (by xent) hk0 rfl h0'
  obtain ⟨i1, h1, e1⟩ := r1 m hm1
  obtain ⟨i2, h2, e2⟩ := r2 m hm1
  rw [h1] at h2
  cases h2
  exact e1.symm.trans e2

/-- **Two records of the chunks at one address agree on every word both have.** -/
theorem cgb_ro_agree {R : RO} {a : BitVec 64} {e e' : List (BitVec 64)} {j : Nat} (he : InRO R a e)
    (he' : InRO R a e') (hj : j < e.length) (hj' : j < e'.length) {F : SepProp} {m : Mem 64}
    (hm : m ⊨ ROCells R ∗ F) : e.getD j 0#64 = e'.getD j 0#64 := by
  have := cgb_ro_agree0 (inRO_word he hj) (inRO_word he' hj') (by simp) (by simp) hm
  simpa using this

/-- A callee whose model is `pure ()` leaves the model state as it was. -/
theorem cgb_pure_ok {v : Unit} {σ σ' : RState} (h : (pure () : RM Unit) σ = .ok (v, σ')) : σ' = σ := by
  change Except.ok ((), σ) = Except.ok (v, σ') at h
  cases h; rfl

/-- The give-up's frame absorbs what lies in front of it. -/
theorem cgb_any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- A copy of a record of the chunks, the chunks staying whole. -/
theorem cgb_ro_eq {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    ROCells R = ROCells R ∗ (a ↦₆₄ᵣ* rec) :=
  SepProp.Entails.antisymm (ro_take h) (ro_give h)

/-- A NAME handle that decodes is a NAME node. -/
theorem cgb_live_N {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) :
    ∃ v, st.node? h = some (.n v) := by
  have hne : st.viewN? h ≠ none := by
    intro h0
    rw [Store.decodeN, h0] at hd
    simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

/-- `pushAll` puts the constants on the overlay, the last one in front. -/
theorem cgb_pushAll_ovl : ∀ (L : List CInfoH) (V : EnvV), (EnvV.pushAll L V).ovl = L.reverse ++ V.ovl
  | [], _ => rfl
  | c :: L, V => by
    show (EnvV.pushAll L (V.push c)).ovl = _
    rw [cgb_pushAll_ovl L (V.push c)]
    simp [EnvV.push, EnvV.pushOvl]

/-- `mapM` in a state-and-error monad keeps the length. -/
theorem cgb_mapM_length {α β σ ε : Type} (f : α → StateT σ (Except ε) β) (l : List α) {s s1 : σ}
    {vs : List β} (h : l.mapM f s = .ok (vs, s1)) : vs.length = l.length := by
  induction l generalizing s vs with
  | nil =>
    simp only [List.mapM_nil, Pure.pure, StateT.pure] at h
    cases h; rfl
  | cons a l ih =>
    simp only [List.mapM_cons, bind, StateT.bind, Pure.pure, StateT.pure, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i q hq
        cases h
        simp only [List.length_cons, ih hq]

/-- The formers' prefix of `n ≤ p.k` members makes `n` constants. -/
theorem cgb_formers_len {σ : Type} [IndCtx σ] {p : BlockShape} {isRec : Bool} {n : Nat} {s s1 : σ}
    {fs : List CInfoH} (h : @formersTake σ _ p isRec n s = .ok (fs, s1)) (hn : n ≤ p.k) : fs.length = n := by
  unfold formersTake at h
  rw [cgb_mapM_length _ _ h]
  simp only [List.length_take, List.length_zipIdx, List.length_map]
  simp only [BlockShape.k] at hn
  omega

/-- The constructors' descriptors of a list of groups, counted. -/
theorem cgb_flat_len (nP : Nat) : ∀ (G : List (Handle × List (CValH × Nat))),
    (G.flatMap fun g => g.2.map fun c => CInfoH.ctorInfo c.1 nP c.2 g.1).length =
      (G.map fun g => g.2.length).sum
  | [] => rfl
  | g :: G => by simp [List.flatMap_cons, cgb_flat_len nP G]

theorem cgb_numCtorsOf : ∀ (L : List MemberShape),
    numCtorsOf L = ((L.map fun ms => (ms.cvT.name, ms.ctors)).map fun g => g.2.length).sum
  | [] => rfl
  | ms :: L => by simp [numCtorsOf, cgb_numCtorsOf L]

/-- A prefix of the groups has at most the block's constructors. -/
theorem cgb_ctorsTake_le (p : BlockShape) (n : Nat) : (ctorsTake p n).length ≤ p.numCtors := by
  have h1 : (blockCtors p).length = p.numCtors := by
    unfold blockCtors
    rw [cgb_flat_len]
    unfold BlockShape.numCtors BlockShape.ctorGroups
    rw [cgb_numCtorsOf]
  have h2 : (blockCtors p).length = (ctorsTake p n).length +
      ((p.ctorGroups.drop n).flatMap fun g => g.2.map fun c => CInfoH.ctorInfo c.1 p.nP c.2 g.1).length := by
    unfold blockCtors ctorsTake
    rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
  omega

theorem cgb_groupTake_len (p : BlockShape) {mi ci : Nat} (h : ci ≤ ctorsOf p mi) :
    (groupTake p mi ci).length = ci := by
  unfold groupTake
  rw [List.length_map, List.length_take]
  unfold ctorsOf at h
  omega

/-- The groups before member `mi` and member `mi`'s own fit in the block's constructors. -/
theorem cgb_ctors_bound (p : BlockShape) {mi : Nat} (hmi : mi < p.k) :
    (ctorsTake p mi).length + ctorsOf p mi ≤ p.numCtors := by
  have := cgb_ctorsTake_le p (mi + 1)
  rw [ctorsTake_succ p hmi, List.length_append, cgb_groupTake_len p (Nat.le_refl _)] at this
  exact this

/-- The DL words as the words below descriptor `i`, descriptor `i` and the words above it. -/
theorem cgb_dws_eq (dws : List (BitVec 64)) (i : Nat) :
    dws = dws.take (1 + 8 * i) ++ dlDesc dws i ++ dws.drop (9 + 8 * i) := by
  have h1 : dws.drop (9 + 8 * i) = (dws.drop (1 + 8 * i)).drop 8 := by
    rw [List.drop_drop]
    first | rfl | (congr 1; omega)
  unfold dlDesc
  rw [h1, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- **The cells of the DL words, descriptor `i` apart.** -/
theorem cgb_dl_split3 (dl : BitVec 64) (A B C : List (BitVec 64)) (i : Nat) (hA : A.length = 1 + 8 * i)
    (hB : B.length = 8) :
    (dl ↦₆₄* (A ++ B ++ C)) = (dl ↦₆₄* A) ∗ (((dl + BitVec.ofNat 64 (8 + 64 * i)) ↦₆₄* B) ∗
      ((dl + BitVec.ofNat 64 (72 + 64 * i)) ↦₆₄* C)) := by
  rw [words64_append dl (A ++ B) C, words64_append dl A B, sepConj_assoc, List.length_append, hA, hB,
    show 8 * (1 + 8 * i) = 8 + 64 * i by omega, show 8 * (1 + 8 * i + 8) = 72 + 64 * i by omega]

theorem cgb_dlDesc_len (dws : List (BitVec 64)) (i : Nat) (h : 9 + 8 * i ≤ dws.length) :
    (dlDesc dws i).length = 8 := by
  simp only [dlDesc, List.length_take, List.length_drop]
  omega

theorem cgb_take_len (dws : List (BitVec 64)) (i : Nat) (h : 9 + 8 * i ≤ dws.length) :
    (dws.take (1 + 8 * i)).length = 1 + 8 * i := by
  simp only [List.length_take]
  omega

theorem cgb_len8 {l : List (BitVec 64)} (h : l.length = 8) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64, l = [w0, w1, w2, w3, w4, w5, w6, w7] := by
  match l, h with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩

/-- Word 0 of the DL words (the count) is not touched by a descriptor's write. -/
theorem cgb_splice_getD0 (dws nw : List (BitVec 64)) (i : Nat) (hn : nw.length = 8)
    (hlen : 9 + 8 * i ≤ dws.length) :
    (dws.take (1 + 8 * i) ++ nw ++ dws.drop (9 + 8 * i)).getD 0 0#64 = dws.getD 0 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, splice_getElem? dws nw i hn hlen]
  simp only [show 0 < 1 + 8 * i by omega, ↓reduceIte]

/-- The DL words' cells, descriptor `i` apart (`cgb_dws_eq` and `cgb_dl_split3`). -/
theorem cgb_dl_open (dl : BitVec 64) (dws : List (BitVec 64)) (i : Nat) (h : 9 + 8 * i ≤ dws.length) :
    (dl ↦₆₄* dws) = (dl ↦₆₄* dws.take (1 + 8 * i)) ∗ (((dl + BitVec.ofNat 64 (8 + 64 * i)) ↦₆₄* dlDesc dws i) ∗
      ((dl + BitVec.ofNat 64 (72 + 64 * i)) ↦₆₄* dws.drop (9 + 8 * i))) := by
  exact (congrArg (fun l => dl ↦₆₄* l) (cgb_dws_eq dws i)).trans
    (cgb_dl_split3 dl _ _ _ i (cgb_take_len dws i h) (cgb_dlDesc_len dws i h))

/-- The next MS entry. -/
theorem cgb_msAddr_succ (hdr : List (BitVec 64)) (mi : Nat) : MsAddr hdr mi + 40#64 = MsAddr hdr (mi + 1) := by
  unfold MsAddr
  rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, wr_ofs_add,
    show 40 * mi + 40 = 40 * (mi + 1) by omega]

/-- The next CS entry. -/
theorem cgb_csAddr_succ (hdr e : List (BitVec 64)) (ci : Nat) : CsAddr hdr e ci + 24#64 = CsAddr hdr e (ci + 1) := by
  unfold CsAddr
  rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, wr_ofs_add,
    show 24 * ci + 24 = 24 * (ci + 1) by omega]

/-- The common data of a constant stay live as the store grows. -/
theorem cgb_cvLiveN_ext {st st' : Store} (hx : st.Ext st') {cv : CValH} (h : CVLiveN st cv) :
    CVLiveN st' cv :=
  ⟨CVLive.ext hx h.1, Leaf.LiveNm.ext hx h.2.1, fun n hn => Leaf.LiveNm.ext hx (h.2.2 n hn)⟩

/-- A pure fact beside the memory assertion, taken into the context. -/
theorem cgb_wpS_pure [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} (h : φ → wpS p Q E s M) : wpS p Q E s (fun m => φ ∧ M m) :=
  fun m hm => h hm.1 m hm.2

theorem cgb_putW2_lo (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v)).toNat = u.toNat := by
  have h1 := toNat_putW w 0 .W32 u (by decide)
  have h2 := toNat_putW (putW w 0 .W32 u) 4 .W32 v (by decide)
  have hu := u.isLt
  have hv := v.isLt
  have hy := (putW w 0 Width.W32 u).isLt
  have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [BitVec.toNat_setWidth, h2]
  omega

theorem cgb_putW2_hi (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v >>> 32)).toNat = v.toNat := by
  have h1 := toNat_putW w 0 .W32 u (by decide)
  have h2 := toNat_putW (putW w 0 .W32 u) 4 .W32 v (by decide)
  have hu := u.isLt
  have hv := v.isLt
  have hy := (putW w 0 Width.W32 u).isLt
  have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h2, Nat.shiftRight_eq_div_pow]
  omega

theorem cgb_lo32_desc (d0 w : BitVec 64) (rest : List (BitVec 64)) (u v : BitVec 32) :
    (lo32 (d0 :: putW (putW w 0 .W32 u) 4 .W32 v :: rest) 1).toNat = u.toNat := cgb_putW2_lo w u v

theorem cgb_hi32_desc (d0 w : BitVec 64) (rest : List (BitVec 64)) (u v : BitVec 32) :
    (hi32 (d0 :: putW (putW w 0 .W32 u) 4 .W32 v :: rest) 1).toNat = v.toNat := cgb_putW2_hi w u v

theorem cgb_or_shl_toNat {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    ((a <<< 32) ||| b).toNat = 2 ^ 32 * a.toNat + b.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt hb]

theorem cgb_zext_toNat (u : BitVec 32) : (BitVec.setWidth 64 u).toNat = u.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := u.isLt; omega)

/-- **The CTOR descriptor `b4` writes** (words 0..7 as the stores leave them) is `DescAtG` of the constructor: kind
5, name and type from the CS entry's word 0, the level list from its word 2 (a BLOCK list), the parameter count
from the SHAPE header's word 1 high half and the field count from the CS entry's word 1 low half, the inductive's
name from the MS entry's word 0. -/
theorem cgb_desc_ctor {b : Blk} {R : RO} {cw hdr e : List (BitVec 64)} {w1 : BitVec 64} {cv : CValH}
    {nP nF T : Nat} (hcn : (lo32 cw 0).toNat = cv.name) (hct : (hi32 cw 0).toNat = cv.type)
    (hcf : (lo32 cw 1).toNat = nF) (hcl : b.LpsL (cw.getD 2 0#64) cv.lps) (hnp : (hi32 hdr 1).toNat = nP)
    (hT : (lo32 e 0).toNat = T) :
    DescAtG b R [] [5#64, putW (putW w1 0 .W32 (lo32 cw 0)) 4 .W32 (hi32 cw 0), cw.getD 2 0#64,
      BitVec.setWidth 64 (lo32 cw 1) <<< 32 ||| BitVec.setWidth 64 (hi32 hdr 1),
      BitVec.setWidth 64 (lo32 e 0), 0#64, 0#64, 0#64] (.ctorInfo cv nP nF T) := by
  have h1 := (lo32 cw 1).isLt
  have h2 := (hi32 hdr 1).isLt
  have h3 := (lo32 e 0).isLt
  refine ⟨rfl, rfl, (cgb_lo32_desc _ _ _ _ _).trans hcn, (cgb_hi32_desc _ _ _ _ _).trans hct, Or.inl hcl, ?_,
    by omega, by omega, ?_⟩
  · show (BitVec.setWidth 64 (lo32 cw 1) <<< 32 ||| BitVec.setWidth 64 (hi32 hdr 1)).toNat = nP + 2 ^ 32 * nF
    rw [cgb_or_shl_toNat (by rw [cgb_zext_toNat]; omega) (by rw [cgb_zext_toNat]; omega),
      cgb_zext_toNat, cgb_zext_toNat]
    omega
  · show (BitVec.setWidth 64 (lo32 e 0)).toNat / 2 ^ 0 % 2 ^ 32 = T
    rw [cgb_zext_toNat, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt h3]
    exact hT

/-- **The same words in `DescAt`'s stricter CTOR form** (word 4 the inductive's name exactly, words 5..7 zero), what
`ovl_pushOK_of_desc` takes. -/
theorem cgb_descAt_ctor {b : Blk} {R : RO} {cw hdr e : List (BitVec 64)} {w1 : BitVec 64} {cv : CValH}
    {nP nF T : Nat} (hcn : (lo32 cw 0).toNat = cv.name) (hct : (hi32 cw 0).toNat = cv.type)
    (hcf : (lo32 cw 1).toNat = nF) (hcl : b.LpsL (cw.getD 2 0#64) cv.lps) (hnp : (hi32 hdr 1).toNat = nP)
    (hT : (lo32 e 0).toNat = T) :
    DescAt b R [] [5#64, putW (putW w1 0 .W32 (lo32 cw 0)) 4 .W32 (hi32 cw 0), cw.getD 2 0#64,
      BitVec.setWidth 64 (lo32 cw 1) <<< 32 ||| BitVec.setWidth 64 (hi32 hdr 1),
      BitVec.setWidth 64 (lo32 e 0), 0#64, 0#64, 0#64] (.ctorInfo cv nP nF T) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := cgb_desc_ctor (b := b) (R := R) (w1 := w1) hcn hct hcf hcl hnp hT
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, ?_, rfl, rfl, rfl⟩
  show (BitVec.setWidth 64 (lo32 e 0)).toNat = T
  rw [cgb_zext_toNat]; exact hT

/-- A pure fact at the end of a callee's records (`A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F`; ConsRecsBare's `sat_pure_r4`). -/
theorem cgb_sat_pure_r4 {φ : Prop} {A B C D G F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F) : φ ∧ m ⊨ A ∗ B ∗ C ∗ D ∗ G ∗ F := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_comm D, sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm C, sepConj_pure_left_comm B,
    sepConj_pure_left_comm A, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem cgb_wpS_pure_r4 [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C D G F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ D ∗ G ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F)) :=
  fun m hm => let ⟨hφ, hm'⟩ := cgb_sat_pure_r4 hm; h hφ m hm'

/-- The stack area below `sp` as the return slot's 8 bytes and the area below them. -/
theorem cgb_split8 (lo sp : BitVec 64) (h : lo.toNat + 8 ≤ sp.toNat) :
    memRegion lo (sp.toNat - lo.toNat) =
      memRegion (sp - 8#64) 8 ∗ memRegion lo ((sp - 8#64).toNat - lo.toNat) := by
  have hrl := sp.isLt
  have hsub : (sp - 8#64).toNat = sp.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 8) (by omega), hsub]

section CallX0

variable (T : TierI) [XHost]

end CallX0

/-! ## The region -/

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)}

end ConLecheX86.Prove.F11.Blk.IIns
