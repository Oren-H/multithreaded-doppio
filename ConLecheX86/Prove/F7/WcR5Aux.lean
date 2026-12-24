import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.Env.View
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M1.LinkBase
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

namespace ConLecheX86.Prove.F7.WhnfCore.R5Aux

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

/-! ## Runs of the model -/

theorem bind_ok {α β : Type} {x : RM α} {f : α → RM β} {a : α} {σ σ' : RState} (h : x σ = .ok (a, σ')) :
    (x >>= f) σ = f a σ' := by
  show StateT.bind x f σ = _
  simp only [StateT.bind, h]
  rfl

theorem bind_congr_run {α β : Type} {x y : RM α} {f : α → RM β} {σ : RState} (hxy : x σ = y σ) :
    (x >>= f) σ = (y >>= f) σ := by
  show StateT.bind x f σ = StateT.bind y f σ
  simp only [StateT.bind, hxy]

theorem bind_err {α β : Type} {x : RM α} {f : α → RM β} {σ : RState} {s : Stop} (h : x σ = .error s) :
    (x >>= f) σ = .error s := by
  show StateT.bind x f σ = _
  simp only [StateT.bind, h]
  rfl

theorem readS_run {α : Type} {f : Store → Option α} {a : α} {σ : RState} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  simp [Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
    Except.pure, Except.bind]

theorem appArgsArr_run {h : Handle} {L : List Handle} {σ : RState} (hL : Red.appArgsAccS σ.store h [] = some L) :
    Red.appArgsArr h σ = .ok (L.toArray, σ) := by
  unfold Red.appArgsArr Red.appArgs
  rw [bind_ok (readS_run hL)]
  rfl

/-! ## The store facts of interning one application at a time (after the model fork's `NL`) -/

section Store

open ConLecheX86.Link

abbrev DE (st : Store) (h : Handle) : Prop := (st.decodeE h).isSome = true

theorem viewE_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : st'.viewE? h = some v := by
  unfold Store.viewE? Store.node? at *
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent => rw [hx.nodes h ent hn]; simpa [hn] using hv

theorem lsLen_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle} {n : Nat}
    (hv : st.lsLen? h = some n) : st'.lsLen? h = some n := by
  unfold Store.lsLen? Store.viewLs? Store.node? at *
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent => rw [hx.nodes h ent hn]; simpa [hn] using hv

theorem appFnS_ext {st st' : Store} (hx : Store.Ext st st') :
    ∀ h r, Red.appFnS st h = some r → Red.appFnS st' h = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro r hr
  rw [Red.appFnS] at hr ⊢
  cases hv : st.viewE? h with
  | none => simp [hv] at hr
  | some v =>
    rw [hv] at hr
    rw [viewE_ext hx hv]
    cases v with
    | app f a =>
      by_cases hf : f < h
      · simp only [hf, ↓reduceIte] at hr ⊢
        exact ih f hf r hr
      · simp [hf] at hr
    | _ => exact hr

theorem numArgsS_ext {st st' : Store} (hx : Store.Ext st st') :
    ∀ h n r, Red.numArgsS st h n = some r → Red.numArgsS st' h n = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro n r hr
  rw [Red.numArgsS] at hr ⊢
  cases hv : st.viewE? h with
  | none => simp [hv] at hr
  | some v =>
    rw [hv] at hr
    rw [viewE_ext hx hv]
    cases v with
    | app f a =>
      by_cases hf : f < h
      · simp only [hf, ↓reduceIte] at hr ⊢
        exact ih f hf _ r hr
      · simp [hf] at hr
    | _ => exact hr

theorem appArgsAccS_ext {st st' : Store} (hx : Store.Ext st st') :
    ∀ h acc r, Red.appArgsAccS st h acc = some r → Red.appArgsAccS st' h acc = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro acc r hr
  rw [Red.appArgsAccS] at hr ⊢
  cases hv : st.viewE? h with
  | none => simp [hv] at hr
  | some v =>
    rw [hv] at hr
    rw [viewE_ext hx hv]
    cases v with
    | app f a =>
      by_cases hf : f < h
      · simp only [hf, ↓reduceIte] at hr ⊢
        exact ih f hf _ r hr
      · simp [hf] at hr
    | _ => exact hr

theorem numArgsS_add (st : Store) : ∀ h n, Red.numArgsS st h n = (Red.numArgsS st h 0).map (· + n) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro n
  rw [Red.numArgsS, Red.numArgsS]
  cases hv : st.viewE? h with
  | none => rfl
  | some v =>
    cases v with
    | app f a =>
      by_cases hf : f < h
      · simp only [hf, ↓reduceIte]
        rw [ih f hf (n + 1), ih f hf 1, Option.map_map]
        congr 1
        funext x
        simp only [Function.comp]
        omega
      · simp [hf]
    | _ => simp

theorem appFnS_app {st : Store} {fa v a : Handle} (hv : st.viewE? fa = some (.app v a)) (hlt : v < fa) :
    Red.appFnS st fa = Red.appFnS st v := by
  conv => lhs; rw [Red.appFnS, hv]
  simp [hlt]

theorem numArgsS_app {st : Store} {fa v a : Handle} (hv : st.viewE? fa = some (.app v a)) (hlt : v < fa) :
    Red.numArgsS st fa 0 = (Red.numArgsS st v 0).map (· + 1) := by
  conv => lhs; rw [Red.numArgsS, hv]
  simp only [hlt, ↓reduceIte]
  exact numArgsS_add st v 1

theorem DE_of_live {st : Store} (hwf : st.WF) {h : Handle} (hl : (st.viewE? h).isSome = true) : DE st h := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
  have hn : st.node? h = some (.e w) := by
    unfold Store.viewE? at hw
    cases hn : st.node? h with
    | none => rw [hn] at hw; cases hw
    | some x =>
      rw [hn] at hw
      cases x <;> simp at hw
      rw [hw]
  exact hwf.decodes_of_node hn

theorem live_of_decodeE {st : Store} {h : Handle} (hs : (st.decodeE h).isSome) : LiveE st h := by
  unfold LiveE
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hs; simp at hs
  | some _ => rfl

theorem app_live {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) :
    LiveE st f ∧ LiveE st a := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨F, A, hF, hA, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  exact ⟨live_of_decodeE (by rw [hF]; rfl), live_of_decodeE (by rw [hA]; rfl)⟩

/-- The arguments of a spine: as many as `numArgsS` counts, every one live. -/
theorem spine_args {st : Store} (hwf : st.WF) (h : Handle) : ∀ (acc L : List Handle),
    Red.appArgsAccS st h acc = some L → (∀ a ∈ acc, LiveE st a) →
      ∃ j, Red.numArgsS st h 0 = some j ∧ L.length = j + acc.length ∧ (∀ a ∈ L, LiveE st a) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc L hL hacc
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at hL; cases hL
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hf : f < h
        · rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf] at hL
          have ha := (app_live hwf hv).2
          obtain ⟨j, hj, hlen, hlv⟩ := ih f hf (a :: acc) L hL (by
            intro b hb
            rcases List.mem_cons.1 hb with rfl | hb
            · exact ha
            · exact hacc b hb)
          refine ⟨j + 1, ?_, ?_, hlv⟩
          · rw [ConLecheX86.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.Prove.F5.Spine.numArgsS_shift, hj]; rfl
          · rw [hlen]; simp only [List.length_cons]; omega
        · rw [Red.appArgsAccS, hv] at hL; simp [hf] at hL
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna] at hL
        cases hL
        exact ⟨0, ConLecheX86.Prove.F5.Spine.numArgsS_other hv hna 0, by simp, hacc⟩

/-- A spine has at most as many arguments as its handle. -/
theorem numArgsS_le {st : Store} (h : Handle) : ∀ j, Red.numArgsS st h 0 = some j → j ≤ h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro j hj
    rcases ConLecheX86.Prove.F5.Spine.numArgsS_cases hj with ⟨_, _, _, rfl⟩ | ⟨f, a, _, hf, h1, hj'⟩
    · exact Nat.zero_le _
    · have := ih f hf _ hj'; omega

end Store

/-! ## Numbers, the stack, the frame (after R2, R4) -/

theorem toNat_sub_of_le {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) : (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; omega

theorem fb_toNat {t : MachineData} (h : 120 ≤ t.regs.rsp.toBitVec.toNat) :
    (fb t).toNat = t.regs.rsp.toBitVec.toNat - 120 := by
  unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem pk_toNat {t : MachineData} {P : List Handle} (h : 16 * P.length + 120 ≤ t.regs.rsp.toBitVec.toNat) :
    (pk t P).toNat = t.regs.rsp.toBitVec.toNat - 120 - 16 * P.length := by
  unfold pk
  have := fb_toNat (t := t) (by omega)
  have hP : 16 * P.length < 2 ^ 64 := by have := t.regs.rsp.toBitVec.isLt; omega
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, this]
  omega

theorem stack_sub [XHost] {lo r r' : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ r'.toNat)
    (h2 : r'.toNat ≤ r.toNat) : StackArea lo r' := by
  obtain ⟨h0, hr, hw⟩ := h
  refine ⟨h1, by omega, hw.within ?_⟩
  rw [BitVec.sub_self, BitVec.toNat_zero]; omega

theorem stack_rd [XHost] {lo r a : BitVec 64} {n : Nat} (h : StackArea lo r) (h1 : lo.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ r.toNat + 8) : RdOK a n := by
  obtain ⟨h0, hr, hw⟩ := h
  refine RdOK.within_wr hw ?_
  have := a.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]; omega

theorem wr_in [XHost] {lo r a : BitVec 64} {n : Nat} (h : StackArea lo r) (h1 : lo.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ r.toNat + 8) : WrOK a n := by
  refine h.2.2.within ?_
  rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using h1)]
  omega

theorem hs_size (ws : List (BitVec 32)) : (hs ws).size = ws.length := by simp [hs]

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem sat_swap {m : DataMem} {A X Y Rst : SepProp} (hm : m ⊨ A) (h1 : A ⊢ X ∗ Rst) (h2 : X ⊢ Y) :
    m ⊨ Y ∗ Rst :=
  SepProp.Satisfies.mono (SepProp.entails_trans h1 (sepConj_mono_left h2)) hm

theorem wpS_subst [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} (s' : MachineData) (hs : s = s') (h : wpS rest Q E s' M) :
    wpS rest Q E s M := hs ▸ h

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- A region of `4k` bytes opened as `k` u32 cells of some contents. -/
theorem wpS_open_words [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {B : BitVec 64} {k : Nat}
    (he : P ⊢ memRegion B (4 * k) ∗ F) (hb : B.toNat + 4 * k ≤ 2 ^ 64)
    (h : ∀ old : List (BitVec 32), old.length = k →
      wpS p Q E s (SepProp.Satisfies (ConLecheX86.Prove.Store.pointsToWords32 B old ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hm' := SepProp.Satisfies.mono (SepProp.entails_trans he (sepConj_mono_left (region_words32 hb))) hm
  rw [sepExists_sepConj] at hm'
  obtain ⟨hp, ⟨old, hold⟩, hk⟩ := hm'
  change ((⌜old.length = k⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 B old) ∗ F).holds hp at hold
  rw [sepConj_assoc, pure_sepConj] at hold
  exact h old hold.1 m ⟨hp, hold.2, hk⟩

theorem hi32_fld (w : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) = BitVec.ofNat 64 (fld w 32 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Store.fld,
    Nat.shiftRight_eq_div_pow] <;> omega

theorem lo32_fld (w : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 w) = BitVec.ofNat 64 (fld w 0 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Store.fld, Nat.pow_zero, Nat.div_one] <;> omega

theorem byte_eq {w : BitVec 64} {c : Nat} (hc : c < 256) (h : BitVec.setWidth 8 w = BitVec.ofNat 8 c) :
    fld w 0 8 = c := by
  rw [← ConLecheX86.Prove.F5.Spine.tag_byte, h, BitVec.toNat_ofNat]; omega

theorem byte_ne {w : BitVec 64} {c : Nat} (hc : c < 256) (h : (BitVec.setWidth 8 w == BitVec.ofNat 8 c) = false)
    (hf : fld w 0 8 = c) : False := by
  have : BitVec.setWidth 8 w = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq
    rw [ConLecheX86.Prove.F5.Spine.tag_byte, hf, BitVec.toNat_ofNat]; omega
  rw [this] at h; simp at h

theorem idx8 {ob : BitVec 64} {o : Nat} (h : ob.toNat = o) (ho : o < 2 ^ 61) : (ob * 8#64).toNat / 8 = o := by
  rw [BitVec.toNat_mul, h, BitVec.toNat_ofNat]; omega

theorem fld_lt (w : BitVec 64) (lo n : Nat) : fld w lo n < 2 ^ n := by
  unfold Store.fld; exact Nat.mod_lt _ (Nat.two_pow_pos n)

theorem ls_len_lt {st : Store} (hwf : st.WF) {us : Handle} {L : List Handle} (hl : st.viewLs? us = some L) :
    L.length < 2 ^ 33 := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewLs hl)
  obtain ⟨-, h1⟩ := hwf.span us ent hent
  have h3 := hwf.top_le
  have h4 := hwf.cap_le
  have h5 : ent.node.words = 2 + (L.length + 1) / 2 := by rw [hev]; rfl
  simp only [Handle] at h1
  omega

/-! ## Store and environment facts (after R3, R4) -/

theorem const_of_tag {v : NodeE} (h : tagOf (.e v) = 4) : ∃ cn us, v = .const cn us := by
  cases v <;> simp [tagOf] at h ⊢

/-- The level list of a live constant node is a level-list node. -/
theorem const_us {st : Store} (hwf : st.WF) {h c us : Handle} (hv : st.viewE? h = some (.const c us)) :
    ∃ L, st.viewLs? us = some L := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
  obtain ⟨N, U, -, hU, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  unfold Store.decodeLs at hU
  cases hl : st.viewLs? us with
  | none => rw [hl] at hU; cases hU
  | some L => exact ⟨L, rfl⟩

/-- The name of a live constant node is a NAME node. -/
theorem const_name' {st : Store} (hwf : st.WF) {h c us : Handle} (hv : st.viewE? h = some (.const c us)) :
    ∃ v, st.node? c = some (.n v) := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
  obtain ⟨N, U, hN, -, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  rw [Store.decodeN] at hN
  cases hvn : st.viewN? c with
  | none => rw [hvn] at hN; simp at hN
  | some v =>
    refine ⟨v, ?_⟩
    unfold Store.viewN? at hvn
    split at hvn
    · rename_i w hn; cases hvn; exact hn
    · cases hvn

/-- The kind byte 6 is a recursor's. -/
theorem kind_rec {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 6) : ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | recInfo cv mI rP isK rules => exact ⟨cv, mI, rP, isK, rules, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; omega
  | defnInfo _ _ _ => simp only [KindAt] at hK; omega
  | thmInfo _ => simp only [KindAt] at hK; omega
  | indInfo _ _ => simp only [KindAt] at hK; omega
  | ctorInfo _ _ _ _ => simp only [KindAt] at hK; omega

/-- The eight state words of the environment's cells. -/
def EnvW3 (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

theorem wpS_set_rax_rdx [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a d : BitVec 64}
    (ha : s.regs.rax.toBitVec = a) (hd : s.regs.rdx.toBitVec = d)
    (h : wpS rest Q E { s with regs := { s.regs with rax := UInt64.ofBitVec a, rdx := UInt64.ofBitVec d } } M) :
    wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rax := UInt64.ofBitVec a, rdx := UInt64.ofBitVec d } } = s := by
    rw [← ha, ← hd]
  rw [e] at h; exact h

theorem wpS_set_rax [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rax.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rax := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rax := UInt64.ofBitVec a } } = s := by rw [← ha]
  rw [e] at h; exact h

theorem wpS_set_rcx [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rcx.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rcx := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rcx := UInt64.ofBitVec a } } = s := by rw [← ha]
  rw [e] at h; exact h

theorem wpS_set_rsi [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rsi.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rsi := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rsi := UInt64.ofBitVec a } } = s := by rw [← ha]
  rw [e] at h; exact h

theorem wpS_set_rsp [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rsp.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rsp := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rsp := UInt64.ofBitVec a } } = s := by rw [← ha]
  rw [e] at h; exact h

/-- A spine buffer `B` of `n` bytes below `A`, given back: the stack region grows to `A` again. -/
theorem wpS_free_buf [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {lo A B : BitVec 64} {cs : List (BitVec 32)} {n : Nat}
    (he : P ⊢ ((ConLecheX86.Prove.Store.pointsToWords32 B cs ∗
      memRegion (B + BitVec.ofNat 64 (4 * cs.length)) (n - 4 * cs.length)) ∗ memRegion lo (B.toNat - lo.toNat)) ∗ F)
    (hAB : A - BitVec.ofNat 64 n = B) (hBn : B.toNat + n = A.toNat) (hlo : lo.toNat ≤ B.toNat)
    (hcs : 4 * cs.length ≤ n)
    (h : wpS p Q E s (SepProp.Satisfies (memRegion lo (A.toNat - lo.toNat) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  refine wpS_ent (SepProp.entails_trans he (sepConj_mono_left ?_)) h
  have hA := A.isLt
  rw [memRegion_split_below (lo := lo) (r := A) (n := n) (by omega), hAB,
    show A.toNat - n - lo.toNat = B.toNat - lo.toNat by omega]
  exact sepConj_mono_left (buf_region (ws := cs) hcs (by omega))

/-! ## The model of the three ends of `whnf_core__nl` -/

section Model

variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle} {cur : Handle}

end Model

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The target of the region `whnf_core__nl` entered at `s`. -/
abbrev NT (f : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState)
    (x : KImg (KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32)) (v : Nat)
    (s : MachineData) : MachineState → Prop :=
  (cuts W K (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t)
    ((cuts W K (f + 1) y R ra t).meas (.nl σ x φ m P cur ws v) s)

end Region

end ConLecheX86.Prove.F7.WhnfCore.R5Aux
