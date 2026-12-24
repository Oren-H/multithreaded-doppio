-- Follows con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE) in part.
import ConLecheX86.F2.Prove.F5c.LiftIlp
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.LPModel
import ConLecheX86.F2.Prove.F5c.LiftNV
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Prove.Kept.XGet

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT)
open ConLecheX86.F2.Compose.Bridge (wTg)

namespace ConLecheX86.F2.Prove.F5c.Lift.IlpX
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.Lift

/-- The ghost arguments of `inst_lparams` in F11's form (`Leaf.ILA`: `ks`, `us`, `vs`, `e`, the place of `ks`). -/
abbrev FA := ConLecheX86.Prove.F11.Leaf.ILA

/-! ## The model -/

theorem bind_of {σ α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α} (h : x s = .ok (a, s₁)) :
    (x >>= f) s = f a s₁ := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e, h]; rfl

theorem model_ok (I : IndCtx RState) (hIs : ∀ s, I.store s = s.store)
    (hIset : ∀ s st, I.setStore s st = { s with store := st }) {σ : RState} {ks vs : List Handle} {e r : Handle}
    {st' : Store} (hrun : instLPWTF2 memoAlways σ.store ks vs e = some (r, st')) :
    (@runStoreW RState I _ (instLPWTF2 (fun _ _ => true) · ks vs e)) σ = .ok (r, { σ with store := st' }) := by
  have hf : instLPWTF2 (fun _ _ => true) (@IndCtx.store RState I σ) ks vs e = some (r, st') := by
    rw [hIs]; exact hrun
  unfold runStoreW
  rw [bind_of (rfl : (@getStore RState I : AM RState Store) σ = .ok (@IndCtx.store RState I σ, σ))]
  simp only [hf]
  rw [bind_of (rfl : (@setStore RState I st' : AM RState Unit) σ = .ok ((), @IndCtx.setStore RState I σ st'))]
  show (Pure.pure r : AM RState Handle) (@IndCtx.setStore RState I σ st') = _
  rw [hIset]; rfl

/-! ## The levels: a level list node in the arena -/

theorem decodeLList_mem {st : Store} :
    ∀ (us : List Handle) {L : List ConLeche.Level}, st.decodeLList us = some L → ∀ u ∈ us, (st.decodeL u).isSome
  | [], _, _, u, hu => absurd hu List.not_mem_nil
  | v :: vs, L, h, u, hu => by
    rw [Store.decodeLList] at h
    obtain ⟨a, b, ha, hb, -⟩ := ConLecheX86.Link.opt2_eq_some.1 h
    rcases List.mem_cons.1 hu with rfl | hu'
    · rw [ha]; rfl
    · exact decodeLList_mem vs hb u hu'

/-- **An L_LIST node `h` holding `us`**: below the top (`WF2.span`), and every handle decodes as a
level. -/
theorem lsnode {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {us : List Handle}
    (hv : st.viewLs? h = some us) :
    h + 4 + us.length ≤ img.top ∧ (∀ i, i < us.length → (img.us.getD (h + 4 + i) 0).toNat = us.getD i 0) ∧
      (∀ u ∈ us, (st.decodeL u).isSome) := by
  obtain ⟨ent, hent, hnode⟩ := ConLecheX86.F2.Roots.ViewE.entry_of_viewLs hv
  have hsp := (hok.wf2.span h ent hent).2
  rw [hnode] at hsp
  have hfo := (hok.arena.node h ent hent).2
  rw [hnode] at hfo
  have hdec := hok.wf2.decodes h ent hent
  rw [hnode] at hdec
  have htop : img.top = st.top := hok.top
  have hu : (Node.ls us).units = 2 * (2 + (us.length + 1) / 2) := rfl
  rw [hu] at hsp
  refine ⟨by simp only [Handle] at *; omega, ?_, ?_⟩
  · intro i hi
    rw [hfo.2 i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · simp only [Store.Decodes, Store.decodeLs, hv] at hdec
    split at hdec
    · obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hdec
      exact decodeLList_mem us hL
    · simp at hdec

/-- The levels' place: `ULoc.arena (us + 4)`, for the first `n` of them, all read levels decode. -/
theorem vs_place {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat} {vs : List Handle}
    (hv : st.viewLs? us = some vs) {n : Nat} (hn : n ≤ vs.length) :
    ConLecheX86.F2.Prove.F5c.ULoc.Holds img.us img.top [] n vs (.arena (us + 4)) ∧
      ∀ v ∈ vs.take n, (st.decodeL v).isSome := by
  obtain ⟨h1, h2, h3⟩ := lsnode hok hv
  exact ⟨⟨by omega, fun i hi => h2 i (by omega)⟩, fun v hv' => h3 v (List.mem_of_mem_take hv')⟩

theorem decode_of_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

/-! ## The names: in read-only memory or in an environment area -/

theorem u32Of_at (ws : List (BitVec 64)) (p m : Nat) : u32Of ws (2 * p + 1 + m) = u32At ws p (m + 1) := by
  unfold u32Of u32At ConLecheX86.Prove.Store.fld
  rw [show (2 * p + 1 + m) / 2 = p + (m + 1) / 2 by omega, show (2 * p + 1 + m) % 2 = (m + 1) % 2 by omega]
  rfl

theorem map_ofNat_toNat : ∀ vs : List (BitVec 32), (vs.map BitVec.toNat).map (BitVec.ofNat 32) = vs
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, BitVec.ofNat_toNat, BitVec.setWidth_eq, map_ofNat_toNat vs]

theorem getD_toNat : ∀ (vs : List (BitVec 32)) (i : Nat),
    (vs.getD i 0).toNat = (vs.map BitVec.toNat).getD i 0
  | [], i => by simp
  | v :: vs, 0 => by simp
  | v :: vs, i + 1 => by simpa using getD_toNat vs i

variable [XHost]

/-- The caller's cells of the names (`ilpSig`'s `xcells`): the counted list read-only, or none. -/
def xcX (loc : ConLecheX86.Prove.F11.Leaf.KsLoc) (ks : List Handle) : SepProp :=
  match loc with
  | .ro A => ConLecheX86.Prove.F11.LpsRO A ks
  | .env _ => emp

theorem xc_eq (nd : Nat) (x : FA) : (F2.Prove.F11.Leaf.ilpSig nd).xcells x = xcX x.loc x.ks := by
  rcases x with ⟨ks, us, vs, e, loc⟩
  cases loc <;> rfl

omit [XHost] in
theorem ro_w32 (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => exact ROPlain.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem ro_xc (loc : ConLecheX86.Prove.F11.Leaf.KsLoc) (ks : List Handle) : ROPlain (xcX loc ks) := by
  cases loc with
  | ro A => exact ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ro_w32 _ _)
  | env A => exact ROPlain.emp

/-- **GAP (a form)**: a counted list of names in read-only memory does not wrap past `2^64` (the native's
`ULoc.buf` asks it; `LpsRO`'s `RdOK` is taken mod `2^64`). True at every list of the environment image. -/
def LpsFit (x : FA) : Prop :=
  match x.loc with
  | .ro A => A.toNat + 4 * (x.ks.length + 1) ≤ 2 ^ 64
  | .env _ => True

/-- The facts the caller's read-only list carries in its cells (`LpsRO`'s pure part). -/
def LpsFacts (loc : ConLecheX86.Prove.F11.Leaf.KsLoc) (ks : List Handle) : Prop :=
  match loc with
  | .ro A => (∃ vs : List (BitVec 32), vs.map BitVec.toNat = ks) ∧ RdOK A (4 * (ks.length + 1))
  | .env _ => True

omit [XHost] in
theorem pure_of_sat {φ : Prop} {P Q : SepProp} {m : Mem 64} (h : m ⊨ P) (he : P ⊢ ⌜φ⌝ ∗ Q) : φ := by
  obtain ⟨hh, hp, -⟩ := h
  have := he hh hp
  rw [SepProp.pure_sepConj] at this
  exact this.1

theorem lps_facts {loc : ConLecheX86.Prove.F11.Leaf.KsLoc} {ks : List Handle} {P R : SepProp} {m : Mem 64}
    (h : m ⊨ (xcX loc ks ∗ P) ∗ R) : LpsFacts loc ks := by
  cases loc with
  | env A => trivial
  | ro A =>
    have h' : m ⊨ (ConLecheX86.Prove.F11.LpsRO A ks ∗ P) ∗ R := h
    have hL : ConLecheX86.Prove.F11.LpsRO A ks ⊢
        ⌜(∃ vs : List (BitVec 32), vs.map BitVec.toNat = ks) ∧ RdOK A (4 * (ks.length + 1))⌝ ∗ anyHeap := by
      unfold ConLecheX86.Prove.F11.LpsRO
      exact Entails.sepExists_elim fun v => Entails.pure_left fun ⟨h1, _, h3⟩ =>
        Entails.pure_right ⟨⟨v, h1⟩, h3⟩ (entails_anyHeap _)
    have hφ : (∃ vs : List (BitVec 32), vs.map BitVec.toNat = ks) ∧ RdOK A (4 * (ks.length + 1)) :=
      pure_of_sat h' (Entails.trans (sepConj_mono_left (sepConj_mono_left hL))
        (Entails.of_eq (by rw [sepConj_assoc, sepConj_assoc])))
    exact hφ

/-- Both environment areas, read-only (what the caller lends). -/
def envRO (e : EnvImg) : SepProp := (e.eb ↦₆₄ᵣ* e.ews) ∗ (e.rb ↦₆₄ᵣ* e.rws)

/-- **The names' native place**, from the knot form's facts: a `ULoc` whose cells are part of the lent areas and
the caller's read-only list, whose first `n` cells hold the names, at `rdi`, readable. -/
theorem ks_place {E : EnvImg} {st : Store} {fe : EnvV} {img : StoreImg2} (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img E)
    (he : EnvAcc E) (loc : ConLecheX86.Prove.F11.Leaf.KsLoc) (ks : List Handle) (B : BitVec 64) {rdi : BitVec 64}
    {n : Nat} (hn : n ≤ ks.length) (hrdi : rdi = loc.addr + 4#64)
    (hxa : ∀ A, loc = .env A → ConLecheX86.Prove.F11.Leaf.EnvListAt E A ks)
    (hfit : ∀ A, loc = .ro A → A.toNat + 4 * (ks.length + 1) ≤ 2 ^ 64) (hmem : LpsFacts loc ks) :
    ∃ (uk : ULoc) (G : SepProp), (envRO E ∗ xcX loc ks ⊢ uk.cells ∗ G) ∧
      ConLecheX86.F2.Prove.F5c.ULoc.Holds img.us img.top [] n ks uk ∧ rdi = uk.addr B 0#64 ∧ uk.acc := by
  cases loc with
  | ro A =>
    obtain ⟨⟨vs32, hvs⟩, hrd⟩ := hmem
    have hfit' : A.toNat + 4 * (ks.length + 1) ≤ 2 ^ 64 := hfit A rfl
    have hA4 : (A + 4#64).toNat ≤ A.toNat + 4 := by
      rw [BitVec.toNat_add]; exact Nat.le_trans (Nat.mod_le _ _) (by simp)
    refine ⟨.buf (A + 4#64) (ks.map (BitVec.ofNat 32)), envRO E ∗ (A ↦₃₂ᵣ BitVec.ofNat 32 ks.length), ?_,
      ⟨by rw [List.length_map]; omega, by rw [List.length_map]; omega, ?_⟩, hrdi, ?_⟩
    · show envRO E ∗ ConLecheX86.Prove.F11.LpsRO A ks ⊢ _
      unfold ConLecheX86.Prove.F11.LpsRO
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
      rw [sepExists_sepConj_left]
      refine Entails.sepExists_elim fun v => ?_
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun ⟨h1, _, _⟩ => ?_)
      have hv : v = ks.map (BitVec.ofNat 32) := by rw [← h1, map_ofNat_toNat]
      subst hv
      rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]
      show _ ⊢ ConLecheX86.Prove.F9.pointsToWords32RO (A + 4#64) _ ∗ _
      exact Entails.of_eq (by ac_rfl)
    · intro i _
      rw [← hvs, map_ofNat_toNat, getD_toNat]
    · show RdOK (A + 4#64) (4 * (ks.map (BitVec.ofNat 32)).length)
      intro j hj
      rw [List.length_map] at hj
      have := hrd (j + 4) (by omega)
      have e : ((A + 4#64).toNat + j) % 2 ^ 64 = (A.toNat + (j + 4)) % 2 ^ 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [e]; exact this
  | env A =>
    obtain ⟨p, hp⟩ := hxa A rfl
    clear hfit hmem
    have hrdi' : rdi = A + 4#64 := hrdi
    have hoff : BitVec.ofNat 64 (8 * p) + 4#64 = BitVec.ofNat 64 (4 * (2 * p + 1)) := by
      change BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 4 = _
      rw [BitVec.ofNat_add_ofNat]; congr 1; omega
    rcases hp with ⟨hA, hl1, hl2, hl3⟩ | ⟨hA, hl1, hl2, hl3⟩
    · refine ⟨.ro E.eb E.ews (2 * p + 1), E.rb ↦₆₄ᵣ* E.rws, ?_, ⟨?_, by have := hr.eb_geom.2; omega, ?_⟩, ?_,
        RdOK.of_wr he.1⟩
      · exact Entails.of_eq (by show (envRO E ∗ emp) = _; rw [sepConj_emp]; rfl)
      · have := hr.et_le; unfold listWords at hl1; omega
      · intro i hi
        rw [u32Of_at, hl3 i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          Option.getD_some]
      · rw [hrdi', hA, BitVec.add_assoc, hoff]; rfl
    · refine ⟨.ro E.rb E.rws (2 * p + 1), E.eb ↦₆₄ᵣ* E.ews, ?_, ⟨?_, by have := hr.rb_geom.2; omega, ?_⟩, ?_,
        RdOK.of_wr he.2.2.2⟩
      · exact Entails.of_eq (by show (envRO E ∗ emp) = _; rw [sepConj_emp]; unfold envRO; rw [sepConj_comm]; rfl)
      · have := hr.rt_le; unfold listWords at hl1; omega
      · intro i hi
        rw [u32Of_at, hl3 i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          Option.getD_some]
      · rw [hrdi', hA, BitVec.add_assoc, hoff]; rfl

/-! ## The form with the gap -/

/-- **THE GAP as a form**: the knot form `c` with the entry fact that a list of names in read-only memory does not
wrap past `2^64` (`LpsFit`, `True` for a list of the environment image). -/
def withLpsFit {V : ConLecheX86.F2.Prove.F7.KView} (c : Contract (KArgs V FA)) : Contract (KArgs V FA) :=
  { c with args := fun a t => c.args a t ∧ LpsFit a.a }

/-! ## The native ghost -/

section Ghost

variable {L2 : ConLecheX86.Model.Lim2} (Lw : WholeLaws L2) (P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop)

/-- The native ghost of a knot call with the lists `Lx`, at the view `NV.tv (P a.x.tv)` of the entry's T image. -/
def gh (a : KArgs (Ilp.VW Lw) FA) (Lx : LPLists) : LPArgs (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P a.x.tv)) :=
  ⟨a.σ.store, a.x.img, a.x.tv, Lx, min a.a.ks.length a.a.vs.length, a.x.kept.walk, a.x.kept.wb, a.x.kept.gen,
    a.lim, a.lo⟩

omit [XHost] in
/-- Two lists of no cells of their own (both in the arena). -/
def L0 (x : FA) : LPLists := ⟨0#64, [], .arena 0, .arena 0, x.ks, x.vs⟩

omit [XHost] in
/-- The call's native lists: the names at `uk`, the levels at `ULoc.arena (us + 4)`. -/
def nl (uk : ULoc) (x : FA) : LPLists := ⟨0#64, [], uk, .arena (x.us + 4), x.ks, x.vs⟩

omit [XHost] in
/-- KWalk's ghost with the same lists of no cells (for `LiftIlp`'s lemmas). -/
def ila0 (x : FA) : F7.ILA := ⟨.arena 0, .arena 0, x.ks, x.vs, x.e⟩

omit [XHost] in
theorem l0_cells (x : FA) : (L0 x).cells = emp := by
  show ((0#64 ↦₆₄ᵣ* []) ∗ emp ∗ emp) = emp
  rw [pointsToWords64RO_nil, emp_sepConj, emp_sepConj]

omit [XHost] in
theorem nl_cells (uk : ULoc) (x : FA) : (nl uk x).cells = uk.cells := by
  show ((0#64 ↦₆₄ᵣ* []) ∗ uk.cells ∗ emp) = uk.cells
  rw [pointsToWords64RO_nil, emp_sepConj, sepConj_emp]

theorem lpmem_gh (a : KArgs (Ilp.VW Lw) FA) (L1 L2 : LPLists) (B S r : BitVec 64) (img : StoreImg2)
    (vi : StoreTImg) (gen : BitVec 32) (ws : List (BitVec 64)) :
    (L2.cells ∗ LPMem (gh Lw P a L1) B S r img vi gen ws) = (L1.cells ∗ LPMem (gh Lw P a L2) B S r img vi gen ws) := by
  simp only [LPMem, gh]
  ac_rfl

/-- **The knot's rest is the native memory** (at the lists of no cells) and `LiftIlp`'s frame. -/
theorem memE (a : KArgs (Ilp.VW Lw) FA) (S B r : BitVec 64) (x : KImg (Ilp.VW Lw)) (φ : Nat) (e : Bool)
    (hwb : a.x.kept.wb = x.kept.wb) :
    (Ilp.ilRest Lw S B x ∗ KnotWords S a.lim φ e ∗ memRegion a.lo (r.toNat - a.lo.toNat)) =
      (LPMem (gh Lw P a (L0 a.a)) B S r x.img x.tv x.kept.gen x.kept.walk ∗ Ilp.ilFrame Lw S x φ e) := by
  have h := Ilp.mem_eq Lw (P a.x.tv) S B r a.lim a.lo x φ e (ila0 a.a) (gh Lw P a (L0 a.a)) rfl rfl hwb rfl trivial
    trivial
  rw [show Ilp.lentOf x.env (ila0 a.a) = (emp ∗ emp) from rfl, emp_sepConj, emp_sepConj] at h
  exact h

/-- The post's memory: the native memory after the call and the frame give the knot's rest at the image after. -/
theorem memX' (a : KArgs (Ilp.VW Lw) FA) (r : BitVec 64) (uk : ULoc) (G : SepProp) (img' : StoreImg2)
    (vi' : StoreTImg) (gen' : BitVec 32) (ws' : List (BitVec 64)) :
    LPMem (gh Lw P a (nl uk a.a)) a.B a.S r img' vi' gen' ws' ∗ (Ilp.ilFrame Lw a.S a.x a.φ a.e ∗ G) ⊢
      (Ilp.ilRest Lw a.S a.B (Ilp.ximg Lw a.x img' vi' gen' ws') ∗ KnotWords a.S a.lim a.φ a.e ∗
        memRegion a.lo (r.toNat - a.lo.toNat)) ∗ anyHeap := by
  have hm := memE Lw P a a.S a.B r (Ilp.ximg Lw a.x img' vi' gen' ws') a.φ a.e rfl
  change _ = (LPMem (gh Lw P a (L0 a.a)) a.B a.S r img' vi' gen' ws' ∗ Ilp.ilFrame Lw a.S a.x a.φ a.e) at hm
  have hs := lpmem_gh Lw P a (L0 a.a) (nl uk a.a) a.B a.S r img' vi' gen' ws'
  rw [l0_cells, nl_cells, emp_sepConj] at hs
  rw [← hs]
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = ((LPMem (gh Lw P a (L0 a.a)) a.B a.S r img' vi' gen' ws' ∗
    Ilp.ilFrame Lw a.S a.x a.φ a.e) ∗ (uk.cells ∗ G)))) ?_
  rw [← hm]
  exact sepConj_mono_right (entails_anyHeap _)

end Ghost

/-! ## The contracts -/

section Main

variable {L2 : ConLecheX86.Model.Lim2} (Lw : WholeLaws L2) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = F2.Prove.F11.indCtxK K I.checkConstantVal false)
  (hc : ∀ S B x, SepProp.NoRO (KCells (wholeKView Lw) S B x))
  (L : F2.Prove.F11.Leaf.EnvLink (wholeKView Lw))
variable (P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop)

/-- The tier at the whole view with the knot family `K` and the context `I`. -/
abbrev TW : F2.Prove.F11.TierI := ⟨wholeKView Lw, K, I, hI, hc⟩

abbrev tgt (nd : Nat) : Contract (KArgs (TW Lw K I hI hc).V FA) :=
  withLpsFit (F2.Prove.F11.Leaf.instLPXK (TW Lw K I hI hc) L nd)

/-- What the caller keeps at the call: the knot's cells besides the environment's, its words, the stack area, its
read-only list. -/
def xQ (nd : Nat) (a : KArgs (Ilp.VW Lw) FA) (t : MachineData) : SepProp :=
  Ilp.ilRest Lw a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
    (F2.Prove.F11.Leaf.ilpSig nd).xcells a.a

/-- The knot post's pure part. -/
def xPost (a : KArgs (Ilp.VW Lw) FA) (s : MachineData) (v : Handle) (σ' : RState) (x' : KImg (Ilp.VW Lw))
    (φ' : Nat) : Prop :=
  (@runStoreW RState I _ (instLPWTF2 (fun _ _ => true) · a.a.ks a.a.vs a.a.e)) a.σ = .ok (v, σ') ∧ resH v σ' s ∧
    KRep (Ilp.VW Lw) a.fe x' σ' ∧ KGeom (Ilp.VW Lw) a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img

/-- What the caller keeps at the return. -/
def xQ' (a : KArgs (Ilp.VW Lw) FA) (t s : MachineData) : SepProp :=
  ∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg (Ilp.VW Lw), ∃∗ φ' : Nat,
    ⌜xPost Lw I a s v σ' x' φ'⌝ ∗
      (Ilp.ilRest Lw a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- **The native contract at the knot's ghost**: both environment areas read-only and the caller's keep in the pre;
the caller's keep at the return and any heap in the post. -/
def xC (nd : Nat) : Contract (KArgs (Ilp.VW Lw) FA) where
  pre a t := envRO (L.img a.x.env) ∗ xQ Lw nd a t
  args a t := (tgt Lw K I hI hc L nd).args a t
  post a t s := xQ' Lw I a t s ∗ anyHeap
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := (tgt Lw K I hI hc L nd).acc a t

/-- The pre's memory: the lent areas, the caller's list and the keep are the native memory and the frame. -/
theorem memX (nd : Nat) (a : KArgs (Ilp.VW Lw) FA) (t : MachineData) (uk : ULoc) (G : SepProp)
    (hG : envRO (L.img a.x.env) ∗ xcX a.a.loc a.a.ks ⊢ uk.cells ∗ G) :
    envRO (L.img a.x.env) ∗ xQ Lw nd a t ⊢
      LPMem (gh Lw P a (nl uk a.a)) a.B a.S t.regs.rsp.toBitVec a.x.img a.x.tv a.x.kept.gen a.x.kept.walk ∗
        (Ilp.ilFrame Lw a.S a.x a.φ a.e ∗ G) := by
  have hm := memE Lw P a a.S a.B t.regs.rsp.toBitVec a.x a.φ a.e rfl
  have hs := lpmem_gh Lw P a (L0 a.a) (nl uk a.a) a.B a.S t.regs.rsp.toBitVec a.x.img a.x.tv a.x.kept.gen
    a.x.kept.walk
  rw [l0_cells, nl_cells, emp_sepConj] at hs
  unfold xQ
  rw [xc_eq]
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = (envRO (L.img a.x.env) ∗ xcX a.a.loc a.a.ks) ∗
    (Ilp.ilRest Lw a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)))) ?_
  refine Entails.trans (sepConj_mono_left hG) ?_
  rw [hm, ← hs]
  exact Entails.of_eq (by ac_rfl)

/-- **Step 1: the native contract (at `NV.tv (P i0)` of the entry's T image `i0`, any family `P` that fits) at
the knot's ghost.** -/
theorem lift_x {nd : Nat} (hnd : 32 ≤ nd) (hF : ConLecheX86.F2.Prove.F5c.Lift.NV.Fit P) {f : Int64} (hn : ∀ i0, (ConLecheX86.F2.Prove.F5c.ilpC (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P i0))).Meets 0 f) :
    (xC Lw K I hI hc L nd).Meets 0 f := by
  refine Contract.Meets.refine (Ilp.sigC_meets (c := fun i0 => ConLecheX86.F2.Prove.F5c.ilpC (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P i0))) hn) ?_
  intro a t m R hargs hacc hsat
  obtain ⟨⟨⟨hr14, hr15, ⟨hrdi, hrsi, hvls, hrdx, hrcx, hlive⟩, hrep, -, -, hlim, hneed⟩, hxa⟩, hfit⟩ := hargs
  obtain ⟨⟨hsA, htA, heA, -, hkA⟩, -, hsa⟩ := hacc
  have hrep0 := hrep
  obtain ⟨hok, htok, henv, -, hk⟩ := hrep0
  replace hk : ConLecheX86.F2.Prove.View.keptOKW L2 a.fe a.x.img a.x.kept a.σ := hk
  have hk' : ConLecheX86.F2.Prove.View.KeptOKW L2 a.fe a.x.img a.x.kept a.σ := hk.1
  have hwrap : a.x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64 := hk.2.wfit
  have hneed' : a.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hrE : EnvRep a.σ.store a.fe a.x.img (L.img a.x.env) := L.ok a.fe a.σ.store a.x.img a.x.env henv
  have heE : EnvAcc (L.img a.x.env) := L.acc a.S a.B a.x.env heA
  have hdecE := decode_of_live hok.wf hlive
  obtain ⟨hvH, hvD⟩ := vs_place hok hvls (Nat.min_le_right a.a.ks.length a.a.vs.length)
  have hmem : LpsFacts a.a.loc a.a.ks := by
    refine lps_facts (P := envRO (L.img a.x.env) ∗ (Ilp.ilRest Lw a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗
      memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat))) (R := R) (m := m) ?_
    refine SepProp.Satisfies.mono (Entails.of_eq ?_) hsat
    show (envRO (L.img a.x.env) ∗ xQ Lw nd a t.noMem) ∗ R = _
    unfold xQ
    rw [xc_eq]
    ac_rfl
  obtain ⟨uk, G, hG, hkH, hkd, hkacc⟩ := ks_place hrE heE a.a.loc a.a.ks t.noMem.regs.r15.toBitVec
    (Nat.min_le_left a.a.ks.length a.a.vs.length) hrdi
    (fun A hA => by simp only [F2.Prove.F11.Leaf.ilpXA, hA] at hxa; exact hxa)
    (fun A hA => by simp only [LpsFit, hA] at hfit; exact hfit) hmem
  refine ⟨⟨a.x.tv, gh Lw P a (nl uk a.a)⟩, Ilp.ilFrame Lw a.S a.x a.φ a.e ∗ G, ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ h => h⟩
  ·
    show _ ⊢ LPMem (gh Lw P a (nl uk a.a)) t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec
      t.noMem.regs.rsp.toBitVec a.x.img a.x.tv a.x.kept.gen a.x.kept.walk ∗ _
    rw [hr14, hr15]
    exact memX Lw L P nd a t.noMem uk G hG
  ·
    refine ⟨⟨hok, hF.enter htok (show ConLecheX86.F2.Prove.F7.EnvOKW a.fe a.σ.store a.x.img a.x.env from henv).decls, ⟨rfl, hkH, hvH, hvD, by simp [gh, nl]⟩, hk'.walkLen, hwrap, hk'.stamps⟩,
      ⟨hkd, ?_, hrdx⟩, ?_, ?_, hlim,
      (by show a.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat; omega)⟩
    · have h8 : ∀ u : Nat, 4 * u + 16 = 4 * (u + 4) := fun u => by omega
      rw [hrsi, h8 a.a.us] <;> rfl
    · show t.noMem.regs.rcx.toBitVec.toNat < 2 ^ 32
      rw [hrcx]; exact ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 hlive
    · show ∃ E, a.σ.store.decodeE t.noMem.regs.rcx.toBitVec.toNat = some E
      rw [hrcx]; exact Option.isSome_iff_exists.mp hdecE
  ·
    have hwr : WrOK a.x.kept.wb (8 * a.x.kept.walk.length) := by
      first
        | exact hkA.2.2.2.2.2
        | exact hkA.2.2.2.2.2.1
        | exact hkA.2.2.2.2.2.2.1
        | exact hkA.2.2.2.2.2.2.2
        | exact hkA.2.2.2.2.2.2.2.1
        | exact hkA.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ⟨fun j hj => absurd hj (by simp [gh, nl]), hkacc, trivial⟩, ?_, hsa⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec a.x.img
      rw [hr14, hr15]; exact hsA
    · show wT.acc t.noMem.regs.r14.toBitVec a.x.tv
      rw [hr14]; exact htA
    · show WrOK a.x.kept.wb (8 * aWords)
      rw [← hk'.walkLen]; exact hwr
  ·
    intro s
    simp only [Ilp.sigC, ConLecheX86.F2.Prove.F5c.ilpC, xC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun hP => ?_)
    rw [hrcx] at hP
    obtain ⟨hrun, hok', hv', -, hss, hwl, hst⟩ := hP
    obtain ⟨htok', hGe⟩ := hF.leave hv'
    obtain ⟨-, hlive', hrep', hgeom, hext⟩ :=
      Ilp.lift_core Lw ⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.e, a.lo, a.lim, ila0 a.a⟩ hrep hvD hdecE hrun hok' htok'
        hss hwl hst hGe
    rw [hr14, hr15]
    refine Entails.trans (memX' Lw P a t.noMem.regs.rsp.toBitVec uk G img' vi' gen' ws') (sepConj_mono_left ?_)
    unfold xQ'
    exact Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { a.σ with store := st' }
      (Entails.sepExists_right (Ilp.ximg Lw a.x img' vi' gen' ws') (Entails.sepExists_right a.φ
        (Entails.pure_right ⟨model_ok I (F2.Prove.F11.TierI.store_eq (TW Lw K I hI hc))
          (F2.Prove.F11.TierI.setStore_eq (TW Lw K I hI hc)) hrun, ⟨rfl, hlive'⟩, hrep', hgeom, hext,
          Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hok.top hss.1.old⟩ (Entails.refl _)))))

omit [XHost] in
/-- The environment's cells lend both of its list areas read-only. -/
theorem lends_envRO (S : BitVec 64) (e : EnvImg) : Lends (EnvCells S e) (envRO e) :=
  Lends.mono (Ilp.lends_env S e 1 1) (Entails.of_eq (by
    show ((e.eb ↦₆₄ᵣ* e.ews) ∗ emp) ∗ ((e.rb ↦₆₄ᵣ* e.rws) ∗ emp) = envRO e
    rw [sepConj_emp, sepConj_emp] <;> rfl))

theorem noro_Q' (a : KArgs (Ilp.VW Lw) FA) (t s : MachineData) : SepProp.NoRO (xQ' Lw I a t s) := by
  unfold xQ'
  refine SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj ((Ilp.noro_rest Lw _ _ _).sepConj ?_)
  unfold KnotWords LimitCell ConLecheX86.Prove.F7.FuelCell TowerCell
  exact (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
    (SepProp.NoRO.pointsTo64 _ _))).sepConj (SepProp.NoRO.memRegion _ _)

/-- **Step 2: the caller lends both environment areas read-only** (`X86WP.Heap.meets_lend`). -/
theorem lift_lend {nd : Nat} {f : Int64} (h : (xC Lw K I hI hc L nd).Meets 0 f) :
    (lendC (xC Lw K I hI hc L nd) (fun a _ => EnvCells a.S (L.img a.x.env)) (xQ Lw nd) (xQ' Lw I)).Meets 0 f :=
  meets_lend h (fun a _ => EnvCells a.S (L.img a.x.env)) (fun a _ => envRO (L.img a.x.env)) (xQ Lw nd) (xQ' Lw I)
    (fun a _ => lends_envRO a.S _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun a t s => noro_Q' Lw I a t s)

/-- **Step 3: the lending contract is the knot form** (the same ghost; `KCells` = `EnvCells` ∗ the rest, the
environment's cells `T.V`'s by `L.cells`; the caller's read-only list held twice). -/
theorem lift_tgt {nd : Nat} (hnd : 32 ≤ nd) (hF : ConLecheX86.F2.Prove.F5c.Lift.NV.Fit P) {f : Int64}
    (hn : ∀ i0, (ConLecheX86.F2.Prove.F5c.ilpC (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P i0))).Meets 0 f) : (tgt Lw K I hI hc L nd).Meets 0 f := by
  refine Contract.Meets.refine (lift_lend Lw K I hI hc L (lift_x Lw K I hI hc L P hnd hF hn)) ?_
  intro a t m R hargs hacc _
  refine ⟨a, xcX a.a.loc a.a.ks, ?_, hargs, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · show (KCells (Ilp.VW Lw) a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗
        (F2.Prove.F11.Leaf.ilpSig nd).xcells a.a ∗
        memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)) ⊢
      (EnvCells a.S (L.img a.x.env) ∗ xQ Lw nd a t.noMem) ∗ xcX a.a.loc a.a.ks
    have hcE : EnvCells a.S a.x.env = EnvCells a.S (L.img a.x.env) := L.cells a.S a.B a.x.env
    have hk : KCells (Ilp.VW Lw) a.S a.B a.x = (EnvCells a.S (L.img a.x.env) ∗ Ilp.ilRest Lw a.S a.B a.x) := by
      rw [← hcE]; exact Ilp.kcells_eq Lw a.S a.B a.x
    unfold xQ
    rw [hk, xc_eq]
    refine Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (Lend.dup (ro_xc a.a.loc a.a.ks))))) ?_
    exact Entails.of_eq (by ac_rfl)
  · intro s
    show (EnvCells a.S (L.img a.x.env) ∗ xQ' Lw I a t.noMem s) ∗ xcX a.a.loc a.a.ks ⊢
      (∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg (Ilp.VW Lw), ∃∗ φ' : Nat, ⌜xPost Lw I a s v σ' x' φ'⌝ ∗
        (KCells (Ilp.VW Lw) a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗
          (F2.Prove.F11.Leaf.ilpSig nd).xcells a.a ∗
          memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)))
    refine Entails.trans (Entails.of_eq (by ac_rfl : _ = xQ' Lw I a t.noMem s ∗
      (EnvCells a.S (L.img a.x.env) ∗ xcX a.a.loc a.a.ks))) ?_
    simp only [xQ', sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' =>
      Entails.sepExists_elim fun φ' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun hP => ?_)
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' (Entails.pure_right hP ?_))))
    have he : x'.env = a.x.env := hP.2.2.2.1.2.2.1
    have hcE : EnvCells a.S a.x.env = EnvCells a.S (L.img a.x.env) := L.cells a.S a.B a.x.env
    rw [Ilp.kcells_eq Lw, he, hcE, xc_eq]
    exact Entails.of_eq (by ac_rfl)

end Main

theorem instLPXK_of_native_dw {L2 : ConLecheX86.Model.Lim2} (Lw : WholeLaws L2) (T : F2.Prove.F11.TierI) (hTV : T.V = wholeKView Lw)
    (L : F2.Prove.F11.Leaf.EnvLink T.V) {nd : Nat} (hnd : 32 ≤ nd)
    (hn : ∀ i0, (ConLecheX86.F2.Prove.F5c.ilpC (F2.Compose.Bridge.dwT (wTg i0))).Meets 0 (Kraken.Labels.label! "inst_lparams")) :
    (withLpsFit (F2.Prove.F11.Leaf.instLPXK T L nd)).Meets 0 (Kraken.Labels.label! "inst_lparams") := by
  obtain ⟨V, K, I, hI, hc⟩ := T
  dsimp only at hTV
  subst hTV
  exact lift_tgt Lw K I hI hc L ConLecheX86.F2.Prove.F5c.Lift.NV.pd hnd ConLecheX86.F2.Prove.F5c.Lift.NV.fit_d hn

end ConLecheX86.F2.Prove.F5c.Lift.IlpX
