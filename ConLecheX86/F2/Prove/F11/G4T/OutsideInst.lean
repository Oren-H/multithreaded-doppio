import ConLecheX86.F2.Prove.F11.G4T.Common
import ConLecheX86.Prove.F11.DgenMajors
import ConLecheX86.F2.Prove.F11.G4T.OutsideInstEntryAux
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetOutsideInst
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.InstPisWithEnv
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.M4b.Proof.Facts.ExprOps
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.FSpec
open ConLecheX86.Prove.F11.G4T.FSpec (OiA resNS oiSig)
open ConLecheX86.F2.Prove.F11.G4T.CtorAt (viewLs_ok ls_facts KRest kcells_eq addr_ls4)
open ConLecheX86.Prove.F11.G4T.CtorAt (zx32_toNat cnt_toNat min_ult_false min_ult_true)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink instLPXK ilpSig famTeleXK ftXA)
open ConLecheX86.Prove.F11.Leaf (ILA KsLoc ftSig FTA IbFrom IbFromAcc EnvListAt)
open ConLecheX86.F2.Prove.Env (envFindC FindArgs)
open ConLecheX86.Prove.Env (EnvImg EnvCells CRecAt CRecOK kindOf KindAt ListAt u32At)
open ConLecheX86.Link.Ind ConLecheX86.Link.Ind.Facts

open ConLecheX86.F2.Prove.F11.G4T.OutsideInstEntryAux

namespace ConLecheX86.F2.Prove.F11.G4T.OutsideInst
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T

open_if_ns ConLecheX86.F2.Prove.F11.G4T.Code

/-! ## The model's run -/

section Model

variable (T : ConLecheX86.F2.Prove.F11.TierI)

/-- `fe.find? n` is the view's lookup, the state unchanged. -/
theorem find_ok (fe : EnvV) (n : Handle) (σ : RState) :
    @EnvV.find? RState T.I fe n σ = .ok (EnvV.findV σ.store fe n, σ) := by
  have e : T.I.store σ = σ.store := T.store_eq σ
  unfold EnvV.find? getStore
  show (pure (EnvV.findV (T.I.store σ) fe n) : AM RState _) σ = _
  rw [e]; rfl

/-- `view h` is the store's reading, the state unchanged. -/
theorem view_ok {h : Handle} {σ : RState} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    @view RState T.I h σ = .ok (v, σ) := by
  have e : T.I.store σ = σ.store := T.store_eq σ
  unfold view getStore
  show (match (T.I.store σ).viewE? h with | some v => pure v | none => fail _) σ = _
  rw [e, hv]; rfl

/-- **The model's run** of `targetOutsideInst` through the five calls and the sort test. -/
theorem oi_run {mode : ConLeche.CheckMode} {fe : EnvV} {I us : Handle} {ds : List Handle}
    {σ σ1 σ2 σ3 : RState} {cv : CValH} {caps : IndCapsH} {vs ibs : List Handle}
    {tyI tl ty r l : Handle}
    (hf : EnvV.findV σ.store fe I = some (.indInfo cv caps))
    (ht : @familyTelescopeF2 RState T.I mode fe cv caps σ = .ok (tyI, σ1))
    (hv : σ1.store.viewLs? us = some vs)
    (hi : @runStoreW RState T.I _ (instLPWTF2 (fun _ _ => true) · cv.lps vs tyI) σ1 = .ok (tl, σ2))
    (hp : @instPisWithF2 RState T.I ds tl σ2 = .ok (some ty, σ3))
    (hb : @piBinders RState T.I coreWalkFuel ty σ3 = .ok ((ibs, r), σ3))
    (hs : σ3.store.viewE? r = some (.sort l)) :
    @targetOutsideInstF2 RState T.I mode fe I us ds σ = .ok ((ibs.length, l), σ3) := by
  have hlp : @instLPFastF2 RState T.I coreWalkFuel cv.levelParams us tyI σ1 = .ok (tl, σ2) := by
    unfold instLPFastF2
    rw [RM.bind_ok (viewLs_ok T hv)]
    exact hi
  unfold targetOutsideInstF2
  rw [RM.bind_ok (find_ok T fe I σ)]
  rw [hf]
  dsimp only
  rw [RM.bind_ok ht, RM.bind_ok hlp, RM.bind_ok hp]
  dsimp only
  rw [RM.bind_ok hb]
  dsimp only
  rw [RM.bind_ok (view_ok T hs)]
  rfl

/-! ## The residual of `piBinders` is a live node -/

/-- The body of a live `∀` node is a live node. -/
theorem live_body {st : Store} (hwf : st.WF) {h ty b : Handle} (hv : st.viewE? h = some (.forallE ty b)) :
    LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  dsimp only at hs
  refine viewE_of_decodeE ?_
  cases hb : st.decodeE b with
  | none => rw [hb] at hs; simp [opt2] at hs
  | some _ => rfl

theorem oi_units_ge (v : NodeE) : 3 ≤ (Node.e v).units := by
  cases h : (Node.e v).small
  · rw [ConLecheX86.Prove.Store.units_big h]; have := ConLecheX86.Prove.F11.words_e_ge v; lia
  · rw [ConLecheX86.Prove.Store.units_small h]; exact Nat.le_refl 3

/-- **The residual of `piBinders` is a live expression node**: `piBinders` strips `∀` binders
of a live node, and every body of a live `∀` node is live. -/
theorem piBinders_live {X : Type} [IndCtx X] :
    ∀ (fuel : Nat) {h : Handle} {p : List Handle × Handle} {s s2 : X},
      (IndCtx.store s).WF → ((IndCtx.store s).viewE? h).isSome →
      (piBinders fuel h : AM X (List Handle × Handle)) s = .ok (p, s2) →
      ((IndCtx.store s).viewE? p.2).isSome := by
  intro fuel
  induction fuel with
  | zero =>
    intro h p s s2 _ _ hrun
    exact absurd hrun (fun hc => ExprOpsAux.fail_ok hc)
  | succ n ih =>
    intro h p s s2 hwf hl hrun
    simp only [piBinders] at hrun
    obtain ⟨tg, sa, h0, h1⟩ := ExprOpsAux.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := ExprOpsAux.tagOf_ok h0
    by_cases ht : (ExprOpsAux.tagV v == ETag.forallE) = true
    · rw [if_pos ht] at h1
      obtain ⟨ty, b, rfl⟩ := ExprOpsAux.tagV_forallE (by simpa using ht)
      obtain ⟨ov, sb, h2, h3⟩ := ExprOpsAux.bind_ok h1
      rw [ExprOpsAux.viewBind_apply, hv] at h2
      simp only [Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      dsimp only at h3
      obtain ⟨q, sc, h4, h5⟩ := ExprOpsAux.bind_ok h3
      obtain ⟨bs, e⟩ := q
      dsimp only at h5
      obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h5
      have hrec := ih hwf (live_body hwf hv) h4
      rw [he]
      exact hrec
    · rw [if_neg ht] at h1
      obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h1
      rw [he]
      exact hl

/-- **`piBinders` strips at most `fuel` binders**: each step takes one and recurses with `fuel - 1`. With the
model's own fuel this bounds the index count by `coreWalkFuel`, which is below `2^32` (`FSpec.resNS`). -/
theorem oi_piBinders_len {X : Type} [IndCtx X] :
    ∀ (fuel : Nat) {h : Handle} {p : List Handle × Handle} {s s2 : X},
      (piBinders fuel h : AM X (List Handle × Handle)) s = .ok (p, s2) → p.1.length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro h p s s2 hrun
    exact absurd hrun (fun hc => ExprOpsAux.fail_ok hc)
  | succ n ih =>
    intro h p s s2 hrun
    simp only [piBinders] at hrun
    obtain ⟨tg, sa, h0, h1⟩ := ExprOpsAux.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := ExprOpsAux.tagOf_ok h0
    by_cases ht : (ExprOpsAux.tagV v == ETag.forallE) = true
    · rw [if_pos ht] at h1
      obtain ⟨ty, b, rfl⟩ := ExprOpsAux.tagV_forallE (by simpa using ht)
      obtain ⟨ov, sb, h2, h3⟩ := ExprOpsAux.bind_ok h1
      rw [ExprOpsAux.viewBind_apply, hv] at h2
      simp only [Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      dsimp only at h3
      obtain ⟨q, sc, h4, h5⟩ := ExprOpsAux.bind_ok h3
      obtain ⟨bs, e⟩ := q
      dsimp only at h5
      obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h5
      have hrec := ih h4
      rw [he]
      simp only [List.length_cons]
      dsimp only at hrec ⊢
      lia
    · rw [if_neg ht] at h1
      obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h1
      rw [he]
      simp

/-- **A sort's level handle is a level node of the store** (the last clause of `FSpec.resNS`): what decodes as a
level is a level node. -/
theorem oi_viewL_of_decodeL {st : Store} {h : Handle} (hd : (st.decodeL h).isSome) :
    (st.viewL? h).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  have hi := ConLecheX86.Link.decodeL_inv hu
  cases u with
  | zero => rw [hi]; rfl
  | succ _ => obtain ⟨p, hv, -⟩ := hi; rw [hv]; rfl
  | max _ _ => obtain ⟨p, q, hv, -⟩ := hi; rw [hv]; rfl
  | imax _ _ => obtain ⟨p, q, hv, -⟩ := hi; rw [hv]; rfl
  | param _ => obtain ⟨p, hv, -⟩ := hi; rw [hv]; rfl

theorem oi_igeom_trans {x y z : KImg T.V} (h1 : IGeom T x y) (h2 : IGeom T y z) : IGeom T x z :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
    T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

end Model

/-! ## The W_IB room -/

section Room

variable [XHost]

/-- The room at its entry top is the floor form `IbFrom` that `ib_family_telescope` takes. -/
theorem ibFrom_intro {S rb rt rl : BitVec 64} (h : IbRoomOK rb rt rl) :
    IbRoom S rb rt rl ⊢ IbFrom S rb rl rt := by
  refine Entails.sepExists_right rt (Entails.pure_right ⟨h, Nat.le_refl _⟩ ?_)
  rw [Nat.sub_self, memRegion_zero, sepConj_emp]
  exact Entails.refl _

/-- The bytes the callees took, merged back into the free room. -/
theorem room_merge {S rb rt top rl : BitVec 64} (h1 : rt.toNat ≤ top.toNat) (h2 : top.toNat ≤ rl.toNat) :
    memRegion rt (top.toNat - rt.toNat) ∗ memRegion top (rl.toNat - top.toNat) =
      memRegion rt (rl.toNat - rt.toNat) := by
  have e : rt + BitVec.ofNat 64 (top.toNat - rt.toNat) = top := by
    apply BitVec.eq_of_toNat_eq
    have := top.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have := memRegion_split rt (top.toNat - rt.toNat) (rl.toNat - top.toNat) (by have := rl.isLt; lia)
  rw [show top.toNat - rt.toNat + (rl.toNat - top.toNat) = rl.toNat - rt.toNat by lia, e] at this
  exact this.symm

omit [XHost] in
theorem pts32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
/-- A W_IB list's bytes. -/
theorem words32_memRegion : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, h => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at h; lia)]
    exact SepProp.sepConj_mono (pts32_memRegion a v)
      (words32_memRegion vs (a + 4#64) (by simp only [List.length_cons] at h; lia))

omit [XHost] in
theorem cells32_length (hs : List Handle) : (G0.cells32 hs).length = hs.length := List.length_map _

omit [XHost] in
theorem oi_round8_ge (n : Nat) : n ≤ round8 n := by unfold round8; lia

/-! ## A callee's answer, opened -/

/-- The memory after a call whose `post` is `∃∗ u, ∃∗ v, ⌜P u v⌝ ∗ f u v`, opened. -/
theorem oi_sat_open2 {α β : Type} {A F : SepProp} {P : α → β → Prop} {f : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ u : α, ∃∗ v : β, ⌜P u v⌝ ∗ f u v) ∗ F)) :
    ∃ u v, P u v ∧ m ⊨ A ∗ (f u v ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh
  obtain ⟨u, v, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨u, v, hh.1, h, hh.2, hk⟩

/-- A pure fact inside the second part of an opened answer. -/
theorem oi_sat_pure {A C D F : SepProp} {φ : Prop} {m : Mem 64}
    (hm : m ⊨ A ∗ ((C ∗ (⌜φ⌝ ∗ D)) ∗ F)) : φ ∧ m ⊨ A ∗ ((C ∗ D) ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_pure_left_comm, sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

/-- **`ib_pi_binders`'s answer, opened**: the binders `bs` and the residual `r` it names, the room's invariant at
the new top, and the cells (the arena, the room, the list and its pad). -/
theorem oi_pb_open {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {st : MachineData}
    {A F : SepProp} {Ba S base top lim : BitVec 64} {img : StoreImg2} {X : Type} [inst : IndCtx X] {σ : X} {e : Handle}
    (h : ∀ (bs : List Handle) (r : Handle),
      (piBinders coreWalkFuel e : AM X (List Handle × Handle)) σ = .ok ((bs, r), σ) →
      G0.IbRoomGrow base top (round8 (4 * bs.length)) lim →
      wpS p Q E st (Satisfies (A ∗ (((X86WP.Heap.pointsToWords32 Ba img.us) ∗
        (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * bs.length))) lim ∗
          IbList top (G0.cells32 bs) ∗
          memRegion (top + BitVec.ofNat 64 (4 * bs.length))
            (round8 (4 * bs.length) - 4 * bs.length))) ∗ F)))) :
    wpS p Q E st (Satisfies (A ∗ ((∃∗ bs : List Handle, ∃∗ r : Handle,
      ⌜(piBinders coreWalkFuel e : AM X (List Handle × Handle)) σ = .ok ((bs, r), σ)⌝ ∗
        (ConLecheX86.F2.Prove.F11.G0.Arena Ba img ∗ G0.IbOut S base top lim bs)) ∗ F))) := by
  intro mm hmm
  obtain ⟨bs, r, hrun, hm2⟩ := oi_sat_open2 hmm
  simp only [G0.IbOut, ConLecheX86.F2.Prove.F11.G0.Arena] at hm2
  obtain ⟨hok, hm3⟩ := oi_sat_pure hm2
  exact h bs r hrun hok mm hm3

end Room

/-! ## The frame: seven words below the entry's `rsp` -/

section Frame

variable [XHost]

theorem frame_cell {lo r : BitVec 64} {n : Nat} (hn : lo.toNat + n + 8 ≤ r.toNat) (hb : n + 8 ≤ 56) :
    memRegion lo (r.toNat - n - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 (n + 8)) 8 ∗ memRegion lo (r.toNat - (n + 8) - lo.toNat) := by
  have hr := r.isLt
  have hn8 : (n : Nat) < 2 ^ 64 := by lia
  have e : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn8]; lia
  have hsp := memRegion_split_below (lo := lo) (r := r - BitVec.ofNat 64 n) (n := 8) (by rw [e]; lia)
  rw [e] at hsp
  rw [hsp]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn8,
    Nat.mod_eq_of_lt (show n + 8 < 2 ^ 64 by lia)]
  lia

/-- **The stack area at a frame of seven words** (four pushes and three slots). -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
          (memRegion (r - 56#64) 8 ∗ memRegion lo (r.toNat - 56 - lo.toNat))))))) := by
  rw [show r.toNat - lo.toNat = r.toNat - 0 - lo.toNat from rfl,
    frame_cell (n := 0) (by lia) (by lia), frame_cell (n := 8) (by lia) (by lia),
    frame_cell (n := 16) (by lia) (by lia), frame_cell (n := 24) (by lia) (by lia),
    frame_cell (n := 32) (by lia) (by lia), frame_cell (n := 40) (by lia) (by lia),
    frame_cell (n := 48) (by lia) (by lia)]

end Frame

/-! ## The cuts -/

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

theorem oi_out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-- The one cut, at `ib_target_outside_inst__n` (56 bytes below the entry's `rsp`), with the ghosts of the state
after `ib_family_telescope`. -/
inductive Cut
  | entry
  | n (top1 : BitVec 64) (cv : CValH) (caps : IndCapsH) (vs : List Handle) (tyI : Handle)
      (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (A : BitVec 64) (nd : BitVec 64)

/-- The facts at `ib_target_outside_inst__n`. -/
def NRegs (mode : ConLeche.CheckMode) (nF nI nP : Nat) (L : EnvLink T.V) (a : IArgs T OiA)
    (t s : MachineData) (top1 : BitVec 64) (cv : CValH) (caps : IndCapsH) (vs : List Handle) (tyI : Handle)
    (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (A nd : BitVec 64) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    s.regs.r13.toBitVec = a.a.A ∧ nd.toNat = a.a.ds.length ∧
    s.regs.rdi.toBitVec = A + 4#64 ∧
    s.regs.rsi.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * a.a.us + 16) ∧
    s.regs.rdx.toBitVec.toNat = min cv.lps.length vs.length ∧
    s.regs.rcx.toBitVec.toNat = tyI ∧
    EnvV.findV a.σ.store a.fe a.a.I = some (.indInfo cv caps) ∧
    @familyTelescopeF2 RState T.I mode a.fe cv caps a.σ = .ok (tyI, σ1) ∧
    σ1.store.viewLs? a.a.us = some vs ∧ LiveE σ1.store tyI ∧
    KRep T.V a.fe x1 σ1 ∧ IGeom T a.x x1 ∧ KAcc T.V a.S a.B x1 ∧ a.σ.store.Ext σ1.store ∧ φ1 ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ1.store a.x.img x1.img ∧
    a.rt.toNat ≤ top1.toNat ∧ IbRoomOK a.rb top1 a.rl ∧ EnvListAt (L.img x1.env) A cv.lps ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (outsideInstC T mode nF nI nP).args a s0 ∧
      (outsideInstC T mode nF nI nP).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x1.env = a.x.env

/-- The cut table. -/
def cuts (mode : ConLeche.CheckMode) (nF nI nP : Nat) (L : EnvLink T.V) (a : IArgs T OiA) (R : SepProp)
    (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_target_outside_inst" | .n .. => "ib_target_outside_inst__n"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (outsideInstC T mode nF nI nP).args a s ∧
        (outsideInstC T mode nF nI nP).acc a s
    | .n top1 cv caps vs tyI σ1 x1 φ1 A nd =>
        fun s => NRegs T mode nF nI nP L a t s top1 cv caps vs tyI σ1 x1 φ1 A nd
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((outsideInstC T mode nF nI nP).pre a t.noMem ∗ R))
    | .n top1 _ _ _ _ _ x1 φ1 _ nd => fun s => SepProp.Satisfies (
        ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.rt) ∗ (s.regs.rsp.toBitVec ↦₆₄ nd) ∗
        KCells T.V a.S a.B x1 ∗ KnotWords a.S a.lim φ1 false ∗
        IbRoom a.S a.rb top1 a.rl ∗ memRegion a.rt (top1.toNat - a.rt.toNat) ∗
        HsRO a.a.A a.a.ds ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 1
    | .n .. => fun _ => 0

set_option maxHeartbeats 4000000 in
/-- The region from the entry to the cut: `env_find`, the kind test, `ib_family_telescope`, the two counts. -/
theorem r_entry {k : Nat} (hk : XInfixAt IbTargetOutsideInst.code k) (mode : ConLeche.CheckMode)
    (nF nI nP : Nat) (L : EnvLink T.V) (hfl : FoundLive T.V)
    (hef : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : (famTeleXK T mode L nF).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (a : IArgs T OiA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T mode nF nI nP L a R ra t).Region ((outsideInstC T mode nF nI nP).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdxA, hcx, hnm, hls, hdsl⟩, hrep, hφ, hlim, hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := id hsaved
  have hneed' : a.lo.toNat + (64 + max nF (max nI (nP + 48))) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hmF : nF ≤ max nF (max nI (nP + 48)) := Nat.le_max_left _ _
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  refine oe_wpS_shape (A := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (K := KCells T.V a.S a.B a.x)
    (W := KnotWords a.S a.lim a.φ false) (I := IbRoom a.S a.rb a.rt a.rl) (X := HsRO a.a.A a.a.ds)
    (mr := memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) (R := R) ?_
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hcarve : memRegion a.lo (s.regs.rsp.toBitVec.toNat - 56 - a.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 56#64 - 8#64) 8 ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - 56 - 8 - a.lo.toNat) := by
    have h := memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec - 56#64) (n := 8)
      (by rw [hr56]; lia)
    rwa [hr56] at h
  have hrdTop : RdOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14]; exact RdOK.of_wr hra.2.1
  have hwrTop : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14]; exact hra.2.1
  rw [← hsp, frame7 h56]
  simp only [IbRoom]
  rw [← h14]
  xrun hk
  rw [h14]
  rw [show ((a.S + 936#64) ↦₆₄ a.rb) ∗ ((a.S + 944#64) ↦₆₄ a.rt) ∗ ((a.S + 952#64) ↦₆₄ a.rl) ∗
      memRegion a.rt (a.rl.toNat - a.rt.toNat) = IbRoom a.S a.rb a.rt a.rl from rfl]
  rw [hcarve]
  refine oe_wpS_callEF (by xtgt) hef L
    (F := ((s.regs.rsp.toBitVec - 48#64) ↦₆₄ a.rt) ∗ ((s.regs.rsp.toBitVec - 56#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      IbRoom a.S a.rb a.rt a.rl ∗ HsRO a.a.A a.a.ds ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
      memRegion a.lo (s.regs.rsp.toBitVec.toNat - 56 - 8 - a.lo.toNat) ∗ R)
    (S := a.S) (B := a.B) (lim := a.lim) (x := a.x) (φ := a.φ) (e := false) (fe := a.fe)
    (σ := a.σ) (n := a.a.I) ?hmem h14 h15 hdi hnm hrep ?hφ hka ?hal hdf ?hstk ?hret ?hend
  case hmem => xent
  case hφ => have h := hφ; simp only [fuelTop] at h; lia
  case hal => rw [hr56]; lia
  case hstk =>
    have hb := harea.below (n := 64) (by lia)
    have hg := hb.guard (slack := 0) (by have := hb.1; lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hg
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · iterate 12 apply any_absorb
      exact hm'
  case hret =>
    intro s1 φ1 hφ1 hres
    simp only [envFindC] at hres
    obtain ⟨hfind, hrdi1, -, -, -⟩ := hres
    cases hfv : EnvV.findV a.σ.store a.fe a.a.I with
    | none =>
      rw [hfv] at hfind
      dsimp only at hfind
      obtain ⟨hrax0, hrdx0⟩ := hfind
      xrun hk
      xend
      refine oe_out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14' h15' rfl hkept ?_
      oe_xanyR2 hm
    | some c =>
      rw [hfv] at hfind
      dsimp only at hfind
      xstep 2
      · xend
        refine oe_out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14' h15' rfl hkept ?_
        oe_xanyR2 hm
      · simp only [afterCall] at hfind
        obtain ⟨ws, lim, o, hraxo, hcarea, hcrec⟩ := oe_crecAt_site hfind
        have hrdArea : RdOK s1.regs.rdx.toBitVec (8 * ws.length) := oe_area_rdok L a.S a.B a.x hka hcarea
        obtain ⟨hlimL, hwlen⟩ := oe_area_len L a.x hrep.2.2.1 hcarea
        have hob : o + 6 ≤ ws.length := by have := hcrec.1; lia
        rw [hraxo] at hfind
        obtain ⟨Rst, hK⟩ := oe_kcells_area L a.S a.B a.x hcarea
        rw [hK]
        simp only [sepConj_assoc]
        have hraxU : s1.regs.rax = ⟨s1.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * o)⟩ := by
          apply UInt64.toBitVec_inj.mp; exact hraxo
        rw [hraxU]
        have E3 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, h14, h15, hdxA, hbx, hbp, h12⟩, ⟨h13, h14', h15', hcarve,
            hrdi1, hfv, hraxo, hK, hraxU⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
        clear hsp hdf hal h14 h15 hdxA hbx hbp h12 h13 h14' h15' hcarve hrdi1 hfv hraxo hK hraxU
        xstep 7
        all_goals obtain ⟨⟨hsp, hdf, hal, h14, h15, hdxA, hbx, hbp, h12⟩, ⟨h13, h14', h15', hcarve, hrdi1, hfv, hraxo,
                    hK, hraxU⟩⟩ := E3 ()
        case ht =>
          xend
          refine oe_out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14' h15' rfl hkept ?_
          oe_xanyR2 hm
        have hk4 : BitVec.setWidth 8 (ws.getD ((BitVec.ofNat 64 (8 * o)).toNat / 8) 0#64) = 4#8 := by assumption
        have hoN : (BitVec.ofNat 64 (8 * o)).toNat / 8 = o := by
          simp only [BitVec.toNat_ofNat]; lia
        rw [hoN] at hk4
        obtain ⟨cv, caps, hcv⟩ := oe_ind_of_kind hcrec (oe_kind_eq hk4)
        subst hcv
        rw [← sepConj_assoc (s1.regs.rdx.toBitVec ↦₆₄* ws) Rst,
          ← sepConj_assoc (X86WP.Heap.pointsToWords32 a.B a.x.img.us) ((s1.regs.rdx.toBitVec ↦₆₄* ws) ∗ Rst), ← hK]
        have hcarve2 : memRegion a.lo ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat) =
            memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗
              memRegion a.lo (s.regs.rsp.toBitVec.toNat - 56 - 8 - a.lo.toNat) := by
          rw [hr56, hcarve,
            show s.regs.rsp.toBitVec - 56#64 - 8#64 = s.regs.rsp.toBitVec - 64#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        have hb64 : StackArea a.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
          have hb := harea.below (n := 64) (by lia)
          rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64
            from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
        refine ConLecheX86.F2.Prove.F11.Leaf.wpS_callKX T.V
          (F := ((s.regs.rsp.toBitVec - 48#64) ↦₆₄ a.rt) ∗
            ((s.regs.rsp.toBitVec - 56#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
            (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ HsRO a.a.A a.a.ds ∗
            memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ R)
          (by xtgt) hft
          ⟨a.S, a.B, a.fe, a.x, a.σ, φ1, false, a.lo, a.lim, ⟨cv, caps, a.S, a.rb, a.rl, a.rt⟩⟩
          ?hmem h14 h15
          (hfl a.fe a.σ.store a.x.img a.x.env hrep.2.2.1 a.a.I (.indInfo cv caps) hfv)
          ⟨rfl, rfl, ?hcrec⟩ hrep ?hn ?htop hlim ?hneed hka hra hb64 ?hal rfl ?hret ?hend
        case hcrec =>
          simpa only [oe_callEntry_rdi, oe_callEntry_rsi] using hfind
        case hmem =>
          refine Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
                (sepConj_mono_left (ibFrom_intro hroom)))))))))))) ?_
          simp only [ConLecheX86.F2.Prove.F7.KAt, ftSig]
          rw [hcarve2]
          xent
        case hn => exact Nat.le_trans hφ1 hφ
        case htop => exact Nat.le_trans hφ1 hφ
        case hneed => simp only [ftSig]; rw [hr56]; lia
        case hal => rw [hr56]; lia
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14'
          · rw [F7.callEntry_r15]; exact h15'
          · iterate 9 apply any_absorb
            exact hm'
        case hret =>
          intro s2 tyI σ1 x1 φ2 hftm hres hrep1 hgeom1 hext1 hφ2 hext1_pk
          simp only [ConLecheX86.F2.Prove.F7.KAt, ftSig] at *
          refine oe_wpS_exNat (Entails.trans (sepConj_mono_right (sepConj_mono_right
            (oe_ibFrom_open a.S a.rb a.rl a.rt _))) (Entails.trans (sepConj_mono_right oe_ex_pull)
              oe_ex_pull)) ?_
          rintro top1 ⟨hroom1, hrt1⟩
          have henv1 : x1.env = a.x.env := hgeom1.2.2.1
          have hcarea1 : OECrecArea (L.img x1.env) s1.regs.rdx.toBitVec ws lim := by
            rw [henv1]; exact hcarea
          obtain ⟨Rst1, hK1⟩ := oe_kcells_area L a.S a.B x1 hcarea1
          rw [hK1]
          simp only [sepConj_assoc]
          have hlist : ListAt ws lim (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32) cv.lps :=
            hcrec.2.2.1
          have hpidx : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32))).toNat
              = ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 := by
            rw [zx32_toNat]
            simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
              Nat.shiftRight_eq_div_pow]
          have hplen : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 + 1 ≤ ws.length := by
            have h1 := hlist.1
            have h2 : 1 ≤ ConLecheX86.Prove.Env.listWords cv.lps.length := by
              simp only [ConLecheX86.Prove.Env.listWords]; lia
            lia
          obtain ⟨vs, hvs0⟩ := hls
          have hvs : σ1.store.viewLs? a.a.us = some vs := hext1.viewLs? hvs0
          obtain ⟨hus2, husw, husl⟩ := ls_facts hrep1.1.wf2 hrep1.1.arena hvs
          have hcap1 : x1.img.us.length ≤ 2 ^ 32 := hrep1.1.arena.len ▸ hrep1.1.wf.cap_le
          have hus32 : a.a.us < 2 ^ 32 :=
            Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by lia) hus2) hcap1
          have husx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = a.a.us := by
            rw [zx32_toNat, BitVec.toNat_setWidth, hsi]; lia
          have hka1 : KAcc T.V a.S a.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeom1
          have hB8 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := (h15 ▸ hka1.1.2.1)
          have hidx1 : ((BitVec.ofNat 64 (8 * o)).toNat + 12) / 8 = o + 1 := by
            simp only [BitVec.toNat_ofNat]; lia
          have hsh1 : 8 * (((BitVec.ofNat 64 (8 * o)).toNat + 12) % 8) = 32 := by
            simp only [BitVec.toNat_ofNat]; lia
          have hp32 : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 < 2 ^ 32 := by
            simp only [ConLecheX86.Prove.Store.fld]; lia
          have hraxv : (BitVec.setWidth 64
              (x1.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat + 2)
                0#32)).toNat = vs.length := by
            rw [husx]; exact unit_val husw husl
          have hrdxv : (BitVec.setWidth 64 (BitVec.setWidth 32
              (ws.getD (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32))).toNat
                0#64))).toNat = cv.lps.length := by
            rw [hpidx, zx32_toNat]; exact oe_list_count hlist
          have E4 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, h14, h15, hdxA, hbx, hbp, h12⟩, ⟨h13, h14', h15', hcarve,
              hrdi1, hraxo, hK, hraxU, hk4⟩, ⟨hoN, hfv, hcarve2, hftm, henv1, hK1, hvs0, hvs, hidx1⟩⟩ :
              (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
              _ ∧ _))
          clear hsp hdf hal h14 h15 hdxA hbx hbp h12 h13 h14' h15' hcarve hrdi1 hraxo hK hraxU hk4 hoN hfv hcarve2
            hftm henv1 hK1 hvs0 hvs hidx1
          xstep 3
          all_goals obtain ⟨⟨hsp, hdf, hal, h14, h15, hdxA, hbx, hbp, h12⟩, ⟨h13, h14', h15', hcarve, hrdi1, hraxo,
                      hK, hraxU, hk4⟩, ⟨hoN, hfv, hcarve2, hftm, henv1, hK1, hvs0, hvs, hidx1⟩⟩ := E4 ()
          rw [hidx1, hsh1, ← h15]
          have E5 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, h14, h15, hdxA, hbx, hbp, h12⟩, ⟨h13, h14', h15', hcarve,
              hrdi1, hraxo, hK, hraxU, hk4⟩, ⟨hoN, hfv, hcarve2, hftm, henv1, hK1, hvs0, hvs, hidx1⟩⟩ :
              (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
              _ ∧ _))
          clear hsp hdf hal h14 h15 hdxA hbx hbp h12 h13 h14' h15' hcarve hrdi1 hraxo hK hraxU hk4 hoN hfv hcarve2
            hftm henv1 hK1 hvs0 hvs hidx1
          xrun hk
          all_goals obtain ⟨⟨hsp, hdf, hal, h14, h15, hdxA, hbx, hbp, h12⟩, ⟨h13, h14', h15', hcarve, hrdi1, hraxo,
                      hK, hraxU, hk4⟩, ⟨hoN, hfv, hcarve2, hftm, henv1, hK1, hvs0, hvs, hidx1⟩⟩ := E5 ()
          case ht =>
            xcut (.n top1 cv caps vs tyI σ1 x1 φ2
              (s1.regs.rdx.toBitVec +
                BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32))
              s.regs.rcx.toBitVec)
            case pre =>
              refine ⟨?_, rfl, hkept, h14', h15', h14' ▸ h14, h15' ▸ h15, hdxA, hcx, ?_, ?_,
                min_ult_false hraxv hrdxv (by assumption), hres.1, hfv, hftm, hvs, hres.2, hrep1,
                ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeom1, hka1, hext1, Nat.le_trans hφ2 hφ1, hext1_pk, hrt1, hroom1,
                oe_envListAt_of_area hcarea1 hlist, ⟨s, hsp, hargs, hacc⟩, hsp ▸ hal, henv1⟩
              · rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
              · rw [oe_mul8 _ _ _ hpidx]
              · exact addr_ls4 _ _ _ husx
            case mem =>
              rw [h15, ← sepConj_assoc (s1.regs.rdx.toBitVec ↦₆₄* ws) Rst1,
                ← sepConj_assoc (X86WP.Heap.pointsToWords32 a.B x1.img.us) ((s1.regs.rdx.toBitVec ↦₆₄* ws) ∗ Rst1), ← hK1,
                hbx, hbp, h12, h13] at hm
              xsep hm
          xcut (.n top1 cv caps vs tyI σ1 x1 φ2
            (s1.regs.rdx.toBitVec +
              BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32))
            s.regs.rcx.toBitVec)
          case pre =>
            refine ⟨?_, rfl, hkept, h14', h15', h14' ▸ h14, h15' ▸ h15, hdxA, hcx, ?_, ?_,
              min_ult_true hraxv hrdxv (by assumption), hres.1, hfv, hftm, hvs, hres.2, hrep1,
              ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeom1, hka1, hext1, Nat.le_trans hφ2 hφ1, hext1_pk, hrt1, hroom1,
              oe_envListAt_of_area hcarea1 hlist, ⟨s, hsp, hargs, hacc⟩, hsp ▸ hal, henv1⟩
            · rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            · rw [oe_mul8 _ _ _ hpidx]
            · exact addr_ls4 _ _ _ husx
          case mem =>
            rw [h15, ← sepConj_assoc (s1.regs.rdx.toBitVec ↦₆₄* ws) Rst1,
              ← sepConj_assoc (X86WP.Heap.pointsToWords32 a.B x1.img.us) ((s1.regs.rdx.toBitVec ↦₆₄* ws) ∗ Rst1), ← hK1,
              hbx, hbp, h12, h13] at hm
            xsep hm

set_option maxHeartbeats 4000000 in
/-- The region from the cut to the return: `inst_lparams`, `ib_inst_pis_with`, `ib_pi_binders`, the sort test. -/
theorem r_n {k : Nat} (hk : XInfixAt IbTargetOutsideInst.code k) (mode : ConLeche.CheckMode)
    (nF nI nP : Nat) (L : EnvLink T.V)
    (hil : (instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hip : (InstPis.ipwEC T nP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders"))
    (a : IArgs T OiA) (R : SepProp) (ra : Int64) (t : MachineData)
    (top1 : BitVec 64) (cv : CValH) (caps : IndCapsH) (vs : List Handle) (tyI : Handle)
    (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (A nd : BitVec 64) :
    (cuts T mode nF nI nP L a R ra t).Region ((outsideInstC T mode nF nI nP).Outcome 0 a R ra t)
      (.n top1 cv caps vs tyI σ1 x1 φ1 A nd) := by
  xenter hk
  obtain ⟨htsp, hdf, hkept, hs14, hs15, h14, h15, h13, hnd, hrdi, hrsi, hrdx, hrcx, hfind, hftm, hvs, htyl,
    hrep1, hgeom1, hka1, hext1, hφ1, hext1_pk, hrt1, hroom1, hEL, ⟨s0, hs0, hargs, hacc⟩, hal, henv1⟩ := hpre
  obtain ⟨⟨-, -, ⟨hdi0, hsi0, hdx0, hcx0, hnm, hls, hdslive⟩, hrep, hφ, hlim, hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (64 + max nF (max nI (nP + 48))) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hmI : nI ≤ max nF (max nI (nP + 48)) := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hmP : nP + 48 ≤ max nF (max nI (nP + 48)) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hwrA : WrOK a.lo (t.regs.rsp.toBitVec.toNat + 8 - a.lo.toNat) := harea.2.2
  have hrdj : ∀ j : Nat, j ≤ 56 → RdOK (s.regs.rsp.toBitVec + BitVec.ofNat 64 j) 8 := by
    intro j hj
    refine RdOK.of_wr (hwrA.within ?_)
    have e : (s.regs.rsp.toBitVec + BitVec.ofNat 64 j - a.lo).toNat =
        s.regs.rsp.toBitVec.toNat + j - a.lo.toNat := by
      have := a.lo.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (show j < 2 ^ 64 by lia)]
      lia
    rw [e]; lia
  have hrd0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := hrdj 0 (by lia); simpa using this
  have hrd8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hrdj 8 (by lia)
  have hrd24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hrdj 24 (by lia)
  have hrd32 : RdOK (s.regs.rsp.toBitVec + 32#64) 8 := hrdj 32 (by lia)
  have hrd40 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := hrdj 40 (by lia)
  have hrd48 : RdOK (s.regs.rsp.toBitVec + 48#64) 8 := hrdj 48 (by lia)
  have hrd56 : RdOK (s.regs.rsp.toBitVec + 56#64) 8 := hrdj 56 (by lia)
  xrun hk
  refine ConLecheX86.F2.Prove.F11.Leaf.wpS_callKX T.V (F := ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.rt) ∗ (s.regs.rsp.toBitVec ↦₆₄ nd) ∗
      IbRoom a.S a.rb top1 a.rl ∗ memRegion a.rt (top1.toNat - a.rt.toNat) ∗
      HsRO a.a.A a.a.ds ∗ R) (by xtgt) hil
    (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨cv.lps, a.a.us, vs, tyI, .env A⟩⟩ : KArgs T.V ILA)
    ?hmem ?h14 ?h15 ?hregs ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt ilpSig
    dsimp only
    xent
  case h14 => rw [hs14]; exact h14
  case h15 => rw [hs15]; exact h15
  case hregs => exact ⟨hrdi, hrsi, hvs, hrdx, hrcx, htyl⟩
  case hxa => exact hEL
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 hφ
  case htop => exact Nat.le_trans hφ1 hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nI + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka1
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hs14
    · rw [F7.callEntry_r15]; exact hs15
    · iterate 11 apply any_absorb
      exact hm'
  case hret =>
    intro s1 tl σ2 x2 φ2 hMi hresi hrep2 hg2 hext2 hφ2 hext2_pk
    delta ConLecheX86.F2.Prove.F7.KAt
    simp only [ilpSig]
    obtain ⟨hax1, htll⟩ := hresi
    have hka2 : KAcc T.V a.S a.B x2 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hg2
    have hdsl2 : ∀ d ∈ a.a.ds, LiveE σ2.store d :=
      fun d hd => LiveE.ext hext2 (LiveE.ext hext1 (hdslive d hd))
    have hraT : IbRoomAcc a.S top1 a.rl := by
      obtain ⟨r1, r2, r3, r4⟩ := hra
      refine ⟨r1, r2, r3, r4.within ?_⟩
      have e : (top1 - a.rt).toNat = top1.toNat - a.rt.toNat := by
        have := top1.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      have := hroom1.le2
      rw [e]; lia
    xrun hk
    refine ConLecheX86.F2.Prove.F11.wpS_callIE T (F := ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.rt) ∗ (s.regs.rsp.toBitVec ↦₆₄ nd) ∗
        memRegion a.rt (top1.toNat - a.rt.toNat) ∗ R) (by xtgt) hip
      (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, top1, a.rl,
        ⟨a.a.A, a.a.ds, tl⟩⟩ : IArgs T InstPis.IPA)
      ?hmem2 ?h142 ?h152 ?hregs2 ?hxargs2 ?hrep2 ?htop2 ?hlo2 ?hneed2 ?hroom2 ?hacc2 ?hracc2 ?hxacc2 ?harea2
      ?hal2 ?hdf2 ?hret2 ?hend2
    case hmem2 =>
      delta ConLecheX86.F2.Prove.F11.IAt InstPis.ipSig
      dsimp only
      xent
    case h142 => rw [hs14]; exact h14
    case h152 => rw [hs15]; exact h15
    case hregs2 => exact ⟨h13, hnd, hax1, htll, hdsl2⟩
    case hxargs2 => trivial
    case hrep2 => exact hrep2
    case htop2 => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)
    case hlo2 => exact hlim
    case hneed2 => show a.lo.toNat + (nP + 48) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom2 => exact hroom1
    case hacc2 => exact hka2
    case hracc2 => exact hraT
    case hxacc2 => trivial
    case harea2 => exact harea'
    case hal2 => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf2 => rfl
    case hend2 =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact hs14
      · rw [F7.callEntry_r15]; exact hs15
      · iterate 9 apply any_absorb
        exact hm'
    case hret2 =>
      intro s2 ov σ3 x3 φ3 rt3 hMp hresp hrep3 hg3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 henvp
      delta ConLecheX86.F2.Prove.F11.IAt
      simp only [InstPis.ipSig]
      have e14 : s.regs.r14.toBitVec = a.S := by rw [hs14]; exact h14
      have e15 : s.regs.r15.toBitVec = a.B := by rw [hs15]; exact h15
      have hwf3 : σ3.store.WF := hrep3.1.wf
      have hwf32 : σ3.store.WF2 := hrep3.1.wf2
      have har3 : ArenaOK2 σ3.store x3.img.us := hrep3.1.arena
      have hcap3 := hwf3.cap_le
      have hlen3 := har3.len
      have hB3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) :=
        by rw [e15]; exact hka3.1.2.1
      have hwr944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [e14]; exact hra.2.1
      have hrt13 : a.rt.toNat ≤ rt3.toNat := Nat.le_trans hrt1 hrt3
      have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
        have := s.regs.rsp.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      cases ov with
      | none =>
        have hax : s2.regs.rax.toBitVec.toNat = 0 := hresp
        xstep 4
        ·
          xend
          refine oi_out_end T ConLecheX86.Prove.Exit.GiveUp.reject hs14 hs15
            (by first | rfl | exact hdf) hkept ?_
          iterate 13 apply any_absorb
          exact any_frame hm
        ·
          exfalso
          have hne : (s2.regs.rax.toBitVec == 0#64) = false := by assumption
          rw [beq_eq_false_iff_ne, ne_eq] at hne
          exact hne (BitVec.eq_of_toNat_eq (by rw [hax]; rfl))
      | some ty =>
        have hax : s2.regs.rax.toBitVec.toNat = ty := hresp.1
        have htyl3 : LiveE σ3.store ty := hresp.2
        obtain ⟨vty, hvty⟩ := htyl3.node
        have hty1 : 1 ≤ ty := (handle_bounds hwf3 hvty).1
        have hwf3T : (T.I.store σ3).WF := by rw [T.store_eq]; exact hwf3
        have hviewty : ((T.I.store σ3).viewE? ty).isSome := by rw [T.store_eq]; exact htyl3
        xstep 4
        ·
          exfalso
          have h0 : s2.regs.rax.toBitVec = 0#64 := by assumption
          rw [h0, show ((0#64 : BitVec 64)).toNat = 0 from by decide] at hax
          first
            | lia
            | (rw [← hax] at hty1; exact absurd hty1 (by decide))
        ·
          refine wpS_callR' (x := (⟨σ3, x3.img, a.rb, rt3, a.rl⟩ : ConLecheX86.F2.Prove.F11.G0.LArgs RState)) (D := 8)
            (F := KRest T.V a.S a.B x3 ∗ KnotWords a.S a.lim φ3 false ∗
              (HsRO a.a.A a.a.ds ∗ memRegion top1 (rt3.toNat - top1.toNat)) ∗
              memRegion a.lo (s.regs.rsp.toBitVec.toNat - 8 - a.lo.toNat) ∗
              (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
                memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
                ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.rt) ∗ (s.regs.rsp.toBitVec ↦₆₄ nd) ∗
                memRegion a.rt (top1.toNat - a.rt.toNat) ∗ R))
            (by xtgt) hpb (by lia) (by decide) ?hmem3 ?hal3 ?hdf3 ?hargs3 ?hret3 ?hend3 ?hacc3 ?hstk3
          case hmem3 =>
            simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, ConLecheX86.F2.Prove.F11.G0.LCells, ConLecheX86.F2.Prove.F11.G0.Arena, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64]
            rw [e14, e15, kcells_eq,
              memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by lia)]
            xent
          case hal3 => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
          case hdf3 => first | rfl | exact hdf
          case hargs3 =>
            simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, ConLecheX86.F2.Prove.F11.G0.ArenaR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨⟨by rw [T.store_eq]; exact hwf32, ?_⟩, ?_, hroom3⟩
            · rw [T.store_eq]; exact har3
            · simp only [hax]; exact hviewty
          case hacc3 =>
            simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, ConLecheX86.F2.Prove.F11.G0.ArenaAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hB3, ?_⟩
            · rw [e14]
              obtain ⟨r1, r2, r3, r4⟩ := hra
              refine ⟨r1, r2, r3, r4.within ?_⟩
              have hl2 : rt3.toNat ≤ a.rl.toNat := hroom3.le2
              have e : (rt3 - a.rt).toNat = rt3.toNat - a.rt.toNat := by
                have := rt3.isLt
                have := a.rt.isLt
                have := hrt13
                simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
                lia
              rw [e]; lia
          case hstk3 =>
            show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
            exact StackArea.guard (slack := 0) harea' (by rw [hsub8]; have := harea'.1; lia)
          case hend3 =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact hs14
            · rw [F7.callEntry_r15]; exact hs15
            · iterate 13 apply any_absorb
              exact hm'
          case hret3 =>
            intro s3 hres3
            simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
              Reg64s.set64] at hres3
            obtain ⟨bs, r, hpbrun, hrax3, hrdx3, hrcx3⟩ := hres3
            simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            have hpbrun' : @piBinders RState T.I coreWalkFuel ty σ3 = .ok ((bs, r), σ3) := by
              rw [← hax]; exact hpbrun
            have hlivr : ((T.I.store σ3).viewE? r).isSome :=
              @piBinders_live RState T.I coreWalkFuel ty (bs, r) σ3 σ3 hwf3T hviewty hpbrun'
            obtain ⟨vr, hvr⟩ := Option.isSome_iff_exists.mp (by rwa [T.store_eq] at hlivr :
              (σ3.store.viewE? r).isSome)
            obtain ⟨hr1, hspan⟩ := ConLecheX86.F2.Prove.F11.viewE_span hwf32 har3 hvr
            replace hspan : @LE.le Nat instLENat
              (@HAdd.hAdd Nat Nat Nat instHAdd r (Node.e vr).units) x3.img.us.length := hspan
            have htag := ConLecheX86.F2.Prove.F11.viewE_tag har3 hvr
            have hw3 : 3 ≤ (Node.e vr).units := oi_units_ge vr
            have hbyte : (BitVec.setWidth 8 (x3.img.us.getD s3.regs.rax.toBitVec.toNat 0#32)).toNat =
                Store.tagOf (Node.e vr) := by
              rw [hrax3, BitVec.toNat_setWidth, ← htag]; rfl
            have hj : s3.regs.rax.toBitVec.toNat < x3.img.us.length := by lia
            refine oi_pb_open (X := RState) (inst := T.I) (σ := σ3) fun bs' r' hrun' hok' => ?_
            have hbs : bs' = bs := by
              have heq := hrun'.symm.trans hpbrun
              simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at heq
              first | exact heq.1 | exact heq.1.1
            rw [hbs] at hok' ⊢
            simp only [IbRoom]
            have E10 := fun (_ : Unit) => (⟨⟨htsp, hdf, hs14, hs15, h14, h15, h13, hrdi, hrsi⟩, ⟨hfind, hftm, hvs,
                hs0, hal, henv1, hdx0, hs56, hMi⟩, ⟨henvp, e14, e15, hMp, hvty, hviewty, hpbrun, hrdx3, hpbrun'⟩,
                ⟨hlivr, hvr, htag, hrun', hbs⟩⟩ :
                (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
                ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
            clear htsp hdf hs14 hs15 h14 h15 h13 hrdi hrsi hfind hftm hvs hs0 hal henv1 hdx0 hs56 hMi henvp e14 e15
              hMp hvty hviewty hpbrun hrdx3 hpbrun' hlivr hvr htag hrun' hbs
            xstep 13
            all_goals obtain ⟨⟨htsp, hdf, hs14, hs15, h14, h15, h13, hrdi, hrsi⟩, ⟨hfind, hftm, hvs, hs0, hal, henv1,
                        hdx0, hs56, hMi⟩, ⟨henvp, e14, e15, hMp, hvty, hviewty, hpbrun, hrdx3, hpbrun'⟩, ⟨hlivr, hvr,
                        htag, hrun', hbs⟩⟩ := E10 ()
            ·
              xend
              refine oi_out_end T ConLecheX86.Prove.Exit.GiveUp.reject hs14 hs15
                (by first | rfl | exact hdf) hkept ?_
              iterate 14 apply any_absorb
              exact any_frame hm
            ·
              have h3n : (BitVec.setWidth 8 (x3.img.us.getD s3.regs.rax.toBitVec.toNat 0#32)).toNat = 3 := by
                have hlt := (BitVec.setWidth 8 (x3.img.us.getD s3.regs.rax.toBitVec.toNat 0#32)).isLt
                have h32 : BitVec.setWidth 32 (BitVec.setWidth 8
                    (x3.img.us.getD s3.regs.rax.toBitVec.toNat 0#32)) = 3#32 := by
                  first
                    | assumption
                    | (have hb : (BitVec.setWidth 32 (BitVec.setWidth 8
                          (x3.img.us.getD s3.regs.rax.toBitVec.toNat 0#32)) == 3#32) = true := by assumption
                       exact beq_iff_eq.mp hb)
                have h' := congrArg BitVec.toNat h32
                simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h' ⊢
                lia
              have htag3 : Store.tagOf (Node.e vr) = 3 := by rw [← hbyte]; exact h3n
              obtain ⟨l, rfl⟩ : ∃ l, vr = .sort l := by
                cases vr <;> simp [Store.tagOf] at htag3
                exact ⟨_, rfl⟩
              have hfo : u64At x3.img.us (r + 2) = pack l 0 := ConLecheX86.F2.Prove.F11.viewE_fields har3 hvr
              have hul : @LT.lt Nat instLTNat l r :=
                hwf3.kids_lt (ConLecheX86.Prove.F11.node_of_viewE hvr) l (by simp [Node.kids])
              have hl32 : @LT.lt Nat instLTNat l (2 ^ 32) := by
                have := hwf3.cap_le
                have : x3.img.us.length = σ3.store.cap := har3.len
                lia
              have hrdxl : (BitVec.setWidth 64
                  (x3.img.us.getD (s3.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = l := by
                rw [hrax3]
                exact unit_val (u64At_pack hfo hl32 (by decide)).1 hl32
              obtain ⟨lv, hdl⟩ : ∃ lv, σ3.store.decodeL l = some lv := by
                have e := ConLecheX86.Link.decodeE_of_view hwf3 hvr
                have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf3 hvr
                rw [e] at hs
                dsimp only at hs
                cases hd : σ3.store.decodeL l with
                | none => rw [hd] at hs; simp at hs
                | some lv => exact ⟨lv, rfl⟩
              xrun hk
              xend
              have hrl1 : top1.toNat ≤ a.rl.toNat := hroom1.le2
              have hrt31 : top1.toNat ≤ rt3.toNat := hrt3
              have hrl3 : rt3.toNat ≤ a.rl.toNat := hroom3.le2
              have hL := a.rl.isLt
              have h8 := oi_round8_ge (4 * bs.length)
              have htL := t.regs.rsp.toBitVec.isLt
              have h56N : (s.regs.rsp.toBitVec + 56#64).toNat = s.regs.rsp.toBitVec.toNat + 56 := by
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
              have hbsroom : ∃ D, bs.length ≤ D ∧ 3 * D < 2 ^ 32 :=
                @ConLecheX86.Prove.F11.Dgen.piBinders_room RState T.I _ _ hwf3T _ _ _ hpbrun'
              have hbs32 : bs.length < 2 ^ 32 := by
                have hlen := @oi_piBinders_len RState T.I coreWalkFuel ty (bs, r) σ3 σ3 hpbrun'
                dsimp only at hlen
                unfold coreWalkFuel at hlen
                lia
              have hW : IbList rt3 (G0.cells32 bs) ⊢ memRegion rt3 (4 * bs.length) := by
                have := words32_memRegion (G0.cells32 bs) rt3 (by rw [cells32_length]; lia)
                rwa [cells32_length] at this
              have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
                (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hW)))))) hm
              rw [e14, e15] at hm2
              have hr8 : rt3.toNat + round8 (4 * bs.length) ≤ a.rl.toNat := hok'.nowrap
              have hrtN : (rt3 + BitVec.ofNat 64 (round8 (4 * bs.length))).toNat =
                  rt3.toNat + round8 (4 * bs.length) := by
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
              refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T (bs.length, l) σ3 x3 φ3 a.rt
                (by show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
                    rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
                (by first | rfl | exact hdf)
                ⟨rfl, rfl, rfl, rfl, (by first | exact hs14 | exact hs14.symm),
                  (by first | exact hs15 | exact hs15.symm)⟩ hkept
                ⟨oi_run T hfind hftm hvs hMi hMp hpbrun' hvr,
                  ⟨hrcx3, hbs32, hrdxl, oi_viewL_of_decodeL (by rw [hdl]; rfl), hbsroom⟩, hrep3,
                  oi_igeom_trans T (oi_igeom_trans T hgeom1 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hg2)) hg3, hka3,
                  hext1.trans (hext2.trans hext3), Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (hext2.trans hext3) hext1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)),
                  Nat.le_refl _, hroom⟩
                (henvp.trans (hg2.2.2.1.trans henv1)) ?_
              simp only [oiSig, Nat.sub_self, memRegion_zero, emp_sepConj, IbRoom]
              rw [kcells_eq, htsp,
                ← room_merge (S := a.S) (rb := a.rb) (rt := a.rt) (top := top1) (rl := a.rl) hrt1 hrl1,
                ← room_merge (S := a.S) (rb := a.rb) (rt := top1) (top := rt3) (rl := a.rl) hrt31 hrl3,
                ← room_merge (S := a.S) (rb := a.rb) (rt := rt3)
                  (top := rt3 + BitVec.ofNat 64 (round8 (4 * bs.length))) (rl := a.rl)
                  (by lia) (by lia),
                show (rt3 + BitVec.ofNat 64 (round8 (4 * bs.length))).toNat - rt3.toNat
                    = 4 * bs.length + (round8 (4 * bs.length) - 4 * bs.length) by lia,
                memRegion_split rt3 (4 * bs.length) (round8 (4 * bs.length) - 4 * bs.length) (by lia),
                frame7 (lo := a.lo) (r := s.regs.rsp.toBitVec + 56#64) (by lia),
                show (s.regs.rsp.toBitVec + 56#64).toNat - 56 - a.lo.toNat
                    = s.regs.rsp.toBitVec.toNat - a.lo.toNat by lia,
                show s.regs.rsp.toBitVec + 56#64 - 8#64 = s.regs.rsp.toBitVec + 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                show s.regs.rsp.toBitVec + 56#64 - 16#64 = s.regs.rsp.toBitVec + 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                show s.regs.rsp.toBitVec + 56#64 - 24#64 = s.regs.rsp.toBitVec + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                show s.regs.rsp.toBitVec + 56#64 - 32#64 = s.regs.rsp.toBitVec + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                show s.regs.rsp.toBitVec + 56#64 - 40#64 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                show s.regs.rsp.toBitVec + 56#64 - 48#64 = s.regs.rsp.toBitVec + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                show s.regs.rsp.toBitVec + 56#64 - 56#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by lia)]
              xsep hm2

/-! ## The result -/

/-- **`ib_target_outside_inst` meets `outsideInstC T mode nF nI nP`** on every host that holds the function's
code, at every placement. -/
theorem outsideInst_meets_code {k : Nat} (hk : XInfixAt IbTargetOutsideInst.code k)
    (mode : ConLeche.CheckMode) (nF nI nP : Nat) (L : EnvLink T.V) (hfl : FoundLive T.V)
    (hef : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : (famTeleXK T mode L nF).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (hil : (instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hip : (InstPis.ipwEC T nP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders"))
    :
    (outsideInstC T mode nF nI nP).Meets 0 (Kraken.Labels.label! "ib_target_outside_inst") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T mode nF nI nP L x R ra t).runs_label
    (fun | .entry => r_entry T hk mode nF nI nP L hfl hef hft x R ra t
         | .n top1 cv caps vs tyI σ1 x1 φ1 A nd =>
            r_n T hk mode nF nI nP L hil hip hpb x R ra t top1 cv caps vs tyI σ1 x1 φ1 A nd)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.G4T.OutsideInst
