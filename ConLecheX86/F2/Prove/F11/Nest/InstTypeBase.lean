import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Prove.F11.Nest.InstTypeBinders
import ConLecheX86.F2.Prove.F11.Nest.EnvFindI
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.G4Callees
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.Store
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.PiBinders
import ConLecheX86.F2.Prove.F11.G0.PiResult
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Nest.InstType
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.InstType
open_if_ns ConLecheX86.Prove.F11.Nest.InstType
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.InstType

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest

/-! ## The NCTX opened -/

variable [XHost]

open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt)
open ConLecheX86.F2.Prove.Env (EnvRep)

theorem crec_in {st : Store} {V : EnvV} {img : StoreImg2} {S : BitVec 64} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hc : CRecAt e c rax rdx) (hR : EnvRep st V img e) (hA : EnvAcc e) :
    ∃ (pre : Bool) (o : Nat), ConLecheX86.Prove.F11.Nest.InstType.CRecIn e c rax rdx pre o ∧ ConLecheX86.Prove.F11.Nest.InstType.aL e pre ≤ (ConLecheX86.Prove.F11.Nest.InstType.aW e pre).length ∧
      (ConLecheX86.Prove.F11.Nest.InstType.aB e pre).toNat + 8 * (ConLecheX86.Prove.F11.Nest.InstType.aW e pre).length ≤ 2 ^ 64 ∧ 0 < (ConLecheX86.Prove.F11.Nest.InstType.aB e pre).toNat ∧
      WrOK (ConLecheX86.Prove.F11.Nest.InstType.aB e pre) (8 * (ConLecheX86.Prove.F11.Nest.InstType.aW e pre).length) ∧ ∃ Oth : SepProp, EnvCells S e = (ConLecheX86.Prove.F11.Nest.InstType.aB e pre ↦₆₄* ConLecheX86.Prove.F11.Nest.InstType.aW e pre) ∗ Oth := by
  obtain ⟨o, ⟨hax, hdx, hcr⟩ | ⟨hax, hdx, hcr⟩⟩ := hc
  · refine ⟨true, o, ⟨hax, hdx, hcr⟩, hR.et_le, hR.eb_geom.2, hR.eb_geom.1, hA.1, ?_⟩
    exact ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), by simp only [EnvCells, ConLecheX86.Prove.F11.Nest.InstType.aB, ConLecheX86.Prove.F11.Nest.InstType.aW]; ac_rfl⟩
  · refine ⟨false, o, ⟨hax, hdx, hcr⟩, hR.rt_le, Nat.le_of_lt hR.rb_geom.2, hR.rb_geom.1, hA.2.2.2, ?_⟩
    exact ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), by simp only [EnvCells, ConLecheX86.Prove.F11.Nest.InstType.aB, ConLecheX86.Prove.F11.Nest.InstType.aW]; ac_rfl⟩

variable (T : TierI)

/-! ## Reads of the model at `T.I` -/

omit [XHost] in
/-- The environment read at `T.I`. -/
theorem find_eq (fe : EnvV) (n : Handle) (σ : RState) :
    @EnvV.find? RState T.I fe n σ = .ok (fe.findV σ.store n, σ) := by
  simp only [EnvV.find?, getStore, T.store_eq, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, Except.pure, Except.bind]
  all_goals rfl

omit [XHost] in
/-- The level list's length read at `T.I`. -/
theorem lsLen_eq (h : Handle) (σ : RState) :
    @viewLsLen RState T.I h σ = .ok (σ.store.lsLen? h, σ) := by
  simp only [viewLsLen, getStore, T.store_eq, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, Except.pure, Except.bind]
  all_goals rfl

omit [XHost] in
/-- M4b's `instLPFast` at `T.I`, the level list being there: `inst_lparams`' model on the list's handles. -/
theorem instLP_eq (fuel : Nat) (ks : List Handle) (h e : Handle) (σ : RState) {vs : List Handle}
    (hv : σ.store.viewLs? h = some vs) :
    @instLPFastF2 RState T.I fuel ks h e σ =
      @runStoreW RState T.I _ (instLPWTF2 (fun _ _ => true) · ks vs e) σ := by
  simp only [instLPFastF2, viewLs, getStore, T.store_eq, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind, hv]

omit [XHost] in
/-- M4b's `view` at `T.I` of a live expression node. -/
theorem view_eq (h : Handle) (σ : RState) {v : NodeE} (hv : σ.store.viewE? h = some v) :
    @view RState T.I h σ = .ok (v, σ) := by
  simp only [view, getStore, T.store_eq, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, StateT.pure, Except.pure, Except.bind, hv]

omit [XHost] in
theorem ls_idx {st : Store} {au : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st au) {h : Handle}
    {us : List Handle} (hv : st.node? h = some (.ls us)) : h + 3 < au.length := by
  obtain ⟨ent, hent, he⟩ := node?_eq_some hv
  have h1 := hwf.span h ent hent
  have h2 := two_le_words ent.node
  have h3 := hwf.top_le
  have h4 := har.len
  rw [he] at h1 h2
  simp only [Node.units, Node.small, Bool.false_eq_true, ↓reduceIte] at h1
  simp only [Handle] at h1 ⊢
  lia

omit [XHost] in
theorem ls_cnt {st : Store} {au : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st au) {h : Handle}
    {us : List Handle} (hv : st.node? h = some (.ls us)) :
    au.getD (h + 2) 0 = BitVec.ofNat 32 us.length ∧ us.length < 2 ^ 32 := by
  obtain ⟨ent, hent, he⟩ := node?_eq_some hv
  have hf := (har.node h ent hent).2
  have hfit := hwf.fits h ent hent
  rw [he] at hf hfit
  have hl : us.length < 2 ^ 32 := of_decide_eq_true hfit
  refine ⟨?_, hl⟩
  have hlow := ConLecheX86.Prove.Store.u64At_low au (h + 2)
  rw [hf.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)] at hlow
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  exact hlow.symm

omit [XHost] in
/-- A node's first two words are in the arena (`omega` does not see a `≤` stated on `Handle`). -/
theorem it_span3 {h n : Nat} (hs : h + 3 ≤ n) : h < n ∧ h + 2 < n := by lia

omit [XHost] in
theorem unit_low32 {au : List (BitVec 32)} {j u : Nat} (h : (BitVec.setWidth 32 (u64At au j)).toNat = u) :
    (BitVec.setWidth 64 (au.getD j 0#32)).toNat = u := by
  have hlow : (u64At au j).toNat % 2 ^ 32 = (au.getD j 0#32).toNat := ConLecheX86.Prove.Store.u64At_low au j
  have hl := (au.getD j 0#32).isLt
  rw [← h, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  lia

omit [XHost] in
/-- The frame's places from the stack pointer of the call, under names of their own: in the region each would be computed with
its whole context. -/
theorem rsp_up (r : BitVec 64) : r - 72#64 - 8#64 = r - 80#64 ∧ r - 72#64 + 72#64 = r ∧ r - 72#64 + 64#64 = r - 8#64 ∧
    r - 72#64 + 56#64 = r - 16#64 ∧ r - 72#64 + 48#64 = r - 24#64 ∧ r - 72#64 + 40#64 = r - 32#64 ∧ r - 72#64 + 32#64 = r - 40#64 ∧
    r - 72#64 + 24#64 = r - 48#64 ∧ r - 72#64 + 16#64 = r - 56#64 ∧ r - 72#64 + 8#64 = r - 64#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-! ## The cuts -/

structure G where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  cw : List (BitVec 64)
  base : BitVec 64
  ty : BitVec 64
  sw : BitVec 64
  lw : BitVec 64
  nw : BitVec 64
  bs : List Handle
  j : Nat
  s : Handle
  tyH : Handle

inductive Cut (T : TierI) | entry | occ (g : G T) | sort (g : G T)

def SortOK (mode : ConLeche.CheckMode) (a : IArgs T IT) (g : G T) : Prop :=
  ∀ σ' : RState, (@lvlEq? RState T.I g.s a.a.ctx.sort) g.σ = .ok (some true, σ') →
    (@nestInstTypeF2 RState T.I mode a.fe a.a.ctx a.a.hi a.a.key) a.σ = .ok ((g.bs.length, g.tyH), σ')

def HeadMem (a : IArgs T IT) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (r : BitVec 64)
    (L : SepProp) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 32#64) ↦₆₄ g.nw) ∗ ((r + 24#64) ↦₆₄ g.lw) ∗
    ((r + 16#64) ↦₆₄ g.sw) ∗ ((r + 8#64) ↦₆₄ g.ty) ∗ (r ↦₆₄ g.base) ∗
    ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    (a.a.C ↦₆₄ᵣ* g.cw) ∗ ConLecheX86.Prove.F11.Nest.InstType.NRest g.cw a.a.ctx a.a.holes ∗ KeyIn a.a.ro a.a.K a.a.key a.a.nPc ∗ L ∗
    memRegion a.lo (r.toNat - a.lo.toNat) ∗ R

/-- `HeadMem` is monotone in the room's part. -/
theorem HeadMem_mono (a : IArgs T IT) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (r : BitVec 64)
    {L L' : SepProp} (h : L ⊢ L') : HeadMem T a R ra t g r L ⊢ HeadMem T a R ra t g r L' := by
  unfold HeadMem
  iterate 16 refine sepConj_mono_right ?_
  exact sepConj_mono_left h

theorem model_entry (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (hi : Nat) (key : NestKey)
    {σ0 σ1 σ2 σ3 σ4 σ5 σ6 : RState} {cv : CValH} {caps : IndCapsH} {nl : Nat} {tyC tl ty res s : Handle}
    {r5 : List Handle × Handle} {bs : List Handle}
    (h1 : (@EnvV.find? RState T.I fe key.cname) σ0 = .ok (some (.indInfo cv caps), σ0))
    (h2 : (@viewLsLen RState T.I key.lvls) σ0 = .ok (some nl, σ0))
    (h3 : nl = cv.levelParams.length)
    (h4 : (@familyTelescopeF2 RState T.I mode fe cv caps) σ0 = .ok (tyC, σ1))
    (h5 : (@stripPis RState T.I key.ds.length tyC) σ1 = .ok (some r5, σ2))
    (h6 : (@instLPFastF2 RState T.I coreWalkFuel cv.levelParams key.lvls tyC) σ2 = .ok (tl, σ3))
    (h7 : (@instPisWithF2 RState T.I key.ds tl) σ3 = .ok (some ty, σ4))
    (h8 : (@piBinders RState T.I coreWalkFuel ty) σ4 = .ok ((bs, res), σ5))
    (h9 : (@view RState T.I res) σ5 = .ok (.sort s, σ6)) :
    ∀ σ', (@lvlEq? RState T.I s ctx.sort) σ6 = .ok (some true, σ') →
      (bs.anyM (fun b => @nestOcc RState T.I ctx.names ctx.nP hi b)) σ6 = .ok (false, σ6) →
      (@nestInstTypeF2 RState T.I mode fe ctx hi key) σ0 = .ok ((bs.length, ty), σ') := by
  intro σ' hlv hany
  subst h3
  simp only [nestInstTypeF2, bind, StateT.bind, Except.bind, h1, unwrapOr, Pure.pure, StateT.pure, Except.pure, h2,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h4, h5, h6, h7, h8, h9, hany, hlv, liftFueled]

/-- The loop head after `g.j` binders: the binder list at `g.lw` (u32 handles, owned: the room's cells
`ib_pi_binders` wrote), every binder before `g.j` free of the block and the holes. -/
def OccOK (mode : ConLeche.CheckMode) (a : IArgs T IT) (g : G T) : Prop :=
  g.j ≤ g.bs.length ∧ a.rt.toNat ≤ g.lw.toNat ∧ g.lw.toNat + 4 * g.bs.length ≤ g.rt.toNat ∧
    (∀ b ∈ g.bs, LiveE g.σ.store b ∧ b < 2 ^ 32) ∧
    (∀ h ∈ a.a.ctx.names, h < 2 ^ 32) ∧ RdOK (g.cw.getD 1 0#64) (4 * a.a.ctx.names.length) ∧
    ∀ σ', (@lvlEq? RState T.I g.s a.a.ctx.sort) g.σ = .ok (some true, σ') →
      ((g.bs.drop g.j).anyM (fun b => @nestOcc RState T.I a.a.ctx.names a.a.ctx.nP a.a.hi b)) g.σ = .ok (false, g.σ) →
      (@nestInstTypeF2 RState T.I mode a.fe a.a.ctx a.a.hi a.a.key) a.σ = .ok ((g.bs.length, g.tyH), σ')

end ConLecheX86.F2.Prove.F11.Nest.InstType
