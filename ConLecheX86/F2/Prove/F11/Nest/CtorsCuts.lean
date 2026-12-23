import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.Prove.F11.Nest.FrameForms
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.NestState.CtorNfKC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F11.TierCall
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestCtors)

/-! ## The model: one entry of `nestCtors`, split at the cuts -/

section ModelSide

variable {σ : Type} [IndCtx σ]

/-- The frame's parameters of a `nestCtors` run. -/
structure Fx where
  mode : ConLeche.CheckMode
  fe : EnvV
  ctx : NestCtx
  root : Bool
  fuel : Nat
  prog : List NestHole
  hi : Nat
  us : Handle
  ds : List Handle
  names : List Handle
  holes : List Handle

abbrev Out := List (List NestFieldKind × Handle) × NestState

/-- `nestCtors` at the frame's parameters. -/
noncomputable abbrev runC (p : Fx) (cs : List (CValH × Nat)) (ns : NestState) (outs : List (List NestFieldKind × Handle)) :
    AM σ Out :=
  nestCtorsF2 p.mode p.fe p.ctx p.root p.fuel p.prog p.hi p.us p.ds p.names p.holes cs ns outs

/-- One step of the `U4` test: field `i`'s kind, then `structUsedLater`. -/
def u4f (ks : List NestFieldKind) (closed : Handle) (i : Nat) : AM σ Bool :=
  if (ks[i]?.map (· == .ordinary)).getD true then pure false
  else structUsedLater closed 0 i

def u4Rest (ks : List NestFieldKind) (closed : Handle) (nF j : Nat) : AM σ Bool :=
  (List.range' j (nF - j)).anyM (u4f ks closed)

/-- After the result test passed: the constructor's normal form, then the next entries. -/
noncomputable def afterR (p : Fx) (cv : CValH) (cs' : List (CValH × Nat)) (outs : List (List NestFieldKind × Handle))
    (ks : List NestFieldKind) (ns2 : NestState) (closed : Handle) : AM σ Out := do
  let nf ← nestCtorNfF2 p.ctx p.prog p.us p.ds cv closed
  let ns3 := { ns2 with ctorNfs := ns2.ctorNfs.push nf }
  runC p cs' ns3 (outs ++ [(ks, closed)])

/-- The result test's answer, then the rest. -/
noncomputable def kR (p : Fx) (cv : CValH) (cs' : List (CValH × Nat)) (outs : List (List NestFieldKind × Handle))
    (ks : List NestFieldKind) (ns2 : NestState) (closed : Handle) (resOk : Bool) : AM σ Out :=
  if !resOk then
    fail (.invalid "nested positivity: invalid return type — a constructor's result index mentions the block")
  else afterR p cv cs' outs ks ns2 closed

/-- After the `U4` test passed: the result's head and its arguments (`resOk`), then the rest (the model's shape). -/
noncomputable def afterU (p : Fx) (cv : CValH) (cs' : List (CValH × Nat)) (outs : List (List NestFieldKind × Handle))
    (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState) (closed : Handle) : AM σ Out := do
  let hd ← nestResHead cur
  if hd then do
    let args ← getAppArgs coreWalkFuel cur
    let occ ← args.anyM fun x => nestOcc p.ctx.names p.ctx.nP p.hi x
    let resOk ← pure !occ
    kR p cv cs' outs ks ns2 closed resOk
  else do
    let resOk ← pure false
    kR p cv cs' outs ks ns2 closed resOk

/-- The `U4` test's answer, then the rest. -/
noncomputable def kU (p : Fx) (cv : CValH) (cs' : List (CValH × Nat)) (outs : List (List NestFieldKind × Handle))
    (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState) (closed : Handle) (u4 : Bool) : AM σ Out :=
  if u4 then
    fail (.invalid "nested positivity: non valid occurrence of the datatypes being declared (a later field or the result depends on a recursive or nested field)")
  else afterU p cv cs' outs ks cur ns2 closed

/-- After `closeTelescope`: the `U4` test, then the rest. -/
noncomputable def afterC (p : Fx) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
    (outs : List (List NestFieldKind × Handle)) (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState)
    (closed : Handle) : AM σ Out := do
  let u4 ← (List.range nF).anyM fun i =>
    if (ks[i]?.map (· == .ordinary)).getD true then pure false
    else structUsedLater closed 0 i
  kU p cv cs' outs ks cur ns2 closed u4

/-- **After the fields**: `closeTelescope`, then the rest of the entry and the next entries. -/
noncomputable def afterF (p : Fx) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
    (outs : List (List NestFieldKind × Handle)) :
    List NestFieldKind × List Handle × Handle × NestState → AM σ Out
  | (ks, nds, cur, ns2) => do
    let closed ← closeTelescopeF2 nds p.hi cur
    afterC p cv nF cs' outs ks cur ns2 closed

/-- The fields at the fuel `f`, then the rest. -/
noncomputable def atFuel (p : Fx) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
    (outs : List (List NestFieldKind × Handle)) (crest : Handle) (ns : NestState) (f : Nat) : AM σ Out :=
  nestFieldsF2 p.mode p.fe p.ctx f p.prog p.hi nF 0 crest ns [] [] >>= afterF p cv nF cs' outs

/-- After `ensureSortCore`, in the model's own shape (the join point pushed
into both arms). -/
noncomputable def afterES (p : Fx) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
    (outs : List (List NestFieldKind × Handle)) (crest : Handle) (ns : NestState) : AM σ Out :=
  if _h : p.root = true then do
    let fuelC ← whnfWalkFuel crest
    let r ← nestFieldsF2 p.mode p.fe p.ctx fuelC p.prog p.hi nF 0 crest ns [] []
    afterF p cv nF cs' outs r
  else do
    let r ← nestFieldsF2 p.mode p.fe p.ctx p.fuel p.prog p.hi nF 0 crest ns [] []
    afterF p cv nF cs' outs r

/-- After the crest. -/
noncomputable def afterCrest (p : Fx) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
    (outs : List (List NestFieldKind × Handle)) (crest : Handle) (ns : NestState) : AM σ Out := do
  let ty ← inferTypeCore p.mode p.fe checkFuel p.hi crest
  let _ ← ensureSortCore p.mode p.fe checkFuel p.hi ty
  afterES p cv nF cs' outs crest ns

/-- **One entry of `nestCtors`, split at the cuts**: the model's own text (`rfl`). -/
theorem nestCtors_cons (p : Fx) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat)) (ns : NestState)
    (outs : List (List NestFieldKind × Handle)) :
    (runC p ((cv, nF) :: cs') ns outs : AM σ Out) =
      if !nameNodup cv.levelParams then
        fail (.invalid "nested positivity: invalid nested inductive datatype, its constructor has a duplicate universe level parameter (official: duplicate universe level parameter)")
      else (do
        let cty ← instLPFastF2 coreWalkFuel cv.levelParams p.us cv.type
        match ← nestCrestF2 p.names p.us p.ds p.holes cty with
        | none => fail (.invalid "nested positivity: invalid nested inductive datatype, its constructor type does not bind the parameters (official: ill-formed constructor)")
        | some crest => (afterCrest p cv nF cs' outs crest ns)) := by
  rw [runC, nestCtorsF2]
  rfl

theorem runC_nil (p : Fx) (ns : NestState) (outs : List (List NestFieldKind × Handle)) :
    (runC p [] ns outs : AM σ Out) = pure (outs, ns) := by
  rw [runC, nestCtorsF2]

/-- At a root frame the fuel's choice is `whnfWalkFuel crest`. -/
theorem afterES_root (p : Fx) (hr : p.root = true) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
    (outs : List (List NestFieldKind × Handle)) (crest : Handle) (ns : NestState) :
    (afterES p cv nF cs' outs crest ns : AM σ Out) =
      whnfWalkFuel crest >>= atFuel p cv nF cs' outs crest ns := by
  simp only [afterES, hr, dite_true]
  rfl

/-- The `U4` test over all fields is the test from field `0`. -/
theorem u4_all (ks : List NestFieldKind) (closed : Handle) (nF : Nat) :
    ((List.range nF).anyM (fun i => if (ks[i]?.map (· == .ordinary)).getD true then pure false
      else structUsedLater closed 0 i) : AM σ Bool) = u4Rest ks closed nF 0 := by
  rw [u4Rest, Nat.sub_zero, List.range_eq_range']
  rfl

end ModelSide

variable [XHost] (T : TierI)

/-- The answer of `ib_walk_fuel`: `rax` the fuel. -/
def resNat (v : Nat) (_ : RState) (s : MachineData) : Prop := s.regs.rax.toBitVec.toNat = v

def walkFuelK (nd : Nat) : Contract (KArgs T.V E1) :=
  rmC T.V { regs := E1.regs, res := resNat, need := nd } (fun x _ _ => @whnfWalkFuel RState T.I x.e) fuelTop

/-! ## Helpers -/

theorem rm_bind_ok {α β : Type} {m : RM α} {f : α → RM β} {σ σ₁ : RState} {v : α}
    (h : m σ = .ok (v, σ₁)) : (m >>= f) σ = f v σ₁ := by
  show (do let p ← m σ; f p.1 p.2 : Except Stop (β × RState)) = _
  rw [h]; rfl

theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem sat_intro {α : Sort _} {P : α → SepProp} {m : Mem 64} (v : α) (hm : m ⊨ P v) : m ⊨ ∃∗ v, P v :=
  let ⟨h, hv, hk⟩ := hm
  ⟨h, ⟨v, hv⟩, hk⟩

theorem pure_sep_of {φ : Prop} (hφ : φ) (P : SepProp) : (⌜φ⌝ ∗ P) = P := by
  rw [pure_sepConj]
  cases P
  congr
  funext h
  exact propext ⟨fun x => x.2, fun x => ⟨hφ, x⟩⟩

/-- The image's span from nothing: at the entry the room's top is the call's, and `[a, a)` is `emp`. -/
theorem img_span0 {m : Mem 64} {A K L I X N O M R : SepProp} (a : BitVec 64)
    (h : m ⊨ A ∗ ((K ∗ L ∗ I ∗ X ∗ N ∗ O ∗ M) ∗ R)) :
    m ⊨ A ∗ ((K ∗ L ∗ I ∗ X ∗ N ∗ O ∗ RoomBytes a (a.toNat - a.toNat) ∗ M) ∗ R) := by
  have hM : M ⊢ RoomBytes a (a.toNat - a.toNat) ∗ M := by
    have h1 := sepConj_mono_left (Q := M) (roomSpan_empty a)
    rwa [emp_sepConj] at h1
  exact SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hM)))))))) h

theorem sat_ex {α : Sort _} {P : α → SepProp} {m : Mem 64} (hm : m ⊨ ∃∗ v, P v) : ∃ v, m ⊨ P v :=
  let ⟨h, ⟨v, hv⟩, hk⟩ := hm
  ⟨v, h, hv, hk⟩

/-- The 72 slot bytes below the four saved words: slot 0, slot 1, the other seven. -/
theorem slots3 (r : BitVec 64) : memRegion (r - 104#64) 72 =
    memRegion (r - 104#64) 8 ∗ memRegion (r - 96#64) 8 ∗ memRegion (r - 88#64) 56 := by
  have e1 : r - 104#64 + BitVec.ofNat 64 8 = r - 96#64 := by bv_omega
  have e2 : r - 96#64 + BitVec.ofNat 64 8 = r - 88#64 := by bv_omega
  rw [ConLecheX86.Prove.F11.Nest.msplit (r - 104#64) (i := 8) (j := 64) (n := 72) rfl (by omega), e1,
    ConLecheX86.Prove.F11.Nest.msplit (r - 96#64) (i := 8) (j := 56) (n := 64) rfl (by omega), e2]

def FrameC (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 104#64) ↦₆₄ sl.getD 0 0#64) ∗
    ((t.regs.rsp.toBitVec - 96#64) ↦₆₄ sl.getD 1 0#64) ∗
    ((t.regs.rsp.toBitVec - 88#64) ↦₆₄ sl.getD 2 0#64) ∗
    ((t.regs.rsp.toBitVec - 80#64) ↦₆₄ sl.getD 3 0#64) ∗
    ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ sl.getD 4 0#64) ∗
    ((t.regs.rsp.toBitVec - 64#64) ↦₆₄ sl.getD 5 0#64) ∗
    ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ sl.getD 6 0#64) ∗
    ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ sl.getD 7 0#64) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ sl.getD 8 0#64)

def FrameL (ra : Int64) (t : MachineData) (n O : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 104#64) ↦₆₄ n) ∗ ((t.regs.rsp.toBitVec - 96#64) ↦₆₄ O) ∗
    memRegion (t.regs.rsp.toBitVec - 88#64) 56

/-- `FrameL` from the slot base `b` (`rbp` inside the function). -/
def FrameLb (ra : Int64) (t : MachineData) (n O b : BitVec 64) : SepProp :=
  ((b + 104#64) ↦₆₄ ra.toBitVec) ∗ ((b + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (b ↦₆₄ n) ∗
    ((b + 8#64) ↦₆₄ O) ∗ memRegion (b + 16#64) 56

omit [XHost] in
theorem FrameL_rel {ra : Int64} {t : MachineData} {n O b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 104#64) :
    FrameL ra t n O = FrameLb ra t n O b := by
  have e1 : b + 104#64 - 8#64 = b + 96#64 := by bv_omega
  have e2 : b + 104#64 - 16#64 = b + 88#64 := by bv_omega
  have e3 : b + 104#64 - 24#64 = b + 80#64 := by bv_omega
  have e4 : b + 104#64 - 32#64 = b + 72#64 := by bv_omega
  have e5 : b + 104#64 - 104#64 = b := by bv_omega
  have e6 : b + 104#64 - 96#64 = b + 8#64 := by bv_omega
  have e7 : b + 104#64 - 88#64 = b + 16#64 := by bv_omega
  simp only [FrameL, FrameLb, hb, e1, e2, e3, e4, e5, e6, e7]

/-- The 72 slot bytes from the base. -/
theorem slots3b (b : BitVec 64) : memRegion b 72 = memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 56 := by
  have e1 : b + 8#64 + BitVec.ofNat 64 8 = b + 16#64 := by bv_omega
  rw [ConLecheX86.Prove.F11.Nest.msplit b (i := 8) (j := 64) (n := 72) rfl (by omega),
    ConLecheX86.Prove.F11.Nest.msplit (b + BitVec.ofNat 64 8) (i := 8) (j := 56) (n := 64) rfl (by omega)]
  rw [show b + BitVec.ofNat 64 8 = b + 8#64 from rfl, e1]

theorem sep_pure_of {φ : Prop} (hφ : φ) (P : SepProp) : (P ∗ ⌜φ⌝) = P := by
  rw [sepConj_comm, pure_sep_of hφ]

/-! ## The ghost and the facts every body cut carries -/

/-- The frame's parameters of the call. -/
def px (x : IArgs T NCsA) : Fx :=
  ⟨x.a.mode, x.fe, x.a.ctx, x.a.fr.root, x.a.fr.fuel, x.a.prog, x.a.fr.hi, x.a.fr.us, x.a.fr.ds, x.a.fr.names,
    x.a.fr.holes⟩

/-- The whole run of the model the contract names. -/
noncomputable abbrev MS (x : IArgs T NCsA) : RM Out :=
  @nestCtorsF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fr.root x.a.fr.fuel x.a.prog x.a.fr.hi x.a.fr.us
    x.a.fr.ds x.a.fr.names x.a.fr.holes x.a.cs x.a.ns []

/-- The model state, the room's top, the nine slot words and the loop's accumulators. -/
structure Gh (V : ConLecheX86.F2.Prove.F7.KView) where
  σc : RState
  xc : KImg V
  φc : Nat
  rtc : BitVec 64
  sl : List (BitVec 64)
  outs : List (List NestFieldKind × Handle)
  ns : NestState

/-- The frame's root flag is `root`; inside a frame (`root = false`) its fuel is at most `Fb` (`ncsCf T nd Fb`). -/
def RootP (root : Bool) (Fb : Nat) (x : IArgs T NCsA) : Prop :=
  x.a.fr.root = root ∧ (root = false → x.a.fr.fuel ≤ Fb)

def nlkLoc : NLk → (BitVec 64 → List Handle → Prop)
  | .blk b => b.LpsL
  | .env E => ConLecheX86.Prove.F11.Nest.LpsEnv E

/-- The facts of the call that every body cut carries unchanged. -/
structure Common (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (root : Bool) (Fb : Nat) (x : IArgs T NCsA) (t : MachineData) : Prop where
  r14 : t.regs.r14.toBitVec = x.S
  r15 : t.regs.r15.toBitVec = x.B
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  need : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  guard : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  area : StackArea x.lo t.regs.rsp.toBitVec
  slack : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  fuel : x.φ ≤ fuelTop
  rootP : RootP T root Fb x
  /-- `ncsSig.regs`' facts on the ghost (the registers themselves are the entry's) -/
  cs32 : 24 * x.a.cs.length + 8 < 2 ^ 64
  names59 : x.a.fr.names.length < 2 ^ 59
  us32 : x.a.fr.us < 2 ^ 32
  ds32 : x.a.fr.ds.length < 2 ^ 32
  dsLive : ∀ d ∈ x.a.fr.ds, LiveE x.σ.store d
  hole : Replace.FvMapOK x.σ.store (.holeImg x.a.ctx x.a.prog x.a.prog.length)
  rb0 : 0 < x.rb.toNat
  nsacc : NsAcc x.a.C
  oacc : WrOK x.a.O (16 * x.a.cs.length)
  vus : (x.σ.store.viewLs? x.a.fr.us).isSome
  tyLive : ∀ c ∈ x.a.cs, LiveE x.σ.store c.1.type
  keyMap : Replace.FvMapOK x.σ.store (.keyMap x.a.fr.ds x.a.fr.holes)
  sum : x.a.ctx.nP + x.a.ctx.names.length + x.a.prog.length < 2 ^ 64
  sort : Leaf.LiveL x.σ.store x.a.ctx.sort
  hi63 : x.a.fr.hi < 2 ^ 63
  /-- `ncsSig.xacc`'s and `wargs`' facts of the LPS lists' place (`.blk`: BLOCK readable, its top inside its words) -/
  lkacc : x.a.lk.acc
  tie : ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL x.a.lk x.x

/-- The registers that hold at every body cut. -/
structure Regs (x : IArgs T NCsA) (t s : MachineData) : Prop where
  df : s.df = false
  kept : Kept t s
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  rbx : s.regs.rbx.toBitVec = x.a.F
  rbp : s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 104#64

/-- The model state reached at a body cut. -/
structure Reached (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (x : IArgs T NCsA) (g : Gh T.V) : Prop where
  rep : KRep T.V x.fe g.xc g.σc
  geom : IGeom T x.x g.xc
  ext : x.σ.store.Ext g.σc.store
  fuel : g.φc ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σc.store x.x.img g.xc.img
  acc : KAcc T.V x.S x.B g.xc
  rtle : x.rt.toNat ≤ g.rtc.toNat
  roomOK : IbRoomOK x.rb g.rtc x.rl
  racc : IbRoomAcc x.S g.rtc x.rl
  nsroom : NsRoomOK g.ns g.rtc
  olive : ∀ o ∈ g.outs, LiveE g.σc.store o.2
  /-- the LPS link's env tie at the image reached -/
  tie : ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL x.a.lk g.xc
  env : g.xc.env = x.x.env

/-- What every body cut asks: the registers, the call's facts, the state reached, `r12` / `r13` at the entry's
index and address, the two slots of the whole run. -/
def Body (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (root : Bool) (Fb : Nat) (x : IArgs T NCsA) (t : MachineData) (i : Nat) (g : Gh T.V) (s : MachineData) : Prop :=
  Regs T x t s ∧ Common T EL nd root Fb x t ∧ Reached T EL x g ∧ s.regs.r12.toBitVec.toNat = i ∧ i ≤ x.a.cs.length ∧
    s.regs.r13.toBitVec = x.a.CS + BitVec.ofNat 64 (24 * i) ∧ g.outs.length = i ∧ g.sl.length = 9 ∧
    g.sl.getD 0 0#64 = BitVec.ofNat 64 x.a.cs.length ∧ g.sl.getD 1 0#64 = x.a.O

/-- At the frame's bottom. -/
def AtFrame (t s : MachineData) : Prop := s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64

/-- The entry `i` is `(cv, nF)` and `cs'` follows it. -/
def EntryAt (x : IArgs T NCsA) (i : Nat) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat)) : Prop :=
  x.a.cs.drop i = (cv, nF) :: cs'

/-! ## The OUTS region and the image at a cut -/

/-- At the loop head after `i` entries: the `i` entries made are written, the rest raw. -/
def OutsPart (x : IArgs T NCsA) (i : Nat) (outs : List (List NestFieldKind × Handle)) : SepProp :=
  OutsCells x.a.O outs ∗ memRegion (x.a.O + BitVec.ofNat 64 (16 * i)) (16 * (x.a.cs.length - i))

def Img (nd : Nat) (x : IArgs T NCsA) (g : Gh T.V) (i : Nat) (rsp : BitVec 64) : SepProp :=
  KCells T.V x.S x.B g.xc ∗ KnotWords x.S x.lim g.φc false ∗ IbRoom x.S x.rb g.rtc x.rl ∗
    (ncsSig nd).xcells x.a ∗ NsCells x.a.C g.ns ∗ OutsPart T x i g.outs ∗
    RoomBytes x.rt (g.rtc.toNat - x.rt.toNat) ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

def SpanU (x : IArgs T NCsA) (g : Gh T.V) (nF : Nat) : SepProp :=
  ⌜x.rt.toNat ≤ (g.sl.getD 4 0#64).toNat ∧
    (g.sl.getD 5 0#64).toNat = (g.sl.getD 4 0#64).toNat + round8 (4 * nF) ∧
    (g.sl.getD 5 0#64).toNat + round8 (4 * nF) ≤ g.rtc.toNat⌝ ∗
  (RoomBytes x.rt ((g.sl.getD 4 0#64).toNat - x.rt.toNat) ∗
    RoomBytes (g.sl.getD 4 0#64 + BitVec.ofNat 64 (4 * nF)) (round8 (4 * nF) - 4 * nF) ∗
    RoomBytes (g.sl.getD 5 0#64 + BitVec.ofNat 64 (4 * nF)) (g.rtc.toNat - ((g.sl.getD 5 0#64).toNat + 4 * nF)))

def ImgU (nd : Nat) (x : IArgs T NCsA) (g : Gh T.V) (i nF : Nat) (rsp : BitVec 64) : SepProp :=
  KCells T.V x.S x.B g.xc ∗ KnotWords x.S x.lim g.φc false ∗ IbRoom x.S x.rb g.rtc x.rl ∗
    (ncsSig nd).xcells x.a ∗ NsCells x.a.C g.ns ∗ OutsPart T x i g.outs ∗ SpanU T x g nF ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- `SpanU` reads only the slots 4 and 5 and the room top. -/
theorem spanU_mk {σ : RState} {xc : KImg T.V} {φ : Nat} {rt : BitVec 64} {sl : List (BitVec 64)}
    {outs : List (List NestFieldKind × Handle)} {ns : NestState} (x : IArgs T NCsA) (g : Gh T.V) (nF : Nat)
    (h4 : sl.getD 4 0#64 = g.sl.getD 4 0#64) (h5 : sl.getD 5 0#64 = g.sl.getD 5 0#64) (hr : rt = g.rtc) :
    SpanU T x ⟨σ, xc, φ, rt, sl, outs, ns⟩ nF = SpanU T x g nF := by
  simp only [SpanU, h4, h5, hr]

def Arrays (sl : List (BitVec 64)) (ks nl : List (BitVec 32)) : SepProp :=
  X86WP.Heap.pointsToWords32 (sl.getD 4 0#64) ks ∗ X86WP.Heap.pointsToWords32 (sl.getD 5 0#64) nl

def cOfA (n : Nat) : Nat := 16 * ((4 * n + 15) / 16)

theorem cOfA_ge (n : Nat) : 4 * n ≤ cOfA n := by unfold cOfA; omega
theorem cOfA_le (n : Nat) : cOfA n ≤ 4 * n + 15 := by unfold cOfA; omega
theorem cOfA_mod (n : Nat) : cOfA n % 16 = 0 := by unfold cOfA; omega

/-! ## The cuts -/

inductive Cut (V : ConLecheX86.F2.Prove.F7.KView) where
  | entry
  | loop (i : Nat) (g : Gh V)
  | min (i : Nat) (g : Gh V) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
  | fuel (i : Nat) (g : Gh V) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat)) (crest : Handle) (f : Nat)
  | u4 (i j : Nat) (g : Gh V) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
      (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState) (closed : Handle) (kw nl : List (BitVec 32))
  | u4n (i j : Nat) (g : Gh V) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
      (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState) (closed : Handle) (kw nl : List (BitVec 32))
  | res (i : Nat) (g : Gh V) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
      (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState) (closed : Handle) (kw nl : List (BitVec 32))
  | rocc (i u : Nat) (g : Gh V) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
      (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState) (closed : Handle) (kw nl : List (BitVec 32))
      (args : List Handle)
  | nf (i : Nat) (g : Gh V) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
      (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState) (closed : Handle) (kw nl : List (BitVec 32))
      (nargs : Nat)

/-- The label of each cut. -/
def lab : Cut T.V → String
  | .entry => "ib_nest_ctors"
  | .loop .. => "ib_nest_ctors__loop"
  | .min .. => "ib_nest_ctors__min"
  | .fuel .. => "ib_nest_ctors__fuel"
  | .u4 .. => "ib_nest_ctors__u4"
  | .u4n .. => "ib_nest_ctors__u4n"
  | .res .. => "ib_nest_ctors__res"
  | .rocc .. => "ib_nest_ctors__rocc"
  | .nf .. => "ib_nest_ctors__nf"

/-- The outer index's weight. -/
def W : Nat := 2 ^ 40

/-- A strictly decreasing measure. -/
def meas (x : IArgs T NCsA) : Cut T.V → Nat
  | .entry => W * (x.a.cs.length + 1) + 2 ^ 39
  | .loop i _ => W * (x.a.cs.length + 1 - i) + 2 ^ 38
  | .min i .. => W * (x.a.cs.length + 1 - i) + 2 ^ 37
  | .fuel i .. => W * (x.a.cs.length + 1 - i) + 2 ^ 36
  | .u4 i j .. => W * (x.a.cs.length + 1 - i) + 2 ^ 34 + 2 * (2 ^ 32 - j)
  | .u4n i j .. => W * (x.a.cs.length + 1 - i) + 2 ^ 34 + 2 * (2 ^ 32 - j) - 1
  | .res i .. => W * (x.a.cs.length + 1 - i) + 2 ^ 33
  | .rocc i u .. => W * (x.a.cs.length + 1 - i) + 2 ^ 31 + (2 ^ 32 - u)
  | .nf i .. => W * (x.a.cs.length + 1 - i) + 1

def SlotsE (sl : List (BitVec 64)) (cur closed : Handle) : Prop :=
  sl.getD 6 0#64 = BitVec.ofNat 64 cur ∧ sl.getD 7 0#64 = BitVec.ofNat 64 closed

/-- The arrays' words: one u32 kind code per field, `nF` a u32. -/
def ArraysOK (nF : Nat) (ks : List NestFieldKind) (kw nl : List (BitVec 32)) : Prop :=
  kw = ks.map (fun k => BitVec.ofNat 32 (nkCode k)) ∧ ks.length = nF ∧ nl.length = nF ∧ nF < 2 ^ 32

/-- The arrays' places are writable. -/
def ArraysAcc (nF : Nat) (sl : List (BitVec 64)) : Prop :=
  WrOK (sl.getD 4 0#64) (4 * nF) ∧ WrOK (sl.getD 5 0#64) (4 * nF)

/-- **The cut table.** -/
def cuts2 (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (root : Bool) (Fb : Nat) (x : IArgs T NCsA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T.V) where
  lab := lab T
  pre c := match c with
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ncsC T EL nd).args x s ∧ RootP T root Fb x ∧
        (ncsC T EL nd).acc x s
    | .loop i g => fun s => Body T EL nd root Fb x t i g s ∧ AtFrame t s ∧
        MS T x x.σ = (@runC RState T.I (px T x) (x.a.cs.drop i) g.ns g.outs) g.σc
    | .min i g cv nF cs' => fun s => Body T EL nd root Fb x t i g s ∧ AtFrame t s ∧ EntryAt T x i cv nF cs' ∧
        nameNodup cv.levelParams = true ∧
        s.regs.rcx.toBitVec.toNat = x.a.fr.us ∧
        (∃ A, s.regs.rdi.toBitVec = A + 4#64 ∧ nlkLoc x.a.lk A cv.lps) ∧
        (∃ vs, g.σc.store.viewLs? x.a.fr.us = some vs ∧ s.regs.rdx.toBitVec.toNat = min cv.lps.length vs.length) ∧
        MS T x x.σ = (@runC RState T.I (px T x) ((cv, nF) :: cs') g.ns g.outs) g.σc
    | .fuel i g cv nF cs' crest f => fun s => Body T EL nd root Fb x t i g s ∧ AtFrame t s ∧ EntryAt T x i cv nF cs' ∧
        s.regs.rax.toBitVec.toNat = f ∧ (root = false → f = x.a.fr.fuel) ∧ g.sl.getD 2 0#64 = BitVec.ofNat 64 crest ∧ crest < 2 ^ 32 ∧
        LiveE g.σc.store crest ∧
        MS T x x.σ = (@atFuel RState T.I (px T x) cv nF cs' g.outs crest g.ns f) g.σc
    | .u4 i j g cv nF cs' ks cur ns2 closed kw nl => fun s => Body T EL nd root Fb x t i g s ∧ AtFrame t s ∧
        EntryAt T x i cv nF cs' ∧ SlotsE g.sl cur closed ∧ LiveE g.σc.store cur ∧ LiveE g.σc.store closed ∧
        g.sl.getD 8 0#64 = BitVec.ofNat 64 j ∧ j ≤ nF ∧
        ArraysOK nF ks kw nl ∧ ArraysAcc nF g.sl ∧ g.ns = ns2 ∧
        MS T x x.σ = (@u4Rest RState T.I ks closed nF j >>= @kU RState T.I (px T x) cv cs' g.outs ks cur ns2 closed) g.σc
    | .u4n i j g cv nF cs' ks cur ns2 closed kw nl => fun s => Body T EL nd root Fb x t i g s ∧ AtFrame t s ∧
        EntryAt T x i cv nF cs' ∧ SlotsE g.sl cur closed ∧ LiveE g.σc.store cur ∧ LiveE g.σc.store closed ∧
        g.sl.getD 8 0#64 = BitVec.ofNat 64 j ∧ j < nF ∧
        ArraysOK nF ks kw nl ∧ ArraysAcc nF g.sl ∧ g.ns = ns2 ∧
        MS T x x.σ = (@u4Rest RState T.I ks closed nF (j + 1) >>= @kU RState T.I (px T x) cv cs' g.outs ks cur ns2 closed) g.σc
    | .res i g cv nF cs' ks cur ns2 closed kw nl => fun s => Body T EL nd root Fb x t i g s ∧ AtFrame t s ∧
        EntryAt T x i cv nF cs' ∧ SlotsE g.sl cur closed ∧ LiveE g.σc.store cur ∧ LiveE g.σc.store closed ∧
        ArraysOK nF ks kw nl ∧ ArraysAcc nF g.sl ∧ g.ns = ns2 ∧
        MS T x x.σ = (@afterU RState T.I (px T x) cv cs' g.outs ks cur ns2 closed) g.σc
    | .rocc i u g cv nF cs' ks cur ns2 closed kw nl args => fun s => Body T EL nd root Fb x t i g s ∧
        EntryAt T x i cv nF cs' ∧ SlotsE g.sl cur closed ∧ LiveE g.σc.store closed ∧ ArraysOK nF ks kw nl ∧ ArraysAcc nF g.sl ∧
        g.ns = ns2 ∧ g.sl.getD 8 0#64 = BitVec.ofNat 64 args.length ∧ g.sl.getD 3 0#64 = BitVec.ofNat 64 u ∧
        u ≤ args.length ∧ args.length < 2 ^ 32 ∧ (∀ e ∈ args, LiveE g.σc.store e) ∧
        s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 - BitVec.ofNat 64 (cOfA args.length) ∧
        x.lim.toNat + cOfA args.length ≤ (t.regs.rsp.toBitVec - 104#64).toNat ∧
        MS T x x.σ = (((args.drop u).anyM fun e => @nestOcc RState T.I x.a.ctx.names x.a.ctx.nP x.a.fr.hi e)
          >>= fun occ => (pure (!occ) : RM Bool) >>= @kR RState T.I (px T x) cv cs' g.outs ks ns2 closed) g.σc
    | .nf i g cv nF cs' ks cur ns2 closed kw nl nargs => fun s => Body T EL nd root Fb x t i g s ∧
        EntryAt T x i cv nF cs' ∧ SlotsE g.sl cur closed ∧ LiveE g.σc.store closed ∧ ArraysOK nF ks kw nl ∧ ArraysAcc nF g.sl ∧
        g.ns = ns2 ∧
        g.sl.getD 8 0#64 = BitVec.ofNat 64 nargs ∧
        MS T x x.σ = (@afterR RState T.I (px T x) cv cs' g.outs ks ns2 closed) g.σc
  mem c := match c with
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ncsC T EL nd).pre x t.noMem ∗ R))
    | .loop i g | .min i g .. => fun s =>
        SepProp.Satisfies (FrameL ra t (BitVec.ofNat 64 x.a.cs.length) x.a.O ∗ (Img T nd x g i s.regs.rsp.toBitVec ∗ R))
    | .fuel i g .. => fun s =>
        SepProp.Satisfies (FrameC ra t g.sl ∗ (Img T nd x g i s.regs.rsp.toBitVec ∗ R))
    | .u4 i _ g _ nF _ _ _ _ _ kw nl | .u4n i _ g _ nF _ _ _ _ _ kw nl | .res i g _ nF _ _ _ _ _ kw nl => fun s =>
        SepProp.Satisfies (FrameC ra t g.sl ∗ ((ImgU T nd x g i nF s.regs.rsp.toBitVec ∗ Arrays g.sl kw nl) ∗ R))
    | .nf i g _ nF _ _ _ _ _ kw nl _ => fun _ =>
        SepProp.Satisfies (FrameC ra t g.sl ∗ ((ImgU T nd x g i nF (t.regs.rsp.toBitVec - 104#64) ∗
          Arrays g.sl kw nl) ∗ R))
    | .rocc i _ g _ nF _ _ _ _ _ kw nl args => fun s => SepProp.Satisfies (FrameC ra t g.sl ∗
        (((ImgU T nd x g i nF s.regs.rsp.toBitVec ∗ Arrays g.sl kw nl) ∗ R) ∗
          (X86WP.Heap.pointsToWords32 s.regs.rsp.toBitVec (args.map (BitVec.ofNat 32)) ∗
            memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * args.length))
              (cOfA args.length - 4 * args.length))))
  meas c _ := meas T x c

/-- The outcomes of `ncsC` are `ibKWC`'s. -/
theorem out_eq {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} (nd d : Nat) (x : IArgs T NCsA) (F : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) :
    (ncsC T EL nd).Outcome d x F ra t st =
      (ibKWC T (ncsSig nd) (fun x => NsCells x.C x.ns ∗ memRegion x.O (16 * x.cs.length))
        (fun x fe => @nestCtorsF2 RState T.I x.mode fe x.ctx x.fr.root x.fr.fuel x.prog x.fr.hi
          x.fr.us x.fr.ds x.fr.names x.fr.holes x.cs x.ns [])
        (fun a => nestW T (·.ns) a ∧ ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL a.a.lk a.x)).Outcome d x F ra t st := rfl

/-! ## The nine region statements -/

namespace Stmt

variable (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c : Nat) (root : Bool) (Fb : Nat)

/-- The fields contract a frame's run may call: at a root at every fuel, inside a frame at the bound `Fb`. -/
def FieldsAt : Prop :=
  ∀ f, (root = true ∨ f = Fb) → (nfdCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_fields")

def r_entry : Prop :=
  ∀ {k : Nat}, XInfixAt fnIbNestCtors k → ∀ (x : IArgs T NCsA) (R : SepProp) (ra : Int64) (t : MachineData),
    (cuts2 T EL nd root Fb x R ra t).Region ((ncsC T EL nd).Outcome 0 x R ra t) .entry

def r_loop : Prop :=
  ∀ {k : Nat}, XInfixAt fnIbNestCtors k →
    G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup") →
    ∀ (x : IArgs T NCsA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (g : Gh T.V),
      (cuts2 T EL nd root Fb x R ra t).Region ((ncsC T EL nd).Outcome 0 x R ra t) (.loop i g)

def r_min : Prop :=
  ∀ {k : Nat}, XInfixAt fnIbNestCtors k → c + 112 ≤ cStackSlack →
    (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL c).Meets 0 (Kraken.Labels.label! "inst_lparams") →
    (ncrKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_crest") →
    (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer") →
    (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort") →
    (walkFuelK T c).Meets 0 (Kraken.Labels.label! "ib_walk_fuel") →
    ∀ (x : IArgs T NCsA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (g : Gh T.V) (cv : CValH)
      (nF : Nat) (cs' : List (CValH × Nat)),
      (cuts2 T EL nd root Fb x R ra t).Region ((ncsC T EL nd).Outcome 0 x R ra t) (.min i g cv nF cs')

def r_fuel : Prop :=
  ∀ {k : Nat}, XInfixAt fnIbNestCtors k → nd + 112 ≤ cStackSlack → c + 112 ≤ cStackSlack →
    ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") → FieldsAt T nd root Fb →
    (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele") →
    ∀ (x : IArgs T NCsA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (g : Gh T.V) (cv : CValH)
      (nF : Nat) (cs' : List (CValH × Nat)) (crest : Handle) (f : Nat),
      (cuts2 T EL nd root Fb x R ra t).Region ((ncsC T EL nd).Outcome 0 x R ra t) (.fuel i g cv nF cs' crest f)

def r_u4 : Prop :=
  ∀ {k : Nat}, XInfixAt fnIbNestCtors k →
    (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_struct_used_later") →
    ∀ (x : IArgs T NCsA) (R : SepProp) (ra : Int64) (t : MachineData) (i j : Nat) (g : Gh T.V) (cv : CValH)
      (nF : Nat) (cs' : List (CValH × Nat)) (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState)
      (closed : Handle) (kw nl : List (BitVec 32)),
      (cuts2 T EL nd root Fb x R ra t).Region ((ncsC T EL nd).Outcome 0 x R ra t)
        (.u4 i j g cv nF cs' ks cur ns2 closed kw nl)

def r_u4n : Prop :=
  ∀ {k : Nat}, XInfixAt fnIbNestCtors k →
    ∀ (x : IArgs T NCsA) (R : SepProp) (ra : Int64) (t : MachineData) (i j : Nat) (g : Gh T.V) (cv : CValH)
      (nF : Nat) (cs' : List (CValH × Nat)) (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState)
      (closed : Handle) (kw nl : List (BitVec 32)),
      (cuts2 T EL nd root Fb x R ra t).Region ((ncsC T EL nd).Outcome 0 x R ra t)
        (.u4n i j g cv nF cs' ks cur ns2 closed kw nl)

def r_res : Prop :=
  ∀ {k : Nat}, XInfixAt fnIbNestCtors k → c + 112 ≤ cStackSlack →
    ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
    (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill") →
    ∀ (x : IArgs T NCsA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (g : Gh T.V) (cv : CValH)
      (nF : Nat) (cs' : List (CValH × Nat)) (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState)
      (closed : Handle) (kw nl : List (BitVec 32)),
      (cuts2 T EL nd root Fb x R ra t).Region ((ncsC T EL nd).Outcome 0 x R ra t)
        (.res i g cv nF cs' ks cur ns2 closed kw nl)

def r_rocc : Prop :=
  ∀ {k : Nat}, XInfixAt fnIbNestCtors k → c + 112 ≤ cStackSlack →
    (nestOccROK T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ") →
    ∀ (x : IArgs T NCsA) (R : SepProp) (ra : Int64) (t : MachineData) (i u : Nat) (g : Gh T.V) (cv : CValH)
      (nF : Nat) (cs' : List (CValH × Nat)) (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState)
      (closed : Handle) (kw nl : List (BitVec 32)) (args : List Handle),
      (cuts2 T EL nd root Fb x R ra t).Region ((ncsC T EL nd).Outcome 0 x R ra t)
        (.rocc i u g cv nF cs' ks cur ns2 closed kw nl args)

def r_nf : Prop :=
  ∀ {k : Nat}, XInfixAt fnIbNestCtors k → c + 112 ≤ cStackSlack →
    (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf") →
    ∀ (x : IArgs T NCsA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (g : Gh T.V) (cv : CValH)
      (nF : Nat) (cs' : List (CValH × Nat)) (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState)
      (closed : Handle) (kw nl : List (BitVec 32)) (nargs : Nat),
      (cuts2 T EL nd root Fb x R ra t).Region ((ncsC T EL nd).Outcome 0 x R ra t)
        (.nf i g cv nF cs' ks cur ns2 closed kw nl nargs)

end Stmt

/-! ## The function from its nine regions -/

/-- A restriction by a stronger predicate of a met restriction is met. -/
theorem meets_restrict_mono {α : Type} {c : Contract α} {P Q : α → Prop} {d : Nat} {e : Int64}
    (hPQ : ∀ x, P x → Q x) (h : (restrictC c Q).Meets d e) : (restrictC c P).Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  exact h x R ra t hcall ⟨hargs.1, hPQ x hargs.2⟩ hacc hstk

set_option maxHeartbeats 4000000 in
/-- **The table run**: the nine regions give `ncsC` restricted to `RootP root Fb`. -/
theorem meets_of_regions {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c : Nat) (root : Bool) (Fb : Nat) (hndS : nd + 112 ≤ cStackSlack)
    (hc : c + 112 ≤ cStackSlack)
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T c).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    (hfd : Stmt.FieldsAt T nd root Fb)
    (Re : Stmt.r_entry T EL nd root Fb) (Rl : Stmt.r_loop T EL nd root Fb) (Rm : Stmt.r_min T EL nd c root Fb)
    (Rf : Stmt.r_fuel T EL nd c root Fb) (Ru : Stmt.r_u4 T EL nd root Fb) (Run : Stmt.r_u4n T EL nd root Fb)
    (Rr : Stmt.r_res T EL nd c root Fb) (Ro : Stmt.r_rocc T EL nd c root Fb) (Rn : Stmt.r_nf T EL nd c root Fb) :
    (restrictC (ncsC T EL nd) (RootP T root Fb)).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") := by
  obtain ⟨k2, hk2⟩ := ConLecheX86.F2.Prove.F11.Nest.PosFileCode.at_ib_nest_ctors hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal0, hdf, _⟩ := hcall
  simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  rw [restrict_outcome]
  exact (cuts2 T EL nd root Fb x R ra t).runs_label (fun
      | .entry => Re hk2 x R ra t
      | .loop i g => Rl hk2 hnn x R ra t i g
      | .min i g cv nF cs' => Rm hk2 hc hil hcr hin hes hwf x R ra t i g cv nF cs'
      | .fuel i g cv nF cs' cr f => Rf hk2 hndS hc hal hfd hct x R ra t i g cv nF cs' cr f
      | .u4 i j g cv nF cs' ks cu n2 cl kw nl => Ru hk2 hsu x R ra t i j g cv nF cs' ks cu n2 cl kw nl
      | .u4n i j g cv nF cs' ks cu n2 cl kw nl => Run hk2 x R ra t i j g cv nF cs' ks cu n2 cl kw nl
      | .res i g cv nF cs' ks cu n2 cl kw nl => Rr hk2 hc hsl hsf x R ra t i g cv nF cs' ks cu n2 cl kw nl
      | .rocc i u g cv nF cs' ks cu n2 cl kw nl ag => Ro hk2 hc hno x R ra t i u g cv nF cs' ks cu n2 cl kw nl ag
      | .nf i g cv nF cs' ks cu n2 cl kw nl na => Rn hk2 hc hnf x R ra t i g cv nF cs' ks cu n2 cl kw nl na) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal0, hargs.1, hargs.2, hacc⟩ hmem

set_option maxHeartbeats 4000000 in
/-- **At the root frame** (the shape of `cycle_meets`' `hR`): the fields at every fuel give `ncsCroot T EL nd`. -/
theorem root_meets_of_regions {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c : Nat) (hndS : nd + 112 ≤ cStackSlack) (hc : c + 112 ≤ cStackSlack)
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T c).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    (Re : Stmt.r_entry T EL nd true 0) (Rl : Stmt.r_loop T EL nd true 0) (Rm : Stmt.r_min T EL nd c true 0)
    (Rf : Stmt.r_fuel T EL nd c true 0) (Ru : Stmt.r_u4 T EL nd true 0) (Run : Stmt.r_u4n T EL nd true 0)
    (Rr : Stmt.r_res T EL nd c true 0) (Ro : Stmt.r_rocc T EL nd c true 0) (Rn : Stmt.r_nf T EL nd c true 0) :
    (∀ f, (nfdCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_fields")) →
      (ncsCroot T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") := by
  intro hfd
  exact meets_restrict_mono (fun x h => ⟨h, fun h' => by cases h'⟩)
    (meets_of_regions T hk EL nd c true 0 hndS hc hnn hil hcr hin hes hwf hal hct hsu hsl hsf hno hnf
      (fun f _ => hfd f) Re Rl Rm Rf Ru Run Rr Ro Rn)

set_option maxHeartbeats 4000000 in
/-- **Inside a frame** at fuel at most `f`: the fields at `f` give `ncsCf T EL nd f`. -/
theorem nonroot_meets_of_regions {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c f : Nat) (hndS : nd + 112 ≤ cStackSlack) (hc : c + 112 ≤ cStackSlack)
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T c).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    (Re : Stmt.r_entry T EL nd false f) (Rl : Stmt.r_loop T EL nd false f) (Rm : Stmt.r_min T EL nd c false f)
    (Rf : Stmt.r_fuel T EL nd c false f) (Ru : Stmt.r_u4 T EL nd false f) (Run : Stmt.r_u4n T EL nd false f)
    (Rr : Stmt.r_res T EL nd c false f) (Ro : Stmt.r_rocc T EL nd c false f) (Rn : Stmt.r_nf T EL nd c false f) :
    (nfdCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_fields") →
      (ncsCf T EL nd f).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") := by
  intro hfd
  exact meets_restrict_mono (fun x h => ⟨h.1, fun _ => h.2⟩)
    (meets_of_regions T hk EL nd c false f hndS hc hnn hil hcr hin hes hwf hal hct hsu hsl hsf hno hnf
      (fun g hg => hg.elim (fun h => by cases h) (fun h => by subst h; exact hfd)) Re Rl Rm Rf Ru Run Rr Ro Rn)

end ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
