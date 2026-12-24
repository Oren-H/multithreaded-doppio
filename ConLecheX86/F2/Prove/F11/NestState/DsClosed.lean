import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.NestState.Code
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.Leaf.FamKey2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Prove.F11.NestState.KeyIn

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.NestSt.DsClosed
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.NestSt
open ConLecheX86.Prove.F11.Nest (KeyRO NctxFix NsRO)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## The model, one parameter at a time -/

section Model

variable (T : TierI)

theorem closedM_cons {hi a v : Nat} {as : List Handle} {σ σ' : RState}
    (h : @fvarB RState T.I coreWalkFuel a σ = .ok (v, σ')) :
    closedM T hi (a :: as) σ = if v ≤ hi then closedM T hi as σ' else .ok (false, σ') := by
  have hp : (do let b ← @fvarB RState T.I coreWalkFuel a; pure (decide (b ≤ hi)) : RM Bool) σ =
      .ok (decide (v ≤ hi), σ') := by rw [RM.bind_ok h]; rfl
  unfold closedM
  rw [List.allM, RM.bind_ok hp]
  by_cases hv : v ≤ hi
  · simp only [hv, decide_true, ite_true]
  · simp only [hv, decide_false]; rfl

end Model

/-! ## The records opened -/

section Open

variable [XHost]

/-- The NCTX's pure facts (`NctxFix`'s). -/
def NP (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : Prop :=
  cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
      ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
      ctx.formers.length = ctx.names.length ∧ holes.length = ctx.names.length ∧
      (cw.getD 3 0#64).toNat = ctx.lps.length ∧ (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
      cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ cw.getD 10 0#64 = 0#64 ∧ RdOK C 88

/-- The NCTX's cells (`NctxFix`'s). -/
def NB (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : SepProp :=
  (C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗
    HsRO (cw.getD 4 0#64) ctx.params ∗ NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
    HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) holes

theorem nctx_open (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) :
    NctxFix C ctx holes = ∃∗ cw, ⌜NP C ctx holes cw⌝ ∗ NB C ctx holes cw := rfl

/-- The KEY's pure facts and its ds cells' (`KeyRO`'s, `HsRO`'s). -/
def KP (A : BitVec 64) (k : NestKey) (kw : List (BitVec 64)) (vs : List (BitVec 32)) : Prop :=
  (kw.length = 3 ∧ (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧
      (lo32 kw 2).toNat = k.ds.length ∧ RdOK A 24) ∧
    (vs.map BitVec.toNat = k.ds ∧ RdOK (kw.getD 1 0#64) (4 * vs.length))

theorem key_open (A : BitVec 64) (k : NestKey) :
    KeyRO A k = ∃∗ kw, ∃∗ vs, ⌜KP A k kw vs⌝ ∗ ((A ↦₆₄ᵣ* kw) ∗ (kw.getD 1 0#64 ↦₃₂ᵣ* vs)) := by
  unfold KeyRO HsRO KP
  refine congrArg sepExists (funext fun kw => ?_)
  rw [sepExists_sepConj_right, sepExists_sepConj_right]
  refine congrArg sepExists (funext fun vs => ?_)
  rw [sepConj_pure_left_comm, pure_sepConj_pure_assoc]

/-- The records `ib_nest_ds_closed` reads, opened: the NCTX's words, the KEY's words, its ds cells. -/
theorem cells_open (x : DCArgs) :
    DCArgs.cells x = ∃∗ cw, ∃∗ kw, ∃∗ vs, ⌜NP x.C x.ctx x.holes cw ∧ KP x.K x.k kw vs⌝ ∗
      (NB x.C x.ctx x.holes cw ∗ ((x.K ↦₆₄ᵣ* kw) ∗ (kw.getD 1 0#64 ↦₃₂ᵣ* vs))) := by
  unfold DCArgs.cells
  rw [nctx_open, key_open, sepExists_sepConj_left]
  refine congrArg sepExists (funext fun cw => ?_)
  rw [sepExists_sepConj_right]
  refine congrArg sepExists (funext fun kw => ?_)
  rw [sepExists_sepConj_right]
  refine congrArg sepExists (funext fun vs => ?_)
  rw [sepConj_assoc, sepConj_pure_left_comm, pure_sepConj_pure_assoc]

end Open

/-! ## wpS and the opened records -/

theorem wpS_sepEx [XHost] {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (SepProp.Satisfies (P x))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ x, P x)) :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

theorem wpS_entD [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem wpS_pure [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem zx_add {u v : BitVec 32} : (BitVec.setWidth 64 u + BitVec.setWidth 64 v).toNat = u.toNat + v.toNat := by
  have := u.isLt; have := v.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth]; lia

theorem zx_toNat {u : BitVec 32} : (BitVec.setWidth 64 u).toNat = u.toNat := by
  have := u.isLt
  simp only [BitVec.toNat_setWidth]; lia

theorem zx_sh0 {w : BitVec 64} {n : Nat} (h : (BitVec.setWidth 32 w).toNat = n) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0))).toNat = n := by
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth] at h ⊢; lia

theorem getD_toNat {vs : List (BitVec 32)} {ds : List Nat} (h : vs.map BitVec.toNat = ds) {i : Nat}
    (hi : i < ds.length) : (vs.getD i 0#32).toNat = ds[i] := by
  subst h
  have hi' : i < vs.length := by simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.getElem_map]

theorem sub_toNat40 {r : BitVec 64} (h : 40 ≤ r.toNat) : (r - 40#64).toNat = r.toNat - 40 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

theorem endAny {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-- The ghost at the loop head: `i` parameters done, the model state, the image, the fuel word; the NCTX's
words, the KEY's words and its ds cells. -/
structure G (T : TierI) where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  cw : List (BitVec 64)
  kw : List (BitVec 64)
  vs : List (BitVec 32)

inductive Cut (T : TierI) | entry | loop (g : G T)

def Regs (a : IArgs T DCArgs) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
    s.regs.rbx.toBitVec.toNat = a.a.ctx.hiAt 0 ∧ s.regs.rbp.toBitVec = g.kw.getD 1 0#64 ∧
    s.regs.r12.toBitVec.toNat = g.i ∧ s.regs.r13.toBitVec.toNat = a.a.k.ds.length ∧ g.i ≤ a.a.k.ds.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    a.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea a.lo t.regs.rsp.toBitVec ∧
    a.lo.toNat + cStackSlack ≤ a.lim.toNat ∧ a.φ ≤ fuelTop ∧ IbRoomOK a.rb a.rt a.rl ∧
    KAcc T.V a.S a.B a.x ∧ IbRoomAcc a.S a.rt a.rl ∧
    NP a.a.C a.a.ctx a.a.holes g.cw ∧ KP a.a.K a.a.k g.kw g.vs ∧ (∀ h ∈ a.a.k.ds, LiveE a.σ.store h) ∧
    closedM T (a.a.ctx.hiAt 0) a.a.k.ds a.σ = closedM T (a.a.ctx.hiAt 0) (a.a.k.ds.drop g.i) g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ KGeom T.V a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img

def FrameM (a : IArgs T DCArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
    NB a.a.C a.a.ctx a.a.holes g.cw ∗ (a.a.K ↦₆₄ᵣ* g.kw) ∗ (g.kw.getD 1 0#64 ↦₃₂ᵣ* g.vs) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (a : IArgs T DCArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_nest_ds_closed"
    | .loop _ => "ib_nest_ds_closed__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (dsClosedC T).args a s ∧ (dsClosedC T).acc a s
    | .loop g => fun s => Regs T a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((dsClosedC T).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (FrameM T a R ra t s g)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.k.ds.length - g.i + 1

/-- The opened records closed again. -/
theorem cells_close (x : DCArgs) {cw kw : List (BitVec 64)} {vs : List (BitVec 32)}
    (h : NP x.C x.ctx x.holes cw ∧ KP x.K x.k kw vs) :
    (NB x.C x.ctx x.holes cw ∗ ((x.K ↦₆₄ᵣ* kw) ∗ (kw.getD 1 0#64 ↦₃₂ᵣ* vs))) ⊢ DCArgs.cells x := by
  rw [cells_open]
  exact Entails.sepExists_right cw (Entails.sepExists_right kw (Entails.sepExists_right vs (pure_intro h)))

omit [XHost] in
/-- The top 8 bytes of a stack area. -/
theorem split8 {lo r q : BitVec 64} (hq : r = q + 8#64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion q 8 ∗ memRegion lo (q.toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e1 : r - BitVec.ofNat 64 8 = q := by rw [hq]; exact BitVec.add_sub_cancel _ _
  have e2 : r.toNat - 8 = q.toNat := by
    have : q = r - 8#64 := by rw [hq]; exact (BitVec.add_sub_cancel _ _).symm
    rw [this, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  rw [e1, e2]

omit [XHost] in
/-- **The frame of the entry**: the 5 words below `r` (four pushes, the pad), the area below them. -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  have hk : ∀ c : Nat, c ≤ 40 → (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
    intro c hc; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [split8 (q := r - 8#64) (BitVec.sub_add_cancel _ _).symm (by lia)]
  rw [split8 (q := r - 16#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 8 (by lia)]; lia)]
  rw [split8 (q := r - 24#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 16 (by lia)]; lia)]
  rw [split8 (q := r - 32#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 24 (by lia)]; lia)]
  rw [split8 (q := r - 40#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 32 (by lia)]; lia)]

omit [XHost] in
/-- **The frame at the return**, from the loop's `rsp` `p` (the entry's `p + 40`). -/
theorem frame5s {lo p : BitVec 64} (h : lo.toNat + 40 ≤ (p + 40#64).toNat) :
    memRegion lo ((p + 40#64).toNat - lo.toNat) = memRegion (p + 32#64) 8 ∗ (memRegion (p + 24#64) 8 ∗
      (memRegion (p + 16#64) 8 ∗ (memRegion (p + 8#64) 8 ∗ (memRegion p 8 ∗
        memRegion lo (p.toNat - lo.toNat))))) := by
  rw [frame5 h]
  have e1 : p + 40#64 - 8#64 = p + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : p + 40#64 - 16#64 = p + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : p + 40#64 - 24#64 = p + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : p + 40#64 - 32#64 = p + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : p + 40#64 - 40#64 = p := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

/-- **The memory at a return** of the loop, from the loop's frame at `rsp = p`: the saved words, the pad and the
return cell given back to the stack area, the records closed, the room's used part empty. -/
theorem ret_mem {a : IArgs T DCArgs} {R : SepProp} {ra : Int64} {t : MachineData} {p : BitVec 64}
    {x' : KImg T.V} {φ' : Nat} {cw kw : List (BitVec 64)} {vs : List (BitVec 32)} {L : BitVec 64}
    {v : Bool} {st : MachineData} {m : DataMem}
    (htsp : t.regs.rsp.toBitVec = p + 40#64) (hlo : a.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (hNK : NP a.a.C a.a.ctx a.a.holes cw ∧ KP a.a.K a.a.k kw vs) (hL : L = kw.getD 1 0#64)
    (hm : m ⊨ ((p + 40#64) ↦₆₄ ra.toBitVec) ∗ ((p + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((p + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((p + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((p + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion p 8 ∗ KCells T.V a.S a.B x' ∗
      KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb a.rt a.rl ∗ NB a.a.C a.a.ctx a.a.holes cw ∗
      (a.a.K ↦₆₄ᵣ* kw) ∗ (L ↦₃₂ᵣ* vs) ∗ memRegion a.lo (p.toNat - a.lo.toNat) ∗ R) :
    m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ dsClosedSig.xcells a.a ∗ dsClosedSig.out a.a v st a.rt a.rt ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R) := by
  subst hL
  refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (cells_close a.a hNK))))))) ?_
  show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ (NB a.a.C a.a.ctx a.a.holes cw ∗ ((a.a.K ↦₆₄ᵣ* kw) ∗
        (kw.getD 1 0#64 ↦₃₂ᵣ* vs))) ∗ memRegion a.rt (a.rt.toNat - a.rt.toNat) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
  rw [Nat.sub_self, memRegion_zero, htsp, frame5s (by rw [← htsp]; lia)]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) ?_
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (pointsTo64_memRegion _ _)))) ?_
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (pointsTo64_memRegion _ _))))) ?_
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

/-- The entry's memory with the records opened (the knot's three words apart). -/
theorem pre_open (a : IArgs T DCArgs) (X Y R : SepProp) :
    (X ∗ ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      DCArgs.cells a.a ∗ Y) ∗ R)) ⊢
    ∃∗ cw, ∃∗ kw, ∃∗ vs, ⌜NP a.a.C a.a.ctx a.a.holes cw ∧ KP a.a.K a.a.k kw vs⌝ ∗
      (X ∗ KCells T.V a.S a.B a.x ∗ LimitCell a.S a.lim ∗ FuelCell a.S a.φ ∗ TowerCell a.S false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ NB a.a.C a.a.ctx a.a.holes cw ∗ (a.a.K ↦₆₄ᵣ* kw) ∗
        (kw.getD 1 0#64 ↦₃₂ᵣ* vs) ∗ Y ∗ R) := by
  rw [cells_open]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun cw => Entails.sepExists_elim fun kw => Entails.sepExists_elim fun vs => ?_
  refine Entails.sepExists_right cw (Entails.sepExists_right kw (Entails.sepExists_right vs ?_))
  simp only [sepConj_assoc, sepConj_pure_left_comm]
  refine sepConj_mono_right ?_
  simp only [KnotWords]
  xent

/-! ## The theorems -/

end ConLecheX86.F2.Prove.F11.NestSt.DsClosed

namespace ConLecheX86.F2.Prove.F11.NestSt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt

open X86WP (XHost XInfixAt)

end ConLecheX86.F2.Prove.F11.NestSt
