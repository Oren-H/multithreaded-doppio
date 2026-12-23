import ConLecheX86.F2.Prove.F11.Iota.ListEqForms
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.ListLvlEqCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.ListLvlEq
open_if_ns ConLecheX86.Prove.F11.Iota.ListLvlEq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (T : TierI)

inductive Cut (T : TierI)
  | entry
  | loop (i : Nat) (σ : RState) (xc : KImg T.V) (φ : Nat)

/-- What the loop head holds (`rsp` = the entry's `rsp - 40`). -/
def Base (x : IArgs T LL) (t s : MachineData) (i : Nat) (σc : RState) (xc : KImg T.V) (φc : Nat) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat ∧ x.φ ≤ fuelTop ∧
  KAcc T.V x.S x.B x.x ∧ IbRoomAcc x.S x.rt x.rl ∧ RdOK x.a.base (8 * x.a.ws.length) ∧
  StackArea x.lo t.regs.rsp.toBitVec ∧ IbRoomOK x.rb x.rt x.rl ∧
  SegList x.a.base x.a.ws x.a.pa x.a.as ∧ SegList x.a.base x.a.ws x.a.pb x.a.bs ∧
  x.a.base.toNat % 8 = 0 ∧ 8 * x.a.ws.length ≤ 2 ^ 64 ∧
  (∀ h ∈ x.a.as, LiveE σc.store h) ∧ (∀ h ∈ x.a.bs, LiveE σc.store h) ∧
  s.regs.rbx.toBitVec.toNat = x.a.pa ∧ s.regs.rbp.toBitVec.toNat = x.a.pb ∧
  s.regs.r12.toBitVec.toNat = min x.a.as.length x.a.bs.length ∧ s.regs.r13.toBitVec.toNat = i ∧
  i ≤ min x.a.as.length x.a.bs.length ∧
  KRep T.V x.fe xc σc ∧ KGeom T.V x.x xc ∧ x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧
  (@listLvlEq RState T.I x.a.as x.a.bs) x.σ = (@listLvlEq RState T.I (x.a.as.drop i) (x.a.bs.drop i)) σc

/-- The memory at the loop head. -/
def LoopMem (x : IArgs T LL) (R : SepProp) (ra : Int64) (t s : MachineData) (xc : KImg T.V) (φc : Nat) :
    SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ConLecheX86.Prove.F11.Iota.ListLvlEq.flag x.a) ∗
    ((KCells T.V x.S x.B xc ∗ KnotWords x.S x.lim φc false ∗ IbRoom x.S x.rb x.rt x.rl ∗
      (x.a.base ↦₆₄* x.a.ws) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

def cuts2 (x : IArgs T LL) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_list_lvl_eq" | .loop .. => "ib_list_lvl_eq__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (listLvlEqCA T 0).args x s ∧ (listLvlEqCA T 0).acc x s
    | .loop i σc xc φc => fun s => Base T x t s i σc xc φc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb x.rt x.rl ∗
          ((x.a.base ↦₆₄* x.a.ws) ∗ emp) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .loop _ _ xc φc => fun s => SepProp.Satisfies (LoopMem T x R ra t s xc φc)
  meas
    | .entry => fun _ => 2 ^ 66
    | .loop .. => fun s => s.regs.r12.toBitVec.toNat - s.regs.r13.toBitVec.toNat

/-! ## Arithmetic of the frame (each its own lemma: no `bv_omega` inside a large context) -/

/-- **The return** from the loop's frame at `r` (the entry's `rsp - 40`): `addq $8, %rsp`, four pops, `retq`,
with the answer `v` in `rax` and the model's run. -/
theorem ll_ret {x : IArgs T LL} {R : SepProp} {ra : Int64} {t st : MachineData} (r : BitVec 64)
    (v : Bool) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
    (hr : t.regs.rsp.toBitVec = r + 40#64) (hrsp : st.regs.rsp.toBitVec = r + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hlo : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (hM : (@listLvlEq RState T.I x.a.as x.a.bs) x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep T.V x.fe x' σ') (hgeo : KGeom T.V x.x x') (hacc : KAcc T.V x.S x.B x.x)
    (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img) (hroom : IbRoomOK x.rb x.rt x.rl)
    {w1 w2 w3 w4 w5 : BitVec 64}
    (hm : st.dmem ⊨ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ w1) ∗ ((r + 24#64) ↦₆₄ w2) ∗
        ((r + 16#64) ↦₆₄ w3) ∗ ((r + 8#64) ↦₆₄ w4) ∗ (r ↦₆₄ w5) ∗
        ((KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb x.rt x.rl ∗
          (x.a.base ↦₆₄* x.a.ws) ∗ memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R)) :
    (listLvlEqCA T 0).Outcome 0 x R ra t ⟨st, ra⟩ := by
  have hrsp' : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 := by rw [hrsp, hr, ConLecheX86.Prove.F11.Iota.ListLvlEq.add48_eq]
  refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T v σ' x' φ' x.rt hrsp' hdf hsaved hkept
    ⟨⟨hM, hrax, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo, hacc.of_geom hgeo, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩, hgeo.2.2.1⟩ ?_
  rw [ConLecheX86.Prove.F11.Iota.ListLvlEq.split40 hlo, hr, ConLecheX86.Prove.F11.Iota.ListLvlEq.add40_sub8, ConLecheX86.Prove.F11.Iota.ListLvlEq.add40_sub16, ConLecheX86.Prove.F11.Iota.ListLvlEq.add40_sub24, ConLecheX86.Prove.F11.Iota.ListLvlEq.add40_sub32, ConLecheX86.Prove.F11.Iota.ListLvlEq.add40_sub40]
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
  simp only [sigLLA, pure_true, emp_sepConj]
  xsep hm'

end ConLecheX86.F2.Prove.F11.Iota.ListLvlEq
