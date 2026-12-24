import ConLecheX86.F2.Prove.F11.Iota.LvlEqC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F11.Iota.Code
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.WordsSub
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
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.LvlEqCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

namespace ConLecheX86.F2.Prove.F11.Iota
open_if_ns ConLecheX86.Prove.F11.Iota
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

/-! ## Store facts -/

end ConLecheX86.F2.Prove.F11.Iota

namespace ConLecheX86.F2.Prove.F11.Iota.LvlEq
open_if_ns ConLecheX86.Prove.F11.Iota.LvlEq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (V : ConLecheX86.F2.Prove.F7.KView)

/-! ## The cut table -/

inductive Cut (V : ConLecheX86.F2.Prove.F7.KView)
  | entry
  | top (a b F : Nat) (σ : RState) (xc : KImg V) (φ : Nat)
  | bin (a b f x g y F : Nat) (σ : RState) (xc : KImg V) (φ : Nat)
  | let_ (a b t v y t' v' y' F : Nat) (σ : RState) (xc : KImg V) (φ : Nat)
  | proj (a b sn i e sn' i' e' F : Nat) (σ : RState) (xc : KImg V) (φ : Nat)
  | sort (a b u v F : Nat) (σ : RState) (xc : KImg V) (φ : Nat)
  | const (a b nm us nm' vs F : Nat) (σ : RState) (xc : KImg V) (φ : Nat)

def Base (n N : Nat) (x : KArgs V LE) (t s : MachineData) (a b : Nat) (σc : RState) (xc : KImg V) (φc : Nat) :
    Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  KAcc V x.S x.B x.x ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ x.a.F < N ∧
  s.regs.rbx.toBitVec.toNat = a ∧ s.regs.rbp.toBitVec.toNat = b ∧
  KRep V x.fe xc σc ∧ KGeom V x.x xc ∧ x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img

/-- An arm's facts: `a ≠ b`, both nodes of the arm's form, the fuel, and the answer of the whole call is
`lvlEq (F + 1) a b` at `σc`. -/
def ArmFacts [I : IndCtx RState] (x : KArgs V LE) (a b F : Nat) (va vb : NodeE) (σc : RState) : Prop :=
  a ≠ b ∧ σc.store.viewE? a = some va ∧ σc.store.viewE? b = some vb ∧ a < 3 * (F + 1) ∧ F + 1 ≤ x.a.F ∧
  (lvlEq x.a.F x.a.a x.a.b : AM RState Bool) x.σ = (lvlEq (F + 1) a b : AM RState Bool) σc

/-- The memory at every cut inside the call. -/
def LoopMem (x : KArgs V LE) (R : SepProp) (ra : Int64) (t s : MachineData) (xc : KImg V) (φc : Nat) : SepProp :=
  ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
    ((ConLecheX86.F2.Prove.F7.KCells V x.S x.B xc ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φc) ∗
      ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
      R)

def cuts2 [I : IndCtx RState] (n N : Nat) (x : KArgs V LE) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .entry => "ib_lvl_eq" | .top .. => "ib_lvl_eq__top" | .bin .. => "ib_lvl_eq__bin"
    | .let_ .. => "ib_lvl_eq__let" | .proj .. => "ib_lvl_eq__proj" | .sort .. => "ib_lvl_eq__sort"
    | .const .. => "ib_lvl_eq__const"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lvlEqB V n N).args x s ∧ (lvlEqB V n N).acc x s
    | .top a b F σc xc φc => fun s => Base V n N x t s a b σc xc φc ∧ LiveE σc.store a ∧ LiveE σc.store b ∧
        a < 3 * F ∧ F ≤ x.a.F ∧
        (lvlEq x.a.F x.a.a x.a.b : AM RState Bool) x.σ = (lvlEq F a b : AM RState Bool) σc
    | .bin a b f y g y' F σc xc φc => fun s => Base V n N x t s a b σc xc φc ∧
        xc.img.us.getD (a + 1) 0 = BitVec.ofNat 32 f ∧ xc.img.us.getD (a + 2) 0 = BitVec.ofNat 32 y ∧
        xc.img.us.getD (b + 1) 0 = BitVec.ofNat 32 g ∧ xc.img.us.getD (b + 2) 0 = BitVec.ofNat 32 y' ∧
        a + 3 ≤ xc.img.us.length ∧ b + 3 ≤ xc.img.us.length ∧
        LiveE σc.store f ∧ LiveE σc.store y ∧ LiveE σc.store g ∧ LiveE σc.store y' ∧ f + 3 ≤ a ∧ y + 3 ≤ a ∧
        a < 3 * (F + 1) ∧ F + 1 ≤ x.a.F ∧
        (lvlEq x.a.F x.a.a x.a.b : AM RState Bool) x.σ =
          ((do if ← lvlEq F f g then lvlEq F y y' else pure false) : AM RState Bool) σc
    | .let_ a b t1 v y t' v' y' F σc xc φc => fun s => Base V n N x t s a b σc xc φc ∧
        ArmFacts V x a b F (.letE t1 v y) (.letE t' v' y') σc
    | .proj a b sn i e sn' i' e' F σc xc φc => fun s => Base V n N x t s a b σc xc φc ∧
        ArmFacts V x a b F (.proj sn i e) (.proj sn' i' e') σc
    | .sort a b u v F σc xc φc => fun s => Base V n N x t s a b σc xc φc ∧
        ArmFacts V x a b F (.sort u) (.sort v) σc
    | .const a b nm us nm' vs F σc xc φc => fun s => Base V n N x t s a b σc xc φc ∧
        ArmFacts V x a b F (.const nm us) (.const nm' vs) σc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ConLecheX86.F2.Prove.F7.KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .top _ _ _ _ xc φc | .bin _ _ _ _ _ _ _ _ xc φc | .let_ _ _ _ _ _ _ _ _ _ _ xc φc
    | .proj _ _ _ _ _ _ _ _ _ _ xc φc | .sort _ _ _ _ _ _ xc φc | .const _ _ _ _ _ _ _ _ xc φc =>
        fun s => SepProp.Satisfies (LoopMem V x R ra t s xc φc)
  meas
    | .entry => fun _ => 2 ^ 66
    | .top .. => fun s => 2 * s.regs.rbx.toBitVec.toNat + 1
    | _ => fun s => 2 * s.regs.rbx.toBitVec.toNat

omit [XHost] in
/-- The tag byte as `cmpb %al, (%r15,%rbp,4)` sees it. -/
theorem tag8u {us : List (BitVec 32)} {j c : Nat} (h : Store.fld (hdrAt us j) 0 8 = c) (hc : c < 256 := by decide) :
    BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 c := by
  have h1 := tag32u us j
  rw [h] at h1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
  lia

/-- **The return** from the loop's frame at `r` (the entry's `rsp - 24`): `addq $8, %rsp; popq %rbp; popq %rbx;
retq` with the answer `v` in `rax` and the model's run `lvlEq x.F a b σ = .ok (v, σ')`. -/
theorem le_ret [I : IndCtx RState] {n N : Nat} {x : KArgs V LE} {R : SepProp} {ra : Int64} {t st : MachineData} (r : BitVec 64)
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hr : t.regs.rsp.toBitVec = r + 24#64) (hrsp : st.regs.rsp.toBitVec = r + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hlo : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat)
    (hM : (lvlEq x.a.F x.a.a x.a.b : AM RState Bool) x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {w1 w2 : BitVec 64}
    (hm : st.dmem ⊨ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ w1) ∗ ((r + 8#64) ↦₆₄ w2) ∗ memRegion r 8 ∗
        ((ConLecheX86.F2.Prove.F7.KCells V x.S x.B x' ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ') ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R)) :
    (lvlEqB V n N).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [ConLecheX86.Prove.F11.Iota.LvlEq.split24 hlo, hr]
  have e1 : r + 24#64 - 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 24#64 - 16#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 - 24#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm'

end ConLecheX86.F2.Prove.F11.Iota.LvlEq
