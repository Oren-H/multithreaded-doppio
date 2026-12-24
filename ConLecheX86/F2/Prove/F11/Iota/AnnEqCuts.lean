import ConLecheX86.F2.Prove.F11.Iota.LvlEqCuts
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.AnnEqCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

namespace ConLecheX86.F2.Prove.F11.Iota.AnnEq
open_if_ns ConLecheX86.Prove.F11.Iota.AnnEq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (V : ConLecheX86.F2.Prove.F7.KView)

inductive Cut (V : ConLecheX86.F2.Prove.F7.KView)
  | entry
  | top (c F : Nat) (σ : RState) (xc : KImg V) (φ : Nat)
  | one (c f x n F : Nat) (σ : RState) (xc : KImg V) (φ : Nat)
  | two (c f x g a n F : Nat) (σ : RState) (xc : KImg V) (φ : Nat)
  | twoS (c f x g a F : Nat) (σ0 σ : RState) (xc : KImg V) (φ : Nat)
  | no (σ : RState) (xc : KImg V) (φ : Nat)

/-- What every cut inside the call holds (`rsp` = the entry's `rsp - 24`). -/
def Base (nd n : Nat) (x : KArgs V AE) (t s : MachineData) (c : Nat) (σc : RState) (xc : KImg V) (φc : Nat) :
    Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.lo.toNat + (32 + nd) ≤ t.regs.rsp.toBitVec.toNat ∧ x.φ ≤ n ∧
  x.φ ≤ fuelTop ∧ KAcc V x.S x.B x.x ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  s.regs.rbx.toBitVec.toNat = x.a.s ∧ s.regs.rbp.toBitVec.toNat = c ∧
  KRep V x.fe xc σc ∧ KGeom V x.x xc ∧ x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧ LiveE σc.store x.a.s

/-- What `ib_ann_eq__no` holds: the frame, the kept registers, and the model's answer `false`. -/
def NoPre [I : IndCtx RState] (x : KArgs V AE) (t s : MachineData) (σc : RState) (xc : KImg V) (φc : Nat) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  (annEqF2 x.fe x.a.F x.a.s x.a.c : AM RState Bool) x.σ = .ok (false, σc) ∧
  KRep V x.fe xc σc ∧ KGeom V x.x xc ∧ x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img

/-- The memory at every cut inside the call. -/
def LoopMem (x : KArgs V AE) (R : SepProp) (ra : Int64) (t s : MachineData) (xc : KImg V) (φc : Nat) : SepProp :=
  ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
    ((ConLecheX86.F2.Prove.F7.KCells V x.S x.B xc ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φc) ∗
      ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
      R)

def cuts2 [I : IndCtx RState] (nd n : Nat) (x : KArgs V AE) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .entry => "ib_ann_eq" | .top .. => "ib_ann_eq__top" | .one .. => "ib_ann_eq__one"
    | .two .. => "ib_ann_eq__two_ok" | .twoS .. => "ib_ann_eq__two" | .no .. => "ib_ann_eq__no"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (annEqC V nd n).args x s ∧ (annEqC V nd n).acc x s
    | .top c F σc xc φc => fun s => Base V nd n x t s c σc xc φc ∧ LiveE σc.store c ∧ c < 3 * F ∧
        (annEqF2 x.fe x.a.F x.a.s x.a.c : AM RState Bool) x.σ = (annEqF2 x.fe F x.a.s c : AM RState Bool) σc
    | .one c f y nm F σc xc φc => fun s => Base V nd n x t s c σc xc φc ∧
        σc.store.viewE? c = some (.app f y) ∧ c < 3 * (F + 1) ∧ (σc.store.decodeN nm).isSome ∧
        s.regs.rdi.toBitVec.toNat = nm ∧
        (annEqF2 x.fe x.a.F x.a.s x.a.c : AM RState Bool) x.σ =
          ((do if ← annIdentF2 x.fe nm 1 then annEqF2 x.fe F x.a.s y else pure false) : AM RState Bool) σc
    | .two c f y g a nm F σc xc φc => fun s => Base V nd n x t s c σc xc φc ∧
        σc.store.viewE? c = some (.app f y) ∧ σc.store.viewE? f = some (.app g a) ∧ c < 3 * (F + 1) ∧
        (σc.store.decodeN nm).isSome ∧ s.regs.rdi.toBitVec.toNat = nm ∧
        (annEqF2 x.fe x.a.F x.a.s x.a.c : AM RState Bool) x.σ =
          ((do if ← annIdentF2 x.fe nm 2 then annEqF2 x.fe F x.a.s a else pure false) : AM RState Bool) σc
    | .twoS c f y g a F σ0 σc xc φc => fun s => Base V nd n x t s c σc xc φc ∧
        σc.store.viewE? c = some (.app f y) ∧ σc.store.viewE? f = some (.app g a) ∧
        s.regs.rax.toBitVec.toNat = f ∧ c < 3 * (F + 1) ∧
        (annEqF2 x.fe x.a.F x.a.s x.a.c : AM RState Bool) x.σ = (annEqF2 x.fe (F + 1) x.a.s c : AM RState Bool) σ0 ∧
        (lvlEq coreWalkFuel x.a.s c : AM RState Bool) σ0 = .ok (false, σc)
    | .no σc xc φc => fun s => NoPre V x t s σc xc φc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ConLecheX86.F2.Prove.F7.KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .top _ _ _ xc φc | .one _ _ _ _ _ _ xc φc | .two _ _ _ _ _ _ _ _ xc φc | .twoS _ _ _ _ _ _ _ _ xc φc
    | .no _ xc φc =>
        fun s => SepProp.Satisfies (LoopMem V x R ra t s xc φc)
  meas
    | .entry => fun _ => 2 ^ 66
    | .top .. => fun s => 3 * s.regs.rbp.toBitVec.toNat + 3
    | .twoS .. => fun s => 3 * s.regs.rbp.toBitVec.toNat + 2
    | .no .. => fun _ => 0
    | _ => fun s => 3 * s.regs.rbp.toBitVec.toNat + 1

omit [XHost] in
/-- The count word of a level-list node. -/
theorem ls_len_word {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {l : List Handle}
    (hv : st.viewLs? h = some l) : u64At us (h + 2) = BitVec.ofNat 64 l.length := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  unfold Store.node? at hn
  cases he : st.nodes[h]? with
  | none => simp [he] at hn
  | some ent =>
    simp only [he, Option.map_some, Option.some.injEq] at hn
    have := (har.node h ent he).2
    rw [hn] at this
    exact this.1

omit [XHost] in
/-- A level-list node's first four units (header, count pair) lie inside the arena. -/
theorem span_ls2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {l : List Handle}
    (hv : st.viewLs? h = some l) : h + 4 ≤ img.us.length := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hn'⟩ := node?_eq_some hn
  have h1 := hok.wf2.span h ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  have h6 := two_le_words ent.node
  have h7 : ent.node.units = 2 * ent.node.words := by rw [hn']; rfl
  simp only [Handle] at h1 ⊢
  lia

/-- **The return** from the loop's frame at `r` (the entry's `rsp - 24`). -/
theorem ae_ret [I : IndCtx RState] {nd n : Nat} {x : KArgs V AE} {R : SepProp} {ra : Int64} {t st : MachineData}
    (r : BitVec 64) (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hr : t.regs.rsp.toBitVec = r + 24#64) (hrsp : st.regs.rsp.toBitVec = r + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hlo : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat)
    (hM : (annEqF2 x.fe x.a.F x.a.s x.a.c : AM RState Bool) x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {w1 w2 : BitVec 64}
    (hm : st.dmem ⊨ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ w1) ∗ ((r + 8#64) ↦₆₄ w2) ∗ memRegion r 8 ∗
        ((ConLecheX86.F2.Prove.F7.KCells V x.S x.B x' ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ') ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R)) :
    (annEqC V nd n).Outcome 0 x R ra t ⟨st, ra⟩ := by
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

end ConLecheX86.F2.Prove.F11.Iota.AnnEq
