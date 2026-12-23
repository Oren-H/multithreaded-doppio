import ConLecheX86.F2.Prove.Head.ProjModel
import ConLecheX86.F2.Prove.Head.WmCode
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.Prove.Kept.CtGet
import ConLecheX86.Prove.View.Whole
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig LiveE resOH resH KnotWords cStackSlack fuelTop)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.Pj

/-- **The law of the value kept at a constant's node**: the memo of values is the node's unit 7 (0: none), its answers are live. -/
def KvLaw (W : KView) : Prop :=
  ∀ {fe : EnvV} {img : StoreImg2} {kp : W.Kept} {σ : RState}, W.keptOK fe img kp σ →
    ∀ k, ConLecheX86.Prove.View.IsConstN σ.store k →
      σ.constVal.get? k = ConLecheX86.Prove.Kept.dec32 (ConLecheX86.F2.Prove.Kept.cvalRead img.us k) ∧
      ∀ v, σ.constVal.get? k = some v → LiveE σ.store v

inductive PC (W : KView) where
  | entry
  | lvl (σ : RState) (x : KImg W) (φ : Nat) (cur : Handle)
  | lvh (σ : RState) (x : KImg W) (φ : Nat) (h : Handle)
  | run (σ : RState) (x : KImg W) (φ : Nat)
  | old (σ : RState) (x : KImg W) (φ : Nat)
  | field (σ : RState) (x : KImg W) (φ : Nat) (v : Handle)
  | ret (σ : RState) (x : KImg W) (φ : Nat) (v : Option Handle)

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)

/-- The registers and the frame at every cut but the entry. -/
structure PjFr (m : Nat) (y : KArgs (KView.withEnv W) PjA) (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
  df : s.df = false
  kept : Kept t s
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  h14 : t.regs.r14.toBitVec = y.S
  h15 : t.regs.r15.toBitVec = y.B
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  area : StackArea y.lo t.regs.rsp.toBitVec
  lo : y.lo.toNat + cStackSlack ≤ y.lim.toNat
  lim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  top : y.φ ≤ fuelTop
  m : y.φ ≤ m
  rbx : s.regs.rbx.toBitVec.toNat = y.a.pe
  rbp : s.regs.rbp.toBitVec.toNat = y.a.sn
  r12 : s.regs.r12.toBitVec.toNat = y.a.i
  r13 : s.regs.r13.toBitVec.toNat = y.a.d
  live : LiveE y.σ.store y.a.pe
  sn : (y.σ.store.decodeN y.a.sn).isSome

/-- The model's state and what is left of its run. -/
structure PjSt (n : Nat) (y : KArgs (KView.withEnv W) PjA) (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) (rest : RM (Option Handle)) : Prop where
  eq : wmProjHF2 L (projP K C n y.fe y.e y.a) y.a.pe y.a.sn y.a.i y.σ = rest σ
  rep : KRep (KView.withEnv W) y.fe x σ
  geom : KGeom (KView.withEnv W) y.x x
  ext : y.σ.store.Ext σ.store
  fuel : φ ≤ y.φ
  pads : KPadsKept y.σ.store σ.store y.x.img x.img
  acc : KAcc (KView.withEnv W) y.S y.B x

/-- What `wm_proj` is given at the ghost `y`. -/
abbrev pP (n : Nat) (y : KArgs (KView.withEnv W) PjA) : WmP := projP K C n y.fe y.e y.a

/-- The memory at the cuts behind the entry. -/
def PjMem (y : KArgs (KView.withEnv W) PjA) (R : SepProp) (ra : Int64) (t : MachineData) (x : KImg (KView.withEnv W)) (φ : Nat) : SepProp :=
  Spine.FrameCells ra t ∗ ((KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
    memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R)

/-- **The cut table.** -/
noncomputable def pcuts (np n m : Nat) (y : KArgs (KView.withEnv W) PjA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (PC (KView.withEnv W)) where
  lab
    | .entry => "wm_proj" | .lvl .. => "wm_proj__lv_l" | .lvh .. => "wm_proj__lv_h" | .run .. => "wm_proj__run" | .old .. => "wm_proj__whnf"
    | .field .. => "wm_proj__field" | .ret .. => "wm_proj__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (wmProjC L W K C np n m).args y s ∧ (wmProjC L W K C np n m).acc y s
    | .lvl σ x φ cur => fun s => PjFr W m y t s ∧ s.regs.rdx.toBitVec.toNat = cur ∧ (∃ f a, σ.store.viewE? cur = some (.app f a)) ∧
        ∃ h v, Red.appFnS σ.store cur = some h ∧ σ.store.viewE? h = some v ∧ (∀ f a, v ≠ .app f a) ∧ σ.store.lbr y.a.pe = 0 ∧
          PjSt L W K C n y σ x φ (pjLv L (pP W K C n y) y.a.pe y.a.sn y.a.i h v)
    | .lvh σ x φ h => fun s => PjFr W m y t s ∧ s.regs.rdx.toBitVec.toNat = h ∧ ∃ v, σ.store.viewE? h = some v ∧ σ.store.lbr y.a.pe = 0 ∧
        PjSt L W K C n y σ x φ (pjLv L (pP W K C n y) y.a.pe y.a.sn y.a.i h v)
    | .run σ x φ => fun s => PjFr W m y t s ∧ σ.store.lbr y.a.pe = 0 ∧ PjSt L W K C n y σ x φ (pjGoF2 L (pP W K C n y) y.a.pe y.a.sn y.a.i)
    | .old σ x φ => fun s => PjFr W m y t s ∧ PjSt L W K C n y σ x φ (pjOldF2 (pP W K C n y) y.a.pe y.a.sn y.a.i)
    | .field σ x φ v => fun s => PjFr W m y t s ∧ (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = v ∧ LiveE σ.store v ∧
        PjSt L W K C n y σ x φ (reduceProjCoreHF2 y.fe y.a.sn y.a.i v)
    | .ret σ x φ v => fun s => PjFr W m y t s ∧ resOH v σ s ∧ PjSt L W K C n y σ x φ (pure v)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (KView.withEnv W) y.S y.B y.x ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
          ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
    | .lvl _ x φ _ | .lvh _ x φ _ | .run _ x φ | .old _ x φ | .field _ x φ _ | .ret _ x φ _ => fun _ => SepProp.Satisfies (PjMem W y R ra t x φ)
  meas
    | .entry => fun _ => 2 ^ 33
    | .lvl _ _ _ cur => fun _ => 2 ^ 32 + cur
    | .lvh .. => fun _ => 5
    | .run .. => fun _ => 4
    | .old .. => fun _ => 3
    | .field .. => fun _ => 2
    | .ret .. => fun _ => 1

end ConLecheX86.F2.Prove.Head.Pj
