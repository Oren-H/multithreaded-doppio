import ConLecheX86.F2.Prove.Head.WmIotaC
import ConLecheX86.F2.Prove.Head.WmIotaCode
import ConLecheX86.F2.Prove.Head.WmIotaBase
import ConLecheX86.F2.Prove.F7.IotaRecA
import ConLecheX86.F2.Prove.F7.IotaRecA2Model
import ConLecheX86.F2.Prove.F7.M2c.CtorView
import ConLecheX86.F2.Prove.F7.M2c.ModelA
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.IotaRec (rulesOff)

/-! ## The frame -/

/-- The return cell, the four saved words and the 40-byte frame, relative to the body's stack pointer `b`; `dv` the depth, `X` what stands in word 1. -/
def FrameS (ra : Int64) (t : MachineData) (dv : BitVec 64) (X : SepProp) (b : BitVec 64) : SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 16#64) 8 ∗ X ∗ (b ↦₆₄ dv)

/-- The same frame relative to the entry's stack pointer. -/
theorem frame_rel {ra : Int64} {t : MachineData} {dv : BitVec 64} {X : SepProp} (r : BitVec 64) :
    FrameS ra t dv X (r - 72#64) =
      ((r ↦₆₄ ra.toBitVec) ∗ ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗
        memRegion (r - 56#64) 8 ∗ X ∗ ((r - 72#64) ↦₆₄ dv)) := by
  have e1 : r - 72#64 + 72#64 = r := by bv_omega
  have e2 : r - 72#64 + 64#64 = r - 8#64 := by bv_omega
  have e3 : r - 72#64 + 56#64 = r - 16#64 := by bv_omega
  have e4 : r - 72#64 + 48#64 = r - 24#64 := by bv_omega
  have e5 : r - 72#64 + 40#64 = r - 32#64 := by bv_omega
  have e6 : r - 72#64 + 32#64 = r - 40#64 := by bv_omega
  have e7 : r - 72#64 + 24#64 = r - 48#64 := by bv_omega
  have e8 : r - 72#64 + 16#64 = r - 56#64 := by bv_omega
  simp only [FrameS, e1, e2, e3, e4, e5, e6, e7, e8]

/-- A register's low half, zero-extended. -/
theorem sw32 {v : BitVec 64} {n : Nat} (h : v.toNat = n) (hn : n < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt hn]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (by decide))

/-- A loaded 32-bit word is below `2 ^ 32`. -/
theorem zx_lt (v : BitVec 32) : (BitVec.setWidth 64 v).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) v.isLt

/-- A 32-bit number loaded into a register. -/
theorem zx32 {n : Nat} (hn : n < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (by decide))

/-- **The memory at the return**: the saved words and the frame given back to the stack area. -/
theorem ret_mem {m : DataMem} {b lo ra v1 v2 v3 v4 w0 : BitVec 64} {A B C R : SepProp}
    (h72 : lo.toNat + 72 ≤ (b + 72#64).toNat)
    (hm : m ⊨ ((b + 72#64) ↦₆₄ ra) ∗ ((b + 64#64) ↦₆₄ v1) ∗ ((b + 56#64) ↦₆₄ v2) ∗ ((b + 48#64) ↦₆₄ v3) ∗
      ((b + 40#64) ↦₆₄ v4) ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 8#64) 8 ∗ (b ↦₆₄ w0) ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 72#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 72#64).toNat - lo.toNat)) ∗ R) := by
  rw [frame9 h72]
  have e1 : b + 72#64 - 8#64 = b + 64#64 := by bv_omega
  have e2 : b + 72#64 - 16#64 = b + 56#64 := by bv_omega
  have e3 : b + 72#64 - 24#64 = b + 48#64 := by bv_omega
  have e4 : b + 72#64 - 32#64 = b + 40#64 := by bv_omega
  have e5 : b + 72#64 - 40#64 = b + 32#64 := by bv_omega
  have e6 : b + 72#64 - 48#64 = b + 24#64 := by bv_omega
  have e7 : b + 72#64 - 56#64 = b + 16#64 := by bv_omega
  have e8 : b + 72#64 - 64#64 = b + 8#64 := by bv_omega
  have e9 : b + 72#64 - 72#64 = b := by bv_omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))))))))))) ?_
  xent

/-! ## The cuts -/

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- What `prepare_major` answered: the state reached, the constructor's application `major`, its head `cj usj`, its record. -/
structure G where
  σ₁ : RState
  x₁ : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)
  φ₁ : Nat
  major : Handle
  cj : Handle
  usj : Handle
  cvj : CValH
  cnP : Nat
  nF : Nat
  ind : Handle

abbrev A := KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) WIA

/-- The model's run at the call's arguments. -/
noncomputable abbrev Run (n : Nat) (x : A W) : RM WmI :=
  wmIotaHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.us x.a.cv x.a.mI x.a.isK x.a.rules x.a.m

/-- The major made ready at the call's arguments. -/
noncomputable abbrev Prep (n : Nat) (x : A W) : RM MajorViewH :=
  prepareMajorHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.isK x.a.rules x.a.m

/-- The facts of the call, about the entry state `t` alone, as the caller gives them. -/
structure EA (n : Nat) (x : A W) (t : MachineData) : Prop where
  h14 : t.regs.r14.toBitVec = x.S
  h15 : t.regs.r15.toBitVec = x.B
  hal : t.regs.rsp.toBitVec.toNat % 16 = 8
  harea : StackArea x.lo t.regs.rsp.toBitVec
  hlo : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  hφn : x.φ ≤ n
  hφt : x.φ ≤ fuelTop
  hregs : WIA.regs x.σ x.a t
  hxi : WIA.xi W x.a x.x
  hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ
  hacc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x

/-- The same behind the stack guard: the room below the entry's stack pointer. -/
structure E0 (n : Nat) (x : A W) (t : MachineData) : Prop extends EA W n x t where
  hlo1 : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat

/-- The state inside the frame. -/
structure FP (x : A W) (t s : MachineData) : Prop where
  hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64
  hdf : s.df = false
  hkept : Kept t s
  h14 : s.regs.r14 = t.regs.r14
  h15 : s.regs.r15 = t.regs.r15
  hbx : s.regs.rbx.toBitVec = x.a.R
  hbp : s.regs.rbp.toBitVec = x.a.base
  h12 : s.regs.r12.toBitVec.toNat = x.a.us

/-- The state reached: its image stands for it, the geometry kept, the store grew, the fuel did not rise. -/
structure SP (x : A W) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) : Prop where
  rep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe xc σc
  geo : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x xc
  ext : x.σ.store.Ext σc.store
  fuel : φc ≤ x.φ
  pads : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img

/-- `prepare_major` answered `g`; its record at `r9` / `r8`. -/
structure GP (n : Nat) (x : A W) (g : G W) (s : MachineData) : Prop where
  peel : (Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type).isSome = true
  run : Prep W K n x x.σ = .ok (.ctor g.major g.cj g.usj g.cvj g.cnP g.nF g.ind, g.σ₁)
  st : SP W x g.σ₁ g.x₁ g.φ₁
  live : LiveE g.σ₁.store g.major
  h13 : s.regs.r13.toBitVec.toNat = g.major
  crec : CRecAt g.x₁.env (.ctorInfo g.cvj g.cnP g.nF g.ind) s.regs.r9.toBitVec s.regs.r8.toBitVec
  head : ∃ h, Red.appFnS g.σ₁.store g.major = some h ∧ g.σ₁.store.viewE? h = some (.const g.cj g.usj)
  hind : IsName g.σ₁.store g.ind

/-- The memory inside the frame. -/
def FMem (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (X : SepProp)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (b : BitVec 64) : SepProp :=
  FrameS ra t t.regs.r8.toBitVec X b ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
    memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

inductive Cut where
  | entry
  | peel (j h : Nat)
  | w (i h : Nat)
  | prep
  | v (g : G W) (i h : Nat)
  | hav (g : G W)
  | rule (g : G W) (i : Nat)
  | found (g : G W) (i : Nat)
  | nocert (g : G W) (rl : RecRuleH)
  | ok (g : G W) (rl : RecRuleH)
  | ask (g : G W)
  | none (σo : RState) (xo : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φo : Nat)

def cuts (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut W) where
  lab
    | .entry => "wm_iota"
    | .peel .. => "wm_iota__peel"
    | .w .. => "wm_iota__w"
    | .prep => "wm_iota__prep"
    | .v .. => "wm_iota__v"
    | .hav .. => "wm_iota__have"
    | .rule .. => "wm_iota__rule"
    | .found .. => "wm_iota__found"
    | .nocert .. => "wm_iota__nocert"
    | .ok .. => "wm_iota__ok"
    | .ask .. => "wm_iota__ask"
    | .none .. => "wm_iota__none"
  pre
    | .entry => fun s => s = t ∧ s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ EA W n x t
    | .peel j h => fun s => E0 W n x t ∧ FP W x t s ∧ s.regs.r13.toBitVec.toNat = x.a.m ∧ s.regs.rax.toBitVec.toNat = h ∧
        s.regs.rcx.toBitVec.toNat = j ∧ 1 ≤ j ∧ j ≤ x.a.mI + 1 ∧ LiveE x.σ.store h ∧
        Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type = Red.peelPisS x.σ.store j h
    | .w i h => fun s => E0 W n x t ∧ FP W x t s ∧ s.regs.r13.toBitVec.toNat = x.a.m ∧ s.regs.rdx.toBitVec.toNat = h ∧
        s.regs.rax.toBitVec.toNat = i ∧ LiveE x.σ.store h ∧ (Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type).isSome = true ∧
        Red.numArgsS x.σ.store x.a.m 0 = Red.numArgsS x.σ.store h i ∧ Red.appFnS x.σ.store x.a.m = Red.appFnS x.σ.store h
    | .prep => fun s => E0 W n x t ∧ FP W x t s ∧ s.regs.r13.toBitVec.toNat = x.a.m ∧
        (Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type).isSome = true
    | .v g i h => fun s => E0 W n x t ∧ FP W x t s ∧ GP W K n x g s ∧ s.regs.rdx.toBitVec.toNat = h ∧ s.regs.rax.toBitVec.toNat = i ∧
        LiveE g.σ₁.store h ∧ Red.numArgsS g.σ₁.store g.major 0 = Red.numArgsS g.σ₁.store h i ∧
        Red.appFnS g.σ₁.store g.major = Red.appFnS g.σ₁.store h
    | .hav g => fun s => E0 W n x t ∧ FP W x t s ∧ GP W K n x g s ∧ s.regs.rdi.toBitVec.toNat = g.cj ∧
        Red.numArgsS g.σ₁.store g.major 0 = some s.regs.rax.toBitVec.toNat
    | .rule g i => fun s => E0 W n x t ∧ FP W x t s ∧ GP W K n x g s ∧ s.regs.rdi.toBitVec.toNat = g.cj ∧
        Red.numArgsS g.σ₁.store g.major 0 = some s.regs.rax.toBitVec.toNat ∧ i ≤ x.a.rules.length ∧
        s.regs.rcx.toBitVec.toNat = x.a.rules.length - i ∧
        (∃ o, x.a.R = x.a.base + BitVec.ofNat 64 (8 * o) ∧ ∃ ws lim, CRecOK ws lim o (.recInfo x.a.cv x.a.mI x.a.rP x.a.isK x.a.rules) ∧
          ConLecheX86.Prove.F7.IotaRec.RecArea x.x.env x.a.base ws lim ∧
          s.regs.rsi.toBitVec = x.a.base + BitVec.ofNat 64 (8 * (rulesOff ws o + 2 * i))) ∧
        (∀ rl ∈ x.a.rules.take i, rl.ctor ≠ g.cj)
    | .found g i => fun s => E0 W n x t ∧ FP W x t s ∧ GP W K n x g s ∧ s.regs.rdi.toBitVec.toNat = g.cj ∧
        Red.numArgsS g.σ₁.store g.major 0 = some s.regs.rax.toBitVec.toNat ∧
        (∃ o, x.a.R = x.a.base + BitVec.ofNat 64 (8 * o) ∧ ∃ ws lim, CRecOK ws lim o (.recInfo x.a.cv x.a.mI x.a.rP x.a.isK x.a.rules) ∧
          ConLecheX86.Prove.F7.IotaRec.RecArea x.x.env x.a.base ws lim ∧
          s.regs.rsi.toBitVec = x.a.base + BitVec.ofNat 64 (8 * (rulesOff ws o + 2 * i))) ∧
        ∃ hi : i < x.a.rules.length, x.a.rules.find? (fun r' => r'.ctor == g.cj) = some x.a.rules[i]
    | .nocert g rl => fun s => E0 W n x t ∧ FP W x t s ∧ GP W K n x g s ∧ s.regs.rdi.toBitVec.toNat = g.cj ∧
        x.a.rules.find? (fun r' => r'.ctor == g.cj) = some rl ∧
        (∃ L, Red.appArgsAccS g.σ₁.store g.major [] = some L ∧ L.length = g.cnP + rl.nfields) ∧
        x.a.isK = false ∧ s.regs.rdx.toBitVec.toNat = recFireLevelCountH rl g.cvj.lps ∧ s.regs.rdx.toBitVec.toNat < 2 ^ 32
    | .ok g rl => fun s => E0 W n x t ∧ FP W x t s ∧ (∃ s₀, GP W K n x g s₀) ∧ s.regs.r13.toBitVec.toNat = g.major ∧ s.regs.rdi.toBitVec.toNat = g.cj ∧
        x.a.rules.find? (fun r' => r'.ctor == g.cj) = some rl ∧
        (∃ L, Red.appArgsAccS g.σ₁.store g.major [] = some L ∧ L.length = g.cnP + rl.nfields) ∧
        noCertNear x.fe x.a.isK g.ind (recFireLevelCountH rl g.cvj.lps) g.σ₁ = .ok (true, g.σ₁)
    | .ask g => fun s => E0 W n x t ∧ FP W x t s ∧ SP W x g.σ₁ g.x₁ g.φ₁ ∧ Run W K n x x.σ = .ok (.ask, g.σ₁)
    | .none σo xo φo => fun s => E0 W n x t ∧ FP W x t s ∧ SP W x σo xo φo ∧ Run W K n x x.σ = .ok (.no, σo)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .peel .. | .w .. | .prep => fun s => SepProp.Satisfies (FMem W x R ra t (memRegion (s.regs.rsp.toBitVec + 8#64) 8) x.x x.φ s.regs.rsp.toBitVec)
    | .v g .. | .hav g | .rule g .. | .found g .. => fun s =>
        SepProp.Satisfies (FMem W x R ra t (memRegion (s.regs.rsp.toBitVec + 8#64) 8) g.x₁ g.φ₁ s.regs.rsp.toBitVec)
    | .nocert g rl | .ok g rl => fun s =>
        SepProp.Satisfies (FMem W x R ra t ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 rl.nfields) g.x₁ g.φ₁ s.regs.rsp.toBitVec)
    | .ask g => fun s =>
        SepProp.Satisfies (FMem W x R ra t (memRegion (s.regs.rsp.toBitVec + 8#64) 8) g.x₁ g.φ₁ s.regs.rsp.toBitVec)
    | .none _ xo φo => fun s =>
        SepProp.Satisfies (FMem W x R ra t (memRegion (s.regs.rsp.toBitVec + 8#64) 8) xo φo s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 70
    | .peel j _ => fun _ => 2 ^ 69 + j
    | .w _ h => fun _ => 2 ^ 68 + h
    | .prep => fun _ => 2 ^ 67
    | .v _ _ h => fun _ => 2 ^ 66 + h
    | .hav _ => fun _ => 2 ^ 66
    | .rule _ i => fun _ => 2 ^ 65 + (x.a.rules.length - i)
    | .found .. => fun _ => 3
    | .nocert .. => fun _ => 2
    | .ok .. => fun _ => 1
    | .ask .. => fun _ => 0
    | .none .. => fun _ => 0

/-- **A return through the frame** (`b` the body's stack pointer). -/
theorem ret_out {n : Nat} {x : A W} {R : SepProp} {ra : Int64} {t st : MachineData}
    {b : BitVec 64} (v : WmI) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (h0 : E0 W n x t) (hb : t.regs.rsp.toBitVec = b + 72#64)
    (hrsp : st.regs.rsp.toBitVec = b + 80#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : Run W K n x x.σ = .ok (v, σ')) (hres : WIA.res v σ' st.noMem) (hsp : SP W x σ' x' φ')
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 8#64) 8 ∗ (b ↦₆₄ t.regs.r8.toBitVec) ∗ memRegion x.lo (b.toNat - x.lo.toNat) ∗
      KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ R) :
    (wmIotaC W K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  unfold wmIotaC
  rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v σ' x' φ' (by rw [hrsp, hb]; bv_omega) hdf hsaved hkept
    ⟨hrun, hres, hsp.rep, hsp.geo, hsp.ext, hsp.fuel, hsp.pads⟩ ?_
  rw [hb]
  exact ret_mem (by rw [← hb]; have := h0.hlo1; unfold cStackSlack at this; omega) (SepProp.Satisfies.mono hP hm)

set_option maxHeartbeats 4000000 in
/-- `wm_iota__none`: 0, 0. -/
theorem r_none {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData)
    (σo : RState) (xo : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φo : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.none σo xo φo) := by
  xenter hk
  obtain ⟨h0, hf, hs, hrun⟩ := hpre
  have hb := t_of_s hf.hsp
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; omega)
  rw [hb] at hsr hsw
  simp only [FMem, FrameS]
  xrun hk
  xend
  refine ret_out W K .no σo xo φo h0 hb ?_ hf.hdf ⟨rfl, rfl, rfl, rfl, hf.h14, hf.h15⟩ hf.hkept hrun ⟨rfl, rfl⟩ hs hm ?_
  · rfl
  · xent

set_option maxHeartbeats 4000000 in
/-- `wm_iota__ask`: 0, 1. -/
theorem r_ask {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.ask g) := by
  xenter hk
  obtain ⟨h0, hf, hs, hrun⟩ := hpre
  have hb := t_of_s hf.hsp
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; omega)
  rw [hb] at hsr hsw
  simp only [FMem, FrameS]
  xrun hk
  xend
  refine ret_out W K .ask g.σ₁ g.x₁ g.φ₁ h0 hb ?_ hf.hdf ⟨rfl, rfl, rfl, rfl, hf.h14, hf.h15⟩ hf.hkept hrun ⟨rfl, rfl⟩ hs hm ?_
  · rfl
  · xent

end Cuts

end ConLecheX86.F2.Prove.F7.WmIota
