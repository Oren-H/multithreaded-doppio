import ConLecheX86.F2.Prove.Head.WmIotaC
import ConLecheX86.F2.Prove.Head.WmIotaCode
import ConLecheX86.F2.Prove.Head.WmIotaBase
import ConLecheX86.F2.Prove.F7.IotaRecA
import ConLecheX86.F2.Prove.F7.IotaRecA2Model
import ConLecheX86.F2.Prove.F7.StkView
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

/-- The return cell, the four saved words and the 40-byte frame, relative to the body's stack pointer `b`; `dv` the depth, `X` what stands in word 1, `Y` in word 3. -/
def FrameS (ra : Int64) (t : MachineData) (dv : BitVec 64) (X Y : SepProp) (b : BitVec 64) : SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 32#64) 8 ∗ Y ∗ memRegion (b + 16#64) 8 ∗ X ∗ (b ↦₆₄ dv)

/-- The same frame relative to the entry's stack pointer. -/
theorem frame_rel {ra : Int64} {t : MachineData} {dv : BitVec 64} {X Y : SepProp} (r : BitVec 64) :
    FrameS ra t dv X Y (r - 72#64) =
      ((r ↦₆₄ ra.toBitVec) ∗ ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r - 40#64) 8 ∗ Y ∗
        memRegion (r - 56#64) 8 ∗ X ∗ ((r - 72#64) ↦₆₄ dv)) := by
  have e1 : r - 72#64 + 72#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 72#64 + 64#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 72#64 + 56#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 72#64 + 48#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 72#64 + 40#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 72#64 + 32#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r - 72#64 + 16#64 = r - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameS, e1, e2, e3, e4, e5, e6, e8]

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
  have e1 : b + 72#64 - 8#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 72#64 - 16#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 72#64 - 24#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 72#64 - 32#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 72#64 - 40#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 72#64 - 48#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 72#64 - 56#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 72#64 - 64#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 72#64 - 72#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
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

/-- The major made ready: the state reached, the constructor's application `major`, its head `cj usj`, its record. -/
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

/-- The major made ready, as a view. -/
def G.view (g : G W) : MajorViewH := .ctor g.major g.cj g.usj g.cvj g.cnP g.nF g.ind

/-- The model's run at the call's arguments. -/
noncomputable abbrev Run (n : Nat) (x : A W) : RM WmI :=
  wmIotaHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.r x.a.cv x.a.mI x.a.isK x.a.rules x.a.m

/-- The rule for a major made ready, at the call's arguments. -/
noncomputable abbrev Step (x : A W) (v : MajorViewH) : RM WmI := ruleStep x.fe x.a.c x.a.r x.a.isK x.a.rules v

/-- The way behind the binders: what `r11` says. `have0`: the raw major is a constructor's application, its head `h`. -/
inductive Way where
  | prep
  | slow
  | have0 (h cj usj : Handle) (cvj : CValH) (nP nF : Nat) (ind : Handle)

/-- What `r11` holds. -/
def Way.num : Way → Nat
  | .prep => 0
  | .slow => 1
  | .have0 .. => 2

noncomputable def Way.rest (n : Nat) (x : A W) : Way → RM WmI
  | .prep => tests x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.r x.a.isK x.a.rules x.a.m
  | .slow => slowWay x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.r x.a.isK x.a.rules x.a.m
  | .have0 _ cj usj cvj nP nF ind => Step W x (.ctor x.a.m cj usj cvj nP nF ind)

/-- **A constructor's application by its head's link**: `h` stands at the head of `m`, it is the constant `cj usj`, and `cj` has a link to a constructor's record. -/
structure HC (fe : EnvV) (st : Store) (m h cj usj : Handle) (cvj : CValH) (nP nF : Nat) (ind : Handle) : Prop where
  fn : Red.appFnS st m = some h
  vw : st.viewE? h = some (.const cj usj)
  fd : fe.base.findH st cj = some (.ctorInfo cvj nP nF ind)

omit [XHost] in
theorem HC.headK {fe : EnvV} {σ : RState} {m h cj usj : Handle} {cvj : CValH} {nP nF : Nat} {ind : Handle} (hc : HC fe σ.store m h cj usj cvj nP nF ind) :
    headK fe σ.store m = .ctor cj usj cvj nP nF ind := by
  rw [hk_const hc.fn hc.vw, hc.fd]

/-- What the registers `r9` and `r10` hold for the way: at `have0` the head and the number of the arguments. -/
def Way.regs (x : A W) (s : MachineData) : Way → Prop
  | .have0 h cj usj cvj nP nF ind => HC x.fe x.σ.store x.a.m h cj usj cvj nP nF ind ∧ s.regs.r9.toBitVec.toNat = h ∧
      Red.numArgsS x.σ.store x.a.m 0 = some s.regs.r10.toBitVec.toNat
  | _ => True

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
  hxi : CRecAt x.x.env (.recInfo x.a.cv x.a.mI x.a.rP x.a.isK x.a.rules) x.a.R x.a.base
  heb : x.a.base = x.x.env.eb
  hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ
  hacc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x

/-- The same behind the stack guard: the room below the entry's stack pointer. -/
structure E0 (n : Nat) (x : A W) (t : MachineData) : Prop extends EA W n x t where
  hlo1 : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat

/-- The state before the frame: the call's registers as they came. -/
structure BP (x : A W) (t s : MachineData) : Prop where
  hsp : s.regs.rsp = t.regs.rsp
  hsaved : Kraken.X64.SysV.SavedRegs t s
  hdf : s.df = false
  hkept : Kept t s
  hdi : s.regs.rdi.toBitVec = x.a.R
  hsi : s.regs.rsi.toBitVec = x.a.base
  hdx : s.regs.rdx.toBitVec.toNat = x.a.r
  hcx : s.regs.rcx.toBitVec.toNat = x.a.m
  h8 : s.regs.r8 = t.regs.r8

/-- The state inside the frame. -/
structure FP (x : A W) (t s : MachineData) : Prop where
  hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64
  hdf : s.df = false
  hkept : Kept t s
  h14 : s.regs.r14 = t.regs.r14
  h15 : s.regs.r15 = t.regs.r15
  hbx : s.regs.rbx.toBitVec = x.a.R
  hbp : s.regs.rbp.toBitVec = x.a.base
  h12 : s.regs.r12.toBitVec.toNat = x.a.r

/-- Another state with the same words of the frame's registers. -/
theorem FP.keep {x : A W} {t s s' : MachineData} (hf : FP W x t s) (a : s'.regs.rsp = s.regs.rsp) (b : s'.df = s.df) (c : Kept s s') (d : s'.regs.r14 = s.regs.r14)
    (e : s'.regs.r15 = s.regs.r15) (f : s'.regs.rbx = s.regs.rbx) (g : s'.regs.rbp = s.regs.rbp) (h : s'.regs.r12 = s.regs.r12) : FP W x t s' :=
  ⟨(congrArg _ a).trans hf.hsp, b.trans hf.hdf, ⟨c.1.trans hf.hkept.1, c.2.1.trans hf.hkept.2.1, c.2.2.1.trans hf.hkept.2.2.1, c.2.2.2.trans hf.hkept.2.2.2⟩,
    d.trans hf.h14, e.trans hf.h15, (congrArg _ f).trans hf.hbx, (congrArg _ g).trans hf.hbp, (congrArg (fun r => r.toBitVec.toNat) h).trans hf.h12⟩

/-- The state reached: its image stands for it, the geometry kept, the store grew, the fuel did not rise. -/
structure SP (x : A W) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) : Prop where
  rep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe xc σc
  geo : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x xc
  ext : x.σ.store.Ext σc.store
  fuel : φc ≤ x.φ
  pads : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img

/-- The state of the call is a state reached. -/
theorem SP.start {n : Nat} {x : A W} {t : MachineData} (h : EA W n x t) : SP W x x.σ x.x x.φ :=
  ⟨h.hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩

/-- **The major `g` is made ready**: its state, its record at `r9` / `r8`, itself in `r13`. -/
structure GS (x : A W) (g : G W) (s : MachineData) : Prop where
  st : SP W x g.σ₁ g.x₁ g.φ₁
  live : LiveE g.σ₁.store g.major
  h13 : s.regs.r13.toBitVec.toNat = g.major
  crec : CRecAt g.x₁.env (.ctorInfo g.cvj g.cnP g.nF g.ind) s.regs.r9.toBitVec s.regs.r8.toBitVec
  head : ∃ h, Red.appFnS g.σ₁.store g.major = some h ∧ g.σ₁.store.viewE? h = some (.const g.cj g.usj)
  hind : IsName g.σ₁.store g.ind

structure GP (n : Nat) (x : A W) (g : G W) (s : MachineData) : Prop extends GS W x g s where
  run : Run W K n x x.σ = Step W x g.view g.σ₁

/-- Another state with the same words of the registers that the major stands in. -/
theorem GS.keep {x : A W} {g : G W} {s s' : MachineData} (hg : GS W x g s) (a : s'.regs.r13 = s.regs.r13) (b : s'.regs.r9 = s.regs.r9) (c : s'.regs.r8 = s.regs.r8) :
    GS W x g s' :=
  ⟨hg.st, hg.live, (congrArg (fun r => r.toBitVec.toNat) a).trans hg.h13, by rw [b, c]; exact hg.crec, hg.head, hg.hind⟩

theorem GP.keep {n : Nat} {x : A W} {g : G W} {s s' : MachineData} (hg : GP W K n x g s) (a : s'.regs.r13 = s.regs.r13) (b : s'.regs.r9 = s.regs.r9)
    (c : s'.regs.r8 = s.regs.r8) : GP W K n x g s' := ⟨hg.toGS.keep W a b c, hg.run⟩

/-- **The memory before the frame**, `r` the stack pointer: the return cell and the caller's memory. -/
def EMem (x : A W) (R : SepProp) (ra : Int64) (r : BitVec 64) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 0) 0 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
    KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R)

/-- The memory inside the frame. -/
def FMem (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (X Y : SepProp)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (b : BitVec 64) : SepProp :=
  FrameS ra t t.regs.r8.toBitVec X Y b ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
    memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- The same with nothing said of the frame's words 1 and 3. -/
def FMem0 (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (b : BitVec 64) : SepProp :=
  FMem W x R ra t (memRegion (b + 8#64) 8) (memRegion (b + 24#64) 8) xc φc b

inductive Cut where
  | entry
  | w (i h : Nat)
  | ask0 (h cj usj : Handle) (cvj : CValH) (nP nF : Nat) (ind : Handle)
  | succ (h cj usj : Handle) (cvj : CValH) (nP nF : Nat) (ind : Handle)
  | go (y : Way)
  | peel (y : Way) (j h : Nat)
  | prep
  | sh (σs : RState) (xs : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W))
  | slow
  | have0 (h cj usj : Handle) (cvj : CValH) (nP nF : Nat) (ind : Handle)
  | sw (σ₂ : RState) (x₂ : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ₂ : Nat) (m₁ i h : Nat)
  | ask1 (g : G W) (h : Handle)
  | sm (σ₂ : RState) (x₂ : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ₂ : Nat) (m₁ : Nat)
  | back (v : MajorViewH) (σ₁ : RState) (x₁ : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ₁ : Nat)
  | v (g : G W) (i h : Nat)
  | hav (g : G W)
  | rule (g : G W) (i : Nat)
  | found (g : G W) (i : Nat)
  | nocert (g : G W) (rl : RecRuleH)
  | ok (g : G W) (rl : RecRuleH)
  | nk (b major : Handle) (nf : Nat) (σo : RState) (xo : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φo : Nat)
  | ask (g : G W)
  | none (σo : RState) (xo : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φo : Nat)

/-- The rules' place, for the rule loop: `rsi` at rule `i`. -/
def RuleAt' (x : A W) (i : Nat) (s : MachineData) : Prop :=
  ∃ o, x.a.R = x.a.base + BitVec.ofNat 64 (8 * o) ∧ ∃ ws lim, CRecOK ws lim o (.recInfo x.a.cv x.a.mI x.a.rP x.a.isK x.a.rules) ∧
    ConLecheX86.Prove.F7.IotaRec.RecArea x.x.env x.a.base ws lim ∧ s.regs.rsi.toBitVec = x.a.base + BitVec.ofNat 64 (8 * (rulesOff ws o + 2 * i))

def cuts (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut W) where
  lab
    | .entry => "wm_iota"
    | .w .. => "wm_iota__w"
    | .ask0 .. => "wm_iota__ask0"
    | .succ .. => "wm_iota__succ"
    | .go .. => "wm_iota__go"
    | .peel .. => "wm_iota__peel"
    | .prep => "wm_iota__prep"
    | .sh .. => "wm_iota__short"
    | .slow => "wm_iota__slow"
    | .have0 .. => "wm_iota__have0"
    | .sw .. => "wm_iota__s_w"
    | .ask1 .. => "wm_iota__ask1"
    | .sm .. => "wm_iota__s_m"
    | .back .. => "wm_iota__back"
    | .v .. => "wm_iota__v"
    | .hav .. => "wm_iota__have"
    | .rule .. => "wm_iota__rule"
    | .found .. => "wm_iota__found"
    | .nocert .. => "wm_iota__nocert"
    | .ok .. => "wm_iota__ok"
    | .nk .. => "wm_iota__nk"
    | .ask .. => "wm_iota__ask"
    | .none .. => "wm_iota__none"
  pre
    | .entry => fun s => s = t ∧ s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ EA W n x t
    | .w i h => fun s => EA W n x t ∧ BP W x t s ∧ s.regs.r9.toBitVec.toNat = h ∧ s.regs.r10.toBitVec.toNat = i ∧ LiveE x.σ.store h ∧
        Red.numArgsS x.σ.store x.a.m 0 = Red.numArgsS x.σ.store h i ∧ Red.appFnS x.σ.store x.a.m = Red.appFnS x.σ.store h
    | .ask0 h cj usj cvj nP nF ind => fun s => EA W n x t ∧ BP W x t s ∧ HC x.fe x.σ.store x.a.m h cj usj cvj nP nF ind ∧
        ¬ Succ1 x.fe cj (numA x.σ.store x.a.m) ∧ s.regs.r9.toBitVec.toNat = h ∧ s.regs.rax.toBitVec.toNat = cj ∧
        Red.numArgsS x.σ.store x.a.m 0 = some s.regs.r10.toBitVec.toNat
    | .succ h cj usj cvj nP nF ind => fun s => EA W n x t ∧ BP W x t s ∧ HC x.fe x.σ.store x.a.m h cj usj cvj nP nF ind ∧
        M3c.wkIs x.fe cj .natSuccName = true ∧ s.regs.r9.toBitVec.toNat = h ∧ s.regs.rax.toBitVec.toNat = cj ∧
        Red.numArgsS x.σ.store x.a.m 0 = some s.regs.r10.toBitVec.toNat
    | .go y => fun s => EA W n x t ∧ BP W x t s ∧ s.regs.r11.toBitVec.toNat = y.num ∧ y.regs W x s ∧
        match y with
        | .prep => Run W K n x x.σ = prepWay x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.r x.a.cv x.a.mI x.a.isK x.a.rules x.a.m x.σ
        | y => Run W K n x x.σ = peeled x.a.cv x.a.mI (y.rest W K n x) x.σ
    | .peel y j h => fun s => E0 W n x t ∧ FP W x t s ∧ s.regs.r13.toBitVec.toNat = x.a.m ∧ s.regs.r11.toBitVec.toNat = y.num ∧ y.regs W x s ∧
        Run W K n x x.σ = peeled x.a.cv x.a.mI (y.rest W K n x) x.σ ∧ s.regs.rax.toBitVec.toNat = h ∧
        s.regs.rcx.toBitVec.toNat = j ∧ 1 ≤ j ∧ j ≤ x.a.mI + 1 ∧ LiveE x.σ.store h ∧
        Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type = Red.peelPisS x.σ.store j h
    | .prep => fun s => E0 W n x t ∧ FP W x t s ∧ s.regs.r13.toBitVec.toNat = x.a.m ∧ Run W K n x x.σ = Way.prep.rest W K n x x.σ
    | .sh σs xs => fun s => E0 W n x t ∧ FP W x t s ∧ s.regs.r13.toBitVec.toNat = x.a.m ∧ SP W x σs xs x.φ ∧
        Run W K n x x.σ = shortWay x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.r x.a.isK x.a.rules x.a.m σs
    | .slow => fun s => E0 W n x t ∧ FP W x t s ∧ s.regs.r13.toBitVec.toNat = x.a.m ∧ Run W K n x x.σ = Way.slow.rest W K n x x.σ
    | .have0 h cj usj cvj nP nF ind => fun s => E0 W n x t ∧ FP W x t s ∧ s.regs.r13.toBitVec.toNat = x.a.m ∧
        (Way.have0 h cj usj cvj nP nF ind).regs W x s ∧ Run W K n x x.σ = (Way.have0 h cj usj cvj nP nF ind).rest W K n x x.σ
    | .sw σ₂ x₂ φ₂ m₁ i h => fun s => E0 W n x t ∧ FP W x t s ∧ SP W x σ₂ x₂ φ₂ ∧ LiveE σ₂.store m₁ ∧
        Run W K n x x.σ = shortTail x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.r x.a.isK x.a.rules m₁ σ₂ ∧ s.regs.r10.toBitVec.toNat = m₁ ∧
        s.regs.rdx.toBitVec.toNat = h ∧ s.regs.rax.toBitVec.toNat = i ∧ LiveE σ₂.store h ∧
        Red.numArgsS σ₂.store m₁ 0 = Red.numArgsS σ₂.store h i ∧ Red.appFnS σ₂.store m₁ = Red.appFnS σ₂.store h
    | .ask1 g h => fun s => E0 W n x t ∧ FP W x t s ∧ GS W x g s ∧ HC x.fe g.σ₁.store g.major h g.cj g.usj g.cvj g.cnP g.nF g.ind ∧
        Run W K n x x.σ = shortTail x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.r x.a.isK x.a.rules g.major g.σ₁ ∧ s.regs.rdi.toBitVec.toNat = g.cj ∧
        Red.numArgsS g.σ₁.store g.major 0 = some s.regs.rax.toBitVec.toNat
    | .sm σ₂ x₂ φ₂ m₁ => fun s => E0 W n x t ∧ FP W x t s ∧ SP W x σ₂ x₂ φ₂ ∧ LiveE σ₂.store m₁ ∧
        Run W K n x x.σ = (majorToCtorHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.isK x.a.rules m₁ >>= Step W x) σ₂ ∧ s.regs.r10.toBitVec.toNat = m₁
    | .back v σ₁ x₁ φ₁ => fun s => E0 W n x t ∧ FP W x t s ∧ SP W x σ₁ x₁ φ₁ ∧ Run W K n x x.σ = Step W x v σ₁ ∧ MajorRes (v, x.x.env) σ₁ s
    | .v g i h => fun s => E0 W n x t ∧ FP W x t s ∧ GP W K n x g s ∧ s.regs.rdx.toBitVec.toNat = h ∧ s.regs.rax.toBitVec.toNat = i ∧
        LiveE g.σ₁.store h ∧ Red.numArgsS g.σ₁.store g.major 0 = Red.numArgsS g.σ₁.store h i ∧
        Red.appFnS g.σ₁.store g.major = Red.appFnS g.σ₁.store h
    | .hav g => fun s => E0 W n x t ∧ FP W x t s ∧ GP W K n x g s ∧ s.regs.rdi.toBitVec.toNat = g.cj ∧
        Red.numArgsS g.σ₁.store g.major 0 = some s.regs.rax.toBitVec.toNat
    | .rule g i => fun s => E0 W n x t ∧ FP W x t s ∧ GP W K n x g s ∧ s.regs.rdi.toBitVec.toNat = g.cj ∧
        Red.numArgsS g.σ₁.store g.major 0 = some s.regs.rax.toBitVec.toNat ∧ i ≤ x.a.rules.length ∧
        s.regs.rcx.toBitVec.toNat = x.a.rules.length - i ∧ RuleAt' W x i s ∧ (∀ rl ∈ x.a.rules.take i, rl.ctor ≠ g.cj)
    | .found g i => fun s => E0 W n x t ∧ FP W x t s ∧ GP W K n x g s ∧ s.regs.rdi.toBitVec.toNat = g.cj ∧
        Red.numArgsS g.σ₁.store g.major 0 = some s.regs.rax.toBitVec.toNat ∧ RuleAt' W x i s ∧
        ∃ hi : i < x.a.rules.length, x.a.rules.find? (fun r' => r'.ctor == g.cj) = some x.a.rules[i]
    | .nocert g rl => fun s => E0 W n x t ∧ FP W x t s ∧ GP W K n x g s ∧ s.regs.rdi.toBitVec.toNat = g.cj ∧
        x.a.rules.find? (fun r' => r'.ctor == g.cj) = some rl ∧
        (∃ L, Red.appArgsAccS g.σ₁.store g.major [] = some L ∧ L.length = g.cnP + rl.nfields) ∧ g.cnP + rl.nfields < 2 ^ 64 ∧
        x.a.isK = false ∧ s.regs.rdx.toBitVec.toNat = recFireLevelCountH rl g.cvj.lps ∧ s.regs.rdx.toBitVec.toNat < 2 ^ 32
    | .ok g rl => fun s => E0 W n x t ∧ FP W x t s ∧ (∃ s₀, GP W K n x g s₀) ∧ s.regs.r13.toBitVec.toNat = g.major ∧ s.regs.rdi.toBitVec.toNat = g.cj ∧
        x.a.rules.find? (fun r' => r'.ctor == g.cj) = some rl ∧
        (∃ L, Red.appArgsAccS g.σ₁.store g.major [] = some L ∧ L.length = g.cnP + rl.nfields) ∧ g.cnP + rl.nfields < 2 ^ 64 ∧
        noCertNear x.fe x.a.isK g.ind (recFireLevelCountH rl g.cvj.lps) g.σ₁ = .ok (true, g.σ₁)
    | .nk b major nf σo xo φo => fun s => E0 W n x t ∧ FP W x t s ∧ SP W x σo xo φo ∧ Run W K n x x.σ = .ok (.fire b major nf, σo) ∧
        s.regs.rax.toBitVec.toNat = b ∧ LiveE σo.store b ∧ s.regs.r13.toBitVec.toNat = major ∧ LiveE σo.store major ∧ nf < 2 ^ 64 ∧
        ∃ L, Red.appArgsAccS σo.store major [] = some L ∧ nf ≤ L.length
    | .ask g => fun s => E0 W n x t ∧ FP W x t s ∧ SP W x g.σ₁ g.x₁ g.φ₁ ∧ Run W K n x x.σ = .ok (.ask, g.σ₁)
    | .none σo xo φo => fun s => E0 W n x t ∧ FP W x t s ∧ SP W x σo xo φo ∧ Run W K n x x.σ = .ok (.no, σo)
  mem
    | .entry | .w .. | .ask0 .. | .succ .. | .go .. => fun s => SepProp.Satisfies (EMem W x R ra s.regs.rsp.toBitVec)
    | .peel .. | .prep | .slow | .have0 .. => fun s => SepProp.Satisfies (FMem0 W x R ra t x.x x.φ s.regs.rsp.toBitVec)
    | .sh _ xs => fun s => SepProp.Satisfies (FMem0 W x R ra t xs x.φ s.regs.rsp.toBitVec)
    | .sw _ x₂ φ₂ .. | .sm _ x₂ φ₂ _ | .back _ _ x₂ φ₂ => fun s => SepProp.Satisfies (FMem0 W x R ra t x₂ φ₂ s.regs.rsp.toBitVec)
    | .ask1 g _ | .v g .. | .hav g | .rule g .. | .found g .. | .ask g => fun s => SepProp.Satisfies (FMem0 W x R ra t g.x₁ g.φ₁ s.regs.rsp.toBitVec)
    | .nocert g rl | .ok g rl => fun s =>
        SepProp.Satisfies (FMem W x R ra t ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 rl.nfields)
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 (g.cnP + rl.nfields)) g.x₁ g.φ₁ s.regs.rsp.toBitVec)
    | .nk _ _ nf _ xo φo => fun s =>
        SepProp.Satisfies (FMem W x R ra t ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 nf) (memRegion (s.regs.rsp.toBitVec + 24#64) 8) xo φo s.regs.rsp.toBitVec)
    | .none _ xo φo => fun s => SepProp.Satisfies (FMem0 W x R ra t xo φo s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 72
    | .w _ h => fun _ => 2 ^ 71 + h
    | .ask0 .. => fun _ => 2 ^ 70 + 1
    | .succ .. => fun _ => 2 ^ 70 + 2
    | .go _ => fun _ => 2 ^ 70
    | .peel _ j _ => fun _ => 2 ^ 69 + j
    | .prep => fun _ => 2 ^ 68 + 1
    | .sh .. => fun _ => 2 ^ 68
    | .sw _ _ _ _ _ h => fun _ => 2 ^ 67 + 3 + h
    | .slow | .sm .. | .have0 .. | .ask1 .. => fun _ => 2 ^ 67 + 2
    | .back .. => fun _ => 2 ^ 67 + 1
    | .v _ _ h => fun _ => 2 ^ 66 + h
    | .hav _ => fun _ => 2 ^ 66
    | .rule _ i => fun _ => 2 ^ 65 + (x.a.rules.length - i)
    | .found .. => fun _ => 3
    | .nocert .. => fun _ => 2
    | .ok .. => fun _ => 1
    | .nk .. | .ask .. | .none .. => fun _ => 0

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
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v σ' x' φ' (by rw [hrsp, hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept
    ⟨hrun, hres, hsp.rep, hsp.geo, hsp.ext, hsp.fuel, hsp.pads⟩ ?_
  rw [hb]
  exact ret_mem (by rw [← hb]; have := h0.hlo1; unfold cStackSlack at this; lia) (SepProp.Satisfies.mono hP hm)

/-- **A return without a frame**: a kept rule's answer from the entry's memory. -/
theorem ret_out0 {n : Nat} {x : A W} {R : SepProp} {ra : Int64} {t s st : MachineData} (v : WmI) (h0 : EA W n x t) (hp : BP W x t s)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : Run W K n x x.σ = .ok (v, x.σ)) (hres : WIA.res v x.σ st.noMem) (hm : st.dmem ⊨ EMem W x R ra s.regs.rsp.toBitVec) :
    (wmIotaC W K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  unfold wmIotaC
  rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
  have hs := SP.start W h0
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v x.σ x.x x.φ (by rw [hrsp, hp.hsp]) hdf hsaved hkept
    ⟨hrun, hres, hs.rep, hs.geo, hs.ext, hs.fuel, hs.pads⟩ ?_
  unfold EMem at hm
  rw [hp.hsp, memRegion_zero, emp_sepConj] at hm
  exact SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm

set_option maxHeartbeats 4000000 in
/-- `wm_iota__none`: 0, 0. -/
theorem r_none {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData)
    (σo : RState) (xo : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φo : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.none σo xo φo) := by
  xenter hk
  obtain ⟨h0, hf, hs, hrun⟩ := hpre
  have hb := t_of_s hf.hsp
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; lia)
  rw [hb] at hsr hsw
  simp only [FMem0, FMem, FrameS]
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
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; lia)
  rw [hb] at hsr hsw
  simp only [FMem0, FMem, FrameS]
  xrun hk
  xend
  refine ret_out W K .ask g.σ₁ g.x₁ g.φ₁ h0 hb ?_ hf.hdf ⟨rfl, rfl, rfl, rfl, hf.h14, hf.h15⟩ hf.hkept hrun ⟨rfl, rfl⟩ hs hm ?_
  · rfl
  · xent

end Cuts

end ConLecheX86.F2.Prove.F7.WmIota
