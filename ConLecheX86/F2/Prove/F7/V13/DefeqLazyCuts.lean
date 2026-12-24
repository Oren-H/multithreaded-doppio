import ConLecheX86.Hand.Prove.F7.DefeqLazyMid
import ConLecheX86.F2.Prove.F7.V13.Code
import ConLecheX86.F2.Prove.F7.PairIndRuns
import ConLecheX86.F2.Prove.F7.V13.ArmNe

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.V13.DefeqLazy
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (st1 stT st2 st2b st3 tailL tailU tailP tailF LzM kc_split frame5 frame5B)

/-- A handle that is an application node of the store. -/
def IsApp (σ : RState) (h : Handle) : Prop := ∃ f a, σ.store.viewE? h = some (.app f a)

theorem IsApp.ext {σ σ' : RState} {h : Handle} (hx : σ.store.Ext σ'.store) (hh : IsApp σ h) : IsApp σ' h := by
  obtain ⟨f, a, hv⟩ := hh
  exact ⟨f, a, hx.viewE? hv⟩

theorem IsApp.live {σ : RState} {h : Handle} (hh : IsApp σ h) : LiveE σ.store h := by
  obtain ⟨f, a, hv⟩ := hh
  exact Option.isSome_iff_exists.mpr ⟨_, hv⟩

/-- A 32-bit cell's value as the 64-bit register that `movl` loads it into. -/
theorem zx_cell {w : BitVec 32} {h : Nat} (hw : w.toNat = h) : (BitVec.setWidth 64 w).toNat = h := by
  rw [BitVec.toNat_setWidth, hw]
  have := w.isLt
  lia

/-- The low half of a register that holds a number below `2^32`, as a cell's value. -/
theorem cell_of {r : BitVec 64} {h : Nat} (hr : r.toNat = h) (h32 : h < 2 ^ 32) : (BitVec.setWidth 32 r).toNat = h := by
  rw [BitVec.toNat_setWidth, hr]; lia

/-- A register's low half different from a cell's value: different numbers. -/
theorem ne_of_cell {u : BitVec 64} {w : BitVec 32} {a b : Nat} (hu : u.toNat = a) (hw : w.toNat = b) (ha : a < 2 ^ 32)
    (h : (BitVec.setWidth 32 u == w) = false) : a ≠ b := by
  intro hab
  have h' : BitVec.setWidth 32 u = w :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hu, hw, ← hab]; lia)
  rw [h', beq_self_eq_true] at h
  exact absurd h (by decide)

/-- A register's low half equal to a cell's value: the same number. -/
theorem eq_of_cell {u : BitVec 64} {w : BitVec 32} {a b : Nat} (hu : u.toNat = a) (hw : w.toNat = b) (ha : a < 2 ^ 32)
    (h : BitVec.setWidth 32 u = w) : a = b := by
  rw [← hw, ← h, BitVec.toNat_setWidth, hu]; lia

/-- `lazy_delta`'s answer with the pair in two registers: a verdict in `eax`; on `.unknown a b` 2 in `eax`, `a` in `edi`,
`b` in `edx`, their spine heads in `r8` and `r9`. -/
def resLazyH2 (v : LazyResH) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | .verdict b => s.regs.rax.toBitVec.toNat = b.toNat
  | .unknown a b => s.regs.rax.toBitVec.toNat = 2 ∧ s.regs.rdi.toBitVec.toNat = a ∧ s.regs.rdx.toBitVec.toNat = b ∧
      a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ LiveE σ'.store a ∧ LiveE σ'.store b ∧
      ConLecheX86.F2.Prove.F7.Arm.HeadR σ' a s.regs.r8.toBitVec ∧ ConLecheX86.F2.Prove.F7.Arm.HeadR σ' b s.regs.r9.toBitVec

/-- `lazy_delta`'s answer that is not 2: a verdict, `rax` its value. -/
theorem lazy_verdict2 {v : LazyResH} {σ : RState} {s : MachineData} (h : resLazyH2 v σ s)
    (hb : (BitVec.setWidth 32 s.regs.rax.toBitVec == 2#32) = false) :
    ∃ b, v = .verdict b ∧ s.regs.rax.toBitVec.toNat = b.toNat := by
  cases v with
  | verdict b => exact ⟨b, rfl, h⟩
  | unknown a b =>
    exfalso
    have h2 : BitVec.setWidth 32 s.regs.rax.toBitVec = 2#32 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, h.1]; rfl)
    rw [h2] at hb; exact absurd hb (by decide)

/-- `lazy_delta`'s answer 2: `.unknown a b`. -/
theorem lazy_unknown2 {v : LazyResH} {σ : RState} {s : MachineData} (h : resLazyH2 v σ s)
    (hb : BitVec.setWidth 32 s.regs.rax.toBitVec = 2#32) :
    ∃ a b, v = .unknown a b ∧ s.regs.rdi.toBitVec.toNat = a ∧ s.regs.rdx.toBitVec.toNat = b ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧
      LiveE σ.store a ∧ LiveE σ.store b ∧ ConLecheX86.F2.Prove.F7.Arm.HeadR σ a s.regs.r8.toBitVec ∧
      ConLecheX86.F2.Prove.F7.Arm.HeadR σ b s.regs.r9.toBitVec := by
  cases v with
  | verdict c =>
    exfalso
    have := congrArg BitVec.toNat hb
    have h' : s.regs.rax.toBitVec.toNat = c.toNat := h
    rw [BitVec.toNat_setWidth, h'] at this
    cases c <;> simp at this
  | unknown a b => exact ⟨a, b, rfl, h.2⟩

def LinkHead (σ : RState) (img : StoreImg2) (a : Handle) (r : BitVec 64) (n : Handle) : Prop :=
  ∃ h us, Red.appFnS σ.store a = some h ∧ r.toNat = h ∧ σ.store.viewE? h = some (.const n us) ∧ ConLecheX86.F2.Prove.Env.nw img.us n ≠ 0

def RecBase {V : KView} (e : V.Env) (r : BitVec 64) : Prop := ∀ h : V.Env = ConLecheX86.Prove.Env.EnvImg, r = (cast h e).eb

/-! ## The cut table -/

/-- The cuts of `defeq_lazy`: the entry and the inner labels, each with the model state `σ`, the image `xi`, the fuel
`φ`, the frame's cell of the second side `bw` and of the depth `dw` as its ghost; from `pz2` on also the first side's
cheap `whnf_core` answer, from `q2` on the pair of handles at the cut. `restart` has the first side's full answer in the
frame's answer cell `sw`. The cuts `sq1n`, `sha`, `spi0`, `spz1c`, `spz2` are those of the path on which both sides are known to
be applications: `sha` is a round of the walk to the first side's head, at the application `c`; from there to `spi0` the head stands in the frame (`hw`). -/
inductive Cut (V : KView) where
  | entry
  | q1n (σ : RState) (xi : KImg V) (φ : Nat) (bw : BitVec 32) (dw : BitVec 64)
  | sq1n (σ : RState) (xi : KImg V) (φ : Nat) (bw : BitVec 32) (dw : BitVec 64)
  | sha (σ : RState) (xi : KImg V) (φ : Nat) (c : Handle) (bw : BitVec 32) (dw : BitVec 64)
  | pi0 (σ : RState) (xi : KImg V) (φ : Nat) (bw : BitVec 32) (dw : BitVec 64)
  | spi0 (σ : RState) (xi : KImg V) (φ : Nat) (hw bw : BitVec 32) (dw : BitVec 64)
  | pz1c (σ : RState) (xi : KImg V) (φ : Nat) (bw : BitVec 32) (dw : BitVec 64)
  | spz1c (σ : RState) (xi : KImg V) (φ : Nat) (bw : BitVec 32) (dw : BitVec 64)
  | pz2 (σ : RState) (xi : KImg V) (φ : Nat) (a : Handle) (bw : BitVec 32) (dw : BitVec 64)
  | spz2 (σ : RState) (xi : KImg V) (φ : Nat) (a : Handle) (bw : BitVec 32) (dw : BitVec 64)
  | pz2i (σ : RState) (xi : KImg V) (φ : Nat) (bw : BitVec 32) (dw : BitVec 64)
  | two (σ : RState) (xi : KImg V) (φ : Nat) (na nb : Handle) (bw : BitVec 32) (dw : BitVec 64)
  | pz2c (σ : RState) (xi : KImg V) (φ : Nat) (a : Handle) (bw : BitVec 32) (dw : BitVec 64)
  | q2 (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) (bw : BitVec 32) (dw : BitVec 64)
  | q2n (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) (bw : BitVec 32) (dw : BitVec 64)
  | q2h (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) (bw : BitVec 32) (dw : BitVec 64)
  | q2c (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) (bw : BitVec 32) (dw : BitVec 64)
  | np (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) (bw : BitVec 32) (dw : BitVec 64)
  | full (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) (bw : BitVec 32) (dw : BitVec 64)
  | restart (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) (sw bw : BitVec 32) (dw : BitVec 64)
  | stuck (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) (bw : BitVec 32) (dw : BitVec 64)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (PI : KnotH → EnvV → Nat → H → H → RM Bool)
  (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)

/-- `defeq_lazy`'s contract. -/
abbrev lazyNeC (n : Nat) : Contract (KArgs V HHD) :=
  armNeC V K (fun e k fe => M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe)) n

/-- The frame inside `defeq_lazy`, at its `rsp` `b` (the entry's minus 40): the return cell, the caller's `rbx`, 8 bytes not
used, the answer cell, the depth, the second side. -/
def FrameB (ra : Int64) (t : MachineData) (b : BitVec 64) (bw : BitVec 32) (dw : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ memRegion (b + 24#64) 8 ∗
    memRegion (b + 20#64) 4 ∗ memRegion (b + 16#64) 4 ∗ ((b + 8#64) ↦₆₄ dw) ∗ memRegion (b + 4#64) 4 ∗ (b ↦₃₂ bw)

/-- What holds inside `defeq_lazy`'s frame at every inner cut, besides the memory and the pair: the stack, the
callee-saved registers that are never written, the depth cell's value, `r14` / `r15`, the image `xi` standing for `σ`,
the fuel `φ`. -/
def InPre (n : Nat) (x : KArgs V HHD) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) (dw : BitVec 64)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat ∧ s.df = false ∧ Kept t s ∧
  (s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13) ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ dw.toNat = x.a.d ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat ∧
  StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧ RdOK s.regs.rsp.toBitVec 48 ∧ WrOK s.regs.rsp.toBitVec 48 ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ φ ≤ n ∧ φ ≤ fuelTop ∧ φ ≤ x.φ ∧
  KRep V x.fe xi σ ∧ KAcc V x.S x.B x.x ∧ KGeom V x.x xi ∧ x.σ.store.Ext σ.store ∧
    ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ.store x.x.img xi.img

/-- The memory at an inner cut, at its `rsp` `b`. -/
def InMemB (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (xi : KImg V) (φ : Nat) (bw : BitVec 32)
    (dw : BitVec 64) (b : BitVec 64) : SepProp :=
  FrameB ra t b bw dw ∗
    ((KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- The memory on the way from the first side's walk to `defeq_lazy__s_pi0`: the head `hw` in the frame. -/
def InMemH (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (xi : KImg V) (φ : Nat) (hw bw : BitVec 32)
    (dw : BitVec 64) (b : BitVec 64) : SepProp :=
  (((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((b + 24#64) ↦₃₂ hw) ∗ memRegion (b + 28#64) 4) ∗
    memRegion (b + 20#64) 4 ∗ memRegion (b + 16#64) 4 ∗ ((b + 8#64) ↦₆₄ dw) ∗ memRegion (b + 4#64) 4 ∗ (b ↦₃₂ bw)) ∗
    ((KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- The memory at `defeq_lazy__restart`: the answer cell holds `sw`. -/
def InMemR (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (xi : KImg V) (φ : Nat) (sw bw : BitVec 32)
    (dw : BitVec 64) (b : BitVec 64) : SepProp :=
  (((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ memRegion (b + 24#64) 8 ∗
    memRegion (b + 20#64) 4 ∗ ((b + 16#64) ↦₃₂ sw) ∗ ((b + 8#64) ↦₆₄ dw) ∗ memRegion (b + 4#64) 4 ∗ (b ↦₃₂ bw)) ∗
    ((KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "defeq_lazy"
    | .q1n .. => "defeq_lazy__q1n"
    | .sq1n .. => "defeq_lazy__s_q1n"
    | .sha .. => "defeq_lazy__s_ha"
    | .pi0 .. => "defeq_lazy__pi0"
    | .spi0 .. => "defeq_lazy__s_pi0"
    | .pz1c .. => "defeq_lazy__pz1_c"
    | .spz1c .. => "defeq_lazy__s_pz1_c"
    | .pz2 .. => "defeq_lazy__pz2"
    | .spz2 .. => "defeq_lazy__s_pz2"
    | .pz2i .. => "defeq_lazy__pz2i_l"
    | .two .. => "defeq_two_types"
    | .pz2c .. => "defeq_lazy__pz2_c"
    | .q2 .. => "defeq_lazy__q2"
    | .q2n .. => "defeq_lazy__q2n"
    | .q2h .. => "defeq_lazy__q2h"
    | .q2c .. => "defeq_lazy__q2c"
    | .np .. => "defeq_lazy__np"
    | .full .. => "defeq_lazy__full"
    | .restart .. => "defeq_lazy__restart"
    | .stuck .. => "defeq_lazy__stuck"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lazyNeC V K PI LDS LR n).args x s ∧ (lazyNeC V K PI LDS LR n).acc x s
    | .q1n σ xi φ bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = st1 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe)
          x.a.d x.a.a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = x.a.a ∧ bw.toNat = x.a.b ∧
        LiveE σ.store x.a.a ∧ LiveE σ.store x.a.b ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat + 40 ∧ ¬ (IsApp σ x.a.a ∧ IsApp σ x.a.b)
    | .sq1n σ xi φ bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = st1 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe)
          x.a.d x.a.a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = x.a.a ∧ bw.toNat = x.a.b ∧
        IsApp σ x.a.a ∧ IsApp σ x.a.b ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat + 40
    | .sha σ xi φ c bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = st1 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe)
          x.a.d x.a.a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = x.a.a ∧ bw.toNat = x.a.b ∧
        IsApp σ x.a.a ∧ IsApp σ x.a.b ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat + 40 ∧
        s.regs.rdi.toBitVec.toNat = c ∧ IsApp σ c ∧ Red.appFnS σ.store x.a.a = Red.appFnS σ.store c
    | .pi0 σ xi φ bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = st2 x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = x.a.a ∧ bw.toNat = x.a.b ∧ LiveE σ.store x.a.a ∧ LiveE σ.store x.a.b ∧
        ¬ (IsApp σ x.a.a ∧ IsApp σ x.a.b)
    | .spi0 σ xi φ hw bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = stT x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = x.a.a ∧ bw.toNat = x.a.b ∧ IsApp σ x.a.a ∧ IsApp σ x.a.b ∧ Red.appFnS σ.store x.a.a = some hw.toNat
    | .pz1c σ xi φ bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = st2 x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = x.a.a ∧ bw.toNat = x.a.b ∧ LiveE σ.store x.a.a ∧ LiveE σ.store x.a.b
    | .spz1c σ xi φ bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = st2 x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = x.a.a ∧ bw.toNat = x.a.b ∧ LiveE σ.store x.a.a ∧ IsApp σ x.a.b
    | .pz2 σ xi φ a bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = st2b x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ bw.toNat = x.a.b ∧
        LiveE σ.store a ∧ LiveE σ.store x.a.b ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ σ a s.regs.rcx.toBitVec
    | .spz2 σ xi φ a bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = st2b x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ bw.toNat = x.a.b ∧
        LiveE σ.store a ∧ IsApp σ x.a.b ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ σ a s.regs.rcx.toBitVec
    | .pz2i σ xi φ bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = stT x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = x.a.a ∧ bw.toNat = x.a.b ∧ IsApp σ x.a.a ∧ IsApp σ x.a.b ∧
        (K x.fe n x.e).whnfCore true x.a.d x.a.a σ = .ok (x.a.a, σ) ∧ (∃ na, LinkHead σ xi.img x.a.a s.regs.rcx.toBitVec na) ∧
        s.regs.rdx.toBitVec.toNat = x.a.b
    | .two σ xi φ na nb bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = stT x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = x.a.a ∧ bw.toNat = x.a.b ∧ IsApp σ x.a.a ∧ IsApp σ x.a.b ∧
        (K x.fe n x.e).whnfCore true x.a.d x.a.a σ = .ok (x.a.a, σ) ∧ LinkHead σ xi.img x.a.a s.regs.rcx.toBitVec na ∧
        LinkHead σ xi.img x.a.b s.regs.rdx.toBitVec nb ∧ s.regs.r10.toBitVec.toNat = ConLecheX86.F2.Prove.Env.nw xi.img.us nb ∧
        RecBase xi.env s.regs.r11.toBitVec
    | .pz2c σ xi φ a bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = st2b x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ bw.toNat = x.a.b ∧ LiveE σ.store a ∧ LiveE σ.store x.a.b
    | .q2 σ xi φ a b bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = st3 x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ bw.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b
    | .q2n σ xi φ a b bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = tailL x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ bw.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b
    | .q2h σ xi φ a b bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = tailL x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ bw.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadZ σ a s.regs.rcx.toBitVec ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadR σ b s.regs.rdx.toBitVec
    | .q2c σ xi φ a b bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = tailL x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ bw.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadZ σ a s.regs.rcx.toBitVec ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadZ σ b s.regs.r8.toBitVec
    | .np σ xi φ a b bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = tailP x.e (K x.fe n x.e) x.fe x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ bw.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadR σ a s.regs.r8.toBitVec ∧ ConLecheX86.F2.Prove.F7.Arm.HeadR σ b s.regs.r9.toBitVec
    | .full σ xi φ a b bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = tailF x.e (K x.fe n x.e) x.fe x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ bw.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b
    | .restart σ xi φ a b sw _ dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = (K x.fe n x.e).defeq x.a.d a b σ ∧
        sw.toNat = a ∧ s.regs.rax.toBitVec.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b
    | .stuck σ xi φ a b bw dw => fun s => InPre V n x t σ xi φ dw s ∧
        LzM V K PI LDS LR n x x.σ = M3c.defeqStuckHF2 x.e (K x.fe n x.e) x.fe x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ bw.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .q1n _ xi φ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .sq1n _ xi φ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .pi0 _ xi φ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .sha _ xi φ _ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .spi0 _ xi φ hw bw dw => fun s => SepProp.Satisfies (InMemH V x R ra t xi φ hw bw dw s.regs.rsp.toBitVec)
    | .pz1c _ xi φ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .spz1c _ xi φ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .pz2 _ xi φ _ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .spz2 _ xi φ _ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .pz2i _ xi φ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .two _ xi φ _ _ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .pz2c _ xi φ _ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .q2 _ xi φ _ _ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .q2n _ xi φ _ _ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .q2h _ xi φ _ _ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .q2c _ xi φ _ _ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .np _ xi φ _ _ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .full _ xi φ _ _ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
    | .restart _ xi φ _ _ sw bw dw => fun s => SepProp.Satisfies (InMemR V x R ra t xi φ sw bw dw s.regs.rsp.toBitVec)
    | .stuck _ xi φ _ _ bw dw => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ bw dw s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 34
    | .sq1n .. => fun _ => 2 ^ 33
    | .sha _ _ _ c _ _ => fun _ => 21 + c
    | .q1n .. => fun _ => 20
    | .pi0 .. => fun _ => 19
    | .spi0 .. => fun _ => 18
    | .pz1c .. => fun _ => 17
    | .spz1c .. => fun _ => 16
    | .pz2 .. => fun _ => 15
    | .spz2 .. => fun _ => 14
    | .pz2i .. => fun _ => 14
    | .two .. => fun _ => 13
    | .pz2c .. => fun _ => 12
    | .q2 .. => fun _ => 11
    | .q2n .. => fun _ => 10
    | .q2h .. => fun _ => 9
    | .q2c .. => fun _ => 8
    | .np .. => fun _ => 7
    | .full .. => fun _ => 6
    | .restart .. => fun _ => 2
    | .stuck .. => fun _ => 1

/-! ## The frame cut from the stack area and given back -/

omit [XHost] in
/-- An 8-byte area as two 4-byte areas. -/
theorem region8_44 (a : BitVec 64) : memRegion a 8 = memRegion a 4 ∗ memRegion (a + 4#64) 4 :=
  memRegion_split a 4 4 (by decide)

/-- The 40-byte frame at `b`, cut from the stack area below `b + 40`: the caller's `rbx`, 8 bytes, the answer cell and the 4
bytes above it, the depth, the 4 bytes above the second side, the second side. -/
theorem frame40 {lo b : BitVec 64} (hlo : lo.toNat ≤ b.toNat) (hb : b.toNat + 40 < 2 ^ 64) :
    memRegion lo ((b + 40#64).toNat - lo.toNat) = memRegion (b + 32#64) 8 ∗ (memRegion (b + 24#64) 8 ∗
      ((memRegion (b + 16#64) 4 ∗ memRegion (b + 20#64) 4) ∗ (memRegion (b + 8#64) 8 ∗
        ((memRegion b 4 ∗ memRegion (b + 4#64) 4) ∗ memRegion lo (b.toNat - lo.toNat))))) := by
  rw [frame5B hlo hb, region8_44 (b + 16#64), region8_44 b,
    show b + 16#64 + 4#64 = b + 20#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The frame of an inner cut at `b` given back but for the return cell: the stack area below `b + 40`. -/
theorem frame_back {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {xi : KImg V} {φ : Nat}
    {bw : BitVec 32} {dw : BitVec 64} {b : BitVec 64} {mm : DataMem} (hlo : x.lo.toNat ≤ b.toNat)
    (hb : b.toNat + 40 < 2 ^ 64) (hm : mm ⊨ InMemB V x R ra t xi φ bw dw b) :
    mm ⊨ ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗
      memRegion x.lo ((b + 40#64).toNat - x.lo.toNat)) ∗ R) := by
  rw [frame40 hlo hb]
  simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell] at hm ⊢
  xsep hm

/-- **The return** of `defeq_lazy` from its frame (`b` its `rsp`, the entry's minus 40), the memory as at an inner cut. -/
theorem dl_retB {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t st : MachineData} {b : BitVec 64}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat) {bw : BitVec 32} {dw : BitVec 64}
    (hb : b.toNat + 40 = t.regs.rsp.toBitVec.toNat) (hlo : x.lo.toNat ≤ b.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : LzM V K PI LDS LR n x x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ InMemB V x R ra t x' φ' bw dw b) :
    (lazyNeC V K PI LDS LR n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  have hlt := t.regs.rsp.toBitVec.isLt
  have ht : t.regs.rsp.toBitVec = b + 40#64 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept
    ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  have hm' := frame_back V hlo (by lia) hm
  have hm2 := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion (b + 40#64) ra.toBitVec)) hm'
  rw [ht]
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj] at hm2 ⊢
  exact hm2

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
