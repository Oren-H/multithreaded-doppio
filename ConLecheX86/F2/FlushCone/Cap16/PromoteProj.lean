import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ
import ConLecheX86.F2.FlushCone.Cap16.PartCarry
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Store.Whole
import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86Text.Checker3C16
import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.F2.Prove.Cap16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

variable [XHost]

namespace Proj

/-- The table at the loop head with `i` bodies done: the promoted constructor `c'`, the original `nparams` and
`w3`, and `i` promoted body words followed by the untouched tail. -/
def stageTab (tab : ProjTab) (c' : BitVec 32) (bs' : List (BitVec 32)) (i : Nat) : ProjTab :=
  { ctor := c', nparams := tab.nparams, w3 := tab.w3, bodies := bs' ++ tab.bodies.drop i }

@[simp] theorem stageTab_nparams (tab : ProjTab) (c' : BitVec 32) (bs' : List (BitVec 32)) (i : Nat) :
    (stageTab tab c' bs' i).nparams = tab.nparams := rfl

@[simp] theorem stageTab_w3 (tab : ProjTab) (c' : BitVec 32) (bs' : List (BitVec 32)) (i : Nat) :
    (stageTab tab c' bs' i).w3 = tab.w3 := rfl

@[simp] theorem stageTab_ctor (tab : ProjTab) (c' : BitVec 32) (bs' : List (BitVec 32)) (i : Nat) :
    (stageTab tab c' bs' i).ctor = c' := rfl

/-- **The header-length lemma.** `ProjCells` puts `BitVec.ofNat 32 p.bodies.length` in the byte-4 cell -- it is
NOT a stored field of `ProjTab` -- so the cell the loop's `cmpq` reads is a function of the stage's body list.
This says the stage never moves it: with `i` words promoted and `i ≤ N` the stage's list is still `N` long.
Without it the `jae` at the loop head would be comparing against a cell whose value changes under the proof's
own rewriting. -/
theorem stageTab_bodies_length {tab : ProjTab} {c' : BitVec 32} {bs' : List (BitVec 32)} {i : Nat}
    (hb : bs'.length = i) (hi : i ≤ tab.bodies.length) :
    (stageTab tab c' bs' i).bodies.length = tab.bodies.length := by
  simp only [stageTab, List.length_append, List.length_drop, hb]
  omega

/-- The three heads: the entry, the loop head with `i` bodies done, and the exit that unwinds the frame. -/
inductive Cut | entry | loop (i : Nat) | out

/-- The labels of the three heads, in the fixed text's block names. -/
def Cut.lab : Cut → String
  | .entry => "cap_promote_proj"
  | .loop _ => "cap_promote_proj__loop"
  | .out => "cap_promote_proj__out"

def LoopRegs {V : Tables2} (x : ProjArgs V) (t : MachineData) (i : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 40 ∧
    Kept t s ∧ s.regs.r13 = t.regs.r13 ∧ s.df = false ∧
    s.regs.rbx.toBitVec = x.eb + BitVec.ofNat 64 (8 * x.off) ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 x.tab.bodies.length ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 i ∧ i ≤ x.tab.bodies.length ∧
    x.tab.bodies.length < 2 ^ 32

def ProjStack (t : MachineData) (ra : Int64) (r : BitVec 64) : SepProp :=
  memRegion r 8 ∗
    ((r + BitVec.ofNat 64 8) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + BitVec.ofNat 64 16) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + BitVec.ofNat 64 24) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + BitVec.ofNat 64 32) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + BitVec.ofNat 64 40) ↦₆₄ ra.toBitVec)

def stageMem {V : Tables2} (x : ProjArgs V) (t : MachineData) (i : Nat) (r : BitVec 64) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ c' : BitVec 32, ∃∗ bs' : List (BitVec 32),
    ⌜bs'.length = i ∧
      PromotedList x.sb x.src x.st st'
        (x.tab.ctor.toNat :: (x.tab.bodies.take i).map (·.toNat))
        (c'.toNat :: bs'.map (·.toNat)) ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      LitResOK st' x.lr ∧ ScratchOK x.src img'.us x.sus ∧
      SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → x.st.node? hh = none →
        F2.Prove.Env.nw img'.us hh = 0) ∧
      st'.WF2 ∧ ConLecheX86.Model.Store.Ext x.st st' ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st' img'.us⌝ ∗
    (x.toGoArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' r ∗
      ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ x.eb) ∗
      ProjCells (x.eb + BitVec.ofNat 64 (8 * x.off)) (stageTab x.tab c' bs' i))

def CutAcc {V : Tables2} (x : ProjArgs V) (t : MachineData) (s : MachineData) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧
    WrOK (x.eb + BitVec.ofNat 64 (8 * x.off)) (16 + 4 * x.tab.bodies.length) ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧
    x.lo.toNat + needProj ≤ t.regs.rsp.toBitVec.toNat ∧
    s.regs.r14.toBitVec = t.regs.r14.toBitVec ∧ s.regs.r15.toBitVec = t.regs.r15.toBitVec ∧
    Kraken.X64.Stack.EntryAligned t ∧
    StoreImgOK2 x.st x.img ∧ x.st.WF2 ∧ (x.sb ≤ 2 ^ 32 ∧ SrcIs V x.src) ∧ LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.sus ∧
    SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
    (∀ h ∈ x.tab.hs, x.sb ≤ h → h < x.src.top ∧ (x.src.node? h).isSome) ∧
    StackFit x.lo x.lim t.regs.rsp.toBitVec needProj ∧
    ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus

def cuts {V : Tables2} (x : ProjArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab := Cut.lab
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ Kraken.X64.Stack.EntryAligned t ∧ (projC V).args x s ∧ (projC V).acc x s
    | .loop i => fun s => LoopRegs x t i s ∧ CutAcc x t s
    | .out => fun s => LoopRegs x t x.tab.bodies.length s ∧ CutAcc x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((projC V).pre x t.noMem ∗ R))
    | .loop i => fun s => SepProp.Satisfies (ProjStack t ra s.regs.rsp.toBitVec ∗
        (stageMem x t i s.regs.rsp.toBitVec ∗ R))
    | .out => fun s => SepProp.Satisfies (ProjStack t ra s.regs.rsp.toBitVec ∗
        (stageMem x t x.tab.bodies.length s.regs.rsp.toBitVec ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop i => fun _ => 2 * (x.tab.bodies.length - i) + 1
    | .out => fun _ => 0

/-- The table's labels are the fixed text's block names, which is what `runs_label` has to match. -/
@[simp] theorem cuts_lab {V : Tables2} (x : ProjArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).lab = Cut.lab := rfl

/-- The entry head sits at `cap_promote_proj`, which is the label `projC.Meets` is stated at. -/
theorem cuts_lab_entry {V : Tables2} (x : ProjArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).lab .entry = "cap_promote_proj" := rfl

/-- The one callee contract the proj blocks need, stated as `Callees.kid`'s field type verbatim. -/
abbrev KidMeets (V : Tables2) : Prop :=
  (kidC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid")

/-- **The entry region.** `off ≠ 0` together with `off < 2 ^ 32` excludes the `je` (the `testl` sees the low 32
bits only, so without the bound a nonzero `off` whose low word is zero would take the branch and the two
readings of "no table" would disagree). The four saves and the `subq` give `rsp = t.rsp - 40`; `rbx` comes from
`1248(%r14)` and the `leaq` after the truncating `movl %edi, %edi`; `rbp` comes from the byte-4 cell, which
`ProjCells` gives as `BitVec.ofNat 32 bodies.length`; one `Callees.kid` call on the constructor handle yields
the first `PromotedW`, `movl %eax, 0(%rbx)` writes it back, and `xorl %r12d, %r12d` lands at `loop 0` with
`bs' = []`. -/
def EntryRegion {V : Tables2} (x : ProjArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  KidMeets V → (cuts x R ra t).Region ((projC V).Outcome 0 x R ra t) .entry

/-- **The loop region**, `i` bodies done. `i < bodies.length` (the `jae` is UNSIGNED, so the compare is sound
only with both sides zero-extended -- `rbp` from a 32-bit load and `r12` from `xorl` plus `addq`, both below
`2 ^ 32` by `i ≤ N < 2 ^ 32`). The pair `pushq %rax` / `pushq %rax` is the only place the body cell's address
lives across the call: the callee's `SavedRegs` does not cover it, so the stack cell must sit in the frame the
callee is given, which is what the second push buys and what the `popq %rcx` twice reads back. -/
def LoopRegion {V : Tables2} (x : ProjArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    Prop :=
  KidMeets V → (cuts x R ra t).Region ((projC V).Outcome 0 x R ra t) (.loop i)

def OutRegion {V : Tables2} (x : ProjArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  (cuts x R ra t).Region ((projC V).Outcome 0 x R ra t) .out

/-- **The assembly, and it is proved.** The three regions above are not a convenient decomposition: by the cut
fixpoint they are *sufficient*, so whatever is still owed for this row is exactly those three and nothing
around them. This is `Cuts.runs` at the entry cut with the three regions supplied by name; the measure
`measure_loop_gt_out` and `measure_loop_step` are what make the recursion well founded, and they are proved
above. **It asserts none of the three** -- they are hypotheses. -/
theorem runs_of_obligations {V : Tables2} (x : ProjArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hkid : KidMeets V)
    (he : EntryRegion x R ra t) (hl : ∀ i : Nat, LoopRegion x R ra t i) (ho : OutRegion x R ra t) :
    ∀ s, (cuts x R ra t).P .entry s →
      Runs ((cuts x R ra t).addr .entry) s ((projC V).Outcome 0 x R ra t) :=
  fun s hp =>
    (cuts x R ra t).runs (fun | .entry => he hkid | .loop i => (hl i) hkid | .out => ho) .entry s hp

/-- **The frame's cells become an area again.** After the four pops nothing reads the saved words, and what
the contract's `post` asks for is an undifferentiated stack area, so the five eight-byte cells below the
caller's return address are weakened to one forty-byte region. -/
theorem frame_region (r a b c d : BitVec 64) :
    memRegion r 8 ∗ ((r + BitVec.ofNat 64 8) ↦₆₄ a ∗ ((r + BitVec.ofNat 64 16) ↦₆₄ b ∗
        ((r + BitVec.ofNat 64 24) ↦₆₄ c ∗ (r + BitVec.ofNat 64 32) ↦₆₄ d)))
      ⊢ memRegion r 40 := by
  have e8 : r + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = r + BitVec.ofNat 64 16 := by bv_omega
  have e16 : r + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = r + BitVec.ofNat 64 24 := by bv_omega
  have e24 : r + BitVec.ofNat 64 24 + BitVec.ofNat 64 8 = r + BitVec.ofNat 64 32 := by bv_omega
  have s1 : memRegion r 40 = memRegion r 8 ∗ memRegion (r + BitVec.ofNat 64 8) 32 :=
    memRegion_split r 8 32 (by omega)
  have s2 : memRegion (r + BitVec.ofNat 64 8) 32
      = memRegion (r + BitVec.ofNat 64 8) 8 ∗ memRegion (r + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 24 :=
    memRegion_split (r + BitVec.ofNat 64 8) 8 24 (by omega)
  have s3 : memRegion (r + BitVec.ofNat 64 16) 24
      = memRegion (r + BitVec.ofNat 64 16) 8 ∗ memRegion (r + BitVec.ofNat 64 16 + BitVec.ofNat 64 8) 16 :=
    memRegion_split (r + BitVec.ofNat 64 16) 8 16 (by omega)
  have s4 : memRegion (r + BitVec.ofNat 64 24) 16
      = memRegion (r + BitVec.ofNat 64 24) 8 ∗ memRegion (r + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8 :=
    memRegion_split (r + BitVec.ofNat 64 24) 8 8 (by omega)
  rw [s1, s2, e8, s3, e16, s4, e24]
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))

/-- **The stack area a `cells` holds grows when `rsp` rises.** `GoArgs.cells` owns `memRegion x.lo (r - x.lo)`,
the area BELOW the `rsp` it is given, and nothing else in it depends on `r`; so handing back the `n` bytes
starting at `r` turns a `cells` at `r` into a `cells` at `r + n`. This is the whole of what the pops do to the
contract's heap, and it is why the cut's memory is stated at the cut's own `rsp`. -/
theorem cells_pop {V : Tables2} (x : GoArgs V) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img)
    (r : BitVec 64) (n : Nat) (hlo : x.lo.toNat ≤ r.toNat) (hn : r.toNat + n < 2 ^ 64) :
    x.cells B S img vi r ∗ memRegion r n ⊢ x.cells B S img vi (r + BitVec.ofNat 64 n) := by
  have hlt := x.lo.isLt
  have haddr : x.lo + BitVec.ofNat 64 (r.toNat - x.lo.toNat) = r := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have htop : (r + BitVec.ofNat 64 n).toNat = r.toNat + n := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hsplit : memRegion x.lo ((r + BitVec.ofNat 64 n).toNat - x.lo.toNat)
      = memRegion x.lo (r.toNat - x.lo.toNat) ∗ memRegion r n := by
    have h := memRegion_split x.lo (r.toNat - x.lo.toNat) n (by omega)
    rw [haddr] at h
    rw [htop, show r.toNat + n - x.lo.toNat = r.toNat - x.lo.toNat + n by omega, h]
  simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells, hsplit, SepProp.sepConj_assoc]
  exact Entails.of_eq (by ac_rfl)

/-- **The frame comes out of the stack area, the prologue's direction.** The four pushes and the pad of the
entry block write into the area `GoArgs.cells` owns, so the `n` bytes below the entry's `rsp` are carved out
of it before the block is stepped; the entry and loop regions both need this, and `cells_pop` above puts them
back. Stated as an equality because the heap is the same one, read in two groupings. -/
theorem cells_split {V : Tables2} (x : GoArgs V) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img)
    (r : BitVec 64) (n : Nat) (hlo : x.lo.toNat + n ≤ r.toNat) (hr : r.toNat < 2 ^ 64) :
    x.cells B S img vi r
      = x.cells B S img vi (r - BitVec.ofNat 64 n) ∗ memRegion (r - BitVec.ofNat 64 n) n := by
  have hlt := x.lo.isLt
  have hsub : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have haddr : x.lo + BitVec.ofNat 64 ((r - BitVec.ofNat 64 n).toNat - x.lo.toNat)
      = r - BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsub]
    omega
  have hsplit : memRegion x.lo (r.toNat - x.lo.toNat)
      = memRegion x.lo ((r - BitVec.ofNat 64 n).toNat - x.lo.toNat)
        ∗ memRegion (r - BitVec.ofNat 64 n) n := by
    have h := memRegion_split x.lo ((r - BitVec.ofNat 64 n).toNat - x.lo.toNat) n (by rw [hsub]; omega)
    rw [haddr] at h
    rw [show r.toNat - x.lo.toNat = (r - BitVec.ofNat 64 n).toNat - x.lo.toNat + n by rw [hsub]; omega, h]
  simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells, hsplit]
  ac_rfl

/-- **The exit's heap, with the contract's three other parts held abstract.** The return cell leaves the
frame as the caller's `Owned 8`; the pad and the four saved words weaken to the forty-byte area and are
handed to the stack area inside `C` (the hypothesis `hC`, discharged by `cells_pop`); the environment cell,
the table and the caller's frame `R` are untouched. Stating it with `C E P R` as atoms keeps the
rearrangement small enough for `ac_rfl`. -/
theorem out_frame (r a b c d e : BitVec 64) (C C' E P R : SepProp) (hC : C ∗ memRegion r 40 ⊢ C') :
    memRegion r 8 ∗ (r + BitVec.ofNat 64 8) ↦₆₄ a ∗ (r + BitVec.ofNat 64 16) ↦₆₄ b ∗
        (r + BitVec.ofNat 64 24) ↦₆₄ c ∗ (r + BitVec.ofNat 64 32) ↦₆₄ d ∗
          (r + BitVec.ofNat 64 40) ↦₆₄ e ∗ C ∗ E ∗ P ∗ R
      ⊢ memRegion (r + BitVec.ofNat 64 40) 8 ∗ C' ∗ E ∗ P ∗ R := by
  have heq : memRegion r 8 ∗ (r + BitVec.ofNat 64 8) ↦₆₄ a ∗ (r + BitVec.ofNat 64 16) ↦₆₄ b ∗
        (r + BitVec.ofNat 64 24) ↦₆₄ c ∗ (r + BitVec.ofNat 64 32) ↦₆₄ d ∗
          (r + BitVec.ofNat 64 40) ↦₆₄ e ∗ C ∗ E ∗ P ∗ R
      = (r + BitVec.ofNat 64 40) ↦₆₄ e ∗ (C ∗ memRegion r 8 ∗ (r + BitVec.ofNat 64 8) ↦₆₄ a ∗
          (r + BitVec.ofNat 64 16) ↦₆₄ b ∗ (r + BitVec.ofNat 64 24) ↦₆₄ c ∗
            (r + BitVec.ofNat 64 32) ↦₆₄ d) ∗ E ∗ P ∗ R := by
    ac_rfl
  rw [heq]
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (SepProp.entails_trans
      (SepProp.sepConj_mono_right (frame_region r a b c d)) hC) (SepProp.entails_refl _))

/-- **The exit's memory.** At the `.out` cut the frame holds the pad, the four saved words and the return
address, and `stageMem` holds the heap after the last body with the stack area below the cut's own `rsp`.
After the pops the two fit together into what the caller is owed: the return cell is the `Owned 8` of
`SysV.Ret`, and the frame rejoins the stack area, which is `projC.post`'s `cells` at the CALLER's `rsp`. The
stage's table is the post's table by `stageTab_out`. -/
theorem out_mem {V : Tables2} (x : ProjArgs V) (t : MachineData) (ra : Int64) (r : BitVec 64)
    (R : SepProp) (s : MachineData) (hlo : x.lo.toNat ≤ r.toNat) (hn : r.toNat + 40 < 2 ^ 64)
    (hts : t.regs.rsp.toBitVec = r + BitVec.ofNat 64 40) :
    ProjStack t ra r ∗ (stageMem x t x.tab.bodies.length r ∗ R)
      ⊢ memRegion t.regs.rsp.toBitVec 8 ∗ ((projC V).post x t s ∗ R) := by
  simp only [projC, ProjStack, stageMem, hts, SepProp.sepExists_sepConj, SepProp.sepConj_sepExists,
    SepProp.sepConj_assoc, sepConj_pure_left_comm]
  refine SepProp.sepExists_elim fun st' => SepProp.sepExists_elim fun img' =>
    SepProp.sepExists_elim fun vi' => SepProp.sepExists_elim fun c' => SepProp.sepExists_elim fun bs' => ?_
  refine SepProp.pure_elim fun hφ => ?_
  obtain ⟨hlen, hpl, hok, hvok, hacc, hgrow, hlr', hsok', hsrc', hdecl', hfresh', -, -, hcz, hpz⟩ := hφ
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st')
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img')
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro vi')
  refine SepProp.entails_trans ?_
    (SepProp.sepExists_intro (stageTab x.tab c' bs' x.tab.bodies.length))
  exact SepProp.entails_trans (SepProp.pure_intro
      ⟨by simpa only [ProjTab.hs, stageTab, List.take_length, List.drop_length,
            List.append_nil] using hpl,
        rfl, rfl, stageTab_bodies_length hlen (Nat.le_refl _), hok, hvok, hacc, hgrow,
        hlr', hsok', hsrc', hdecl', hfresh', hcz, hpz⟩)
    (SepProp.sepConj_mono_right
      (out_frame r _ _ _ _ _ _ _ _ _ _ (cells_pop x.toGoArgs _ _ img' vi' r 40 hlo (by omega))))

set_option maxHeartbeats 1000000 in
theorem r_out {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_proj k) (x : ProjArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) : OutRegion x R ra t := by
  show (cuts x R ra t).Region ((projC V).Outcome 0 x R ra t) .out
  xenter hk
  obtain ⟨⟨hsp, hkept, h13, hdf, hbx, hbp, h12, hle⟩, hA, hwr, hstk, hfit, h14, h15, hal,
    himg, hwf, hsb, hlr, hsok, hsrc, hlim, hhs, hfitS, hsacc⟩ := hpre
  have hat : StackAt needProj t.regs.rsp.toBitVec := hstk.guard hfit
  have hr1 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hat.1.within (by
    rw [hsp]; simp only [needProj, needKid, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_add]; omega)
  have hr2 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hat.1.within (by
    rw [hsp]; simp only [needProj, needKid, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_add]; omega)
  have hr3 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hat.1.within (by
    rw [hsp]; simp only [needProj, needKid, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_add]; omega)
  have hr4 : RdOK (s.regs.rsp.toBitVec + 32#64) 8 := hat.1.within (by
    rw [hsp]; simp only [needProj, needKid, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_add]; omega)
  have hr5 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := hat.1.within (by
    rw [hsp]; simp only [needProj, needKid, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_add]; omega)
  simp only [ProjStack] at hmem ⊢
  xnorm_at hmem
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨by rw [hsp]; bv_omega, hdf,
    ⟨rfl, rfl, rfl, h13, UInt64.eq_of_toBitVec_eq h14, UInt64.eq_of_toBitVec_eq h15⟩, ?_⟩, hkept, trivial⟩
  have hfit' : x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat := by
    simpa only [needProj, needKid] using hfit
  have hsn : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hub := t.regs.rsp.toBitVec.isLt
  apply sysv_ret_mem (by omega)
  simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono
    (out_mem x t ra s.regs.rsp.toBitVec R s (by omega) (by omega) (by rw [hsp]; bv_omega)) hm

theorem sat_open3' {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [SepProp.sepExists_sepConj, SepProp.sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [SepProp.sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm,
    SepProp.pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

/-- `sat_open3'` under a WP judgement: the form the continuation after the call of `cap_promote_kid` is in. -/
theorem wpS_open3' {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3' hm; h a b c hφ m hm'

/-- One conjunct of a frame absorbed into `anyHeap`: the give-up
path hands the caller `anyHeap ∗ R` and the frame at the call is longer than that. -/
theorem any_drop {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

set_option maxHeartbeats 1000000 in
theorem r_entry {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_proj k) (x : ProjArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) : EntryRegion x R ra t := by
  intro hkid
  show (cuts x R ra t).Region ((projC V).Outcome 0 x R ra t) .entry
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨hoff, hoff0, hoff32, himg, hvok, hwf, hsb, hlr, hsok, hsrc, hlim, hhs, hblen, hfit, hpz⟩ := hargs
  obtain ⟨hA, hvacc, hwr, hstk, hsacc⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hslack, hfit2⟩ := hfit
  have hspb : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hfit64 : x.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := by
    simpa only [needProj, needKid] using hfit2
  have hsub := s.regs.rsp.toBitVec.isLt
  have hso : StackOK needProj s := hstk.guard hfit2
  have hw8 : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 :=
    hso.wr (by decide) (j := 8) (by decide) (by decide)
  have hw16 : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) 8 :=
    hso.wr (by decide) (j := 16) (by decide) (by decide)
  have hw24 : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 8 :=
    hso.wr (by decide) (j := 24) (by decide) (by decide)
  have hw32 : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 8 :=
    hso.wr (by decide) (j := 32) (by decide) (by decide)
  have hw40 : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 40) 8 :=
    hso.wr (by decide) (j := 40) (by decide) (by decide)
  have hw48 : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 8 :=
    hso.wr (by decide) (j := 48) (by decide) (by decide)
  have hrEnv : RdOK (s.regs.r14.toBitVec + 1248#64) 8 :=
    RdOK.of_wr (hA.1.sub 1248 8 (by omega))
  have hrTab : RdOK (x.eb + BitVec.ofNat 64 (8 * x.off)) (16 + 4 * x.tab.bodies.length) :=
    RdOK.of_wr hwr
  simp only [projC, MachineData.noMem, O_ENV_BASE] at hmem ⊢
  rw [← h14, ← h15, ← hspb] at hmem ⊢
  rw [cells_split x.toGoArgs s.regs.r15.toBitVec s.regs.r14.toBitVec x.img x.vi
      s.regs.rsp.toBitVec 48 (by omega) (by omega)] at hmem ⊢
  have hoffne : BitVec.setWidth 32 s.regs.rdi.toBitVec ≠ 0#32 := by
    intro hz
    have h0 := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h0
    omega
  xnorm_at hmem
  xrun hk
  ·
    xrun hk
    rw [show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 8#64 : BitVec 64)
        = BitVec.ofNat 64 (8 * x.off) by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega]
    simp only [ProjCells] at hmem ⊢
    xrun hk
    have hctor : (BitVec.setWidth 64 x.tab.ctor).toNat = x.tab.ctor.toNat := by
      have := x.tab.ctor.isLt
      simp only [BitVec.toNat_setWidth]
      omega
    rw [show s.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega]
    have hroom : memRegion (s.regs.rsp.toBitVec - 40#64 - 8) 16
        = memRegion (s.regs.rsp.toBitVec - 40#64 - 8) 8 ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 := by
      have h := memRegion_split (s.regs.rsp.toBitVec - 40#64 - 8) 8 8 (by omega)
      rw [show s.regs.rsp.toBitVec - 40#64 - 8 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 40#64 by
        bv_omega] at h
      exact h
    rw [hroom]
    xcallHe hkid with x.toGoArgs (frame := F)
    case hd => omega
    case hdf => exact hdf
    case hal =>
      have h8 : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hspb]; exact hal
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    case hacc =>
      have e : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 := by bv_omega
      simp only [kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, e]
      exact ⟨hA, hvacc, hstk.below (by omega), hsacc⟩
    case hstk =>
      have e : s.regs.rsp.toBitVec - 40#64 - 8 - BitVec.ofNat 64 0
          = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 := by bv_omega
      simp only [StackAt, Reg64s.get64, needKid, e]
      exact ⟨RdOK.of_wr hw48, hw48⟩
    case hmem =>
      simp only [kidC, goC, MachineData.noMem, callEntry, Reg64s.get64, Reg64s.set64,
        memRegion_zero, SepProp.emp_sepConj]
      xent
    case hargs =>
      have e : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 := by bv_omega
      simp only [kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StackFit,
        needKid, hctor, e]
      refine ⟨himg, hvok, hwf, hsb, hlr, hsok, hsrc, hlim, ?_, ?_, ⟨hslack, ?_⟩, hpz⟩
      · have := x.tab.ctor.isLt; omega
      · intro hge
        exact hhs x.tab.ctor.toNat (by simp [ProjTab.hs]) hge
      · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    case hret =>
      intro s1 hres
      refine wpS_open3' (fun st' img' vi' hφ => ?_)
      obtain ⟨hpw, hok', hvok', hvacc', hgr, hlr2, hsok2, hsrc2, hdecl2, hfresh2, hcz1, hpz1⟩ := hφ
      simp only [kidC, goC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        at hpw hvacc' hres
      have hrax : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = s1.regs.rax.toBitVec.toNat := by
        simp only [BitVec.toNat_setWidth]; omega
      have hpw' : PromotedW x.src x.st st' x.sb x.tab.ctor.toNat
          (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat := by
        rw [hrax]; simpa only [hctor] using hpw
      have hwfext : st'.WF2 ∧ ConLecheX86.Model.Store.Ext x.st st' := by
        rcases Nat.lt_or_ge x.tab.ctor.toNat x.sb with hlow | hge
        · obtain ⟨-, e2⟩ := hpw'.1 hlow
          subst e2
          exact ⟨hwf, ConLecheX86.Model.Store.Ext.refl _⟩
        · exact ⟨(hpw'.2 hge).wf, (hpw'.2 hge).ext⟩
      xrun hk
      xcut (.loop 0)
      ·
        refine ⟨⟨by rw [hspb], hkept, h13, rfl, rfl, ?_, ?_, Nat.zero_le _, hblen⟩,
          by rw [← h14, ← h15]; exact hA, hwr, by rw [← hspb]; exact hstk,
          by rw [← hspb]; exact hfit2,
          congrArg UInt64.toBitVec h14, congrArg UInt64.toBitVec h15, hal,
          himg, hwf, hsb, hlr, hsok, hsrc, hlim, hhs, by rw [← hspb]; exact ⟨hslack, hfit2⟩,
          by rw [← h15]; exact hsacc⟩
        · show BitVec.setWidth 64 (BitVec.ofNat 32 x.tab.bodies.length) = BitVec.ofNat 64 _
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        · show BitVec.setWidth 64 (0#32) = BitVec.ofNat 64 0
          rfl
      ·
        refine SepProp.Satisfies.mono ?_ hm
        simp only [ProjStack, stageMem, stageTab, ProjCells, O_ENV_BASE, List.nil_append,
          List.drop_zero, List.take_zero, List.map_nil,
          SepProp.sepExists_sepConj, SepProp.sepConj_sepExists, SepProp.sepConj_assoc,
          sepConj_pure_left_comm]
        rw [← h14, ← h15, ← hbp, ← hbx, ← h12]
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st')
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img')
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro vi')
        refine SepProp.entails_trans ?_
          (SepProp.sepExists_intro (BitVec.setWidth 32 s1.regs.rax.toBitVec))
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro ([] : List (BitVec 32)))
        refine SepProp.entails_trans
          (SepProp.pure_intro ⟨rfl, ?_, hok', hvok', hvacc', hgr, hlr2, hsok2, hsrc2, hdecl2,
            hfresh2, hwfext.1, hwfext.2, hcz1, hpz1⟩)
          (SepProp.sepConj_mono_right ?_)
        ·
          simp only [List.nil_append, List.drop_zero]
          rw [cells_split x.toGoArgs s.regs.r15.toBitVec s.regs.r14.toBitVec img' vi'
              (s.regs.rsp.toBitVec - 40#64) 8
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
            show s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 48#64 by
              bv_omega,
            show s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega,
            show s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 by bv_omega,
            show s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 by bv_omega,
            show s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 by bv_omega,
            show s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec by bv_omega]
          xent
        ·
          refine PromotedList.cons ?_ PromotedList.nil
          have hr : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = s1.regs.rax.toBitVec.toNat := by
            simp only [BitVec.toNat_setWidth]
            omega
          rw [hr]
          simpa only [hctor] using hpw
      ·
        omega
    case hend =>
      intro ra' a' s1 hends hm'
      obtain ⟨hg, h14', h15', hdf', hkp⟩ := hends
      simp only [callEntry, Reg64s.set64, MachineData.noMem] at h14' h15' hkp
      refine Runs.done (Or.inl (Or.inr ⟨⟨hg, h14'.trans h14, h15'.trans h15, hdf',
        ⟨hkp.1.trans hkept.1, hkp.2.1.trans hkept.2.1, hkp.2.2.1.trans hkept.2.2.1,
          hkp.2.2.2.trans hkept.2.2.2⟩⟩, ?_⟩))
      repeat replace hm' := any_drop hm'
      exact hm'

/-- **One more word promoted at the end of the chain.** `PromotedList.cons` prepends; a walk that has done
`i` words and now does the `i`-th appends, each in the store the one before it left. -/
theorem PromotedList.snoc {sb : Nat} {src st st1 st2 : Store} {hs hs' : List Handle} {h h' : Handle}
    (hl : PromotedList sb src st st1 hs hs') (hw : PromotedW src st1 st2 sb h h') :
    PromotedList sb src st st2 (hs ++ [h]) (hs' ++ [h']) := by
  revert hw
  induction hl with
  | nil => intro hw; exact PromotedList.cons hw PromotedList.nil
  | cons hw1 _ ih => intro hw; exact PromotedList.cons hw1 (ih hw)

/-- The words of the first `i + 1` bodies: the first `i` and the one at `i`. -/
theorem take_succ_map {bodies : List (BitVec 32)} {i : Nat} (hi : i < bodies.length) :
    ((bodies.take (i + 1)).map (fun w => w.toNat))
      = (bodies.take i).map (fun w => w.toNat) ++ [(bodies[i]'hi).toNat] := by
  have h : bodies.take (i + 1) = bodies.take i ++ bodies[i]?.toList := List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.toList_some] at h
  rw [h, List.map_append, List.map_cons, List.map_nil]

/-- The loop head's heap opens five ghost values under a pure fact: the store, its image, the view's image,
the promoted constructor word and the promoted prefix (`stageMem`). The shape is `A ∗ ((∃∗ ..) ∗ F)` -- the
frame is the first factor, not a grant -- so it is not `sat_open3'` above with three more binders. -/
theorem sat_open5' {α β γ δ ε : Type} {A F : SepProp} {φ : α → β → γ → δ → ε → Prop}
    {C : α → β → γ → δ → ε → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ∃∗ e, ⌜φ a b c d e⌝ ∗ C a b c d e) ∗ F)) :
    ∃ a b c d e, φ a b c d e ∧ m ⊨ A ∗ (C a b c d e ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [SepProp.sepExists_sepConj, SepProp.sepConj_sepExists] at hh
  obtain ⟨a, b, c, d, e, hh⟩ := hh
  simp only [] at hh
  rw [SepProp.sepConj_assoc (⌜φ a b c d e⌝), sepConj_pure_left_comm, SepProp.pure_sepConj] at hh
  exact ⟨a, b, c, d, e, hh.1, h, hh.2, hk⟩

/-- `sat_open5'` under a WP judgement: the form a loop region starts in. -/
theorem wpS_open5' {α β γ δ ε : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A F : SepProp} {φ : α → β → γ → δ → ε → Prop}
    {C : α → β → γ → δ → ε → SepProp}
    (h : ∀ a b c d e, φ a b c d e → wpS p Q E s (SepProp.Satisfies (A ∗ (C a b c d e ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies
      (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ∃∗ e, ⌜φ a b c d e⌝ ∗ C a b c d e) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, e, hφ, hm'⟩ := sat_open5' hm; h a b c d e hφ m hm'

/-- **The stage's word list after the body at `i` is promoted**: the promoted prefix grows by one word and
the untouched tail loses its head, which is the stage at `i + 1`. -/
theorem set_mid {α : Type} {l r : List α} {y v : α} :
    (l ++ (y :: r)).set l.length v = (l ++ [v]) ++ r := by
  induction l with
  | nil => simp
  | cons a as ih => simpa using ih

/-- **The body word at `i` is the original one**: the promoted prefix stops right below it. -/
theorem stage_get {bs' bodies : List (BitVec 32)} {i : Nat} (hb : bs'.length = i)
    (hi : i < bodies.length) (d : BitVec 32) :
    (bs' ++ bodies.drop i).getD i d = bodies.getD i d := by
  subst hb
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl bs'.length),
    Nat.sub_self, List.getElem?_drop, Nat.add_zero]

theorem stage_set {bs' bodies : List (BitVec 32)} {i : Nat} (hb : bs'.length = i)
    (hi : i < bodies.length) (v : BitVec 32) :
    (bs' ++ bodies.drop i).set i v = (bs' ++ [v]) ++ bodies.drop (i + 1) := by
  subst hb
  rw [List.drop_eq_getElem_cons hi, set_mid]

/-! ## 7. The loop region -/

set_option maxHeartbeats 1000000 in
theorem r_loop {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_proj k) (x : ProjArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) : LoopRegion x R ra t i := by
  intro hkid
  show (cuts x R ra t).Region ((projC V).Outcome 0 x R ra t) (.loop i)
  xenter hk
  obtain ⟨⟨hsp, hkept, h13, hdf, hbx, hbp, h12, hle, hblen⟩, hA, hwr, hstk, hfit, h14, h15, hal,
    himg, hwf, hsb, hlr, hsok, hsrc, hlim, hhs, hfitS, hsacc⟩ := hpre
  refine wpS_open5' (fun st' img' vi' c' bs' hφ => ?_)
  obtain ⟨hblen', hpl, hok', hvok', hvacc', hgrow, hlr', hsok', hsrc', hdecl', hfresh', hwf', hext',
    hcz', hpz'⟩ := hφ
  xrun hk
  ·
    rename_i hge
    rw [h12, hbp] at hge
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt,
      Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show x.tab.bodies.length < 2 ^ 64 by omega)] at hge
    have hiN : i = x.tab.bodies.length := Nat.le_antisymm hle hge
    subst hiN
    xcut .out
    · exact ⟨⟨hsp, hkept, h13, hdf, hbx, hbp, h12, hle, hblen⟩, hA, hwr, hstk, hfit, h14, h15, hal,
        himg, hwf, hsb, hlr, hsok, hsrc, hlim, hhs, hfitS, hsacc⟩
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [stageMem, SepProp.sepExists_sepConj, SepProp.sepConj_sepExists,
        SepProp.sepConj_assoc, sepConj_pure_left_comm]
      refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st')
      refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img')
      refine SepProp.entails_trans ?_ (SepProp.sepExists_intro vi')
      refine SepProp.entails_trans ?_ (SepProp.sepExists_intro c')
      refine SepProp.entails_trans ?_ (SepProp.sepExists_intro bs')
      exact SepProp.pure_intro ⟨hblen', hpl, hok', hvok', hvacc', hgrow, hlr', hsok', hsrc',
        hdecl', hfresh', hwf', hext', hcz', hpz'⟩
    · omega
  ·
    rename_i hlt
    rw [h12, hbp] at hlt
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
      Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show x.tab.bodies.length < 2 ^ 64 by omega)] at hlt
    have hfit' : x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat := by
      simpa only [needProj, needKid] using hfit
    have hub := t.regs.rsp.toBitVec.isLt
    have hspn : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
      rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hso : StackOK 24 s := by
      have h40 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 40) :=
        hstk.below (by omega)
      rw [← hsp] at h40
      exact h40.guard (by omega)
    have hw8 : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 :=
      hso.wr (by decide) (by decide) (by decide)
    have hw16 : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) 8 :=
      hso.wr (by decide) (by decide) (by decide)
    have hw24 : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 8 :=
      hso.wr (by decide) (by decide) (by decide)
    rw [cells_split x.toGoArgs t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi'
        s.regs.rsp.toBitVec 24 (by omega) (by exact s.regs.rsp.toBitVec.isLt)]
    xrun hk
    have h4i : 4 * i < 2 ^ 64 := by omega
    have hbsl : i < (bs' ++ x.tab.bodies.drop i).length := by
      simp only [List.length_append, List.length_drop]; omega
    rw [hbx, h12, show (BitVec.ofNat 64 i * 4#64) = BitVec.ofNat 64 (4 * i) from by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega]
    simp only [ProjCells, stageTab]
    xrun hk
    rw [show (x.eb + BitVec.ofNat 64 (8 * x.off) + BitVec.ofNat 64 (4 * i) + 16#64
          - (x.eb + BitVec.ofNat 64 (8 * x.off) + 16#64)) = BitVec.ofNat 64 (4 * i) from by bv_omega,
      show (BitVec.ofNat 64 (4 * i)).toNat / 4 = i from by
        simp only [BitVec.toNat_ofNat]; omega,
      stage_get hblen' (by omega) 0#32,
      show s.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec - 16#64 - 8 from by bv_omega]
    have hi' : i < x.tab.bodies.length := by omega
    have hbod : x.tab.bodies.getD i 0#32 = x.tab.bodies[i]'hi' := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    have hb32 := (x.tab.bodies[i]'hi').isLt
    xcallHe hkid with ({ x.toGoArgs with st := st', img := img', vi := vi' } : GoArgs V) (frame := F)
    case hd => omega
    case hdf => exact hdf
    case hal =>
      have h0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    case hacc =>
      simp only [kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by rw [h14, h15]; exact StoreAcc2.of_grow hA hgrow, by rw [h14]; exact hvacc', ?_,
        by rw [h15, limit_eq himg hok' hext']; exact hsacc⟩
      have e : s.regs.rsp.toBitVec - 16#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 64 := by
        rw [hsp]; bv_omega
      rw [e]
      exact hstk.below (by omega)
    case hstk =>
      have e : s.regs.rsp.toBitVec - 16#64 - 8 - BitVec.ofNat 64 0
          = s.regs.rsp.toBitVec - BitVec.ofNat 64 24 := by bv_omega
      simp only [StackAt, Reg64s.get64, needKid, e]
      exact ⟨RdOK.of_wr hw24, hw24⟩
    case hmem =>
      simp only [kidC, goC, MachineData.noMem, callEntry, Reg64s.get64, Reg64s.set64,
        memRegion_zero, SepProp.emp_sepConj, ConLecheX86.F2.Prove.Cap16.GoArgs.cells]
      rw [← h14, ← h15, limit_eq himg hok' hext']
      xent
    case hargs =>
      simp only [kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StackFit,
        needKid, hbod]
      refine ⟨hok', hvok', hwf', hsb, hlr', hsok', hsrc',
        by rw [limit_eq himg hok' hext']; exact hlim, ?_, ?_, ⟨hfitS.1, ?_⟩, hpz'⟩
      · simp only [BitVec.toNat_setWidth]
        omega
      · intro hge
        have hmem2 : (x.tab.bodies[i]'hi').toNat ∈ x.tab.hs :=
          List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem hi'))
        simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show (x.tab.bodies[i]'hi').toNat < 2 ^ 64 by
          omega)] at hge ⊢
        exact hhs _ hmem2 hge
      · rw [show s.regs.rsp.toBitVec - 16#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 24 from by
          bv_omega]
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    case hret =>
      intro s1 hres
      refine wpS_open3' (fun st'' img'' vi'' hφ => ?_)
      obtain ⟨hpw2, hok'', hvok'', hvacc'', hgr2, hlr3, hsok3, hsrc3, hdecl3, hfresh3, hcz2, hpz2⟩ := hφ
      simp only [kidC, goC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        at hpw2 hvacc'' hres
      xrun hk
      rw [show (x.eb + BitVec.ofNat 64 (8 * x.off) + BitVec.ofNat 64 (4 * i) + 16#64
            - (x.eb + BitVec.ofNat 64 (8 * x.off) + 16#64)) = BitVec.ofNat 64 (4 * i) from by bv_omega,
        show (BitVec.ofNat 64 (4 * i)).toNat / 4 = i from by
          simp only [BitVec.toNat_ofNat]; omega,
        stage_set hblen' hi' (BitVec.setWidth 32 s1.regs.rax.toBitVec)]
      xcut (.loop (i + 1))
      · refine ⟨⟨hsp, hkept, h13, rfl, hbx, hbp, ?_, by omega, hblen⟩,
          hA, hwr, hstk, hfit, h14, h15, hal, himg, hwf, hsb, hlr, hsok, hsrc, hlim, hhs, hfitS, hsacc⟩
        show s.regs.r12.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1)
        rw [h12]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      ·
        have e1 : (BitVec.setWidth 64 (x.tab.bodies.getD i 0#32)).toNat
            = (x.tab.bodies[i]'hi').toNat := by
          rw [hbod]
          simp only [BitVec.toNat_setWidth]
          have := (x.tab.bodies[i]'hi').isLt
          omega
        have e2 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = s1.regs.rax.toBitVec.toNat := by
          simp only [BitVec.toNat_setWidth]
          omega
        rw [e1] at hpw2
        have hstep : st''.WF2 ∧ ConLecheX86.Model.Store.Ext st' st'' := by
          rcases Nat.lt_or_ge (x.tab.bodies[i]'hi').toNat x.sb with hlow | hge
          · obtain ⟨-, e⟩ := hpw2.1 hlow
            subst e
            exact ⟨hwf', ConLecheX86.Model.Store.Ext.refl _⟩
          · exact ⟨(hpw2.2 hge).wf, (hpw2.2 hge).ext⟩
        have hcz3 : ConLecheX86.F2.Flush.Promote.CacheZero2 st'' img''.us x.st.top := by
          rcases Nat.lt_or_ge (x.tab.bodies[i]'hi').toNat x.sb with hlow | hge
          · obtain ⟨-, e⟩ := hpw2.1 hlow
            subst e
            exact ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_old hwf'.toWF hok' hgr2 hcz'
          · exact ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_trans hwf'.toWF hok' hgr2
              (hpw2.2 hge).wf.toWF (hpw2.2 hge).keeps hcz' hcz2
        refine SepProp.Satisfies.mono ?_ hm
        simp only [ProjStack, stageMem, stageTab, ProjCells, O_ENV_BASE,
          SepProp.sepExists_sepConj, SepProp.sepConj_sepExists, SepProp.sepConj_assoc,
          sepConj_pure_left_comm]
        rw [← h14, ← h15]
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st'')
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img'')
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro vi'')
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro c')
        refine SepProp.entails_trans ?_
          (SepProp.sepExists_intro (bs' ++ [BitVec.setWidth 32 s1.regs.rax.toBitVec]))
        refine SepProp.entails_trans (SepProp.pure_intro ⟨?_, ?_, hok'', hvok'', hvacc'',
          hgrow.trans hgr2, hlr3, hsok3, hsrc3, hdecl3.trans hdecl',
          freshTrans hok' hstep.2 hgr2 hfresh' hfresh3, hstep.1,
          hext'.trans hstep.2, hcz3, hpz2⟩) (SepProp.sepConj_mono_right ?_)
        ·
          rw [cells_split x.toGoArgs s.regs.r15.toBitVec s.regs.r14.toBitVec img'' vi''
              s.regs.rsp.toBitVec 24 (by omega) (by exact s.regs.rsp.toBitVec.isLt)]
          simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells, limit_eq himg hok' hext',
            limit_eq himg hok'' (hext'.trans hstep.2)]
          rw [show (bs' ++ List.drop i x.tab.bodies).length = x.tab.bodies.length from by
              simp only [List.length_append, List.length_drop, hblen']; omega,
            show (bs' ++ [BitVec.setWidth 32 s1.regs.rax.toBitVec] ++
                List.drop (i + 1) x.tab.bodies).length = x.tab.bodies.length from by
              simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil,
                hblen']
              omega,
            memRegion_split (s.regs.rsp.toBitVec - 24#64) 8 16 (by omega),
            show s.regs.rsp.toBitVec - 24#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 16#64 from by
              bv_omega,
            memRegion_split (s.regs.rsp.toBitVec - 16#64) 8 8 (by omega),
            show s.regs.rsp.toBitVec - 16#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 8#64 from by
              bv_omega]
          refine SepProp.entails_trans (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
            (SepProp.sepConj_mono_right (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
              (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
          xent
        · simp [hblen']
        · rw [take_succ_map hi']
          simp only [List.map_append, List.map_cons, List.map_nil, ← List.cons_append]
          rw [e2]
          exact PromotedList.snoc hpl hpw2
      · omega
    case hend =>
      intro ra' a' s1 hends hm'
      obtain ⟨hg, h14', h15', hdf', hkp⟩ := hends
      simp only [callEntry, Reg64s.set64, MachineData.noMem] at h14' h15' hkp
      refine Runs.done (Or.inl (Or.inr ⟨⟨hg, h14'.trans (UInt64.eq_of_toBitVec_eq h14),
        h15'.trans (UInt64.eq_of_toBitVec_eq h15), hdf',
        ⟨hkp.1.trans hkept.1, hkp.2.1.trans hkept.2.1, hkp.2.2.1.trans hkept.2.2.1,
          hkp.2.2.2.trans hkept.2.2.2⟩⟩, ?_⟩))
      repeat replace hm' := any_drop hm'
      exact hm'

/-! ## 8. The row's statement: the text meets the contract -/

set_option maxHeartbeats 1000000 in
/-- **`cap_promote_proj` meets its contract**, on every host that holds its code at any placement `k`, for
every table `V`, given the contract of `cap_promote_kid` (the only callee it reaches: the two `callq` sites of
the text are both `cap_promote_kid`). The three regions above are its whole proof: the entry with the
constructor's promotion, the body of the loop with one body word's, and the exit. -/
theorem capPromoteProj_meets_code {V : Tables2} {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_proj k) (hkid : KidMeets V) :
    (projC V).Meets 0 (Kraken.Labels.label! "cap_promote_proj") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t hkid
         | .loop i => r_loop hk x R ra t i hkid
         | .out => r_out hk x R ra t) .entry (cuts_lab_entry x R ra t)
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Proj

end ConLecheX86.F2.Prove.Cap16
