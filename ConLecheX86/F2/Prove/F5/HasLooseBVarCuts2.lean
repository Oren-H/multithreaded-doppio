import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.HasLooseBVarModel2
import ConLecheX86.F2.Prove.F5.HasLooseBVarCode2
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.F2.Prove.F5.Read
open ConLecheX86.Prove (Store.fld)

namespace ConLecheX86.F2.Prove.F5.HLB

/-! ## The internal contract of `has_loose_bvar_in_go` -/

/-- The walk's model on the argument registers: `looseBVarInS st w e d` (`rdi d`, `rsi w`, `rdx e`). -/
def goModel (st : Store) (t : MachineData) : Option Bool :=
  looseBVarInS st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat

/-- What the walk asks of its arguments: `e` decodes; `d + e < 2^33` (every cursor of the walk then stays below
`2^33`: it grows by one per binder entered, each step to a smaller handle). -/
def goNeed (st : Store) (t : MachineData) : Prop :=
  (st.decodeE t.regs.rdx.toBitVec.toNat).isSome ∧
    t.regs.rdi.toBitVec.toNat + t.regs.rdx.toBitVec.toNat < 2 ^ 33

variable [XHost]

/-- **The contract of `has_loose_bvar_in_go`** in the reader form. -/
def goC : Contract RdArgs := readC goNeed goModel

/-- The contract for handles below `n` (the induction: every call goes to a child, a smaller handle). -/
def goBelow (n : Nat) : Contract RdArgs :=
  { goC with args := fun x t => goC.args x t ∧ t.regs.rdx.toBitVec.toNat < n }

def goMNeed (st : Store) (t : MachineData) : Prop :=
  goNeed st t ∧ 0 < t.regs.rsi.toBitVec.toNat ∧ t.regs.rsi.toBitVec.toNat < 2 ^ 32

/-- **The contract of `has_loose_bvar_in_go_m`**, the memo walk, in the reader form lent LBV. `goModel` is
unchanged: the memo is observationally pure, so the walk's value is the same `looseBVarInS` read. -/
def goMC : Contract LbvArgs := lbvReadC goMNeed goModel

/-- The contract for handles below `n` (the induction: every call goes to a child, a smaller handle). -/
def goMBelow (n : Nat) : Contract LbvArgs :=
  { goMC with args := fun x t => goMC.args x t ∧ t.regs.rdx.toBitVec.toNat < n }

/-! ## The stack area -/

omit [XHost] in
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]

omit [XHost] in
theorem split24 {lo T : BitVec 64} (h : lo.toNat + 24 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion lo ((T - 24#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e8 : (T - 8#64).toNat = T.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e16 : (T - 16#64).toNat = T.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e1 : T - 8#64 - 8#64 = T - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : T - 16#64 - 8#64 = T - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [split8 (by lia), split8 (r := T - 8#64) (by lia), e1, split8 (r := T - 16#64) (by lia), e2]

omit [XHost] in
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-! ## The cut table of `has_loose_bvar_in_go` -/

inductive GCut | entry | loop (cur c : Nat) | walk (cur c : Nat)

/-- At the loop head (`rsp` = the entry's `rsp - 24`, the three saved words above it): the node `cur` in `rbx`, the
cursor `c` in `rbp`, the window `w` in `r12`; the model's answer of the call is the walk's at `(cur, c)`. -/
def GLoop (n : Nat) (x : RdArgs) (t : MachineData) (cur c : Nat) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r12 = t.regs.rsi ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ StoreImgOK2 x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (s.regs.r14.toBitVec + 56#64) 8 ∧
  StackArea x.lo t.regs.rsp.toBitVec ∧
  RdOK (s.regs.rsp.toBitVec - 8#64) 40 ∧ WrOK (s.regs.rsp.toBitVec - 8#64) 40 ∧
  s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rbp.toBitVec.toNat = c ∧ (x.st.decodeE cur).isSome ∧
  t.regs.rdi.toBitVec.toNat ≤ c ∧ c + cur ≤ t.regs.rdi.toBitVec.toNat + t.regs.rdx.toBitVec.toNat ∧
  t.regs.rdi.toBitVec.toNat + t.regs.rdx.toBitVec.toNat < 2 ^ 33 ∧ t.regs.rdx.toBitVec.toNat < n ∧
  goModel x.st t = looseBVarInS x.st t.regs.rsi.toBitVec.toNat cur c

def gcuts (n : Nat) (x : RdArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts GCut where
  lab
    | .entry => "has_loose_bvar_in_go"
    | .loop _ _ => "has_loose_bvar_in_go__loop"
    | .walk _ _ => "has_loose_bvar_in_go__walk"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx ∧ (goBelow n).args x s ∧ (goBelow n).acc x s ∧ StackAt 0 s.regs.rsp.toBitVec
    | .loop cur c => fun s => GLoop n x t cur c s
    | .walk cur c => fun s => GLoop n x t cur c s ∧ lbrCut x.st cur c = false
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goBelow n).pre x t.noMem ∗ R))
    | .loop _ _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .walk _ _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop cur _ => fun _ => 2 * cur + 1
    | .walk cur _ => fun _ => 2 * cur

inductive MCut | entry | miss

def lbvKeyOf (s : MachineData) : BitVec 64 :=
  s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)

/-- The address of the key word of the key's slot: the table's base plus `8 * (2 * slot)`, the form
`lbv_off_of_key` puts the machine's `(GOLDEN * key) >>> 38 &&& -16` into. -/
def lbvSlotAddr (x : LbvArgs) (s : MachineData) : BitVec 64 :=
  x.li.base + BitVec.ofNat 64 (8 * (2 * ConLecheX86.Model.hcTop 22 (lbvKeyOf s).toNat))

def MMiss (n : Nat) (x : LbvArgs) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
  s.regs.rdx = t.regs.rdx ∧ (goMBelow n).args x s ∧ (goMBelow n).acc x s ∧
  StackAt 0 s.regs.rsp.toBitVec ∧ t.regs.rdi.toBitVec >>> 32 = 0#64 ∧
  s.regs.rcx.toBitVec = lbvKeyOf t ∧ s.regs.r9.toBitVec = lbvSlotAddr x t ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  ConLecheX86.Model.lbrCut x.st t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat = false ∧
  (Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 5 ∨
    Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 6 ∨
    Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 7 ∨
    Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 8 ∨
    Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 11)

def mcuts (n : Nat) (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts MCut where
  lab
    | .entry => "has_loose_bvar_in_go_m"
    | .miss => "has_loose_bvar_in_go_m__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx ∧ (goMBelow n).args x s ∧ (goMBelow n).acc x s ∧ StackAt 0 s.regs.rsp.toBitVec
    | .miss => fun s => MMiss n x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goMBelow n).pre x t.noMem ∗ R))
    | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goMBelow n).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .miss => fun _ => 1

/-- `out_exh` for the memo walk. `goMBelow n` is `goMC` with a bound added to `args`, so it keeps `goMC.ends`,
which is `GiveUpAt`; the give-up arm is therefore the same four facts. -/
theorem m_out_exh {n : Nat} {x : LbvArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : m ⊨ anyHeap ∗ R) :
    (goMBelow n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-- A give-up at `cl_exhausted` with `r14`, `r15`, DF and the kept fields as at the call. -/
theorem out_exh {n : Nat} {x : RdArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : m ⊨ anyHeap ∗ R) :
    (goBelow n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-! ## The node's header and fields, as the stepper reads them -/

omit [XHost] in
/-- The range field of a live node's header is M1's `lbr`. -/
theorem lbr_fld {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : Store.fld (hdrAt img.us h) 16 16 = st.lbr h := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
  have hH := (hok.arena.node h ent hent).1
  rw [hH.lbr]
  simp only [Store.lbr, Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]

omit [XHost] in
theorem fld16_lt (W : BitVec 64) : Store.fld W 16 16 < 2 ^ 16 := by
  unfold Store.fld; exact Nat.mod_lt _ (by decide)

omit [XHost] in
theorem ne_65535 {X : BitVec 32} (h : (X == 65535#32) = false) : X.toNat ≠ 65535 := by
  intro he
  have : X = 65535#32 := BitVec.eq_of_toNat_eq (by rw [he]; rfl)
  rw [this] at h; exact absurd h (by decide)

/-- A return of the walk from the loop's frame at `r` (the entry's `rsp - 24`): the three saved words popped, the
System V return with the stack area whole again. -/
theorem go_ret {n : Nat} {x : RdArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (r : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 24#64) (hrsp : st.regs.rsp.toBitVec = r + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (b : Bool) (hb : goModel x.st t = some b)
    (hres : st.regs.rax.toBitVec.toNat = b.toNat) (hlo : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (r ↦₆₄ t.regs.r12.toBitVec) ∗
        (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R)) :
    (goBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, b, hb, hres⟩
  simp only [goBelow, goC, readC, RdCells, MachineData.noMem]
  rw [memRegion_zero, split24 (by lia), hr]
  have e1 : r + 24#64 - 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 24#64 - 16#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 - 24#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]
  xsep hm

omit [XHost] in
/-- A tag that is not `d`. -/
theorem tagNe {X : BitVec 32} {c : Nat} (hX : X = BitVec.ofNat 32 c) (d : Nat)
    (hcd : c ≠ d ∧ c < 2 ^ 32 ∧ d < 2 ^ 32 := by decide) : X ≠ BitVec.ofNat 32 d := by
  rw [hX]; intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  lia

omit [XHost] in
/-- `xorl %eax, %eax; ...; setb %al`: the answer bit in `rax`. -/
theorem setb_val (b : Bool) : ((0#64).replaceLow (BitVec.ofNat 8 b.toNat)).toNat = b.toNat := by
  cases b <;> decide

omit [XHost] in
/-- `subq %rbp, %rcx` borrowed: the bvar index is below the depth. -/
theorem bvar_below {W r : BitVec 64} {j : Nat} (hW : W = BitVec.ofNat 64 j) (hj : j < 2 ^ 16)
    (h : W.ult r = true) : j < r.toNat := by
  subst hW
  have hjn : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; lia
  simp only [BitVec.ult, hjn, decide_eq_true_eq] at h
  exact h

omit [XHost] in
/-- `subq %rbp, %rcx` did not borrow: `setb` after `cmpq %r12, %rcx` is the model's window test. -/
theorem bvar_ans {W r q : BitVec 64} {j : Nat} (hW : W = BitVec.ofNat 64 j) (hj : j < 2 ^ 16)
    (hcj : W.ult r = false) :
    (decide (r.toNat ≤ j) && decide (j < r.toNat + q.toNat)) = (W - r).ult q := by
  subst hW
  have hjn : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; lia
  simp only [BitVec.ult, hjn, decide_eq_false_iff_not, Nat.not_lt] at hcj
  have hr := r.isLt
  have e : (BitVec.ofNat 64 j - r).toNat = j - r.toNat := by
    rw [BitVec.toNat_sub, hjn]; lia
  simp only [BitVec.ult, e]
  by_cases h : j < r.toNat + q.toNat
  · have h2 : j - r.toNat < q.toNat := by lia
    simp only [hcj, h, h2, decide_true, Bool.and_self]
  · have h2 : ¬ j - r.toNat < q.toNat := by lia
    simp only [hcj, h, h2, decide_true, decide_false, Bool.and_false]

/-- A live bvar's index fits the machine's field (below `2^16`). -/
theorem bvar_fits {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h j : Nat}
    (hv : st.viewE? h = some (.bvar j)) : j < 2 ^ 16 := by
  have hn := ConLecheX86.Prove.F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have := hok.wf.fits h ent hent
  rw [hev] at this
  simpa [Node.fits] using this

omit [XHost] in
theorem b_of_z {r : BitVec 64} {b : Bool} (h : r.toNat = b.toNat) (hz : BitVec.setWidth 32 r = 0#32) : b = false := by
  cases b
  · rfl
  · exfalso
    have := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_setWidth, h, Bool.toNat_true, BitVec.toNat_ofNat] at this
    lia

omit [XHost] in
theorem b_of_nz {r : BitVec 64} {b : Bool} (h : r.toNat = b.toNat) (hz : (BitVec.setWidth 32 r == 0#32) = false) :
    b = true := by
  cases b
  · exfalso
    have : BitVec.setWidth 32 r = 0#32 := BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_setWidth, h, Bool.toNat_false, BitVec.toNat_ofNat])
    rw [this] at hz; exact absurd hz (by decide)
  · rfl

omit [XHost] in
/-- A live expression handle is below `2^32`. -/
theorem lt32 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hd : (st.decodeE h).isSome) :
    h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := view_of_decodeE hd
  exact (live_facts2 hok hv).2.2.2.2

/-! ## A tail jump as an exit of a region -/

/-- **A tail jump as an exit of a region**: the exit at a contract's entry, with the state in the contract's call
form (return cell on top, `d` bytes reserved), runs to every outcome the caller's continuation accepts. -/
theorem exitS_tail {α : Type} {c : Contract α} {d : Nat} {e : Int64} (hc : c.Meets d e) {x : α} {R : SepProp}
    {ra : Int64} {s : MachineData} {P : SepProp} {T : MachineState → Prop} (hd : d ≤ 2 ^ 64)
    (hmem : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x s.noMem ∗ R))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    (hout : ∀ m st, P.Satisfies m → c.Outcome d x R ra { s with dmem := m } st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) e s P.Satisfies := by
  intro m hm
  have hcall : Kraken.X64.SysV.Call d (SepProp.Satisfies (c.pre x s.noMem ∗ R)) ra { s with dmem := m } := by
    refine ⟨hal, hdf, ?_⟩
    have h1 := SepProp.Satisfies.mono hmem hm
    have h2 := sat_split_retCell h1
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h) h2
  exact Contract.Meets.use hc hcall hargs hacc hstk fun st hst => Eventually.done _ (hout m st hm hst)

omit [XHost] in
/-- Clearing the low four bits after a shift by 38 is a shift by 42 scaled back by 16. -/
theorem mask16_shr (x : BitVec 64) :
    x >>> 38 &&& 18446744073709551600#64 = (x >>> 42) <<< 4 := by
  have hm : ∀ j : Fin 64, (18446744073709551600#64).getLsbD j.val = decide (4 ≤ j.val) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hm ⟨i, hi⟩]
  by_cases h4 : 4 ≤ i
  · have e : 42 + (i - 4) = 38 + i := by lia
    simp [h4, hi, e]
  · simp [h4, hi]

omit [XHost] in
/-- **The probe's offset is the model's slot times the slot's size.** No wrap: the model's slot is below
`2 ^ 22`, so `16 *` it is below `2 ^ 26`. Written as `8 * (2 * slot)` rather than `16 * slot` because that is
the shape a word-list read wants: the word index of a slot's first word is `2 * slot`. -/
theorem lbv_off_of_key (K : BitVec 64) :
    (11400714819323198485#64 * K) >>> 38 &&& 18446744073709551600#64
      = BitVec.ofNat 64 (8 * (2 * ConLecheX86.Model.hcTop 22 K.toNat)) := by
  rw [mask16_shr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [ConLecheX86.Model.hcTop, ConLecheX86.Model.hcBin, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have hmod : (11400714819323198485 : Nat) % 2 ^ 64 = 11400714819323198485 :=
    Nat.mod_eq_of_lt (by decide)
  rw [hmod, Nat.mul_comm K.toNat 11400714819323198485]
  lia

theorem lbvOK_setSlot {li : LbvImg} {st : Store} (hok : li.OK st) {j : Nat} {kw vw : BitVec 64}
    (hnew : ∀ e c w a, (⟨li.base, (li.ws.set (2 * j) kw).set (2 * j + 1) vw⟩ : LbvImg).claim j
        = some (e, c, w, a) → w ≠ 0 → lbvSlot e c = j →
      (st.nodes[e]?).isSome ∧ a ≤ 1 ∧ looseBVarInS st w e c = some (decide (a ≠ 0))) :
    (⟨li.base, (li.ws.set (2 * j) kw).set (2 * j + 1) vw⟩ : LbvImg).OK st := by
  intro i hi e c w a hcl hw hsl
  by_cases hij : i = j
  · subst hij; exact hnew e c w a hcl hw hsl
  · refine hok i hi e c w a ?_ hw hsl
    simp only [LbvImg.claim] at hcl ⊢
    rwa [List.getElem?_set_ne (by lia), List.getElem?_set_ne (by lia),
      List.getElem?_set_ne (by lia), List.getElem?_set_ne (by lia)] at hcl

/-- The length companion of `lbvOK_setSlot`: `lbvReadC.post` asks for `lbvWords` words beside `OK`, and two
`List.set`s change no length. -/
theorem lbv_length_setSlot {li : LbvImg} {kw vw : BitVec 64} {j : Nat} (hlen : li.ws.length = lbvWords) :
    ((li.ws.set (2 * j) kw).set (2 * j + 1) vw).length = lbvWords := by
  rw [List.length_set, List.length_set]; exact hlen

theorem lbv_post_intro {need : Store → MachineData → Prop} {model : Store → MachineData → Option Bool}
    {x : LbvArgs} {t s : MachineData} (hlen : x.li.ws.length = lbvWords) (hliok : x.li.OK x.st) :
    RdCells x.toRdArgs t ∗ x.li.cells t.regs.r14.toBitVec ⊢ (lbvReadC need model).post x t s := by
  simp only [lbvReadC]
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro x.li.ws)
  exact SepProp.pure_intro ⟨hlen, hliok⟩

theorem lbv_out_of_rd {need need' : Store → MachineData → Prop} {model model' : Store → MachineData → Option Bool}
    {x : LbvArgs} {R : SepProp} {ra : Int64} {t s' : MachineData} {st : MachineState}
    (hlen : x.li.ws.length = lbvWords) (hliok : x.li.OK x.st)
    (hsp : s'.regs.rsp = t.regs.rsp) (hsv : Kraken.X64.SysV.SavedRegs t s') (hk : Kept t s')
    (hans : ∀ b, model x.st s'.noMem = some b → model' x.st t.noMem = some b)
    (h : (readC need model).Outcome 0 x.toRdArgs (x.li.cells t.regs.r14.toBitVec ∗ R) ra s' st) :
    (lbvReadC need' model').Outcome 0 x R ra t st := by
  obtain ⟨hb, hp, h12, h13, h14, h15⟩ := hsv
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hb', hp', h12', h13', h14', h15'⟩, hm⟩, hk', hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hb'.trans hb, hp'.trans hp, h12'.trans h12, h13'.trans h13, h14'.trans h14,
      h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', ?_⟩
    · rw [hrsp, hsp]
    ·
      rw [hsp] at hm
      refine Std.ExtHashMap.sep_mono (fun _ hh => hh) (fun _ hh =>
        Std.ExtHashMap.sep_mono (fun _ hh' => hh') (fun m' hh' => ?_) hh) hm
      simp only [readC, RdCells, MachineData.noMem] at hh'
      rw [hsp, h14, h15, ← SepProp.sepConj_assoc] at hh'
      exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (lbv_post_intro hlen hliok)) hh'
    · obtain ⟨b, hb, hr⟩ := hres
      exact ⟨b, hans b hb, hr⟩
  · refine Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, ?_⟩
    rw [← SepProp.sepConj_assoc] at hm
    exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

theorem lbv_out {need need' : Store → MachineData → Prop} {model model' : Store → MachineData → Option Bool}
    {x : LbvArgs} {R : SepProp} {ra : Int64} {t s' : MachineData} {st : MachineState}
    (hsp : s'.regs.rsp = t.regs.rsp) (hsv : Kraken.X64.SysV.SavedRegs t s') (hk : Kept t s')
    (hans : ∀ b, model x.st s'.noMem = some b → model' x.st t.noMem = some b)
    (h : (lbvReadC need model).Outcome 0 x R ra s' st) : (lbvReadC need' model').Outcome 0 x R ra t st := by
  obtain ⟨hb, hp, h12, h13, h14, h15⟩ := hsv
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hb', hp', h12', h13', h14', h15'⟩, hm⟩, hk', hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hb'.trans hb, hp'.trans hp, h12'.trans h12, h13'.trans h13, h14'.trans h14,
      h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', ?_⟩
    · rw [hrsp, hsp]
    · simp only [lbvReadC, RdCells, MachineData.noMem] at hm ⊢
      rw [hsp, h14, h15] at hm
      exact hm
    · obtain ⟨b, hb, hr⟩ := hres
      exact ⟨b, hans b hb, hr⟩
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, hm⟩

theorem lbv_exh {need : Store → MachineData → Prop} {model : Store → MachineData → Option Bool} {x : LbvArgs}
    {R : SepProp} {ra : Int64} {t s : MachineData}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : s.dmem ⊨ anyHeap ∗ R) :
    (lbvReadC need model).Outcome 0 x R ra t ⟨s, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

theorem m_ret {n : Nat} {x : LbvArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (b : Bool)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hb : goModel x.st t = some b) (hres : st.regs.rax.toBitVec.toNat = b.toNat)
    (hlen : x.li.ws.length = lbvWords) (hliok : x.li.OK x.st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          x.li.cells t.regs.r14.toBitVec) ∗ R)) :
    (goMBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, b, hb, hres⟩
  show st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - 0#64) 0 ∗
      ((goMBelow n).post x t.noMem st.noMem ∗ R)
  rw [memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_left ?_)) hm
  show RdCells x.toRdArgs t ∗ x.li.cells t.regs.r14.toBitVec
      ⊢ (lbvReadC goMNeed goModel).post x t.noMem st.noMem
  exact lbv_post_intro (need := goMNeed) (model := goModel) (t := t) (s := st.noMem) hlen hliok

omit [XHost] in
theorem mmiss_lbrCut {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (c : Nat)
    (hsat : BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)) = 65535#32) :
    ConLecheX86.Model.lbrCut st h c = false := by
  have hl := lbr_fld hok hv
  have h' := congrArg BitVec.toNat hsat
  rw [rng32u, hl] at h'
  unfold ConLecheX86.Model.lbrCut ConLecheX86.Model.satLbr
  rw [h']; simp

omit [XHost] in
theorem mmiss_lbrCut' {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) {c : BitVec 64}
    (hne : (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)) == 65535#32) = false)
    (hbelow : c.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (img.us.getD h 0#32 >>> 16)))) = true) :
    ConLecheX86.Model.lbrCut st h c.toNat = false := by
  have hl := lbr_fld hok hv
  have hn := ne_65535 hne
  rw [rng32u, hl] at hn
  have hc := hbelow
  simp only [BitVec.ult, decide_eq_true_eq, rng64u] at hc
  rw [hl] at hc
  unfold ConLecheX86.Model.lbrCut
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right; lia

omit [XHost] in
/-- The tag field from the byte the dispatch compared. `tag32u` is the same read as a field; the comparison the
stepper leaves is on the 32-bit widening of the byte, so this is that equation with the widening removed. The
walk uses the same step at its four tag arms. -/
theorem mmiss_tag {us : List (BitVec 32)} {j : Nat} {k : Nat} (hlt : k < 2 ^ 8)
    (htag : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = BitVec.ofNat 32 k) :
    Store.fld (hdrAt us j) 0 8 = k := by
  have h := congrArg BitVec.toNat htag
  rw [tag32u, BitVec.toNat_ofNat] at h
  lia

omit [XHost] in
/-- `mmiss_tag` against the node the view gives: the spine fact `Store.fld W 0 8 = tagOf (.e v)` turns the
dispatch's byte comparison into a statement about the node itself. -/
theorem tagE_of_eq {us : List (BitVec 32)} {j : Nat} {v : NodeE} {k : Nat}
    (hfld : Store.fld (hdrAt us j) 0 8 = tagOf (.e v))
    (htag : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = BitVec.ofNat 32 k)
    (hlt : k < 2 ^ 8 := by decide) :
    tagOf (.e v) = k := by
  rw [← hfld]; exact mmiss_tag hlt htag

omit [XHost] in
/-- The same for a comparison the dispatch did NOT take. -/
theorem tagE_ne_of_ne {us : List (BitVec 32)} {j : Nat} {v : NodeE} {k : Nat}
    (hfld : Store.fld (hdrAt us j) 0 8 = tagOf (.e v))
    (htag : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) == BitVec.ofNat 32 k) = false)
    (hlt : k < 2 ^ 32 := by decide) :
    tagOf (.e v) ≠ k := by
  rw [← hfld]
  intro he
  have hx : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    rw [tag32u, he, BitVec.toNat_ofNat]
    lia
  rw [hx] at htag
  exact absurd htag (by simp)

omit [XHost] in
theorem tagE_bvar {v : NodeE} (h : tagOf (.e v) = 1) : ∃ j, v = .bvar j := by
  cases v with
  | bvar j => exact ⟨j, rfl⟩
  | _ => simp [tagOf] at h

omit [XHost] in
theorem tagE_nowalk {v : NodeE} (h1 : tagOf (.e v) ≠ 1) (h5 : tagOf (.e v) ≠ 5) (h6 : tagOf (.e v) ≠ 6)
    (h7 : tagOf (.e v) ≠ 7) (h8 : tagOf (.e v) ≠ 8) (h11 : tagOf (.e v) ≠ 11) : NoWalk v := by
  cases v <;> first
    | trivial
    | exact absurd rfl h1
    | exact absurd rfl h5
    | exact absurd rfl h6
    | exact absurd rfl h7
    | exact absurd rfl h8
    | exact absurd rfl h11

omit [XHost] in
theorem lbv_key_toNat {di dx : BitVec 64} (hdi : di >>> 32 = 0#64) (hdx : dx.toNat < 2 ^ 32) :
    (di <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 dx)).toNat = dx.toNat + 2 ^ 32 * di.toNat := by
  have hd : di.toNat < 2 ^ 32 := by
    have h := congrArg BitVec.toNat hdi
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h
    lia
  have hz : (BitVec.setWidth 64 (BitVec.setWidth 32 dx)).toNat = dx.toNat := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hz, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by lia : di.toNat * 2 ^ 32 < 2 ^ 64), Nat.mul_comm di.toNat (2 ^ 32),
    ← Nat.two_pow_add_eq_or_of_lt hdx]
  lia

/-! ### A word list split at a slot -/

omit [XHost] in
/-- A word list split after its first `xs`. -/
theorem words64_append (a : BitVec 64) (xs ys : List (BitVec 64)) :
    (a ↦₆₄* (xs ++ ys)) = (a ↦₆₄* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄* ys) := by
  induction xs generalizing a with
  | nil =>
    rw [List.nil_append, pointsToWords64_nil, SepProp.emp_sepConj, List.length_nil, Nat.mul_zero,
      show a + BitVec.ofNat 64 0 = a by simp]
  | cons x xs ih =>
    rw [List.cons_append, pointsToWords64_cons, pointsToWords64_cons, ih, sepConj_assoc]
    have e : a + 8#64 + BitVec.ofNat 64 (8 * xs.length) = a + BitVec.ofNat 64 (8 * (x :: xs).length) := by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat,
        List.length_cons, show 8 + 8 * xs.length = 8 * (xs.length + 1) by lia]
    rw [e]

omit [XHost] in
theorem words_slot (a : BitVec 64) (ws : List (BitVec 64)) (J : Nat) (h : J + 1 < ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take J) ∗ ((a + BitVec.ofNat 64 (8 * J)) ↦₆₄ ws[J]) ∗
      ((a + BitVec.ofNat 64 (8 * J) + 8#64) ↦₃₂ (ws[J + 1]).extractLsb' 0 32) ∗
      ((a + BitVec.ofNat 64 (8 * J) + 12#64) ↦₃₂ (ws[J + 1]).extractLsb' 32 32) ∗
      ((a + BitVec.ofNat 64 (8 * J) + 16#64) ↦₆₄* ws.drop (J + 1 + 1)) := by
  have hs : ws = ws.take J ++ (ws[J] :: ws[J + 1] :: ws.drop (J + 1 + 1)) := by
    rw [← List.drop_eq_getElem_cons (by lia), ← List.drop_eq_getElem_cons (by lia), List.take_append_drop]
  conv => lhs; rw [hs]
  rw [words64_append, pointsToWords64_cons, pointsToWords64_cons, List.length_take,
    Nat.min_eq_left (by lia), pointsTo64_halves (a + BitVec.ofNat 64 (8 * J) + 8#64) ws[J + 1], sepConj_assoc]
  have e1 : a + BitVec.ofNat 64 (8 * J) + 8#64 + 4#64 = a + BitVec.ofNat 64 (8 * J) + 12#64 := by
    rw [BitVec.add_assoc]; rfl
  have e2 : a + BitVec.ofNat 64 (8 * J) + 8#64 + 8#64 = a + BitVec.ofNat 64 (8 * J) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e1, e2]

theorem m_esc {N : Nat} {x : LbvArgs} {R : SepProp} {ra : Int64} {t s1 : MachineData}
    {T : MachineState → Prop}
    (hgo : goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go"))
    (hT : ∀ st, (goMBelow N).Outcome 0 x R ra t st → T st)
    (hsp : s1.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s1) (hkept : Kept t s1)
    (hal : s1.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s1.df = false)
    (hdi : s1.regs.rdi = t.regs.rdi) (hsi : s1.regs.rsi = t.regs.rsi) (hdx : s1.regs.rdx = t.regs.rdx)
    (hok : StoreImgOK2 x.st x.img) (hlim : x.lo.toNat + 64 ≤ x.lim.toNat)
    (hlen : x.li.ws.length = lbvWords) (hliok : x.li.OK x.st)
    (hlive : (x.st.decodeE s1.regs.rdx.toBitVec.toNat).isSome = true)
    (hbd : s1.regs.rdi.toBitVec.toNat + s1.regs.rdx.toBitVec.toNat < 2 ^ 33)
    (hrB : RdOK s1.regs.r15.toBitVec (4 * x.img.us.length)) (hrS : RdOK (s1.regs.r14.toBitVec + 56#64) 8)
    (hsa : StackArea x.lo s1.regs.rsp.toBitVec) (hstk : StackAt 0 s1.regs.rsp.toBitVec) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "has_loose_bvar_in_go") s1
      ((s1.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((((X86WP.Heap.pointsToWords32 s1.regs.r15.toBitVec x.img.us) ∗ ((s1.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
            memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          x.li.cells s1.regs.r14.toBitVec) ∗ R)).Satisfies := by
  refine exitS_tail hgo (x := x.toRdArgs) (R := x.li.cells t.regs.r14.toBitVec ∗ R) (ra := ra)
    (by decide) ?_ hal hdf ⟨hok, hlim, hlive, hbd⟩ ⟨hrB, hrS, hsa⟩ hstk ?_
  · simp only [goC, readC, RdCells, MachineData.noMem]
    rw [memRegion_zero, SepProp.emp_sepConj, hsaved.2.2.2.2.1, hsp, SepProp.sepConj_assoc]
    exact SepProp.entails_refl _
  · intro m st _ ho
    refine hT st (lbv_out_of_rd (need' := goMNeed) (model' := goModel) hlen hliok hsp hsaved hkept ?_ ho)
    intro b hb
    simp only [goModel] at hb ⊢
    rw [← hsi, ← hdi, ← hdx]
    exact hb

/-- **A memo hit, in the cell form**: the three reads come from the
slot's own cells (`words_slot`), so the key is `ws[2 * J]` itself, the width the low half of `ws[2 * J + 1]` and
the answer its high half. Same argument as `m_hit` from the slot's `claim` on. -/
theorem m_hit2 {n : Nat} {x : LbvArgs} {R : SepProp} {ra : Int64} {t s st : MachineData} {J : Nat}
    (hsp : s.regs.rsp = t.regs.rsp) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hdi : s.regs.rdi = t.regs.rdi) (hsi : s.regs.rsi = t.regs.rsi) (hdx : s.regs.rdx = t.regs.rdx)
    (hlen : x.li.ws.length = lbvWords) (hliok : x.li.OK x.st)
    (hdi32 : s.regs.rdi.toBitVec >>> 32 = 0#64) (hdx32 : s.regs.rdx.toBitVec.toNat < 2 ^ 32)
    (hsipos : 0 < s.regs.rsi.toBitVec.toNat) (hsi32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32)
    (hJ : J = ConLecheX86.Model.hcTop 22
      (s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat)
    (hj1 : 2 * J + 1 < x.li.ws.length)
    (hkey : x.li.ws[2 * J]'(by lia)
      = s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))
    (hwid : BitVec.extractLsb' 0 32 (x.li.ws[2 * J + 1]'hj1) = BitVec.setWidth 32 s.regs.rsi.toBitVec)
    (hrax : st.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (x.li.ws[2 * J + 1]'hj1)))
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          x.li.cells s.regs.r14.toBitVec) ∗ R)) :
    (goMBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  have hJ22 : J < 2 ^ 22 := by
    have h := hj1
    rw [hlen] at h; simp only [lbvWords, lbvSlots] at h; lia
  have hk0 : 2 * J < x.li.ws.length := by lia
  have hcl : x.li.claim J = some ((x.li.ws[2 * J]).toNat % 2 ^ 32, (x.li.ws[2 * J]).toNat / 2 ^ 32,
      (x.li.ws[2 * J + 1]).toNat % 2 ^ 32, (x.li.ws[2 * J + 1]).toNat / 2 ^ 32) := by
    simp only [LbvImg.claim, List.getElem?_eq_getElem hk0, List.getElem?_eq_getElem hj1]
  have hK := lbv_key_toNat hdi32 hdx32
  rw [← hkey] at hK
  have hwn : (x.li.ws[2 * J + 1]).toNat % 2 ^ 32 = s.regs.rsi.toBitVec.toNat := by
    have h := congrArg BitVec.toNat hwid
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth] at h
    lia
  have hsl : lbvSlot ((x.li.ws[2 * J]).toNat % 2 ^ 32) ((x.li.ws[2 * J]).toNat / 2 ^ 32) = J := by
    unfold lbvSlot
    rw [Nat.mod_add_div, hkey]
    exact hJ.symm
  obtain ⟨_, ha1, hans⟩ := hliok J (by simp only [lbvSlots]; lia) _ _ _ _ hcl (by lia) hsl
  have he : (x.li.ws[2 * J]).toNat % 2 ^ 32 = s.regs.rdx.toBitVec.toNat := by lia
  have hc : (x.li.ws[2 * J]).toNat / 2 ^ 32 = s.regs.rdi.toBitVec.toNat := by lia
  rw [he, hc, hwn] at hans
  have hraxn : st.regs.rax.toBitVec.toNat = (x.li.ws[2 * J + 1]).toNat / 2 ^ 32 := by
    rw [hrax, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := (x.li.ws[2 * J + 1]).isLt
    lia
  have hrsp' : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 := by rw [hrsp, hsp]
  refine m_ret (decide ((x.li.ws[2 * J + 1]).toNat / 2 ^ 32 ≠ 0)) hrsp' hdf hsaved hkept ?_ ?_ hlen hliok ?_
  · unfold goModel
    rw [← hsi, ← hdi, ← hdx]
    exact hans
  · rw [hraxn]
    rcases Nat.lt_or_ge ((x.li.ws[2 * J + 1]).toNat / 2 ^ 32) 1 with h | h
    · rw [show (x.li.ws[2 * J + 1]).toNat / 2 ^ 32 = 0 by lia]; rfl
    · rw [show (x.li.ws[2 * J + 1]).toNat / 2 ^ 32 = 1 by lia]; rfl
  · rw [hsp, h14, h15] at hm
    exact hm

end ConLecheX86.F2.Prove.F5.HLB
