import ConLecheX86.F2.Prove.F11.OwnWay
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.FvarModel
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.ViewK
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G0.FvarGoC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar ConLecheX86.Prove.F11.G0.FvarGo

open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode ConLecheX86.F2.Prove.F11.G0.Fvar
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP nKey nRes numW)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says Memo KLookRuns putK)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW wpS_callW)

variable [XHost]

def FvP (st : Store) (e _ : Nat) (r : BitVec 32) : Prop := r.toNat = fvP st e % 2 ^ 32

abbrev FvQ (st : Store) (N : Nat) : BitVec 64 → BitVec 32 → Prop := Says (2 ^ 32) 65535 N (FvP st)

omit [XHost] in
theorem back_hit {st : Store} {e d : Nat} {r : BitVec 32} (h : FvP st e d r) (h0 : fvP st e ≠ 0) (hle : fvP st e ≤ 2 ^ 32) :
    (BitVec.setWidth 64 (r - 1#32) + 1#64).toNat = fvP st e := by
  have h' : r.toNat = fvP st e % 2 ^ 32 := h
  have := r.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem back_look {st : Store} {e d : Nat} {r : BitVec 32} (h : FvP st e d r) (h0 : r ≠ 0#32) (hle : fvP st e ≤ 2 ^ 32) :
    (BitVec.setWidth 64 r).toNat = fvP st e := by
  have h' : r.toNat = fvP st e % 2 ^ 32 := h
  have h1 : r.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by simpa using e))
  have := r.isLt
  rw [BitVec.toNat_setWidth]
  lia

/-- **The contract of `ib_fvr_go`** for the handles below `n`. -/
def fvrGoC (n : Nat) : Contract KWalk where
  pre x t := X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ KWalkCells t.regs.r14.toBitVec x.lim x.c ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := x.st.WF2 ∧ ArenaOK2 x.st x.ws ∧ t.regs.rdi.toBitVec.toNat < n ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ KWalkOK (FvQ x.st x.c.num) x
  post x t _ := ∃∗ c' : NumSt, ⌜KAfter (FvQ x.st x.c.num) x.c c'⌝ ∗
    (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ KWalkCells t.regs.r14.toBitVec x.lim c' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  res x t s := s.regs.rax.toBitVec.toNat = fvP x.st t.regs.rdi.toBitVec.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := KWalkAcc x t

def IsLP : NodeE → Prop
  | .letE .. | .proj .. => True
  | _ => False

def IsC3 : NodeE → Prop
  | .app .. | .lam .. | .forallE .. => True
  | _ => False

omit [XHost] in
theorem IsLP.comp {v : NodeE} (h : IsLP v) : IsComp v := by
  cases v <;> first | exact h | exact trivial

omit [XHost] in
theorem IsC3.comp {v : NodeE} (h : IsC3 v) : IsComp v := by
  cases v <;> first | exact h | exact trivial

inductive Cut
  | entry
  | memo (v : NodeE)
  | miss (w : NumSt) (i : Place) (v : NodeE)
  | proj (w : NumSt) (i : Place) (sn j y : Nat)
  | c3 (v : NodeE)
  | m3 (w : NumSt) (i : Place) (v : NodeE)
  | write (r : Nat) (w : NumSt) (i : Place)

/-- The facts of the entry `t` every cut carries. -/
def EntryOK (n : Nat) (x : KWalk) (t : MachineData) : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fvrGoC n).args x t ∧ (fvrGoC n).acc x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

def Probe (n : Nat) (x : KWalk) (t : MachineData) (v : NodeE) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    EntryOK n x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧
    x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v ∧ x.st.hasFV t.regs.rdi.toBitVec.toNat = true

def Hdr (x : KWalk) (t s : MachineData) : Prop := s.regs.rax.toBitVec = BitVec.setWidth 64 (x.ws.getD t.regs.rdi.toBitVec.toNat 0#32)

def AtPlace (x : KWalk) (w : NumSt) (i : Place) (s : MachineData) : Prop :=
  s.regs.rcx.toBitVec = i.off ∧ KAfter (FvQ x.st x.c.num) x.c w ∧ IsPlace i

def Frame (n : Nat) (x : KWalk) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbp.toBitVec = t.regs.rdi.toBitVec ∧
    s.regs.rbx = t.regs.rbx ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ EntryOK n x t ∧ x.st.hasFV t.regs.rdi.toBitVec.toNat = true

def EarlyMem (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (w : NumSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ KWalkCells t.regs.r14.toBitVec x.lim w ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

def FrameMem (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (w : NumSt) (i : Place) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ i.off) ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ KWalkCells t.regs.r14.toBitVec x.lim w ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat)) ∗ R)

def cuts (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_fvr_go" | .memo _ => "ib_fvr_go__memo" | .miss .. => "ib_fvr_go__miss"
    | .proj .. => "ib_fvr_go__proj" | .c3 _ => "ib_fvr_go__c3" | .m3 .. => "ib_fvr_go__m3"
    | .write .. => "ib_fvr_go__write"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fvrGoC n).args x t ∧
        (fvrGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8
    | .memo v => fun s => Probe n x t v s ∧ Hdr x t s ∧ IsLP v
    | .miss w i v => fun s => Probe n x t v s ∧ Hdr x t s ∧ IsLP v ∧ AtPlace x w i s
    | .c3 v => fun s => Probe n x t v s ∧ IsC3 v
    | .m3 w i v => fun s => Probe n x t v s ∧ IsC3 v ∧ AtPlace x w i s
    | .proj w i sn j y => fun s => Frame n x t s ∧ x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn j y) ∧
        KAfter (FvQ x.st x.c.num) x.c w ∧ IsPlace i
    | .write r w i => fun s => Frame n x t s ∧ s.regs.r12.toBitVec.toNat = r ∧
        r = fvP x.st t.regs.rdi.toBitVec.toNat ∧ KAfter (FvQ x.st x.c.num) x.c w ∧ IsPlace i
  mem
    | .entry | .memo _ | .c3 _ => fun _ => SepProp.Satisfies (EarlyMem x R ra t x.c)
    | .miss w _ _ | .m3 w _ _ => fun _ => SepProp.Satisfies (EarlyMem x R ra t w)
    | .proj w i _ _ _ => fun _ => SepProp.Satisfies (FrameMem x R ra t w i)
    | .write _ w i => fun _ => SepProp.Satisfies (FrameMem x R ra t w i)
  meas
    | .entry => fun _ => 4
    | .memo _ => fun _ => 3
    | .c3 _ => fun _ => 3
    | .miss .. => fun _ => 2
    | .m3 .. => fun _ => 2
    | .proj .. => fun _ => 1
    | .write .. => fun _ => 0

section
variable (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t s : MachineData) (w : NumSt) (i : Place) (v : NodeE) (sn j y r : Nat) (m : DataMem)

theorem cuts_pre_memo : (cuts n x R ra t).pre (.memo v) s = (Probe n x t v s ∧ Hdr x t s ∧ IsLP v) := rfl
theorem cuts_mem_memo : (cuts n x R ra t).mem (.memo v) s m = SepProp.Satisfies (EarlyMem x R ra t x.c) m := rfl
theorem cuts_pre_c3 : (cuts n x R ra t).pre (.c3 v) s = (Probe n x t v s ∧ IsC3 v) := rfl
theorem cuts_mem_c3 : (cuts n x R ra t).mem (.c3 v) s m = SepProp.Satisfies (EarlyMem x R ra t x.c) m := rfl
theorem cuts_pre_miss : (cuts n x R ra t).pre (.miss w i v) s = (Probe n x t v s ∧ Hdr x t s ∧ IsLP v ∧ AtPlace x w i s) := rfl
theorem cuts_mem_miss : (cuts n x R ra t).mem (.miss w i v) s m = SepProp.Satisfies (EarlyMem x R ra t w) m := rfl
theorem cuts_pre_m3 : (cuts n x R ra t).pre (.m3 w i v) s = (Probe n x t v s ∧ IsC3 v ∧ AtPlace x w i s) := rfl
theorem cuts_mem_m3 : (cuts n x R ra t).mem (.m3 w i v) s m = SepProp.Satisfies (EarlyMem x R ra t w) m := rfl
theorem cuts_pre_proj : (cuts n x R ra t).pre (.proj w i sn j y) s = (Frame n x t s ∧ x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn j y) ∧
    KAfter (FvQ x.st x.c.num) x.c w ∧ IsPlace i) := rfl
theorem cuts_mem_proj : (cuts n x R ra t).mem (.proj w i sn j y) s m = SepProp.Satisfies (FrameMem x R ra t w i) m := rfl
theorem cuts_pre_write : (cuts n x R ra t).pre (.write r w i) s = (Frame n x t s ∧ s.regs.r12.toBitVec.toNat = r ∧
    r = fvP x.st t.regs.rdi.toBitVec.toNat ∧ KAfter (FvQ x.st x.c.num) x.c w ∧ IsPlace i) := rfl
theorem cuts_mem_write : (cuts n x R ra t).mem (.write r w i) s m = SepProp.Satisfies (FrameMem x R ra t w i) m := rfl

end

abbrev FvrOwn (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  Own (Kraken.Labels.label! "wk_own_full") (FvQ x.st x.c.num) (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) x R ra t st

abbrev Fin (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW (fvrGoC n) FvrOwn 0 x R ra t st

abbrev Met (n : Nat) : Prop := MeetsW (fvrGoC n) FvrOwn 0 (Kraken.Labels.label! "ib_fvr_go")

/-! ## The returns -/

theorem post_intro {n : Nat} {x : KWalk} {t st : MachineData} (w : NumSt) (ha : KAfter (FvQ x.st x.c.num) x.c w) :
    (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ KWalkCells t.regs.r14.toBitVec x.lim w ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ⊢ (fvrGoC n).post x t st :=
  fun h hp => ⟨w, (pure_intro ha) h hp⟩

/-- **A return of `ib_fvr_go`**: what the outcome asks, from the cells after the walk. -/
theorem go_ret {n : Nat} {x : KWalk} {R : SepProp} {ra : Int64} {t st : MachineData} (w : NumSt)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (ha : KAfter (FvQ x.st x.c.num) x.c w)
    (hres : st.regs.rax.toBitVec.toNat = fvP x.st t.regs.rdi.toBitVec.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ KWalkCells t.regs.r14.toBitVec x.lim w ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    Fin n x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩)
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (post_intro (n := n) (st := st) w ha))) hm

/-- A give-up at `cl_exhausted` with `r14`, `r15`, DF and the kept fields as at the call. -/
theorem out_exh {n : Nat} {x : KWalk} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : m ⊨ anyHeap ∗ R) :
    Fin n x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inl (Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩)

omit [XHost] in
/-- `FrameMem` with the frame's words addressed from the stack pointer `r` inside the visit. -/
theorem frameMem_at {x : KWalk} {R : SepProp} {ra : Int64} {t : MachineData} {w : NumSt} {i : Place}
    {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 24#64) :
    FrameMem x R ra t w i = (((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((r + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (r ↦₆₄ i.off) ∗
      ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ KWalkCells t.regs.r14.toBitVec x.lim w ∗
        memRegion (r - 8#64) 8 ∗ memRegion x.lo ((r - 8#64).toNat - x.lo.toNat)) ∗ R)) := by
  have e1 : r + 8#64 = t.regs.rsp.toBitVec - 16#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 16#64 = t.regs.rsp.toBitVec - 8#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 = t.regs.rsp.toBitVec := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 8#64 = t.regs.rsp.toBitVec - 32#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, hr]; rfl

omit [XHost] in
theorem frameMem_ret {x : KWalk} {R : SepProp} {ra : Int64} {t : MachineData} {w : NumSt} {i : Place}
    {m : DataMem} (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) (h : m ⊨ FrameMem x R ra t w i) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗
      KWalkCells t.regs.r14.toBitVec x.lim w ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
  rw [area_top4 _ _ hlo]
  unfold FrameMem at h
  have h' := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) h
  xsep h'

end ConLecheX86.F2.Prove.F11.G0.FvarGo
