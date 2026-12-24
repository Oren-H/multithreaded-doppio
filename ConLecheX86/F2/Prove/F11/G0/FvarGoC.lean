import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.FvarModel
import ConLecheX86.F2.Prove.F11.WalkArena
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

variable [XHost]

/-- **The contract of `ib_fvr_go`** for the handles below `n`. -/
def fvrGoC (n : Nat) : Contract WalkArgs where
  pre x t := X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗
    WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.mws ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := x.st.WF2 ∧ ArenaOK2 x.st x.ws ∧ t.regs.rdi.toBitVec.toNat < n ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ WalkOK (FvSlot x.st) fvKind x ∧
    t.regs.rbx.toBitVec = x.wbase + 7340032#64
  post x t _ := ∃∗ mws' : List (BitVec 64),
    ⌜WalkAfter (FvSlot x.st) fvKind x mws'⌝ ∗
    (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  res x t s := s.regs.rax.toBitVec.toNat = fvP x.st t.regs.rdi.toBitVec.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := WalkAcc x t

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
  | miss (v : NodeE)
  | proj (sn i y : Nat)
  | c3 (v : NodeE)
  | m3 (v : NodeE)
  | write (r : Nat) (mws' : List (BitVec 64))

/-- The facts of the entry `t` every cut carries. -/
def EntryOK (n : Nat) (x : WalkArgs) (t : MachineData) : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fvrGoC n).args x t ∧ (fvrGoC n).acc x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

def Probe (n : Nat) (x : WalkArgs) (t : MachineData) (v : NodeE) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    EntryOK n x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧
    s.regs.rax.toBitVec = BitVec.setWidth 64 (x.ws.getD t.regs.rdi.toBitVec.toNat 0#32) ∧
    x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v ∧ x.st.hasFV t.regs.rdi.toBitVec.toNat = true

/-- The registers inside a compound visit (three words pushed: `rbp`, `r12`, the alignment word): `rsp` 24 below the
entry's, `rbp` = the handle, the callee-saved registers but `rbp r12` as at the entry. -/
def Frame (n : Nat) (x : WalkArgs) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbp.toBitVec = t.regs.rdi.toBitVec ∧
    s.regs.rbx = t.regs.rbx ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ EntryOK n x t ∧ x.st.hasFV t.regs.rdi.toBitVec.toNat = true

/-- The memory inside a compound visit: the return cell, the caller's `rbp` and `r12`, the alignment word, the arena,
the walk words with the area `mws'`, the callee's return cell and the stack area below it, the caller's frame `R`. -/
def FrameMem (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (mws' : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat)) ∗ R)

/-- The area after a part of the visit: what `WalkAfter` asks, for the area `mws'`. -/
abbrev AreaOK (x : WalkArgs) (mws' : List (BitVec 64)) : Prop := WalkAfter (FvSlot x.st) fvKind x mws'

def cuts (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_fvr_go" | .memo _ => "ib_fvr_go__memo" | .miss _ => "ib_fvr_go__miss"
    | .proj .. => "ib_fvr_go__proj" | .c3 _ => "ib_fvr_go__c3" | .m3 _ => "ib_fvr_go__m3"
    | .write .. => "ib_fvr_go__write"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fvrGoC n).args x t ∧
        (fvrGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8
    | .memo v => fun s => Probe n x t v s ∧ IsLP v
    | .miss v => fun s => Probe n x t v s ∧ IsLP v
    | .c3 v => fun s => Probe n x t v s ∧ IsC3 v
    | .m3 v => fun s => Probe n x t v s ∧ IsC3 v
    | .proj sn i y => fun s => Frame n x t s ∧ x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i y)
    | .write r mws' => fun s => Frame n x t s ∧ s.regs.r12.toBitVec.toNat = r ∧
        r = fvP x.st t.regs.rdi.toBitVec.toNat ∧ AreaOK x mws' ∧
        (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v)
  mem
    | .entry | .memo _ | .miss _ | .c3 _ | .m3 _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((fvrGoC n).pre x t.noMem ∗ R))
    | .proj .. => fun _ => SepProp.Satisfies (FrameMem x R ra t x.mws)
    | .write _ mws' => fun _ => SepProp.Satisfies (FrameMem x R ra t mws')
  meas
    | .entry => fun _ => 4
    | .memo _ => fun _ => 3
    | .c3 _ => fun _ => 3
    | .miss _ => fun _ => 2
    | .m3 _ => fun _ => 2
    | .proj .. => fun _ => 1
    | .write .. => fun _ => 0

/-! ## The returns -/

theorem post_intro {n : Nat} {x : WalkArgs} {t st : MachineData} (mws' : List (BitVec 64)) (ha : AreaOK x mws') :
    (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ⊢ (fvrGoC n).post x t st :=
  fun h hp => ⟨mws', (pure_intro ha) h hp⟩

/-- **A return of `ib_fvr_go`**: what the outcome asks, from the cells after the walk. -/
theorem go_ret {n : Nat} {x : WalkArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (mws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (ha : AreaOK x mws')
    (hres : st.regs.rax.toBitVec.toNat = fvP x.st t.regs.rdi.toBitVec.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (fvrGoC n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (post_intro (n := n) (st := st) mws' ha))) hm

/-- The area unchanged: `WalkAfter` at the entry's area. -/
theorem area_same {x : WalkArgs} (hw : WalkOK (FvSlot x.st) fvKind x) : AreaOK x x.mws :=
  ⟨hw.1, hw.2.1, hw.2.2.1, fun j _ _ => LiveFrom.refl j x.gen x.mws⟩

/-- A give-up at `cl_exhausted` with `r14`, `r15`, DF and the kept fields as at the call. -/
theorem out_exh {n : Nat} {x : WalkArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : m ⊨ anyHeap ∗ R) :
    (fvrGoC n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

omit [XHost] in
/-- `FrameMem` with the frame's words addressed from the stack pointer `r` inside the visit. -/
theorem frameMem_at {x : WalkArgs} {R : SepProp} {ra : Int64} {t : MachineData} {mws' : List (BitVec 64)}
    {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 24#64) :
    FrameMem x R ra t mws' = (((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((r + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion r 8 ∗
      ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗
        memRegion (r - 8#64) 8 ∗ memRegion x.lo ((r - 8#64).toNat - x.lo.toNat)) ∗ R)) := by
  have e1 : r + 8#64 = t.regs.rsp.toBitVec - 16#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 16#64 = t.regs.rsp.toBitVec - 8#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 = t.regs.rsp.toBitVec := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 8#64 = t.regs.rsp.toBitVec - 32#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, hr]; rfl

omit [XHost] in
/-- At the return: the two pushed words, the alignment word and the callee's return cell go back into the area. -/
theorem frameMem_ret {x : WalkArgs} {R : SepProp} {ra : Int64} {t : MachineData} {mws' : List (BitVec 64)}
    {m : DataMem} (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) (h : m ⊨ FrameMem x R ra t mws') :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗
      WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
  rw [area_top4 _ _ hlo]
  unfold FrameMem at h
  have h' := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) h
  xsep h'

omit [XHost] in
theorem area_trans {x : WalkArgs} {m1 m2 : List (BitVec 64)}
    (h1 : AreaOK x m1) (h2 : AreaOK { x with mws := m1 } m2) : AreaOK x m2 :=
  ⟨h2.1, h2.2.1, h2.2.2.1, fun j hj hk => LiveFrom.trans (h1.2.2.2 j hj hk) (h2.2.2.2 j hj hk)⟩

omit [XHost] in
theorem area_ok {x : WalkArgs} {m1 : List (BitVec 64)}
    (hx : WalkOK (FvSlot x.st) fvKind x) (h1 : AreaOK x m1) : WalkOK (FvSlot x.st) fvKind { x with mws := m1 } :=
  ⟨h1.1, h1.2.1, h1.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩

omit [XHost] in
theorem area_put {x : WalkArgs} {m : List (BitVec 64)} (h : AreaOK x m) {i : Nat} (hi : i < kSlots)
    {key : BitVec 64} {res : BitVec 32} (hp : FvSlot x.st key res) :
    AreaOK x (wPut m (kslot fvKind i) key x.gen res) := by
  obtain ⟨hl, hm, hs, hlv⟩ := h
  have hj : 2 * kslot fvKind i + 1 < m.length := by rw [hl]; simp only [kslot, kSlots, aWords, kWords, fvKind] at *; lia
  refine ⟨by rw [length_wPut]; exact hl, memo_put hm hl (by decide) hi hp, stamps_put hs _ hj key res, ?_⟩
  intro j hj16 hjk
  exact LiveFrom.put_ne (hlv j hj16 hjk) hjk hi key x.gen res

end ConLecheX86.F2.Prove.F11.G0.FvarGo
