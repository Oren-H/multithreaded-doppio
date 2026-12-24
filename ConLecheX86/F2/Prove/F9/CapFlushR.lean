import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Extra
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.FlushIface
import ConLecheX86.Prove.F9.CapFlush
import ConLecheX86.F2.Prove.F9.FlushIfaceR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)
open ConLecheX86.Prove.F9.Decl (Iface Cells StackCells AccD DeclShape room stack_split grant_pad_call
  giveUpAt_of wpS_open1 cells_post)

namespace ConLecheX86.F2.Prove.F9.FlushR.Code

open ConLecheX86.Prove.F9.Flush
open ConLecheX86.F2.Prove.F9.FlushR (BndClearR flushCR)
open ConLecheX86.Prove.F9.Flush.Code (frame16 le_of_ult_false)

def code : Program := ⸨prog|
cap_flush:
  subq $8, %rsp
  callq cap_bvar_sweep
  callq cap_rehash
  callq cap_promote
  callq cap_zero_side
  movq 72(%r14), %rax
  cmpq 2056(%r14), %rax
  ja cl_exhausted
  movq 152(%r14), %rax
  cmpq 2064(%r14), %rax
  jb cl_exhausted
  movq 216(%r14), %rax
  cmpq 2072(%r14), %rax
  jb cl_exhausted
  movq 280(%r14), %rax
  cmpq 2080(%r14), %rax
  jb cl_exhausted
  movq 344(%r14), %rax
  cmpq 2088(%r14), %rax
  ja cl_exhausted
  addq $8, %rsp
  retq⸩

inductive Cut | entry

variable [XHost] (I : Iface) (F : FlushI I)

def cuts (x : LArgs I) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "cap_flush"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (flushCR I F).args x s ∧ (flushCR I F).acc x s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((Cells I x.S x.B x.d x.s x.g ∗ StackCells x.lo s.noMem) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (Q : Parts I F) (hc : Callees I F Q)
    (x : LArgs I) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts I F x R ra t).Region ((flushCR I F).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hal⟩ := hpre
  obtain ⟨h14, h15, hshape, hlok, hroom, htl⟩ := hargs
  obtain ⟨⟨hA, hwS, hwD, hwB⟩, harea⟩ := hacc
  simp only [room] at hroom
  have hr72 : X86WP.RdOK (s.regs.r14.toBitVec + 72#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 72 8 (by lia))
  have hr2056 : X86WP.RdOK (s.regs.r14.toBitVec + 2056#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 2056 8 (by lia))
  have hr152 : X86WP.RdOK (s.regs.r14.toBitVec + 152#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 152 8 (by lia))
  have hr2064 : X86WP.RdOK (s.regs.r14.toBitVec + 2064#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 2064 8 (by lia))
  have hr216 : X86WP.RdOK (s.regs.r14.toBitVec + 216#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 216 8 (by lia))
  have hr2072 : X86WP.RdOK (s.regs.r14.toBitVec + 2072#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 2072 8 (by lia))
  have hr280 : X86WP.RdOK (s.regs.r14.toBitVec + 280#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 280 8 (by lia))
  have hr2080 : X86WP.RdOK (s.regs.r14.toBitVec + 2080#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 2080 8 (by lia))
  have hr344 : X86WP.RdOK (s.regs.r14.toBitVec + 344#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 344 8 (by lia))
  have hr2088 : X86WP.RdOK (s.regs.r14.toBitVec + 2088#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 2088 8 (by lia))
  have hroom16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea16 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8) := by
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact harea.below hroom16
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8) := harea16.guard (by have := harea16.1; lia)
  have hroomC : x.lo.toNat + (4096 + 16) ≤ (s.regs.rsp.toBitVec - 8#64 - 8).toNat := by
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; lia)]
    simp only [BitVec.toNat_ofNat]; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 16) hroom16
  simp only [StackCells]
  rw [stack_split hroom16, frame16, ← h14]
  xrun hk
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  xcallHe hc.sweep with x (frame := F0)
  case hd => lia
  case hmem =>
    simp only [partC, CellsT, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero]
    rw [X86WP.Heap.pure_sepConj_of_true htl,
      show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← h14]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨h14, h15, hlok, hroomC⟩
  case hacc => exact ⟨⟨hA, hwS, hwD, hwB⟩, harea16⟩
  case hstk => exact hstk0
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 _
    simp only [partC]
    refine wpS_open1 (fun p1 hp1 => ?_)
    obtain ⟨hst1, hlo1⟩ := hp1
    xcallHe hc.rehash with ({ x with s := p1.1, g := p1.2 } : LArgs I) (frame := F1)
    case hd => lia
    case hmem =>
      simp only [partC, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs => exact ⟨h14, h15, hlo1, hroomC⟩
    case hacc => exact ⟨⟨hA, hwS, hwD, hwB⟩, harea16⟩
    case hstk => exact hstk0
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
      intro s2 _
      simp only [partC]
      refine wpS_open1 (fun p2 hp2 => ?_)
      obtain ⟨hst2, hlo2⟩ := hp2
      xcallHe hc.promote with ({ x with s := p2.1, g := p2.2 } : LArgs I) (frame := F2)
      case hd => lia
      case hmem =>
        simp only [partC, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xnormt
        xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs => exact ⟨h14, h15, hlo2, hroomC⟩
      case hacc => exact ⟨⟨hA, hwS, hwD, hwB⟩, harea16⟩
      case hstk => exact hstk0
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
      case hret =>
        intro s3 _
        simp only [partC]
        refine wpS_open1 (fun p3 hp3 => ?_)
        obtain ⟨hst3, hlo3⟩ := hp3
        xcallHe hc.zero with ({ x with s := p3.1, g := p3.2 } : LArgs I) (frame := F3)
        case hd => lia
        case hmem =>
          simp only [partC, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xnormt
          xent
        case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => rfl
        case hargs => exact ⟨h14, h15, hlo3, hroomC⟩
        case hacc => exact ⟨⟨hA, hwS, hwD, hwB⟩, harea16⟩
        case hstk => exact hstk0
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
        case hret =>
          intro s4 _
          simp only [partC]
          refine wpS_open1 (fun p hp => ?_)
          obtain ⟨hst4, hlo4⟩ := hp
          have hfl : F.Fl x.s x.g p.1 p.2 := Q.comp _ _ _ _ _ _ _ _ _ _ hst1 hst2 hst3 hst4
          simp only [Cells, F.v_bnd, BndCells]
          rw [← h14]
          xrun hk
          all_goals first
            | (xend
               exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14' h15' (by first | rfl | exact hdf) hkept,
                 by xdrop hm⟩)
            | skip
          have hclr : BndClearR (F.bnd s.regs.r14.toBitVec x.B p.1 p.2) := by
            refine ⟨le_of_ult_false ?_, le_of_ult_false ?_, le_of_ult_false ?_, le_of_ult_false ?_,
              le_of_ult_false ?_⟩ <;> assumption
          xend
          refine Or.inl ⟨rfl, ⟨?_, rfl, hsaved, ?_⟩, hkept, trivial⟩
          · first
              | (show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
              | (rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          apply sysv_ret_mem (by lia)
          simp only [flushCR]
          have hclr' : BndClearR (F.bnd x.S x.B p.1 p.2) := by rw [← h14]; exact hclr
          refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_left (cells_post I (T := StackCells x.lo t.noMem) ⟨hfl, hclr', hlo4, F.tiled_flush _ _ _ _ htl hfl⟩)))) ?_
          simp only [Cells, F.v_bnd, BndCells, StackCells]
          rw [← h14, ← hsp, stack_split hroom16, frame16, memRegion_zero]
          simp only [StackCells, callEntry, Reg64s.get64, Reg64s.set64] at hm
          try rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
          xnorm_at hm
          xsep hm

/-- **`cap_flush` meets `flushCR I F`** in the knot's form, on every host that holds its code (at any placement
`k`) and whose four parts meet their contracts (`Callees I F Q`), for every view `I` and flush `F`. -/
theorem capFlush_meets_code {k : Nat} (hk : XInfixAt code k) (Q : Parts I F) (hc : Callees I F Q) :
    (flushCR I F).Meets 0 (Kraken.Labels.label! "cap_flush") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts I F x R ra t).runs_label (fun | .entry => r_entry I F hk Q hc x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

end ConLecheX86.F2.Prove.F9.FlushR.Code
