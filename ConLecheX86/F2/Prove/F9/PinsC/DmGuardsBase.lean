import ConLecheX86.Prove.F9.PinsC.DmGuardsBase
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.PinTermGuard
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Decl (stack_split frame32)

namespace ConLecheX86.F2.Prove.F9.PinsC.DmBase
export ConLecheX86.Prove.F9.PinsC.DmBase (b_false b_true zext32_toNat)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

/-! ## The ghost steps -/

theorem step_refl {T : Tables2} (x : QX T) : CheckStep x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl⟩

theorem step_trans {T : Tables2} {x y z : QX T} (h1 : CheckStep x y) (h2 : CheckStep y z) : CheckStep x z := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8,
    b9.trans a9, Nat.le_trans b10 a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14⟩

theorem crM_congr {T : Tables2} {x y : QX T} (hs : y.st = x.st) (hv : y.V = x.V) (h : Handle) :
    crM y h = crM x h := by
  unfold crM litN litS; rw [hs, hv]

theorem crM_step {T : Tables2} {x y : QX T} (h : CheckStep x y) (e : Handle) : crM y e = crM x e :=
  crM_congr h.2.2.1 h.2.2.2.2.2.1 e

/-! ## A Bool answer in `rax` (`testl %eax, %eax`) -/

variable [XHost]

theorem qacc_step {T : Tables2} {x y : QX T} (h : CheckStep x y) (ha : QAcc x) : QAcc y := by
  obtain ⟨hS, hB, -, hi, ht, -, -, he, hh, -, -, hw, -⟩ := h
  unfold QAcc; rw [hS, hB, hi, ht, he, hh, hw]; exact ha

/-! ## The return -/

/-- **A return of a `qC` function** whose frame is three pushes and one call's return cell: the registers of the
return, the model's answer `b` in `rax`, the memory at the `ret` (the cells at the ghost `y` of a `CheckStep`, the
three saved words, the call's return cell, the rest of the area, the extra cells, the frame). -/
theorem qc_ret {α : Type} {T : Tables2} {sig : QSig T α} {m : QX T → α → Option Bool} {c : QArgs T α}
    {R : SepProp} {ra : Int64} {t st : MachineData} {y : QX T} {b : Bool} {v1 v2 v3 : BitVec 64}
    (hroom : c.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hstep : CheckStep c.x y) (hrep : QRep y)
    (hb : m c.x c.a = some b) (hrax : resB b st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v1) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ v2) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ v3) ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion c.x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - c.x.lo.toNat) ∗ ((QCells y ∗ sig.xcells c.a) ∗ R)) :
    (qC sig m).Outcome 0 c R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hb, hrax⟩⟩
  apply sysv_ret_mem (by lia)
  simp only [qC, MachineData.noMem]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (fun m' hm' => ⟨y, pure_intro ⟨hstep, hrep⟩ m' hm'⟩)))) ?_
  rw [stack_split hroom, frame32, memRegion_zero]
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
  xsep hm'

/-- `qc_ret` with the memory in a loop head's form: the stack pointer `r` there is the entry's less the three pushes
(`r + 24 = rsp`). -/
theorem qc_ret24 {α : Type} {T : Tables2} {sig : QSig T α} {m : QX T → α → Option Bool} {c : QArgs T α}
    {R : SepProp} {ra : Int64} {t st : MachineData} {y : QX T} {b : Bool} {v1 v2 v3 r : BitVec 64}
    (hr : r + 24#64 = t.regs.rsp.toBitVec) (hroom : c.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = r + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hstep : CheckStep c.x y) (hrep : QRep y)
    (hb : m c.x c.a = some b) (hrax : resB b st)
    (hm : st.dmem ⊨ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ v1) ∗ ((r + 8#64) ↦₆₄ v2) ∗ (r ↦₆₄ v3) ∗
      memRegion (r - 8#64) 8 ∗ memRegion c.x.lo ((r - 8#64).toNat - c.x.lo.toNat) ∗
      ((QCells y ∗ sig.xcells c.a) ∗ R)) :
    (qC sig m).Outcome 0 c R ra t ⟨st, ra⟩ := by
  have e1 : t.regs.rsp.toBitVec - 8#64 = r + 16#64 := by rw [← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = r + 8#64 := by rw [← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = r := by rw [← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : t.regs.rsp.toBitVec - 32#64 = r - 8#64 := by rw [← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine qc_ret (v1 := v1) (v2 := v2) (v3 := v3) hroom (by rw [hrsp, ← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept hstep hrep hb
    hrax ?_
  rw [e1, e2, e3, e4, ← hr]; exact hm

end ConLecheX86.F2.Prove.F9.PinsC.DmBase
