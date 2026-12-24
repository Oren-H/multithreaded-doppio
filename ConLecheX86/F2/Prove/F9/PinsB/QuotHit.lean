import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.PinsB.QuotLink
import ConLecheX86.Prove.F9.LpsNodup
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinEqCode2
import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsB.QuotHit

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Model.Builtin (cBIH rdS)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.F1.Decl (quotCode u32At lpsWords LpsAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsB.QuotHit
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F9.PinsB.QuotHit (QA code w32_split w64_split drop4 drop1 mr_split8 region64 rec_bound fc_close cnt_val cnt32 cmp32 mapM_of_getElem lpH lpH_length lpH_get lpH_names)

variable [XHost]

/-! ## The contract of `quot_hit_at` -/

/-- The signature: `rdi` = the pinned record (`S + 8192 + 4 b`), `rsi` = the name, `rdx` = the list, `rcx` = the
type; 64 bytes of stack (four pushes, the 24-byte map block, a return cell). -/
def hitSig : PSig QA where
  regs x a t := t.regs.rdi.toBitVec = x.S + BitVec.ofNat 64 (8192 + 4 * a.b) ∧
    t.regs.rsi.toBitVec.toNat = a.cv.name ∧ t.regs.rdx.toBitVec = a.L.addr ∧
    t.regs.rcx.toBitVec.toNat = a.cv.type ∧ CvA.ok x.st ⟨a.L, a.cv⟩ ∧ (recG gH a.b = some a.pin ∧ a.pin.toConstantVal.type.hasFvar = false)
  xcells a := a.L.cells
  xacc a := a.L.acc
  need := 64

/-- **The contract of `quot_hit_at`**: `rax` = `quotPinHitAtH st pin cv` (1 or 0). -/
def hitC : Contract (CArgs QA) := pC hitSig (fun x a => quotPinHitAtH x.st a.pin a.cv)

inductive Cut | entry

def cuts (x : CArgs QA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "quot_hit_at"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ hitC.args x s ∧ hitC.acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (hitC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- The contract's `pre`, unfolded, the H area and the list split at the cells the code reads. -/
theorem hit_pre (x : CArgs QA) (t : MachineData) (P Q : BitVec 64)
    (hP : P = x.x.S + 8192#64 + BitVec.ofNat 64 (4 * x.a.b)) (hQ : Q = x.a.L.lb + BitVec.ofNat 64 (8 * x.a.L.o))
    (hb : x.a.b ≤ x.x.hs.length) (ho : x.a.L.o ≤ x.a.L.lw.length) :
    hitC.pre x t = (StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S x.x.f ∗
      LimitCell x.x.S x.x.lim ∗ X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) (x.x.hs.take x.a.b) ∗
      X86WP.Heap.pointsToWords32 P (x.x.hs.drop x.a.b)) ∗
      ((x.a.L.lb ↦₆₄* x.a.L.lw.take x.a.L.o) ∗ (Q ↦₆₄* x.a.L.lw.drop x.a.L.o)) ∗
      memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) := by
  show (PCells x.x x.x.f ∗ x.a.L.cells ∗ _) = _
  simp only [PCells, HCells, LList.cells]
  rw [w32_split _ _ _ hb, w64_split _ _ _ ho, ← hP, ← hQ]

/-- **A return** of `quot_hit_at`: the model's answer `b` in `rax`, the entry's memory handed back. -/
theorem hit_ret {x : CArgs QA} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (b : Bool)
    (hb : quotPinHitAtH x.x.st x.a.pin x.a.cv = some b)
    (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (hitC.pre x t.noMem ∗ R)) :
    hitC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hb, hres⟩⟩
  apply sysv_ret_mem (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  refine entails_trans ?_ (sepExists_intro x.x.f)
  exact pure_intro (Nat.le_refl _)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hN : LpsNodup.lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (x : CArgs QA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (hitC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hok, hrec⟩, hrep, hneed⟩,
    ⟨⟨hsacc, heacc, hhacc⟩, hLacc, hsa⟩⟩ := hpre
  simp only [hitC, pC, hitSig, MachineData.noMem] at hneed hdi hsi hdx hcx hok hrec hLacc
  obtain ⟨⟨hlps, hlb, hlw⟩, hn32, ht32, v, hv⟩ := hok
  have hlen : x.x.hs.length = 4096 := hrep.pins.1
  have hbd := rec_bound hrec.1
  have hpin := hrep.pins.recAt hrec.1 (.inr hrec.2)
  have hP : s.regs.rdi.toBitVec = x.x.S + 8192#64 + BitVec.ofNat 64 (4 * x.a.b) := by
    rw [hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hQ : s.regs.rdx.toBitVec = x.a.L.lb + BitVec.ofNat 64 (8 * x.a.L.o) := hdx
  have ho : x.a.L.o ≤ x.a.L.lw.length := by have := hlps.1; simp only [lpsWords] at this; lia
  rw [hit_pre x t.noMem _ _ hP hQ (by simp only [cBIH] at hbd; lia) ho]
  rw [← hsp]
  rw [stack_split x.x.lo s.regs.rsp.toBitVec 64 (by lia), region64]
  have hst : StackAt 64 s.regs.rsp.toBitVec := hsa.guard (by lia)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  obtain ⟨hrd64, hwr64⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw40 : WrOK (s.regs.rsp.toBitVec - 40#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw48 : WrOK (s.regs.rsp.toBitVec - 48#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw56 : WrOK (s.regs.rsp.toBitVec - 56#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw64 : WrOK (s.regs.rsp.toBitVec - 64#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  rw [hlen] at hhacc
  have hrP (j : Nat) (hj : j + 4 ≤ 4 * (4096 - x.a.b)) : RdOK (s.regs.rdi.toBitVec + BitVec.ofNat 64 j) 4 := by
    rw [hP, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact hhacc.sub _ 4 (by simp only [cBIH] at hbd; lia)
  have hr4 : RdOK (s.regs.rdi.toBitVec + 4#64) 4 := hrP 4 (by simp only [cBIH] at hbd; lia)
  have hr8 : RdOK (s.regs.rdi.toBitVec + 8#64) 4 := hrP 8 (by simp only [cBIH] at hbd; lia)
  have hr12 : RdOK (s.regs.rdi.toBitVec + 12#64) 4 := hrP 12 (by simp only [cBIH] at hbd; lia)
  have hrC : RdOK s.regs.rdx.toBitVec 4 := by
    rw [hQ]; exact hLacc.sub _ 4 (by have := hlps.1; simp only [lpsWords] at this; lia)
  have hDL : 3 < (List.drop x.a.b x.x.hs).length := by
    rw [List.length_drop, hlen]; simp only [cBIH] at hbd; lia
  have hDW : 0 < (List.drop x.a.L.o x.a.L.lw).length := by
    rw [List.length_drop]; have := hlps.1; simp only [lpsWords] at this; lia
  have hb4 : x.a.b + 4 ≤ x.x.hs.length := by rw [hlen]; simp only [cBIH] at hbd; lia
  have hb0 : x.a.b ≤ x.x.hs.length := by lia
  have ho1 : x.a.L.o < x.a.L.lw.length := by rw [List.length_drop] at hDW; lia
  rw [drop4 _ _ _ hb4, drop1 _ _ _ ho1]
  xrun hk
  xcallHe hN with (⟨x.a.L.lb, x.a.L.lw, x.a.L.o, x.a.cv.lps⟩ : LpsNodup.Args) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [LpsNodup.lpsNodupC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [← drop1 _ _ _ (by rw [List.length_drop] at hDW; lia), hQ, ← w64_split _ _ _ ho]
    rw [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [LpsNodup.lpsNodupC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨by rw [hQ], cnt_val hlps.2.1, hlps.2.2, hlps.1, hlw⟩
  case hacc =>
    simp only [LpsNodup.lpsNodupC, callEntry, MachineData.noMem]
    exact hLacc
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 56#64 - 8)
    rw [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    refine ⟨?_, ?_⟩ <;> simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, Nat.zero_add]
    · exact RdOK.of_wr hw64
    · exact hw64
  case hend =>
    intro ra' a' s' hends hm'
    exact hends.elim
  case hret =>
    intro s1 hres1
    simp only [LpsNodup.lpsNodupC] at hres1
    obtain ⟨hax0, hun1⟩ := hres1
    have hax1 : s1.regs.rax.toBitVec = (if nodupH x.a.cv.lps then 1#64 else 0#64) := hax0
    have hnd : (BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32) ↔ nodupH x.a.cv.lps = false := by
      rw [hax1]; cases nodupH x.a.cv.lps <;> decide
    xrun hk
    ·
      rename_i hnz
      have hnd1 : nodupH x.a.cv.lps = true := by
        rw [beq_eq_false_iff_ne] at hnz
        cases h : nodupH x.a.cv.lps
        · exact absurd (hnd.mpr h) hnz
        · rfl
      have hcntP : (x.x.hs.getD (x.a.b + 3) 0#32).toNat = x.a.pin.toConstantVal.levelParams.length := hpin.2.2.1
      xcallHe hE with (⟨x.x.S, x.x.B, x.x.st, x.x.img.us, x.x.hs, x.a.L.lb, x.a.L.lw, s.regs.rsp.toBitVec - 56#64,
          x.a.b + 4, x.a.L.o, lpH x.x.hs x.a.b x.a.cv.lps.length, x.a.cv.lps,
          x.a.pin.toConstantVal.levelParams, v.levelParams, x.x.lo, x.x.lim, x.a.cv.type,
          (x.x.hs.getD (x.a.b + 2) 0#32).toNat, v.type, x.a.pin.toConstantVal.type⟩ : ConLecheX86.F2.Prove.F9.PinEq.PArgs Expr)
          (frame := F2)
      case hd => decide
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F9.PinEq.eqeC, ConLecheX86.F2.Prove.F9.PinEq.pinC, ConLecheX86.F2.Prove.F9.PinEq.PCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64, LpsNodup.lpsNodupC, StoreCells2, LimitCell]
        have hA : x.x.S + 8192#64 + BitVec.ofNat 64 (4 * x.a.b) + 16#64 =
            x.x.S + 8192#64 + BitVec.ofNat 64 (4 * (x.a.b + 4)) := by
          rw [BitVec.add_assoc (x.x.S + 8192#64), show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
            BitVec.ofNat_add_ofNat, show 4 * x.a.b + 16 = 4 * (x.a.b + 4) by lia]
        have hB : x.a.L.lb + BitVec.ofNat 64 (8 * x.a.L.o) + 4#64 = x.a.L.lb + BitVec.ofNat 64 (8 * x.a.L.o + 4) := by
          rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]
        rw [← drop4 _ _ _ hb4, hP, ← w32_split _ _ _ hb0, hA, hQ, hB, lpH_length, ← cnt_val hlps.2.1]
        rw [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero]
        xnormt
        xent
      case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.F9.PinEq.eqeC, ConLecheX86.F2.Prove.F9.PinEq.pinC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        have hdv := decCV_iff.mp hv
        have hcl : x.a.cv.lps.length = x.a.pin.toConstantVal.levelParams.length := by
          rw [← hcntP, ← cnt32 hlps.2.1]
          exact congrArg BitVec.toNat ‹BitVec.setWidth 32 (x.a.L.lw.getD x.a.L.o 0#64) = x.x.hs.getD (x.a.b + 3) 0#32›
        have hbd' : x.a.b + 4 + x.a.cv.lps.length ≤ 4096 := by rw [hcl]; simpa only [cBIH] using hbd
        refine ⟨h14, h15, trivial, hcx, ?_, hrep.img.wf2, hrep.img.arena, ?_, hdv.2.2, hpin.2.1, ?_⟩
        · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.x.hs.getD (x.a.b + 2) 0#32).isLt; lia)]
        · refine ⟨fun j hj => (lpH_get _ _ _ j hj).symm, ?_, by rw [hlen]; lia, (lpH_length _ _ _).symm,
            fun j hj => hlps.2.2 j hj, ?_, Nat.lt_of_lt_of_le hlw (by decide), ?_, hdv.2.1⟩
          · rw [lpH_length, hlen]; exact hbd'
          · have := hlps.1; simp only [lpsWords] at this; lia
          · rw [hcl]; exact lpH_names hpin
        · have := hrep.slack; simp only [cSlack] at this; lia
      case hacc =>
        simp only [ConLecheX86.F2.Prove.F9.PinEq.eqeC, ConLecheX86.F2.Prove.F9.PinEq.pinC, callEntry, MachineData.noMem]
        refine ⟨hsacc.2.1, by rw [hlen]; exact hhacc, hLacc, ?_, ?_, ?_⟩
        · exact (RdOK.of_wr hsacc.1).sub 56 8 (by lia)
        · have h := hrd64.sub 8 24 (by lia)
          rwa [show s.regs.rsp.toBitVec - 64#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
        · have h := hsa.below (n := 64) (by lia)
          rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 56#64 - 8)
        rw [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
        · exact RdOK.of_wr hw64
        · exact hw64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
      case hret =>
        intro s2 hres2
        simp only [ConLecheX86.F2.Prove.F9.PinEq.eqeC, ConLecheX86.F2.Prove.F9.PinEq.pinC] at hres2
        obtain ⟨hax2, hun2⟩ := hres2
        xrun hk
        xend
        simp only [ConLecheX86.F2.Prove.F9.PinEq.eqeC, ConLecheX86.F2.Prove.F9.PinEq.pinC, ConLecheX86.F2.Prove.F9.PinEq.PCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64] at hm
        rw [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
        refine hit_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept _ ?_ hax2 ?_
        · rw [hit_link hrep.img.wf hpin hv]
          have hnm : (x.a.cv.name == (x.x.hs.getD (x.a.b + 1) 0#32).toNat) = true := by
            rw [beq_iff_eq]
            exact (cmp32 hsi hn32).mp ‹BitVec.setWidth 32 s.regs.rsi.toBitVec = x.x.hs.getD (x.a.b + 1) 0#32›
          have hc : (x.a.cv.lps.length == (x.x.hs.getD (x.a.b + 3) 0#32).toNat) = true := by
            rw [beq_iff_eq, ← cnt32 hlps.2.1,
              ‹BitVec.setWidth 32 (x.a.L.lw.getD x.a.L.o 0#64) = x.x.hs.getD (x.a.b + 3) 0#32›]
          simp only [hitB, hnm, hc, hnd1, Bool.true_and]
        · show _ ⊨ _ ∗ (PCells x.x x.x.f ∗ x.a.L.cells ∗ _) ∗ R
          simp only [PCells, HCells, LList.cells, MachineData.noMem, StoreCells2, LimitCell]
          rw [← hsp]
          refine Satisfies.mono (entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
            (sepConj_mono_right (fc_close x.x.lo s.regs.rsp.toBitVec (by lia)
              ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ (x.a.L.lb + BitVec.ofNat 64 (8 * x.a.L.o + 4)))
              ((s.regs.rsp.toBitVec - 48#64) ↦₆₄ (x.x.S + 8192#64 + BitVec.ofNat 64 (4 * (x.a.b + 4))))
              ((s.regs.rsp.toBitVec - 56#64) ↦₆₄ BitVec.ofNat 64 (lpH x.x.hs x.a.b x.a.cv.lps.length).length)
              (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)
              s.regs.rbx.toBitVec s.regs.rbp.toBitVec s.regs.r12.toBitVec s.regs.r13.toBitVec)))))) hm
          xnormt
          xent
    ·
      rename_i hz _
      have hnd0 := hnd.mp hz
      xend
      rw [← drop4 _ _ _ hb4, hP, ← w32_split _ _ _ hb0] at hm
      simp only [LpsNodup.lpsNodupC] at hm
      refine hit_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept false ?_ rfl ?_
      · rw [hit_link hrep.img.wf hpin hv, Option.some.injEq]
        simp only [hitB, hnd0, Bool.and_false, Bool.false_and]
      · have hm2 : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
            (((((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
              ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
              ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
              ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
              memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗
              memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗
              memRegion x.x.lo ((s.regs.rsp.toBitVec - 64#64).toNat - x.x.lo.toNat)) ∗
            ((StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S x.x.f ∗ LimitCell x.x.S x.x.lim ∗
              X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs) ∗ (x.a.L.lb ↦₆₄* x.a.L.lw))) ∗ R) := by
          xsep hm
        have hm3 := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
          (fc_close x.x.lo s.regs.rsp.toBitVec (by lia) _ _ _ (entails_refl _) (entails_refl _) (entails_refl _)
            _ _ _ _)))) hm2
        show _ ⊨ _ ∗ (PCells x.x x.x.f ∗ x.a.L.cells ∗ _) ∗ R
        simp only [PCells, HCells, LList.cells, MachineData.noMem]
        rw [← hsp]
        xsep hm3
  all_goals
    xend
    rw [← region64, ← stack_split x.x.lo s.regs.rsp.toBitVec 64 (by lia),
      ← drop4 _ _ _ (by simp only [cBIH] at hbd; lia), ← drop1 _ _ _ (by rw [List.length_drop] at hDW; lia)] at hm
    refine hit_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept false ?_ rfl ?_
    · rw [hit_link hrep.img.wf hpin hv, Option.some.injEq]
      first
        | (have hnm : (x.a.cv.name == (x.x.hs.getD (x.a.b + 1) 0#32).toNat) = false := by
             rw [beq_eq_false_iff_ne]; intro h
             have h2 := ‹(BitVec.setWidth 32 s.regs.rsi.toBitVec == x.x.hs.getD (x.a.b + 1) 0#32) = false›
             rw [beq_eq_false_iff_ne] at h2
             exact h2 ((cmp32 hsi hn32).mpr h)
           simp only [hitB, hnm, Bool.false_and])
        | (have hc : (x.a.cv.lps.length == (x.x.hs.getD (x.a.b + 3) 0#32).toNat) = false := by
             rw [beq_eq_false_iff_ne]; intro h
             have h2 := ‹(BitVec.setWidth 32 (x.a.L.lw.getD x.a.L.o 0#64) == x.x.hs.getD (x.a.b + 3) 0#32) = false›
             rw [beq_eq_false_iff_ne] at h2
             exact h2 (BitVec.eq_of_toNat_eq (by rw [cnt32 hlps.2.1, h]))
           simp only [hitB, hc, Bool.false_and, Bool.and_false])
    · rw [hit_pre x t.noMem _ _ hP hQ (by simp only [cBIH] at hbd; lia) ho]
      simpa only [MachineData.noMem, hsp] using hm

theorem hit_meets_code {k : Nat} (hk : XInfixAt code k)
    (hN : LpsNodup.lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    hitC.Meets 0 (Kraken.Labels.label! "quot_hit_at") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hN hE x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F9.PinsB.QuotHit
