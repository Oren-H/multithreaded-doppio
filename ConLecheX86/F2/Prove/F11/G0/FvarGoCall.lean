import ConLecheX86.F2.Prove.F11.G0.FvarGo
import ConLecheX86.Prove.F11.G0.FvarGoCall
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar ConLecheX86.Prove.F11.G0.FvarGo

open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP nKey nRes numW wpS_nload)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says Memo KLookRuns putK wpS_ask0 wpS_putK wpS_lookK)

open ConLecheX86.F2.Prove.Walk.Whole (wpS_callW)

variable [XHost]

/-- The memory inside a visit, with the visit's stack pointer `S` (= the entry's less 24). -/
def CallMem (S P12 Pbp Pcx B T : BitVec 64) (x : KWalk) (R : SepProp) (ra : Int64) (w : NumSt) :
    SepProp :=
  ((S + 24#64) ↦₆₄ ra.toBitVec) ∗ ((S + 16#64) ↦₆₄ Pbp) ∗ ((S + 8#64) ↦₆₄ P12) ∗ (S ↦₆₄ Pcx) ∗
    ((X86WP.Heap.pointsToWords32 B x.ws ∗ KWalkCells T x.lim w ∗ memRegion (S - 8#64) 8 ∗
      memRegion x.lo ((S - 8#64).toNat - x.lo.toNat)) ∗ R)

omit [XHost] in
theorem frameMem_call {x : KWalk} {R : SepProp} {ra : Int64} {t : MachineData} {w : NumSt} {i : Place}
    {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 24#64) :
    FrameMem x R ra t w i = CallMem r t.regs.r12.toBitVec t.regs.rbp.toBitVec i.off t.regs.r15.toBitVec
      t.regs.r14.toBitVec x R ra w := by
  rw [frameMem_at hr]; rfl

omit [XHost] in
theorem words_up {lo S a b c d : BitVec 64} {R : SepProp} (hlo : lo.toNat + 8 ≤ S.toNat) (hS : S.toNat + 24 < 2 ^ 64) :
    memRegion lo (S.toNat - lo.toNat) ∗ (((S + 24#64) ↦₆₄ d) ∗ ((S + 16#64) ↦₆₄ a) ∗ ((S + 8#64) ↦₆₄ b) ∗ (S ↦₆₄ c) ∗ R) ⊢
      ((S + 24#64) ↦₆₄ d) ∗ memRegion lo ((S + 24#64).toNat - lo.toNat) ∗ R := by
  have hn : (S + 24#64).toNat = S.toNat + 24 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have h1 := memRegion_split_below (lo := lo) (r := S) (n := 8) hlo
  have h2 := area_top4 lo (S + 24#64) (by rw [hn]; lia)
  have e1 : S + 24#64 - 8#64 = S + 16#64 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e2 : S + 24#64 - 16#64 = S + 8#64 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e3 : S + 24#64 - 24#64 = S := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e4 : S + 24#64 - 32#64 = S - 8#64 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e5 : S.toNat - 8 - lo.toNat = (S - 8#64).toNat - lo.toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4] at h2
  rw [h1, h2, e5]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  exact Entails.of_eq (by ac_rfl)

/-- **A recursive call inside a visit** (`callq ib_fvr_go` at `rsp = S`, the child `c` in `rdi`): the callee's
contract at `n`, its return with the new walk words and the child's range. -/
theorem call_go {n : Nat} (ih : Met n)
    {ι : Type} {C : Cuts ι} {N kk : Nat} {t : MachineData}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {σ : MachineData} {S P12 Pbp Pcx B T : BitVec 64} {x : KWalk} {R : SepProp} {ra : Int64}
    {w : NumSt} {c : Nat}
    (htgt : ∀ m, Satisfies (CallMem S P12 Pbp Pcx B T x R ra w) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { σ with dmem := m } pr (Kraken.Labels.label! "ib_fvr_go").toBitVec)
    (hS : σ.regs.rsp.toBitVec = S) (hdf : σ.df = false) (hrdi : σ.regs.rdi.toBitVec = BitVec.ofNat 64 c)
    (ht : t.regs.rsp.toBitVec = S + 24#64) (htn : S.toNat + 24 < 2 ^ 64) (hlo : x.lo.toNat + 8 ≤ S.toNat) (hB15 : σ.regs.r15.toBitVec = B) (hT14 : σ.regs.r14.toBitVec = T)
    (h14 : σ.regs.r14 = t.regs.r14) (h15 : σ.regs.r15 = t.regs.r15) (hkept : Kept t σ)
    (hal : S.toNat % 16 = 0) (hSA : StackArea x.lo (S - 8#64))
    (hwf : x.st.WF2) (har : ArenaOK2 x.st x.ws) (hcn : c < n) (hc32 : c < 2 ^ 32) (hve : (x.st.viewE? c).isSome)
    (hwk : KWalkOK (FvQ x.st x.c.num) x) (haf : KAfter (FvQ x.st x.c.num) x.c w)
    (hBr : RdOK B (4 * x.ws.length)) (hS4 : WrOK T 4096) (hNA : NumAcc T)
    (hret : ∀ σ' w', KAfter (FvQ x.st x.c.num) x.c w' →
      σ'.regs.rax.toBitVec.toNat = fvP x.st c →
      wpS rest Q (fun a s' => Runs a s' (C.Tgt (Fin N x R ra t) kk)) (afterCall σ σ')
        (Satisfies (CallMem S P12 Pbp Pcx B T x R ra w'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' (C.Tgt (Fin N x R ra t) kk)) σ
      (Satisfies (CallMem S P12 Pbp Pcx B T x R ra w)) := by
  have hS8' : σ.regs.rsp.toBitVec - 8 = S - 8#64 := by rw [hS]; rfl
  have hS8 : σ.regs.get64 .rsp - 8 = S - 8#64 := hS8'
  have hcN : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hS8w : σ.regs.get64 .rsp - BitVec.ofNat 64 8 = S - 8#64 := hS8'
  refine wpS_callW htgt ih (x := { x with c := w }) (D := 8)
    (F := ((S + 24#64) ↦₆₄ ra.toBitVec) ∗ ((S + 16#64) ↦₆₄ Pbp) ∗ ((S + 8#64) ↦₆₄ P12) ∗ (S ↦₆₄ Pcx) ∗ R)
    (by decide) (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_ ?_
  ·
    rw [hS8w]
    simp only [fvrGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB15, hT14, hS8']
    unfold CallMem
    xent
  ·
    show σ.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hS]; exact hal
  ·
    simp only [fvrGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf, har, ?_, ?_, ?_, by rw [haf.memo.num]; exact haf.ok hwk⟩
    · rw [hrdi, hcN]; exact hcn
    · rw [hrdi, hcN]; exact hc32
    · rw [hrdi, hcN]; exact hve
  ·
    intro σ' hres m hm
    simp only [fvrGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hres hm
    obtain ⟨w', hwa, hm'⟩ := open0 hm
    rw [haf.memo.num] at hwa
    rw [hrdi, hcN] at hres
    refine hret σ' w' (haf.trans hwa) hres m ?_
    rw [show σ.regs.rsp.toBitVec - 8#64 = S - 8#64 from hS8', hS8'] at hm'
    rw [hB15, hT14] at hm'
    unfold CallMem
    xsep hm'
  ·
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := σ) ⟨hends.1, hends.2.1, hends.2.2.1, hends.2.2.2.1,
      hends.2.2.2.2⟩ h14 h15 hkept, absorb1 (absorb1 (absorb1 (absorb1 hm')))⟩)))
  ·
    intro m ra' st h
    refine Runs.done (Or.inl (Or.inr (Own.up (x := x) (ra := ra) h (by rw [← haf.memo.num]) (by show (X86WP.Heap.pointsToWords32 σ.regs.r15.toBitVec x.ws) = _; rw [h15]) rfl haf h14 h15 hkept (by rw [hS]; exact hlo) ?_)))
    rw [hS, ht]
    exact words_up hlo htn
  ·
    simp only [fvrGoC, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB15, hT14, hS8']
    exact ⟨hBr, hS4, hNA, hSA⟩
  ·
    rw [hS8]
    exact hSA.guard (by have := hSA.1; lia)

end ConLecheX86.F2.Prove.F11.G0.FvarGo
