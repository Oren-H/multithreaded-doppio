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

variable [XHost]

/-- The memory inside a visit, with the visit's stack pointer `S` (= the entry's less 24). -/
def CallMem (S P12 Pbp B T : BitVec 64) (x : WalkArgs) (R : SepProp) (ra : Int64) (mws : List (BitVec 64)) :
    SepProp :=
  ((S + 24#64) ↦₆₄ ra.toBitVec) ∗ ((S + 16#64) ↦₆₄ Pbp) ∗ ((S + 8#64) ↦₆₄ P12) ∗ memRegion S 8 ∗
    ((X86WP.Heap.pointsToWords32 B x.ws ∗ WalkCells T x.lim x.gen x.wbase mws ∗ memRegion (S - 8#64) 8 ∗
      memRegion x.lo ((S - 8#64).toNat - x.lo.toNat)) ∗ R)

omit [XHost] in
theorem frameMem_call {x : WalkArgs} {R : SepProp} {ra : Int64} {t : MachineData} {mws' : List (BitVec 64)}
    {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 24#64) :
    FrameMem x R ra t mws' = CallMem r t.regs.r12.toBitVec t.regs.rbp.toBitVec t.regs.r15.toBitVec
      t.regs.r14.toBitVec x R ra mws' := by
  rw [frameMem_at hr]; rfl

/-- **A recursive call inside a visit** (`callq ib_fvr_go` at `rsp = S`, the child `c` in `rdi`): the callee's
contract at `n`, its return with the new walk words and the child's range. -/
theorem call_go {n : Nat} (ih : (fvrGoC n).Meets 0 (Kraken.Labels.label! "ib_fvr_go"))
    {ι : Type} {C : Cuts ι} {N kk : Nat} {t : MachineData}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {σ : MachineData} {S P12 Pbp B T : BitVec 64} {x : WalkArgs} {R : SepProp} {ra : Int64}
    {mws : List (BitVec 64)} {c : Nat}
    (htgt : ∀ m, Satisfies (CallMem S P12 Pbp B T x R ra mws) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { σ with dmem := m } pr (Kraken.Labels.label! "ib_fvr_go").toBitVec)
    (hS : σ.regs.rsp.toBitVec = S) (hdf : σ.df = false) (hrdi : σ.regs.rdi.toBitVec = BitVec.ofNat 64 c)
    (hbx : σ.regs.rbx.toBitVec = x.wbase + 7340032#64)
    (hB15 : σ.regs.r15.toBitVec = B) (hT14 : σ.regs.r14.toBitVec = T)
    (h14 : σ.regs.r14 = t.regs.r14) (h15 : σ.regs.r15 = t.regs.r15) (hkept : Kept t σ)
    (hal : S.toNat % 16 = 0) (hSA : StackArea x.lo (S - 8#64))
    (hwf : x.st.WF2) (har : ArenaOK2 x.st x.ws) (hcn : c < n) (hc32 : c < 2 ^ 32) (hve : (x.st.viewE? c).isSome)
    (hwk : WalkOK (FvSlot x.st) fvKind { x with mws := mws })
    (hBr : RdOK B (4 * x.ws.length)) (h56 : RdOK (T + 56#64) 8) (h532 : WrOK (T + 532#64) 4)
    (h928 : RdOK (T + 928#64) 8) (hW : WrOK x.wbase (8 * aWords))
    (hret : ∀ σ' mws', AreaOK { x with mws := mws } mws' →
      σ'.regs.rax.toBitVec.toNat = fvP x.st c →
      wpS rest Q (fun a s' => Runs a s' (C.Tgt ((fvrGoC N).Outcome 0 x R ra t) kk)) (afterCall σ σ')
        (Satisfies (CallMem S P12 Pbp B T x R ra mws'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' (C.Tgt ((fvrGoC N).Outcome 0 x R ra t) kk)) σ
      (Satisfies (CallMem S P12 Pbp B T x R ra mws)) := by
  have hS8' : σ.regs.rsp.toBitVec - 8 = S - 8#64 := by rw [hS]; rfl
  have hS8 : σ.regs.get64 .rsp - 8 = S - 8#64 := hS8'
  have hcN : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine X86WP.wpS_callHe htgt ih (x := { x with mws := mws })
    (F := ((S + 24#64) ↦₆₄ ra.toBitVec) ∗ ((S + 16#64) ↦₆₄ Pbp) ∗ ((S + 8#64) ↦₆₄ P12) ∗ memRegion S 8 ∗ R)
    (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    rw [hS8, memRegion_zero, SepProp.emp_sepConj]
    simp only [fvrGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB15, hT14, hS8']
    unfold CallMem
    xent
  ·
    show σ.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hS]; exact hal
  ·
    simp only [fvrGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf, har, ?_, ?_, ?_, hwk, hbx⟩
    · rw [hrdi, hcN]; exact hcn
    · rw [hrdi, hcN]; exact hc32
    · rw [hrdi, hcN]; exact hve
  ·
    intro σ' hres m hm
    simp only [fvrGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hres hm
    obtain ⟨mws', hwa, hm'⟩ := open1 hm
    rw [hrdi, hcN] at hres
    refine hret σ' mws' hwa hres m ?_
    rw [hS8', memRegion_zero, SepProp.emp_sepConj] at hm'
    rw [hB15, hT14] at hm'
    unfold CallMem
    xsep hm'
  ·
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := σ) ⟨hends.1, hends.2.1, hends.2.2.1, hends.2.2.2.1,
      hends.2.2.2.2⟩ h14 h15 hkept, absorb1 (absorb1 (absorb1 (absorb1 hm')))⟩))
  ·
    simp only [fvrGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB15, hT14, hS8']
    exact ⟨hBr, h56, h532, h928, hW, hSA⟩
  ·
    rw [hS8]
    exact hSA.guard (by have := hSA.1; omega)

end ConLecheX86.F2.Prove.F11.G0.FvarGo
