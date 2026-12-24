import ConLecheX86.F2.Prove.F11.G0.FvarGoMeets
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.FvarRangeGo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarRange
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar
open ConLecheX86.Prove.F11.G0.FvarGo (fvKind FvSlot open1 absorb1)
open ConLecheX86.Prove.F11.G0.FvarRange (eOf area_top2)

open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-- The ghost of the call of `ib_fvr_go`: the store, the arena words, the walk words with generation `g` and area
`a`, the stack area's lowest byte. -/
def wx {σ : Type} [IndCtx σ] (x : FArgs σ) (g : BitVec 32) (a : List (BitVec 64)) : WalkArgs :=
  ⟨IndCtx.store x.s, x.img.us, x.lim, g, x.wbase, a, x.lo⟩

inductive Cut
  | entry
  | go (g : BitVec 32) (a : List (BitVec 64))

/-- At the join `ib_fvar_range__go`: `rbx` pushed, `rdi = e`, the generation `g` and the area `a` ready for a walk
of kind 7 (whole, the memo of kind 7 correct, no stamp above `g`). -/
def GoOK {σ : Type} [IndCtx σ] (x : FArgs σ) (t : MachineData) (g : BitVec 32) (a : List (BitVec 64))
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.rdi.toBitVec = BitVec.ofNat 64 (eOf t) ∧
    s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    (fvarRangeC σ).args x t ∧ (fvarRangeC σ).acc x t ∧
    a.length = aWords ∧ MemoOK (FvSlot (IndCtx.store x.s)) fvKind g a ∧ StampsLe g a

/-- The memory at the join: the return cell, the pushed `rbx`, the arena, the walk words, the callee's return cell
and the stack area below it, the frame. -/
def GoMem {σ : Type} [IndCtx σ] (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32)
    (a : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗ WalkCells t.regs.r14.toBitVec x.lim g x.wbase a ∗
      memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat)) ∗ R)

def cuts {σ : Type} [IndCtx σ] (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_fvar_range"
    | .go .. => "ib_fvar_range__go"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fvarRangeC σ).args x t ∧
        (fvarRangeC σ).acc x t ∧ RdOK s.regs.rsp.toBitVec 8
    | .go g a => fun s => GoOK x t g a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((fvarRangeC σ).pre x t.noMem ∗ R))
    | .go g a => fun _ => SepProp.Satisfies (GoMem x R ra t g a)
  meas
    | .entry => fun _ => 1
    | .go .. => fun _ => 0

/-- **A return of `ib_fvar_range`**: what the outcome asks. -/
theorem fr_ret {σ : Type} [IndCtx σ] {x : FArgs σ} {R : SepProp} {ra : Int64} {t st : MachineData}
    (g' : BitVec 32) (mws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hl : mws'.length = aWords) (hs : StampsLe g' mws')
    (hres : ∃ r, fvarB coreWalkFuel (eOf t) x.s = .ok (r, x.s) ∧ st.regs.rax.toBitVec.toNat = r)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((Arena t.regs.r15.toBitVec x.img ∗
      WalkCells t.regs.r14.toBitVec x.lim g' x.wbase mws' ∗ StackMem x.lo t) ∗ R)) :
    (fvarRangeC σ).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (fun h hp => ⟨g', mws', (pure_intro ⟨hl, hs⟩) h hp⟩))) hm

/-- The memory at the call of `ib_fvr_go` (`rsp = S`): the return cell at `S + 8`, the pushed `rbx` at `S`, the
arena at `B`, the walk words at `T` (generation `g`, area `a`), the callee's return cell and the stack area below. -/
def TopMem {σ : Type} [IndCtx σ] (S Pbx B T : BitVec 64) (x : FArgs σ) (R : SepProp) (ra : Int64)
    (g : BitVec 32) (a : List (BitVec 64)) : SepProp :=
  ((S + 8#64) ↦₆₄ ra.toBitVec) ∗ (S ↦₆₄ Pbx) ∗
    ((X86WP.Heap.pointsToWords32 B x.img.us ∗ WalkCells T x.lim g x.wbase a ∗ memRegion (S - 8#64) 8 ∗
      memRegion x.lo ((S - 8#64).toNat - x.lo.toNat)) ∗ R)

/-- **The call of `ib_fvr_go`** (at `rsp = S`, the handle `c` in `rdi`): its contract at `n`, its return with the
new area and `fvP st c` (the state is a variable here: no stepped record for `simp`). -/
theorem call_top {σ : Type} [IndCtx σ] {n : Nat} (ih : (fvrGoC n).Meets 0 (Kraken.Labels.label! "ib_fvr_go"))
    {ι : Type} {C : Cuts ι} {kk : Nat} {t : MachineData}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {ms : MachineData} {S Pbx B T : BitVec 64} {x : FArgs σ} {R : SepProp} {ra : Int64}
    {g : BitVec 32} {a : List (BitVec 64)} {c : Nat}
    (htgt : ∀ m, Satisfies (TopMem S Pbx B T x R ra g a) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { ms with dmem := m } pr (Kraken.Labels.label! "ib_fvr_go").toBitVec)
    (hS : ms.regs.rsp.toBitVec = S) (hdf : ms.df = false) (hrdi : ms.regs.rdi.toBitVec = BitVec.ofNat 64 c)
    (hbx : ms.regs.rbx.toBitVec = x.wbase + 7340032#64)
    (hB15 : ms.regs.r15.toBitVec = B) (hT14 : ms.regs.r14.toBitVec = T)
    (h14 : ms.regs.r14 = t.regs.r14) (h15 : ms.regs.r15 = t.regs.r15) (hkept : Kept t ms)
    (hal : S.toNat % 16 = 0) (hSA : StackArea x.lo (S - 8#64))
    (hwf : (IndCtx.store x.s).WF2) (har : ArenaOK2 (IndCtx.store x.s) x.img.us) (hcn : c < n) (hc32 : c < 2 ^ 32)
    (hve : ((IndCtx.store x.s).viewE? c).isSome)
    (hwk : WalkOK (FvSlot (IndCtx.store x.s)) fvKind (wx x g a))
    (hBr : RdOK B (4 * x.img.us.length)) (h56 : RdOK (T + 56#64) 8) (h532 : WrOK (T + 532#64) 4)
    (h928 : RdOK (T + 928#64) 8) (hW : WrOK x.wbase (8 * aWords))
    (hret : ∀ ms' mws', AreaOK (wx x g a) mws' →
      ms'.regs.rax.toBitVec.toNat = fvP (IndCtx.store x.s) c →
      wpS rest Q (fun a s' => Runs a s' (C.Tgt ((fvarRangeC σ).Outcome 0 x R ra t) kk)) (afterCall ms ms')
        (Satisfies (TopMem S Pbx B T x R ra g mws'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' (C.Tgt ((fvarRangeC σ).Outcome 0 x R ra t) kk)) ms
      (Satisfies (TopMem S Pbx B T x R ra g a)) := by
  have hS8' : ms.regs.rsp.toBitVec - 8 = S - 8#64 := by rw [hS]; rfl
  have hS8 : ms.regs.get64 .rsp - 8 = S - 8#64 := hS8'
  have hcN : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  refine X86WP.wpS_callHe htgt ih (x := wx x g a)
    (F := ((S + 8#64) ↦₆₄ ra.toBitVec) ∗ (S ↦₆₄ Pbx) ∗ R)
    (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    rw [hS8, memRegion_zero, SepProp.emp_sepConj]
    simp only [fvrGoC, wx, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB15, hT14, hS8']
    unfold TopMem
    xent
  ·
    show ms.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hS]; exact hal
  ·
    simp only [fvrGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf, har, ?_, ?_, ?_, hwk, hbx⟩
    · rw [hrdi, hcN]; exact hcn
    · rw [hrdi, hcN]; exact hc32
    · rw [hrdi, hcN]; exact hve
  ·
    intro ms' hres m hm
    simp only [fvrGoC, wx, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hres hm
    obtain ⟨mws', hwa, hm'⟩ := open1 hm
    rw [hrdi, hcN] at hres
    refine hret ms' mws' hwa hres m ?_
    rw [hS8', memRegion_zero, SepProp.emp_sepConj] at hm'
    rw [hB15, hT14] at hm'
    unfold TopMem
    xsep hm'
  ·
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := ms) ⟨hends.1, hends.2.1, hends.2.2.1, hends.2.2.2.1,
      hends.2.2.2.2⟩ h14 h15 hkept, absorb1 (absorb1 hm')⟩))
  ·
    simp only [fvrGoC, wx, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB15, hT14, hS8']
    exact ⟨hBr, h56, h532, h928, hW, hSA⟩
  ·
    rw [hS8]
    exact hSA.guard (by have := hSA.1; lia)

set_option maxHeartbeats 4000000 in
theorem r_go {σ : Type} [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (hfvr : ∀ n, (fvrGoC n).Meets 0 (Kraken.Labels.label! "ib_fvr_go")) (x : FArgs σ) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : BitVec 32) (a : List (BitVec 64)) :
    (cuts x R ra t).Region ((fvarRangeC σ).Outcome 0 x R ra t) (.go g a) := by
  xenter hk
  unfold GoOK at hpre
  obtain ⟨hsp, hrdi, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hl, hmo, hst⟩ := hpre
  obtain ⟨⟨hwf, har⟩, hve, hml, hstl, hwb, hlo16, hlim⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  have he32 : eOf t < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have heN : (BitVec.ofNat 64 (eOf t)).toNat = eOf t := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hr8 := t.regs.rsp.toBitVec.isLt
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  unfold GoMem WalkCells
  rw [e2, ← hsp, e3, ← h14, ← h15]
  rw [← h14] at h928 h56 h532
  rw [← h15] at hB
  xrun hk
  have hwk : WalkOK (FvSlot (wx x g a).st) fvKind (wx x g a) := ⟨hl, hmo, hst, hlim, hwb⟩
  have hS8' : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
  have hSA8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact hSA.below (by lia)
  refine wpS_conseq (M' := Satisfies (TopMem s.regs.rsp.toBitVec t.regs.rbx.toBitVec s.regs.r15.toBitVec
    s.regs.r14.toBitVec x R ra g a)) (fun m hm => by unfold TopMem WalkCells; xsep hm) ?_
  refine call_top (hfvr (eOf t + 1)) (by xtgt) (hS := by xnormt; try rfl) (hdf := by fxr hdf)
    (hrdi := by xnormt; exact hrdi) (hbx := by xnormt; try rfl) (hB15 := by xnormt; try rfl)
    (hT14 := by xnormt; try rfl) (h14 := by fxr h14) (h15 := by fxr h15)
    (hkept := ⟨by fxr hkept.1, by fxr hkept.2.1, by fxr hkept.2.2.1, by fxr hkept.2.2.2⟩)
    (hal := by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia) (hSA := hSA8)
    hwf har (by lia) he32 hve hwk hB h56 h532 h928 hW ?_
  intro ms' mws1 hwa1 hres1
  have hR16 : RdOK s.regs.rsp.toBitVec 16 := by
    have hw := hSA.2.2
    rw [hsp]
    have hlo := x.lo.isLt
    exact RdOK.of_wr (hw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia))
  unfold TopMem
  xrun hk
  xend
  have hm2 : m ⊨ (s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 8 ∗
      (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ WalkCells s.regs.r14.toBitVec x.lim g x.wbase mws1 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R :=
    Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) hm
  refine fr_ret g mws1 ?_ ?_ ?_ ?_ hwa1.1 hwa1.2.2.1 ⟨_, fvarB_run hwf.toWF hve he32, by xnormt; exact hres1⟩ ?_
  · xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · fxr hdf
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · xnormt; try rfl
    · fxr hbp
    · fxr h12
    · fxr h13
    · fxr h14
    · fxr h15
  · refine ⟨?_, ?_, ?_, ?_⟩
    · fxr hkept.1
    · fxr hkept.2.1
    · fxr hkept.2.2.1
    · fxr hkept.2.2.2
  · show m ⊨ _
    unfold StackMem Arena
    rw [area_top2 x.lo t.regs.rsp.toBitVec (by lia), e3, show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← h14, ← h15]
    xsep hm2

end ConLecheX86.F2.Prove.F11.G0.FvarRange
