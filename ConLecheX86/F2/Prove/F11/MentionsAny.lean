import ConLecheX86.F2.Prove.F11.MentionsGo
import ConLecheX86.Prove.F11.MentionsAny
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.MentionsAny
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.MentionsAny
open ConLecheX86.Prove.F11.MentionsGo (mentKind names bw area_top2 area_top4 wpS_open1)
open ConLecheX86.F2.Prove.F11.MentionsAnyCode
open ConLecheX86.F2.Prove.F11.MentionsGo (mentGoC mentAnyC MAArgs EntryAfter EntryOK mentGo_meets)
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-- The facts of the entry `t`. -/
def AEntry (y : MAArgs) (t : MachineData) : Prop :=
  mentAnyC.args y t ∧ mentAnyC.acc y t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8

/-- The memory at a cut: the return cell, the (empty) reservation, the cells at the generation `g` and the area
`ws`, the caller's frame. -/
def AMem (y : MAArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
      WalkCells t.regs.r14.toBitVec y.w.lim g y.w.wbase ws ∗
      memRegion y.w.lo (t.regs.rsp.toBitVec.toNat - y.w.lo.toNat)) ∗ R)

def acuts (y : MAArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ACut where
  lab
    | .entry => "ib_mentions_any" | .run .. => "ib_mentions_any__run"
  pre
    | .entry => fun s => ARegs t s ∧ AEntry y t
    | .run g ws => fun s => ARegs t s ∧ AEntry y t ∧ ws.length = aWords ∧ StampsLe g ws ∧
        (∀ P k, k < 16 → MemoOK P k g ws) ∧ ∀ j, j < 16 → j ≠ mentKind → LiveFrom j y.w.gen y.w.mws g ws
  mem
    | .entry => fun _ => SepProp.Satisfies (AMem y R ra t y.w.gen y.w.mws)
    | .run g ws => fun _ => SepProp.Satisfies (AMem y R ra t g ws)
  meas
    | .entry => fun _ => 2 | .run .. => fun _ => 1

theorem acuts_mem_run (y : MAArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (g : BitVec 32)
    (ws : List (BitVec 64)) (m : DataMem) :
    (acuts y R ra t).mem (.run g ws) s m = SepProp.Satisfies (AMem y R ra t g ws) m := rfl

theorem acuts_pre_run (y : MAArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (g : BitVec 32)
    (ws : List (BitVec 64)) :
    (acuts y R ra t).pre (.run g ws) s = (ARegs t s ∧ AEntry y t ∧ ws.length = aWords ∧ StampsLe g ws ∧
        (∀ P k, k < 16 → MemoOK P k g ws) ∧ ∀ j, j < 16 → j ≠ mentKind → LiveFrom j y.w.gen y.w.mws g ws) := rfl

/-- The post from the cells after the walk. -/
theorem any_post_intro {y : MAArgs} {t st : MachineData} (gen' : BitVec 32) (mws' : List (BitVec 64))
    (ha : EntryAfter mentKind y.w gen' mws') :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
      WalkCells t.regs.r14.toBitVec y.w.lim gen' y.w.wbase mws' ∗
      memRegion y.w.lo (t.regs.rsp.toBitVec.toNat - y.w.lo.toNat)) ⊢ mentAnyC.post y t st :=
  fun h hp => ⟨gen', mws', (pure_intro ha) h hp⟩

/-- **A return of `ib_mentions_any`**: what the outcome asks, from the cells after the walk. -/
theorem any_ret {y : MAArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (gen' : BitVec 32)
    (mws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (ha : EntryAfter mentKind y.w gen' mws')
    (hres : st.regs.rax.toBitVec = bw (mentP y.w.st (names y.as) t.regs.rdx.toBitVec.toNat))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
        WalkCells t.regs.r14.toBitVec y.w.lim gen' y.w.wbase mws' ∗
        memRegion y.w.lo (t.regs.rsp.toBitVec.toNat - y.w.lo.toNat)) ∗ R)) :
    mentAnyC.Outcome 0 y R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (any_post_intro (st := st) gen' mws' ha))) hm

set_option maxHeartbeats 2000000 in
/-- **The region of the entry**: the bump; without carry on to `ib_mentions_any__run` at `gen + 1`; on the carry
`walk_wrap`, then on at the generation 1 and the area `clearStamps mws`. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) (y : MAArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (acuts y R ra t).Region (mentAnyC.Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE⟩ := hpre
  obtain ⟨⟨hwf, har, hdx32, hve, hEO, hrsi, h60, hlo32⟩, ⟨⟨hB, h56, h532, h928, hW, hSA⟩, hP⟩, hal, hrR⟩ := id hE
  obtain ⟨hml, hst, hslack, hwb⟩ := id hEO
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hk1, hk2, hk3, hk4⟩ := id hkept
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  simp only [AMem, WalkCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    rename_i hc
    have hnc := nc_of hc
    have hb := memo_bump hst hnc
    xcutm (ACut.run (y.w.gen + 1#32) y.w.mws)
    · rw [acuts_pre_run]
      refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, hE, hml, hb.2.1, hb.1,
        fun j hj _ => LiveFrom.bump hj hst hnc⟩
      · xn hsp
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · xn hk1
      · xn hk2
      · xn hk3
      · xn hk4
      · xn hdi
      · xn hsi
      · xn hdx
    · rw [acuts_mem_run]
      simp only [AMem, WalkCells]
      rw [← h14, ← h15, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · show 1 < 2
      decide
  ·
    have hlo16 : y.w.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by lia
    rw [area_top2 y.w.lo t.regs.rsp.toBitVec hlo16]
    have e16 : s.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hstk16 := hSA.guard (slack := 16) (by lia)
    have hwr := memo_wrap hml
    xcallHe hwrap with (⟨y.w.mws, y.w.wbase, y.w.gen + 1#32⟩ : Wrap.WrapArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e16, memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      xnormt
      have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    case hdf => xn hdf
    case hargs => exact ⟨hml, hwb⟩
    case hacc =>
      refine ⟨hW, ?_, ?_⟩
      · xn h532
      · xn h928
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hstk16.1.within ?_, hstk16.2.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hend =>
      intro ra' a' s' hends hm'
      exact hends.elim
    case hret =>
      intro s' hres
      simp only [Wrap.wrapC, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres
      obtain ⟨-, hdi', hsi', hdx', -, -, -⟩ := hres
      simp only [Wrap.wrapC]
      xrun hk
      xcutm (ACut.run 1#32 (clearStamps y.w.mws))
      · rw [acuts_pre_run]
        refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, hE,
          (length_clearStamps _).trans hml, hwr.2.1, hwr.1, fun j hj _ => LiveFrom.wrap hj hml⟩
        · xn hsp
        · xn hbx
        · xn hbp
        · xn h12
        · xn h13
        · xn h14
        · xn h15
        · xstf
        · xn hk1
        · xn hk2
        · xn hk3
        · xn hk4
        · xnormt; rw [hdi']; exact hdi
        · xnormt; rw [hsi']; exact hsi
        · xnormt; rw [hdx']; exact hdx
      · rw [acuts_mem_run]
        simp only [AMem, WalkCells]
        rw [← h14, ← h15, area_top2 y.w.lo t.regs.rsp.toBitVec hlo16, memRegion_zero, SepProp.emp_sepConj]
        rw [hsp] at hm
        xsep hm
      · show 1 < 2
        decide

set_option maxHeartbeats 2000000 in
/-- **The region of `ib_mentions_any__run`**: `rbx`, `rbp` saved, `rbx = p`, `rbp = |as|`, `edi = e`, the call of
`ib_mentions_any_go` (the generation `g`, the area `ws`: every slot dead), `rbp`, `rbx` back, the return. -/
theorem r_run {k : Nat} (hk : XInfixAt code k)
    (hgo : ∀ n p as, (mentGoC n p as).Meets 0 (Kraken.Labels.label! "ib_mentions_any_go")) (y : MAArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) :
    (acuts y R ra t).Region (mentAnyC.Outcome 0 y R ra t) (.run g ws) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hwl, hsg, hmemo, hlive⟩ := hpre
  obtain ⟨⟨hwf, har, hdx32, hve, hEO, hrsi, h60, hlo32⟩, ⟨⟨hB, h56, h532, h928, hW, hSA⟩, hP⟩, hal, hrR⟩ := id hE
  obtain ⟨hml, hst, hslack, hwb⟩ := id hEO
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hk1, hk2, hk3, hk4⟩ := id hkept
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  have hlo32' : y.w.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hlo32
  rw [← hsp] at hSA
  have hstk32 := hSA.guard (slack := 32) hlo32'
  obtain ⟨hR32, hW32⟩ := id hstk32
  have hWst : WrOK y.w.lo (s.regs.rsp.toBitVec.toNat + 8 - y.w.lo.toNat) := hSA.2.2
  have hRst : RdOK y.w.lo (s.regs.rsp.toBitVec.toNat + 8 - y.w.lo.toNat) := RdOK.of_wr hWst
  have hed : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = t.regs.rdx.toBitVec.toNat := by
    rw [hdx]; simp only [BitVec.toNat_setWidth]; lia
  simp only [AMem, WalkCells]
  rw [← h14, ← h15, ← hsp, area_top4 y.w.lo s.regs.rsp.toBitVec hlo32', memRegion_zero, SepProp.emp_sepConj]
  xrun hk
  xcallHe (hgo (t.regs.rdx.toBitVec.toNat + 1) t.regs.rdi.toBitVec y.as) with
    ({ y.w with gen := g, mws := ws } : WalkArgs) (frame := F)
  case hd => decide
  case hmem =>
    simp only [mentGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero,
      SepProp.emp_sepConj]
    xent
  case hal =>
    xnormt
    have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  case hdf => xn hdf
  case hargs =>
    simp only [mentGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf, har, ?_, ?_, ?_, ⟨hwl, hmemo _ _ (by decide), hsg, hslack, hwb⟩, ?_, ?_, h60⟩
    · xnormt; rw [hed]; lia
    · xnormt; rw [hed]; exact hdx32
    · xnormt; rw [hed]; exact hve
    · xnormt; rw [hdi]
    · xnormt; rw [hsi, hrsi]
  case hacc =>
    simp only [mentGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨?_, ?_, ?_, ?_, hW, ?_⟩, hP⟩
    · xn hB
    · xn h56
    · xn h532
    · xn h928
    · refine StackArea.eq' (hSA.below (n := 32) hlo32') ?_
      xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hstk32.1.within ?_, hstk32.2.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hends ?_ ?_ ⟨?_, ?_, ?_, ?_⟩, SepProp.Satisfies.mono (by xaf) hm'⟩))
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]; xn h14
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]; xn h15
    · xn hk1
    · xn hk2
    · xn hk3
    · xn hk4
  case hret =>
    intro s' hres
    simp only [mentGoC, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres
    simp only [mentGoC]
    refine wpS_open1 fun mws' hwa => ?_
    xrun hk
    xend
    rw [h14, h15, hsp] at hm
    refine any_ret g mws' ?_ ?_ ?_ ?_
      ⟨hwa.1, hwa.2.2.1, fun j hj hjk => LiveFrom.trans (hlive j hj hjk) (hwa.2.2.2 j hj hjk)⟩ ?_ ?_
    · xnormt; rw [hsp]
    · xstf
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
    · refine ⟨?_, ?_, ?_, ?_⟩
      · xn hk1
      · xn hk2
      · xn hk3
      · xn hk4
    · xnormt; rw [hres, hed]
    · rw [area_top4 y.w.lo t.regs.rsp.toBitVec hlo32]
      simp only [WalkCells] at hm ⊢
      xsep hm

/-- **`ib_mentions_any` meets `mentAnyC`** at the reservation 0, on every host that holds its code at `k`, when
`lps_has` meets `lpsHasC` and `walk_wrap` meets `wrapC` (both at 0). -/
theorem mentAny_meets {k : Nat} (hk : XInfixAt code k)
    (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (hwrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    mentAnyC.Meets 0 (Kraken.Labels.label! "ib_mentions_any") := by
  have hgo := mentGo_meets hk hlh
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (acuts y R ra t).runs_label (fun
    | .entry => r_entry hk hwrap y R ra t
    | .run g ws => r_run hk hgo y R ra t g ws) .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      hargs, hacc, hal, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F11.MentionsAny
