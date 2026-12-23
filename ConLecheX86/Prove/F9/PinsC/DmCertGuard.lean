import ConLecheX86.Prove.F9.PinsC.DmGuardsBase
import ConLecheX86Text.F9PinsC1
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split frame32 wpS_open1 giveUpAt_of)
open ConLecheX86.Prove.F9 (words32RO_splitB)

namespace ConLecheX86.Prove.F9.PinsC.DmCertGuard

open ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.DmBase

/-! ## The code -/

def b0 : Program := ⸨prog|
dm_cert_guard:
  pushq %rbx
  pushq %r12
  pushq %r13
  movq %rsi, %rbx
  callq pin_term_guard
  testl %eax, %eax
  je dm_cert_guard__no
  xorl %r12d, %r12d⸩

def b1 : Program := ⸨prog|
dm_cert_guard__loop:
  cmpl (%rbx), %r12d
  jae dm_cert_guard__eq
  movl 4(%rbx,%r12,4), %edi
  callq consts_resolve
  testl %eax, %eax
  je dm_cert_guard__no
  addl $1, %r12d
  jmp dm_cert_guard__loop⸩

def b2 : Program := ⸨prog|
dm_cert_guard__eq:
  movl 12(%rbx), %edi
  callq consts_resolve
  jmp dm_cert_guard__out⸩

def b3 : Program := ⸨prog|
dm_cert_guard__no:
  xorl %eax, %eax⸩

def b4 : Program := ⸨prog|
dm_cert_guard__out:
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F9PinsC1.fn.dm_cert_guard := by rfl

/-! ## The model -/

theorem crAllM_succ {T : Tables} {x : QX T} {l : List Handle} {i : Nat} (hi : i < l.length)
    (h1 : crAllM x (l.take i) = some true) (h2 : crM x (l.getD i 0) = some true) :
    crAllM x (l.take (i + 1)) = some true := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at h2
      simp only [Nat.zero_add, List.take_succ_cons, List.take_zero, crAllM, h2]
    | succ i =>
      simp only [List.take_succ_cons, crAllM] at h1 ⊢
      simp only [List.getD_cons_succ] at h2
      cases ha : crM x a with
      | none => rw [ha] at h1; exact absurd h1 (by simp)
      | some b =>
        cases b with
        | false => rw [ha] at h1; exact absurd h1 (by simp)
        | true =>
          rw [ha] at h1
          simp only at h1 ⊢
          exact ih (by simp at hi; omega) h1 h2

theorem crAllM_false {T : Tables} {x : QX T} {l : List Handle} {i : Nat} (hi : i < l.length)
    (h1 : crAllM x (l.take i) = some true) (h2 : crM x (l.getD i 0) = some false) :
    crAllM x l = some false := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at h2
      simp only [crAllM, h2]
    | succ i =>
      simp only [List.take_succ_cons, crAllM] at h1 ⊢
      simp only [List.getD_cons_succ] at h2
      cases ha : crM x a with
      | none => rw [ha] at h1; exact absurd h1 (by simp)
      | some b =>
        cases b with
        | false => simp only
        | true =>
          rw [ha] at h1
          simp only at h1 ⊢
          exact ih (by simp at hi; omega) h1 h2

theorem dcHyps_length (a : DCArgs) (hl : a.hy.length = 2) (hn : a.nh ≤ 2) : (dcHyps a).length = a.nh := by
  simp only [dcHyps, List.length_map, List.length_take, hl] <;> omega

theorem dcHyps_getD (a : DCArgs) {i : Nat} (hi : i < (dcHyps a).length) :
    (dcHyps a).getD i 0 = (a.hy.getD i 0#32).toNat := by
  have hi' : i < a.hy.length := by simp only [dcHyps, List.length_map, List.length_take] at hi; omega
  have hi'' : i < a.nh := by simp only [dcHyps, List.length_map, List.length_take] at hi; omega
  simp only [dcHyps, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hi'', ite_true,
    List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]

theorem ult32 {w : BitVec 64} {n : Nat} (hw : w.toNat < 2 ^ 32) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 32 w).ult (BitVec.ofNat 32 n) = decide (w.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hn]

theorem dcHyps_mem (a : DCArgs) {i : Nat} (hi : i < (dcHyps a).length) : (a.hy.getD i 0#32).toNat ∈ dcHyps a := by
  rw [← dcHyps_getD a hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem addr_swap (a j : BitVec 64) : a + 4#64 + j * 4#64 = a + j * 4#64 + 4#64 := by
  rw [BitVec.add_assoc, BitVec.add_comm (4#64), ← BitVec.add_assoc]

theorem add44 (a : BitVec 64) : a + 4#64 + 4#64 = a + 8#64 := by
  rw [BitVec.add_assoc]; rfl

theorem dc_tg_false {T : Tables} {x : QX T} {a : DCArgs} (h : termGuardM x a.sp = some false) :
    dmCertGuardM x a = some false := by
  unfold dmCertGuardM; rw [h]

theorem dc_hyp_false {T : Tables} {x : QX T} {a : DCArgs} (h : termGuardM x a.sp = some true)
    (h2 : crAllM x (dcHyps a) = some false) : dmCertGuardM x a = some false := by
  unfold dmCertGuardM; rw [h]; simp only; rw [h2]

theorem dc_eq {T : Tables} {x : QX T} {a : DCArgs} (h : termGuardM x a.sp = some true)
    (h2 : crAllM x (dcHyps a) = some true) : dmCertGuardM x a = crM x a.eq.toNat := by
  unfold dmCertGuardM; rw [h]; simp only; rw [h2]

/-! ## The machine side -/

inductive Cut (T : Tables) | entry | loop (y : QX T)

variable [XHost]

def cuts (T : Tables) (c : QArgs T DCArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "dm_cert_guard" | .loop _ => "dm_cert_guard__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi
    | .loop y => fun s => s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec ∧ s.regs.rbp = t.regs.rbp ∧
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
        s.regs.rbx.toBitVec = c.a.Q ∧ s.regs.r12.toBitVec.toNat ≤ c.a.nh ∧ CheckStep c.x y ∧ QRep y ∧
        termGuardM c.x c.a.sp = some true ∧
        crAllM c.x ((dcHyps c.a).take s.regs.r12.toBitVec.toNat) = some true
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((dmCertGuardC T).pre c t.noMem ∗ R))
    | .loop y => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion c.x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - c.x.lo.toNat) ∗
        ((QCells y ∗ DCCells c.a) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ => fun s => c.a.nh - s.regs.r12.toBitVec.toNat

theorem args_eq (T : Tables) (c : QArgs T DCArgs) (t : MachineData) :
    (dmCertGuardC T).args c t = (t.regs.r14.toBitVec = c.x.S ∧ t.regs.r15.toBitVec = c.x.B ∧
      (sigDC T).regs c.x c.a t ∧ QRep c.x ∧ c.x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat) := rfl

theorem acc_eq (T : Tables) (c : QArgs T DCArgs) (t : MachineData) :
    (dmCertGuardC T).acc c t = (QAcc c.x ∧ RdOK c.a.Q 16 ∧ StackArea c.x.lo t.regs.rsp.toBitVec) := rfl

theorem pre_eq (T : Tables) (c : QArgs T DCArgs) (t : MachineData) :
    (dmCertGuardC T).pre c t = QCells c.x ∗ DCCells c.a ∗
      memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat) := rfl

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (T : Tables)
    (htg : (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard"))
    (c : QArgs T DCArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (dmCertGuardC T).args c t) (hacc : (dmCertGuardC T).acc c t)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) :
    (cuts T c R ra t).Region ((dmCertGuardC T).Outcome 0 c R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi⟩ := hpre
  rw [args_eq] at hargs
  rw [acc_eq] at hacc
  obtain ⟨h14t, h15t, ⟨hdit, hsit, hhy, hnh, hsp_e, hhyp_e, heq_e⟩, hrep, hroom⟩ := hargs
  obtain ⟨hqacc, hqrd, harea⟩ := hacc
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have h14 : s.regs.r14.toBitVec = c.x.S := by rw [h14']; exact h14t
  have h15 : s.regs.r15.toBitVec = c.x.B := by rw [h15']; exact h15t
  have hroom32 : c.x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; omega
  have harea' : StackArea c.x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact harea
  have harea32 : StackArea c.x.lo (s.regs.rsp.toBitVec - 24#64 - 8) := by
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by bv_omega]
    exact harea'.below hroom32
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8) := harea32.guard (by have := harea32.1; omega)
  obtain ⟨hsr, hsw⟩ := harea'.guard (slack := 32) hroom32
  rw [pre_eq, ← hsp, stack_split hroom32, frame32]
  simp only [QCells]
  xrun hk
  xcallHe htg with (⟨c.x, c.a.sp⟩ : QArgs T Handle) (frame := F)
  case hd => omega
  case hmem =>
    simp only [termGuardC, qC, sigE, QCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; rw [hsp]; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [termGuardC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨h14, h15, ⟨by rw [hdi]; exact hdit, hsp_e⟩, hrep, ?_⟩
    have : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 32 := by bv_omega
    have hroom64 : c.x.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hroom
    omega
  case hacc =>
    simp only [termGuardC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hqacc, trivial, harea32⟩
  case hstk => exact hstk0
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [termGuardC, qC] at hres1 ⊢
    obtain ⟨b, hb, hrax⟩ := hres1
    simp only [resB, afterCall] at hrax
    refine wpS_open1 (fun y hy => ?_)
    obtain ⟨hstep, hrepy⟩ := hy
    simp only [sigE, callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero]
    xrun hk
    ·
      have hbt : b = true := b_true hrax (by assumption)
      subst hbt
      xcut (.loop y)
      · refine ⟨?_, hsaved.2.1, h14', h15', rfl, hkept, ?_, ?_, hstep, hrepy, hb, ?_⟩
        · rw [hsp]
        · rw [hsi]; exact hsit
        · exact Nat.zero_le _
        · simp only [List.take_zero, crAllM]
      · rw [hsaved.1, hsaved.2.2.1, hsaved.2.2.2.1] at hm
        simp only [DCCells] at hm ⊢
        xnorm_at hm
        xsep hm
      · show c.a.nh - (0#64).toNat < 2 ^ 64
        simp only [BitVec.toNat_ofNat]; omega
    ·
      have hbf : b = false := b_false hrax (by assumption)
      subst hbf
      xend
      have hroom64 : c.x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat := hroom
      refine qc_ret (sig := sigDC T) (m := dmCertGuardM) (y := y) (v1 := s.regs.rbx.toBitVec)
        (v2 := s.regs.r12.toBitVec) (v3 := s.regs.r13.toBitVec) (by omega) ?_ rfl hsaved hkept hstep hrepy
        (dc_tg_false hb) rfl ?_
      · show s.regs.rsp.toBitVec + 8#64 = _
        rw [hsp]
      · simp only [sigDC]
        rw [← hsp]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (T : Tables)
    (hcr : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (c : QArgs T DCArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (dmCertGuardC T).args c t) (hacc : (dmCertGuardC T).acc c t)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (y : QX T) :
    (cuts T c R ra t).Region ((dmCertGuardC T).Outcome 0 c R ra t) (.loop y) := by
  xenter hk
  obtain ⟨hsp, hbp, h14', h15', hdf, hkept, hbx, hi, hstep, hrepy, htg, hall⟩ := hpre
  rw [args_eq] at hargs
  rw [acc_eq] at hacc
  obtain ⟨h14t, h15t, ⟨hdit, hsit, hhy, hnh, hsp_e, hhyp_e, heq_e⟩, hrep, hroom⟩ := hargs
  obtain ⟨hqacc, hqrd, harea⟩ := hacc
  have h14 : s.regs.r14.toBitVec = c.x.S := by rw [h14']; exact h14t
  have h15 : s.regs.r15.toBitVec = c.x.B := by rw [h15']; exact h15t
  have hrsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 32#64 := by rw [← hsp]; bv_omega
  have hroomT : c.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have harea8 : StackArea c.x.lo (s.regs.rsp.toBitVec - 8) := by
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 from hrsp8]
    exact harea.below hroomT
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) := harea8.guard (by have := harea8.1; omega)
  have hsr8 : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 from hrsp8]; bv_omega
  have hqrd' : RdOK s.regs.rbx.toBitVec 16 := by rw [hbx]; exact hqrd
  have hlo : y.lo = c.x.lo := hstep.2.2.2.2.2.2.2.2.2.2.2.2
  have hst : y.st = c.x.st := hstep.2.2.1
  have hqaccy : QAcc y := qacc_step hstep hqacc
  have hlen := dcHyps_length c.a hhy hnh
  have hi32 : s.regs.r12.toBitVec.toNat < 2 ^ 32 := by omega
  have hsR : X86WP.RdOK s.regs.rsp.toBitVec 32 := by
    have h := (harea.guard (slack := 32) hroomT).1
    refine h.within ?_
    rw [show s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - BitVec.ofNat 64 32) = 8#64 by rw [← hsp]; bv_omega]
    decide
  have hS : y.S = c.x.S := hstep.1
  have hB : y.B = c.x.B := hstep.2.1
  simp only [DCCells]
  rw [← hbx]
  xrun hk
  ·
    have hlt0 : (BitVec.setWidth 32 s.regs.r12.toBitVec).ult (BitVec.ofNat 32 c.a.nh) = true := by assumption
    rw [ult32 hi32 (by omega)] at hlt0
    simp only [decide_eq_true_eq] at hlt0
    have hil : s.regs.r12.toBitVec.toNat < c.a.hy.length := by omega
    have hgd := dcHyps_getD c.a (i := s.regs.r12.toBitVec.toNat) (by omega)
    have hmemh := dcHyps_mem c.a (i := s.regs.r12.toBitVec.toNat) (by omega)
    have hrdi : RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 + 4#64) 4 := by
      refine hqrd'.within ?_
      have : (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 + 4#64 - s.regs.rbx.toBitVec).toNat =
          s.regs.r12.toBitVec.toNat * 4 + 4 := by bv_omega
      omega
    rw [words32RO_splitB _ s.regs.r12.toBitVec c.a.hy hil, addr_swap, add44]
    xrun hk
    xcallHe hcr with (⟨y, (c.a.hy.getD s.regs.r12.toBitVec.toNat 0#32).toNat⟩ : QArgs T Handle) (frame := F)
    case hd => omega
    case hmem =>
      simp only [crC, qC, sigE, QCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      rw [hlo]
      xnormt
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [crC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by rw [hS]; exact h14, by rw [hB]; exact h15, ⟨zext32_toNat _, by rw [hst]; exact hhyp_e _ hmemh⟩,
        hrepy, ?_⟩
      rw [hlo, hsr8]; omega
    case hacc =>
      simp only [crC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hqaccy, trivial, by rw [hlo]; exact harea8⟩
    case hstk => exact hstk0
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
      intro s2 hres2
      simp only [crC, qC] at hres2 ⊢
      obtain ⟨b, hb, hrax⟩ := hres2
      simp only [resB, afterCall] at hrax
      rw [crM_step hstep] at hb
      refine wpS_open1 (fun z hz => ?_)
      obtain ⟨hstep2, hrepz⟩ := hz
      simp only [sigE, callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero]
      xrun hk
      ·
        have hbt : b = true := b_true hrax (by assumption)
        subst hbt
        have hinc : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec + 1#32)).toNat =
            s.regs.r12.toBitVec.toNat + 1 := by
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        xcut (.loop z)
        · refine ⟨hsp, hbp, h14', h15', rfl, hkept, hbx, ?_, step_trans hstep hstep2, hrepz, htg, ?_⟩
          · simp only [hinc]; omega
          · simp only [hinc]; exact crAllM_succ (by omega) hall (by rw [hgd]; exact hb)
        · rw [hlo] at hm
          simp only [DCCells]
          rw [← hbx, words32RO_splitB _ s.regs.r12.toBitVec c.a.hy hil, addr_swap, add44]
          xnorm_at hm
          xsep hm
        · simp only [hinc]; omega
      ·
        have hbf : b = false := b_false hrax (by assumption)
        subst hbf
        xend
        refine qc_ret24 (sig := sigDC T) (m := dmCertGuardM) (y := z) (v1 := t.regs.rbx.toBitVec)
          (v2 := t.regs.r12.toBitVec) (v3 := t.regs.r13.toBitVec) hsp hroomT ?_ rfl ⟨rfl, hbp, rfl, rfl, h14', h15'⟩
          hkept (step_trans hstep hstep2) hrepz
          (dc_hyp_false htg (crAllM_false (by omega) hall (by rw [hgd]; exact hb))) rfl ?_
        · dsimp only
        · rw [hlo] at hm
          simp only [sigDC, DCCells]
          rw [← hbx, words32RO_splitB _ s.regs.r12.toBitVec c.a.hy hil, addr_swap, add44]
          xnorm_at hm
          xsep hm
  ·
    have hge0 : (BitVec.setWidth 32 s.regs.r12.toBitVec).ult (BitVec.ofNat 32 c.a.nh) = false := by assumption
    rw [ult32 hi32 (by omega)] at hge0
    simp only [decide_eq_false_iff_not] at hge0
    have hin : s.regs.r12.toBitVec.toNat = c.a.nh := by omega
    have hall' : crAllM c.x (dcHyps c.a) = some true := by
      rw [hin, ← hlen, List.take_length] at hall; exact hall
    have hdc := dc_eq htg hall'
    xcallHe hcr with (⟨y, c.a.eq.toNat⟩ : QArgs T Handle) (frame := F)
    case hd => omega
    case hmem =>
      simp only [crC, qC, sigE, QCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      rw [hlo]
      xnormt
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [crC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by rw [hS]; exact h14, by rw [hB]; exact h15, ⟨zext32_toNat _, by rw [hst]; exact heq_e⟩,
        hrepy, ?_⟩
      rw [hlo, hsr8]; omega
    case hacc =>
      simp only [crC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hqaccy, trivial, by rw [hlo]; exact harea8⟩
    case hstk => exact hstk0
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
      intro s2 hres2
      simp only [crC, qC] at hres2 ⊢
      obtain ⟨b, hb, hrax⟩ := hres2
      simp only [resB, afterCall] at hrax
      rw [crM_step hstep] at hb
      refine wpS_open1 (fun z hz => ?_)
      obtain ⟨hstep2, hrepz⟩ := hz
      simp only [sigE, callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero]
      xrun hk
      xend
      refine qc_ret24 (sig := sigDC T) (m := dmCertGuardM) (y := z) (b := b) (v1 := t.regs.rbx.toBitVec)
        (v2 := t.regs.r12.toBitVec) (v3 := t.regs.r13.toBitVec) hsp hroomT ?_ rfl ⟨rfl, hbp, rfl, rfl, h14', h15'⟩
        hkept (step_trans hstep hstep2) hrepz (hdc.trans hb) hrax ?_
      · dsimp only
      · rw [hlo] at hm
        simp only [sigDC, DCCells]
        rw [← hbx]
        xnorm_at hm
        xsep hm

/-- **`dm_cert_guard` meets `dmCertGuardC T`** on every host that holds its code, at every placement `k`, RELATIVE to
the contracts of `pin_term_guard` (`termGuardC T`) and `consts_resolve` (`crC T`). -/
theorem dmCertGuard_meets_code {k : Nat} (hk : XInfixAt code k) (T : Tables)
    (htg : (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard"))
    (hcr : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (dmCertGuardC T).Meets 0 (Kraken.Labels.label! "dm_cert_guard") := by
  intro c R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T c R ra t).runs_label
    (fun | .entry => r_entry hk T htg c R ra t hargs hacc hal
         | .loop y => r_loop hk T hcr c R ra t hargs hacc hal y)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ hmem

theorem dm_cert_guard_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9PinsC1.fn.dm_cert_guard k) (T : Tables)
    (htg : (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard"))
    (hcr : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (dmCertGuardC T).Meets 0 (Kraken.Labels.label! "dm_cert_guard") :=
  dmCertGuard_meets_code (code_eq_text ▸ hk) T htg hcr

/-- **`dm_cert_guard` meets `dmCertGuardC T`, relative to `consts_resolve` alone**: with the text of `pin_term_guard`
placed anywhere too (`PinTermGuard.pin_term_guard_meets`). -/
theorem dm_cert_guard_meets_cr {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.F9PinsC1.fn.dm_cert_guard k)
    (hk' : XInfixAt ConLecheX86.Text.F9PinsC1.fn.pin_term_guard k') (T : Tables)
    (hcr : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (dmCertGuardC T).Meets 0 (Kraken.Labels.label! "dm_cert_guard") :=
  dm_cert_guard_meets hk T (PinTermGuard.pin_term_guard_meets hk' T hcr) hcr

end ConLecheX86.Prove.F9.PinsC.DmCertGuard
