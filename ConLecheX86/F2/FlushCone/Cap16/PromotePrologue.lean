import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.Flush.PromoteWalk
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.FlushCone.Cap16.PromoteTopEntry
import X86WP.Loop.Tactic

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk.Wrap
open ConLecheX86.Prove.F5c (StackCells StackFit WalkCells kILP)
open ConLecheX86.Prove.F7 (LimitCell)

namespace ConLecheX86.F2.Prove.Cap16.Top.Prologue

open ConLecheX86.Prove.Cap16 (O_PROMO_TOP O_PROMO_LIMIT O_SCR_BASE O_ENV_SCAN PromoTopCell ZoneCells ScanCell
  promoNeed)
open ConLecheX86.Prove.Cap16.Top (Saved frame)
open ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16
open ConLecheX86.F2.Flush.Promote

variable [XHost]

/-! ## The call behind the prologue, over the family with the memo -/

/-- The ghost of the call over `memT V x.st gen wb`: the walk area joins the other tables' image. -/
def withMemo {V : Tables2} (x : PromoArgs2 V) (gen : BitVec 32) (wb : BitVec 64) (aws : List (BitVec 64)) :
    PromoArgs2 (memT V x.st gen wb) where
  st := x.st
  stc := x.stc
  img0 := x.img0
  img := x.img
  g0 := x.g0
  g := x.g
  P := x.P
  pl := x.pl
  sb := x.sb
  fe := x.fe
  e := x.e
  ss := x.ss
  lim := x.lim
  lo := x.lo
  vi := (x.vi, aws)
  lr := x.lr

/-- **The arguments over the family with an empty memo.** -/
theorem withMemo_args {V : Tables2} {x : PromoArgs2 V} {gen : BitVec 32} {wb : BitVec 64} {aws : List (BitVec 64)}
    {t : MachineData} (h : (capPromoteC2 V).args x t) (hlen : aws.length = aWords) (hs : StampsLe gen aws)
    (hd : MemoOK (fun _ _ => False) kILP gen aws) :
    (capPromoteC2 (memT V x.st gen wb)).args (withMemo x gen wb aws) t := by
  obtain ⟨ha, hb, hz, he, hc, h6, h7, h8, h9⟩ := h
  exact ⟨⟨ha.tables, ha.arena, ha.arena_ok, ha.payload, ha.top, ha.limit⟩,
    ⟨hb.imgs, hb.cut, hb.tiled, hb.tier, hb.top, hb.sb_lt, hb.sb_pos⟩,
    ⟨hz.zone, hz.below_scratch, hz.zone_cap, hz.zone_empty, hz.wf, hz.scan, hz.app⟩,
    ⟨he.rep, he.ovl_empty, he.live, he.tables_live, he.low_split, he.low_split_tab, he.thm_word, he.name_low,
      he.env_fits, he.env_word0, he.scan_at, he.tails_in, he.fire_at, he.fire, he.below_scan, he.below_scan_tab⟩,
    ⟨hc.imgok, hc.lit, hc.packed, memT_ok_dead hc.vok hlen hs hd, hc.rep⟩, h6, h7, h8, h9⟩

/-- **The outcome over the family with the memo is the whole routine's.** -/
theorem outcome_of_memo {V : Tables2} {y : WalkArgs2 V} {gen : BitVec 32} {aws : List (BitVec 64)} {R : SepProp}
    {ra : Int64} {t : MachineData} {st : MachineState}
    (h : (capPromoteC2 (memT V y.x.st gen y.wb)).Outcome 0 (withMemo y.x gen y.wb aws) R ra t st) :
    (capPromoteWC V).Outcome 0 y R ra t st := by
  rcases h with ⟨hpc, ⟨h1, h2, h3, hm⟩, hk, hr⟩ | ⟨he, hm⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, ?_⟩, hk, trivial⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono (sepConj_mono_left ?_) h) h) hm
    simp only [capPromoteC2, capPromoteWC, withMemo, sepExists_sepConj]
    refine sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun e' => sepExists_elim fun st2 =>
      sepExists_elim fun rho => ?_
    obtain ⟨vi', ws'⟩ := vi'
    refine pure_elim fun hφ => ?_
    obtain ⟨g1, g2, g3, g4, g5, ⟨gv, glen, gst, -⟩, ⟨gac, -⟩, grest⟩ := hφ
    refine entails_trans ?_ (sepExists_intro img')
    refine entails_trans ?_ (sepExists_intro vi')
    refine entails_trans ?_ (sepExists_intro e')
    refine entails_trans ?_ (sepExists_intro st2)
    refine entails_trans ?_ (sepExists_intro rho)
    rw [sepConj_assoc]
    refine entails_trans ?_ (pure_intro ⟨g1, g2, g3, g4, g5, gv, gac, grest⟩)
    rw [memT_cells]
    refine entails_trans (Q := (StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec img' ∗
      V.cells t.noMem.regs.r14.toBitVec vi' ∗ LitCell t.noMem.regs.r14.toBitVec y.x.lr ∗
      ConLecheX86.Prove.Env.EnvCells t.noMem.regs.r14.toBitVec e' ∗
      PromoTopCell t.noMem.regs.r14.toBitVec st2.top ∗ ZoneCells t.noMem.regs.r14.toBitVec y.x.pl y.x.sb ∗
      ScanCell t.noMem.regs.r14.toBitVec e' e'.et ∗ LimitCell t.noMem.regs.r14.toBitVec y.x.lim ∗
      StackCells y.x.lo t.noMem.regs.rsp.toBitVec ∗
      ScratchCells2 t.noMem.regs.r15.toBitVec y.x.pl (y.x.img.us.drop y.x.pl)) ∗
      WalkCells t.noMem.regs.r14.toBitVec gen y.wb ws') (Entails.of_eq (by ac_rfl)) ?_
    refine sepConj_mono_right ?_
    refine entails_trans ?_ (sepExists_intro gen)
    refine entails_trans ?_ (sepExists_intro ws')
    exact pure_intro ⟨glen, gst⟩
  · exact Or.inr ⟨he, hm⟩

/-! ## The prologue -/

inductive PCut | entry

def pcuts {V : Tables2} (y : WalkArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts PCut where
  lab | .entry => "cap_promote"
  pre | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ (capPromoteWC V).args y t.noMem ∧
        (capPromoteWC V).acc y t.noMem ∧ t.regs.rsp.toBitVec.toNat % 16 = 8
  mem | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((capPromoteWC V).pre y t.noMem ∗ R))
  meas | .entry => fun _ => 0

/-- **From the prologue's end on**: with the frame pushed and a generation that no slot carries, every run reaches the
whole routine's outcome. -/
theorem from_gen {V : Tables2} (hin : ∀ src gen wb, FromGen (memT V src gen wb)) {y : WalkArgs2 V} {R : SepProp}
    {ra : Int64} {t s : MachineData} {gen : BitVec 32} {aws : List (BitVec 64)}
    (hargs : (capPromoteWC V).args y t.noMem) (hacc : (capPromoteWC V).acc y t.noMem)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) (hdf : s.df = false) (hkept : Kept t s)
    (hlen : aws.length = aWords) (hs : StampsLe gen aws) (hd : MemoOK (fun _ _ => False) kILP gen aws)
    (hm : s.dmem ⊨ EntMem (withMemo y.x gen y.wb aws) R ra t) :
    Runs (Kraken.Labels.label! "cap_promote__gen") s ((capPromoteWC V).Outcome 0 y R ra t) :=
  (hin y.x.st gen y.wb (withMemo y.x gen y.wb aws) (SrcIs.memT _ _ _ _) R ra t s
    ⟨h14, h15, hrsp, hdf, hal, hkept, withMemo_args hargs.1 hlen hs hd,
      ⟨hacc.1.1, ⟨hacc.1.2.1, hacc.2⟩, hacc.1.2.2⟩⟩ hm).mono fun _ h => outcome_of_memo h

/-- The memory at the prologue's end, from the cells after the pushes and the new generation. -/
theorem entMem_of {V : Tables2} {x : PromoArgs2 V} {gen : BitVec 32} {wb : BitVec 64} {aws : List (BitVec 64)}
    {R : SepProp} {ra : Int64} {t : MachineData} :
    EntMem (withMemo x gen wb aws) R ra t =
      (EntMem x (WalkCells t.regs.r14.toBitVec gen wb aws ∗ R) ra t) := by
  simp only [EntMem, withMemo, memT_cells]
  ac_rfl

set_option maxHeartbeats 1000000 in
/-- **The prologue's region**: the frame, the new generation, `walk_wrap` at the carry. -/
theorem r_prologue {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k)
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hin : ∀ src gen wb, FromGen (memT V src gen wb)) (y : WalkArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (pcuts y R ra t).Region ((capPromoteWC V).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargs, hacc, hal⟩ := hpre
  obtain ⟨hargs1, hlen, hst, hwb⟩ := id hargs
  obtain ⟨⟨hsacc, hvacc, henvacc, harea⟩, hwA⟩ := id hacc
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hbx : s.regs.rbx = t.regs.rbx := by rw [hregs]
  have hbp : s.regs.rbp = t.regs.rbp := by rw [hregs]
  have h12 : s.regs.r12 = t.regs.r12 := by rw [hregs]
  have h13 : s.regs.r13 = t.regs.r13 := by rw [hregs]
  have h14 : s.regs.r14 = t.regs.r14 := by rw [hregs]
  have h15 : s.regs.r15 = t.regs.r15 := by rw [hregs]
  have hfit := hargs1.2.2.2.2.2.2.2.2
  have h40 : y.x.lo.toNat + 160 ≤ s.regs.rsp.toBitVec.toNat := by
    have := hfit.2; simp only [promoNeed] at this; rw [hsp]; exact this
  have hrlt := s.regs.rsp.toBitVec.isLt
  have harea' : StackArea y.x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact harea
  have hsw : WrOK y.x.lo (s.regs.rsp.toBitVec.toNat + 8 - y.x.lo.toNat) := harea'.2.2
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsacc.1
  have hw532 : WrOK (s.regs.r14.toBitVec + 532#64) 4 := hSw.sub 532 4 (by decide)
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
  simp only [capPromoteWC, capPromoteC2, WalkCells]
  rw [show t.noMem.regs.r14.toBitVec = s.regs.r14.toBitVec by rw [h14],
    show t.noMem.regs.r15.toBitVec = s.regs.r15.toBitVec by rw [h15],
    show t.noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec by rw [hsp],
    ConLecheX86.Prove.Cap16.Top.Entry.area_frame40 (by lia : y.x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat)]
  xrun hk stops ["cap_promote__gen"]
  ·
    rename_i hc
    have hnc : y.gen.toNat + 1 < 2 ^ 32 := by
      simp only [decide_eq_false_iff_not, Nat.not_le] at hc; lia
    obtain ⟨hmo, hst', -⟩ := memo_bump hst hnc
    refine X86WP.Loop.exit_runs (fun m hm => ?_)
    refine (from_gen (R := R) (ra := ra) hin hargs hacc hal ?_ ?_ ?_ ?_ ?_ hlen hst' (hmo _ kILP (by decide)) ?_).mono
      (fun _ h => Or.inl h)
    · xn h14
    · xn h15
    · xnormt; rw [hsp]; rfl
    · xn hdf
    · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    · rw [entMem_of]
      simp only [EntMem, Saved, frame, WalkCells]
      rw [← h14, ← h15, ← hsp, ← hbx, ← hbp, ← h12, ← h13]
      xsep hm
  ·
    have hlo8 : y.x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hs40 : StackCells y.x.lo (s.regs.rsp.toBitVec - BitVec.ofNat 64 40) =
        memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ StackCells y.x.lo (s.regs.rsp.toBitVec - 48#64) := by
      show memRegion _ _ = memRegion _ _ ∗ memRegion _ _
      rw [memRegion_split_below (n := 8) hlo8]
      have e1 : s.regs.rsp.toBitVec - BitVec.ofNat 64 40 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : (s.regs.rsp.toBitVec - BitVec.ofNat 64 40).toNat - 8 = (s.regs.rsp.toBitVec - 48#64).toNat := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      rw [e1, show (s.regs.rsp.toBitVec - BitVec.ofNat 64 40).toNat - 8 - y.x.lo.toNat =
        (s.regs.rsp.toBitVec - 48#64).toNat - y.x.lo.toNat by rw [e2]]
    rw [hs40]
    xcallHe hwrap with ({ area := y.aws, A := y.wb, gen := y.gen + 1#32 } : WrapArgs) (frame := F)
    case hd => lia
    case hmem =>
      simp only [wrapC]
      xnormt
      xent
    case hal =>
      xnormt
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xn hdf
    case hargs =>
      simp only [wrapC]
      exact ⟨hlen, hwb⟩
    case hacc =>
      simp only [wrapC]
      xnormt
      exact ⟨hwA, hw532, RdOK.of_wr (hSw.sub 928 8 (by decide))⟩
    case hstk =>
      xnormt
      exact (harea'.below (n := 48) (by lia)).guard (slack := 0) (by
        have e : (s.regs.rsp.toBitVec - BitVec.ofNat 64 48).toNat = s.regs.rsp.toBitVec.toNat - 48 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        rw [e]; lia)
    case hend =>
      intro ra' a' s' hends _
      exact False.elim hends
    case hret =>
      intro s' hres
      simp only [wrapC]
      obtain ⟨hmo, hst', -⟩ := memo_wrap hlen
      xrun hk stops ["cap_promote__gen"]
      refine X86WP.Loop.exit_runs (fun m hm => ?_)
      refine (from_gen (R := R) (ra := ra) hin hargs hacc hal ?_ ?_ ?_ ?_ ?_
        (by rw [length_clearStamps]; exact hlen) hst' (hmo _ kILP (by decide)) ?_).mono (fun _ h => Or.inl h)
      · xn h14
      · xn h15
      · xnormt; rw [hsp]; rfl
      · first | xn hdf | (xnormt; rfl) | xnormt
      · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      · rw [entMem_of]
        simp only [EntMem, Saved, frame, WalkCells]
        rw [← h14, ← h15, ← hsp, ← hbx, ← hbp, ← h12, ← h13, hs40]
        xsep hm

/-- **`cap_promote`, the whole routine**: from `walk_wrap`'s contract and what the function owes behind its prologue over
the family with the memo, `capPromoteWC`. -/
theorem capPromote_meetsW {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k)
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hin : ∀ src gen wb, FromGen (memT V src gen wb)) : CapPromoteMeetsW V := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (d := 0) (by lia) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (pcuts y R ra t).runs_label (fun | .entry => r_prologue hk hwrap hin y R ra t) .entry rfl
    ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

end ConLecheX86.F2.Prove.Cap16.Top.Prologue
