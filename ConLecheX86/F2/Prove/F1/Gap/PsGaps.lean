import ConLecheX86.F2.Prove.F1.Gap.PsGapsWipe0
import ConLecheX86.F2.Prove.F1.Gap.Tail
import ConLecheX86.F2.Prove.F1.Gap.PsGapsWipe1
import ConLecheX86.F2.Prove.F1.Gap.PsGapsWipe2
import ConLecheX86.Hand.Prove.F1.PsLinesInlineSep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1 (line bytesU off_toNat)
open ConLecheX86.Prove.F1.Lines (enc)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_lt off_succ line_off lineAt_off cursor_eq_iff lend_split)
open ConLecheX86.Prove.F1.RenumLines (lineStepR linesR linesR_cons linesR_append)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost] {V : Tables2} {W : RestView}

set_option maxHeartbeats 1000000 in
/-- **The loop**: the next line to `pg_line`, or the end. -/
theorem g_loop {k : Nat} (hg : XInfixAt gcode k) (room : Room) (dc : Nat) (hpg : (withScr (pgLineN V W room)).Meets dc (Kraken.Labels.label! "pg_line"))
    (x : LsArgsG V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop} (hT : ∀ st, (psLinesN V (withTab W) room).Outcome (dc + 80) x R ra t st → T st)
    (j : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd) :
    (gcuts room dc x R ra t).Region T (.loop j pm q g) := by
  xenter hg
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbx, hjl, hlr, hok, hacc, hgr, hkp, hidk, hfar, hLA, hrL, hstk, hdc, hsh, hin⟩ := hpre
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  rcases Nat.lt_or_ge j x.ls.length with hj | hj
  · have hne : s.regs.rbx.toBitVec ≠ x.base + BitVec.ofNat 64 (enc x.ls).length := by
      rw [hbx]; intro h; have := (cursor_eq_iff hLA hjl x.base).1 h; lia
    have hoL : off x.ls j ≤ x.L.length := by have := off_lt hj; have := hLA.2.2.1; lia
    rw [loopMem_rd, rdCells_gen]
    refine wpS_weak (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (scr_out _ _))))))) ?_
    rw [loopF_gap]
    rw [lend_split x.base x.L hoL, ← h14, ← h15]
    generalize hTb : RdT s.regs.r14.toBitVec g = Tb
    xrun hg
    xcallHe hpg with (⟨pm.1, pm.2, toW q, x.base + BitVec.ofNat 64 (off x.ls j), x.L.drop (off x.ls j), false⟩ : PgArgsG V W)
      (frame := F)
    case hd => lia
    case hmem =>
      simp only [withScr, pgLineN, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PCellsN, hfar.1]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs => exact ⟨hbx, rfl, lineAt_off hLA hj, hok, by rw [hfar.1]; exact hin.drop hoL⟩
    case hacc =>
      refine ⟨hrL.within ?_, ?_⟩
      · rw [List.length_drop, off_toNat (by have := hLA.2.2.2; lia)]; lia
      · show PAccG V W s.regs.r15.toBitVec s.regs.r14.toBitVec (toW q) pm.2
        rw [h14, h15]; exact ⟨⟨hacc.1.1, hacc.1.2.1, hacc.1.2.2.1, hacc.1.2.2.2.1⟩, hacc.2⟩
    case hstk => exact stk_call2 hsp hstk0 hdc
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl (hT _ (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2⟩, ?_⟩)))
      have h0 := ConLecheX86.Prove.F1.Apply.any_frame hm'; xdrop_s h0
    case hret =>
      intro s' hres
      simp only [withScr, pgLineN]
      refine wpS_open3S (fun p' k' q1 hφ mac => ?_)
      obtain ⟨hst', hok', hacc', hgr', hkp', hidk', hfar'⟩ := hφ
      have hbx' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) := by
        have hres' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j) +
            BitVec.ofNat 64 ((line (x.L.drop (off x.ls j))).length + 1) := hres
        rw [hres', line_off hLA hj, off_succ hj, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      xrun hg
      have hf2 := hfar.trans hfar'
      simp only [PCellsN, hf2.1]
      xcut (.loop (j + 1) (p', k') (ofW q1) { g with macc := mac })
      · refine ⟨hsp, hal, h14, h15, rfl, hkept, hbx', hj, ?_, hok', ⟨⟨by rw [← h14, ← h15]; exact hacc'.1.1, by rw [← h14]; exact hacc'.1.2.1, hacc'.1.2.2.1,
          by rw [← h14]; exact hacc'.1.2.2.2, hacc.1.2.2.2.2⟩, hacc'.2.1, hacc'.2.2.1, by rw [← h14]; exact hacc'.2.2.2⟩, Grow2.trans hgr hgr', W.keep_trans hkp hkp', ConLecheX86.Prove.Twin.IdKeepW.trans' hidk hidk', hf2, hLA, hrL,
          hstk0, hdc, ⟨hsh.kn, hsh.km, hsh.kl, hsh.vn, hsh.vm, hsh.vl, hsh.msk, fun h0 => ⟨(hsh.bare h0).kn, (hsh.bare h0).km, (hsh.bare h0).kl, (hsh.bare h0).vn, (hsh.bare h0).vm, (hsh.bare h0).vl, (hsh.bare h0).msk⟩⟩, hin⟩
        have h1 : lineStepR (applyLineMF2 room) (pm.1, pm.2.m) x.ls[j] = .ok (p', k'.m) := by rw [← line_off hLA hj]; exact hst'
        rw [List.take_succ_eq_append_getElem hj, linesR_append, hlr]
        dsimp only
        rw [linesR_cons, h1]; rfl
      · rw [loopMem_rd, rdCells_gen, ← h14]
        show m ⊨ (((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ g.nimg) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ g.pimg) ∗
          ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ g.noff) ∗ memRegion (s.regs.r14.toBitVec + 2424864#64) 8 ∗
          (((s.regs.r14.toBitVec + 4032#64) ↦₃₂ mac) ∗ memRegion (s.regs.r14.toBitVec + 4040#64) 8) ∗ RdT s.regs.r14.toBitVec g) ∗ _
        rw [hTb]
        rw [loopF_gap]
        rw [lend_split x.base x.L hoL, ← h14, ← h15]
        simp only [toW, ofW]
        xsep hm
      · show (x.ls.length - (j + 1)) + 1001 < (x.ls.length - j) + 1001
        lia
  · have hjl' : j = x.ls.length := by lia
    have heq : s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length := by
      rw [hbx, (cursor_eq_iff hLA hjl x.base).2 hjl']
    have heq' : s.regs.rbx.toBitVec = (gapArgs pm.2.g x).base + BitVec.ofNat 64 (enc (gapArgs pm.2.g x).ls).length := heq
    simp only [LoopMem]
    rw [cells_gap]
    xrun hg
    xcut (.done j pm q g)
    · exact ⟨hsp, h14, h15, hdf, hkept, ⟨hlr, hok, hacc, hgr, hkp, hidk, hfar, hjl, fun h => absurd h (by lia), hLA, hrL, hin, by rw [hsp, BitVec.toNat_add, show (72#64 : BitVec 64).toNat = 72 from rfl]; lia⟩, hstk0, hdc, hsh, hbx⟩
    · simp only [LoopMem]
      rw [cells_gap]
      exact hm
    · show 1000 < (x.ls.length - j) + 1001
      lia

set_option maxHeartbeats 1000000 in
theorem g_done {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (T : MachineState → Prop) (i : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd) :
    (gcuts room dc x R ra t).Region T (.done i pm q g) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hkept, hres, hstk, hdc, hsh, hbx⟩ := hpre
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hres.acc.1.2.2.2.2
  have r1 : RdOK (s.regs.r14.toBitVec + 2424888#64) 8 := rdTab_rd hwT 2424888 8 (by decide) (by decide)
  clear hwT
  simp only [LoopMem, RdCells]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__wipe", "ps_lines__out"]
  ·
    rename_i h0
    xcut (.out i pm q g)
    · exact ⟨hsp, h14, h15, hdf, hkept, hres, hstk, hdc, hsh.bare h0, hbx⟩
    · simp only [LoopMem, RdCells]
      rw [← h14, ← h15]
      exact hm
  ·
    xcut (.wipe .num 0 i pm q g g.kn)
    · exact ⟨hsp, h14, h15, hdf, hkept, hres, hstk, hdc, hsh.vn, hsh.vm, hsh.vl, hsh.msk, rfl, by decide, hsh.kn, ⟨rfl, hsh.km, hsh.kl⟩, rfl, rfl, hbx⟩
    · simp only [LoopMem, RdCells]
      rw [← h14, ← h15]
      exact hm
    · show 150 * 2 + (512 - 0) < 1000
      lia

set_option maxHeartbeats 1000000 in
theorem g_out {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) {T : MachineState → Prop} (hT : ∀ st, (psLinesN V (withTab W) room).Outcome (dc + 80) x R ra t st → T st) (hH : HandH room dc x R ra t T)
    (i : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd) :
    (gcuts room dc x R ra t).Region T (.out i pm q g) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hkept, hres, hstk, hdc, hcl, hbx⟩ := hpre
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hr : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hbe : (gapArgs pm.2.g x).base + BitVec.ofNat 64 (enc (gapArgs pm.2.g x).ls).length = x.base + BitVec.ofNat 64 (enc x.ls).length := rfl
  have hcur := cursor_eq_iff hres.at_ hres.le x.base
  simp only [LoopMem]
  xrun hk stops ["ps_plain"]
  ·
    rename_i hne
    refine exit_runs (fun m hm => ?_)
    have hlt : i < x.ls.length := by
      rcases Nat.lt_or_ge i x.ls.length with h | h
      · exact h
      · exact absurd (hbx.trans (hcur.2 (Nat.le_antisymm hres.le h))) (by simpa [hbe] using hne)
    refine Runs.mono (hH i pm q g _ hlt hres hcl hstk0 hdc ?_ ?_ ?_ ?_ ?_ ?_ ?_) (fun _ h => Or.inl h)
    · rcases h : t.regs.rsp with ⟨v⟩
      rw [h] at hsp
      exact congrArg _ hsp.symm
    · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    · exact hdf
    · exact hkept
    · exact hbx
    · exact hbe
    · rw [hr]
      simp only [LoopMem]
      exact hm
  ·
    rename_i heq
    have hi : i = x.ls.length := by
      rcases Nat.lt_or_ge i x.ls.length with h | h
      · exact absurd (hcur.1 (hbx.symm.trans (by simpa [hbe] using heq))) (by lia)
      · exact Nat.le_antisymm hres.le h
    subst hi
    xend
    refine hT _ (gaps_ret (r := s.regs.rsp.toBitVec) hdc pm q g hcl hsp rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept hres ?_)
    simp only [LoopMem]
    exact hm

theorem gcuts_all {k k' : Nat} (hk : XInfixAt code k) (hg : XInfixAt gcode k') (room : Room) (dc : Nat) (hpg : (withScr (pgLineN V W room)).Meets dc (Kraken.Labels.label! "pg_line"))
    (x : LsArgsG V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop} (hT : ∀ st, (psLinesN V (withTab W) room).Outcome (dc + 80) x R ra t st → T st)
    (hH : HandH room dc x R ra t T) (c : GCut V W) : (gcuts room dc x R ra t).Region T c :=
  match c with
  | .loop j pm q g => g_loop hg room dc hpg x R ra t hT j pm q g
  | .done i pm q g => g_done hk room dc x R ra t T i pm q g
  | .wipe .num j i pm q g rest => g_wipe0 hk room dc x R ra t T j i pm q g rest
  | .wipe .nam j i pm q g rest => g_wipe1 hk room dc x R ra t T j i pm q g rest
  | .wipe .lst j i pm q g rest => g_wipe2 hk room dc x R ra t T j i pm q g rest
  | .out i pm q g => g_out hk room dc x R ra t hT hH i pm q g

theorem gaps_stands {k k' : Nat} (hk : XInfixAt code k) (hg : XInfixAt gcode k') : GapsStatement V W :=
  fun room dc hpg x R ra t _ hT hH j pm q g _ hpre hm =>
    (gcuts room dc x R ra t).runs_label (gcuts_all hk hg room dc hpg x R ra t hT hH) (.loop j pm q g) rfl hpre hm

theorem done_stands {k k' : Nat} (hk : XInfixAt code k) (hg : XInfixAt gcode k') (room : Room) (dc : Nat) (hpg : (withScr (pgLineN V W room)).Meets dc (Kraken.Labels.label! "pg_line"))
    (x : LsArgsG V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop} (hT : ∀ st, (psLinesN V (withTab W) room).Outcome (dc + 80) x R ra t st → T st)
    (hH : HandH room dc x R ra t T) (i : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd) (s : MachineData)
    (hpre : DoneRegs room dc x t i pm q g s) (hm : Satisfies (LoopMem dc (gapArgs pm.2.g x) R ra t (gapImg pm.2.F q) g s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_lines__done") s T :=
  (gcuts room dc x R ra t).runs_label (gcuts_all hk hg room dc hpg x R ra t hT hH) (.done i pm q g) rfl hpre hm

end ConLecheX86.F2.Prove.F1.Gap
