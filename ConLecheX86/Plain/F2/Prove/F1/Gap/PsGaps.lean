import ConLecheX86.Plain.F2.Prove.F1.Gap.PsGapsWipe0
import ConLecheX86.F2.Prove.F1.Gap.Tail
import ConLecheX86.Plain.F2.Prove.F1.Gap.PsGapsWipe1
import ConLecheX86.Plain.F2.Prove.F1.Gap.PsGapsWipe2
import ConLecheX86.Hand.Prove.F1.PsLinesInlineSep

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1 (line bytesU off_toNat)
open ConLecheX86.Prove.F1.Lines (enc)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_lt off_succ line_off lineAt_off cursor_eq_iff lend_split)
open ConLecheX86.Prove.F1.RenumLines (lineStepR linesR linesR_cons linesR_append)
open ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PsLines2 _root_.ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost] {V : Tables2} {W : RestView}

set_option maxHeartbeats 1000000 in
/-- **The loop**: the next line to `pg_line`, or the end. -/
theorem g_loop {k : Nat} (hg : XInfixAt gcode k) (room : Room) (dc : Nat) (hpg : (pgLineG V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (x : LsArgsG V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd) :
    (gcuts room dc x R ra t).Region ((psLinesG V (withTab W) room).Outcome (dc + 80) x R ra t) (.loop j pm q g) := by
  xenter hg
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbx, hjl, hlr, hok, hacc, hgr, hkp, hidk, hfar, hLA, hrL, hstk, hdc, hsh, hin⟩ := hpre
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [LoopMem]
  rw [cells_gap]
  rcases Nat.lt_or_ge j x.ls.length with hj | hj
  · have hne : s.regs.rbx.toBitVec ≠ x.base + BitVec.ofNat 64 (enc x.ls).length := by
      rw [hbx]; intro h; have := (cursor_eq_iff hLA hjl x.base).1 h; omega
    have hoL : off x.ls j ≤ x.L.length := by have := off_lt hj; have := hLA.2.2.1; omega
    show wpS _ _ _ s (Satisfies (((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ g.fn) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.ie) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₃₂ g.off) ∗ ((s.regs.rsp.toBitVec + 20#64) ↦₃₂ g.w20) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ g.cnt) ∗
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ (x.base + BitVec.ofNat 64 (enc x.ls).length)) ∗
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dc) dc ∗
      (((x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (W.ro ∗ chunkCells x.k.cs) ∗
        (PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec (toW q) ∗ ((t.regs.r14.toBitVec + 3696#64) ↦₃₂ gapWord pm.2.g) ∗ FarCells t.regs.r14.toBitVec pm.2.F) ∗
        RdCells t.regs.r14.toBitVec g) ∗ R)))
    rw [lend_split x.base x.L hoL, ← h14, ← h15]
    generalize hT : RdCells s.regs.r14.toBitVec g = T
    xrun hg
    xcallHe hpg with (⟨pm.1, pm.2, toW q, x.base + BitVec.ofNat 64 (off x.ls j), x.L.drop (off x.ls j), false⟩ : PgArgsG V W)
      (frame := F)
    case hd => omega
    case hmem =>
      simp only [pgLineG, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PCellsG, hfar.1]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs => exact ⟨hbx, rfl, lineAt_off hLA hj, hok, by rw [hfar.1]; exact LineIn.drop hin hoL⟩
    case hacc =>
      refine ⟨hrL.within ?_, ?_⟩
      · rw [List.length_drop, off_toNat (by have := hLA.2.2.2; omega)]; omega
      · show PAccG V W s.regs.r15.toBitVec s.regs.r14.toBitVec (toW q) pm.2
        rw [h14, h15]; exact ⟨⟨hacc.1.1, hacc.1.2.1, hacc.1.2.2.1, hacc.1.2.2.2.1⟩, hacc.2⟩
    case hstk => exact stk_call2 hsp hstk0 hdc
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2⟩, ?_⟩))
      have h0 := ConLecheX86.Prove.F1.Apply.any_frame hm'; xdrop_s h0
    case hret =>
      intro s' hres
      simp only [pgLineG]
      refine wpS_open3 (fun p' k' q1 hφ => ?_)
      obtain ⟨hst', hok', hacc', hgr', hkp', hidk', hfar'⟩ := hφ
      replace hidk' := keep0 hidk' (hidk.xl.trans x.x0)
      have hbx' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) := by
        have hres' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j) +
            BitVec.ofNat 64 ((line (x.L.drop (off x.ls j))).length + 1) := hres
        rw [hres', line_off hLA hj, off_succ hj, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      xrun hg
      have hf2 := hfar.trans hfar'
      simp only [PCellsG, hf2.1]
      xcut (.loop (j + 1) (p', k') (ofW q1) g)
      · refine ⟨hsp, hal, h14, h15, rfl, hkept, hbx', hj, ?_, hok', ⟨⟨by rw [← h14, ← h15]; exact hacc'.1.1, by rw [← h14]; exact hacc'.1.2.1, hacc'.1.2.2.1,
          by rw [← h14]; exact hacc'.1.2.2.2, hacc.1.2.2.2.2⟩, hacc'.2⟩, Grow2.trans hgr hgr', W.keep_trans hkp hkp', ConLecheX86.Prove.Twin.IdKeep.trans' hidk hidk', hf2, hLA, hrL,
          hstk0, hdc, hsh, hin⟩
        have h1 : lineStepR (applyLineMF2 room) (pm.1, pm.2.m) x.ls[j] = .ok (p', k'.m) := by rw [← line_off hLA hj]; exact hst'
        rw [List.take_succ_eq_append_getElem hj, linesR_append, hlr]
        dsimp only
        rw [linesR_cons, h1]; rfl
      · simp only [LoopMem]
        rw [cells_gap]
        show m ⊨ ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ g.fn) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.ie) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₃₂ g.off) ∗ ((s.regs.rsp.toBitVec + 20#64) ↦₃₂ g.w20) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ g.cnt) ∗
          ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ (x.base + BitVec.ofNat 64 (enc x.ls).length)) ∗
          memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dc) dc ∗
          (((x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (W.ro ∗ chunkCells x.k.cs) ∗
            (PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q1 ∗ ((t.regs.r14.toBitVec + 3696#64) ↦₃₂ gapWord k'.g) ∗ FarCells t.regs.r14.toBitVec k'.F) ∗
            RdCells t.regs.r14.toBitVec g) ∗ R)
        rw [lend_split x.base x.L hoL, ← h14, ← h15, hT]
        xsep hm
      · show (x.ls.length - (j + 1)) + 1001 < (x.ls.length - j) + 1001
        omega
  · have hjl' : j = x.ls.length := by omega
    have heq : s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length := by
      rw [hbx, (cursor_eq_iff hLA hjl x.base).2 hjl']
    have heq' : s.regs.rbx.toBitVec = (gapArgs pm.2.g x).base + BitVec.ofNat 64 (enc (gapArgs pm.2.g x).ls).length := heq
    xrun hg
    xcut (.done pm q g)
    · exact ⟨hsp, h14, h15, hdf, hkept, ⟨by rw [hjl', List.take_length] at hlr; exact hlr, hok, hacc, hgr, hkp, hidk, hfar⟩, hstk0, hdc, hsh⟩
    · simp only [LoopMem]
      rw [cells_gap]
      exact hm
    · show 1000 < (x.ls.length - j) + 1001
      omega

set_option maxHeartbeats 1000000 in
/-- **Behind the last line**: the tables are emptied, when they were used. -/
theorem g_done {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd) :
    (gcuts room dc x R ra t).Region ((psLinesG V (withTab W) room).Outcome (dc + 80) x R ra t) (.done pm q g) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hkept, hres, hstk, hdc, hsh⟩ := hpre
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hres.acc.1.2.2.2.2
  have r1 : RdOK (s.regs.r14.toBitVec + 2424888#64) 8 := rdTab_rd hwT 2424888 8 (by decide) (by decide)
  clear hwT
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [LoopMem, RdCells]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__wipe"]
  · xcut (.wipe .num 0 pm q g g.kn)
    · exact ⟨hsp, h14, h15, hdf, hkept, hres, hstk0, hdc, hsh.vn, hsh.vm, hsh.vl, rfl, by decide, hsh.kn, ⟨rfl, hsh.km, hsh.kl⟩, rfl, rfl⟩
    · simp only [LoopMem, RdCells]
      rw [← h14, ← h15]
      exact hm
    · show 150 * 2 + (512 - 0) < 1000
      omega
  ·
    rename_i h0
    xend
    refine gaps_ret (r := s.regs.rsp.toBitVec) hdc pm q g (hsh.bare h0) hsp rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept hres ?_
    simp only [LoopMem, RdCells]
    rw [← h14, ← h15]
    exact hm

/-- **`ps_plain__gaps`**: from the state there every run reaches an outcome of the call. -/
theorem gaps_stands {k k' : Nat} (hk : XInfixAt code k) (hg : XInfixAt gcode k') : GapsStatement V W :=
  fun room dc hpg x R ra t j pm q g _ hpre hm =>
    (gcuts room dc x R ra t).runs_label (fun c => match c with
      | .loop j pm q g => g_loop hg room dc hpg x R ra t j pm q g
      | .done pm q g => g_done hk room dc x R ra t pm q g
      | .wipe .num j pm q g rest => g_wipe0 hk room dc x R ra t j pm q g rest
      | .wipe .nam j pm q g rest => g_wipe1 hk room dc x R ra t j pm q g rest
      | .wipe .lst j pm q g rest => g_wipe2 hk room dc x R ra t j pm q g rest) (.loop j pm q g) rfl hpre hm

end ConLecheX86.F2.Prove.F1.Gap

end ConLecheX86.Plain
