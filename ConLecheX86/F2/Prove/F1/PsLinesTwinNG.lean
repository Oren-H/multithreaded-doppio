import ConLecheX86.F2.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Prove.F10.TwinC
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines
variable {V : Tables2} {W : RestView} [XHost]

theorem r_entryT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cutsT room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hLA, hok⟩, ⟨hrL, hrN, hacc⟩, ⟨hsr, hsw⟩, hdc⟩ := hpre
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  xcut (.next 0 x.p x.q)
  · refine ⟨by rw [← hsp]; bv_omega, by bv_omega, h14, h15, hdf, hkept, hsi, ?_, Nat.zero_le _, rfl, hok,
      by rw [← h14, ← h15]; exact hacc, Grow2.refl _, W.keep_refl _, Twin.IdKeep.refl' _, hLA, hrL, hrN, ?_,
      hdc, ?_⟩
    · show s.regs.rdi.toBitVec = _
      rw [hdi, off_zero]; simp
    · rw [← hsp]; exact ⟨hsr, hsw⟩
    · exact ConLecheX86.Hand.Prove.F1.PsLinesPred627.Pred.none (by show (18446744073709551615#64 : BitVec 64).msb = true; decide)
        (by first | decide | rfl | simp)
  · have e : s.regs.rsp.toBitVec - 32#64 = (s.regs.rsp.toBitVec - 56#64) + 24#64 := by bv_omega
    have e1 : s.regs.rsp.toBitVec - 24#64 = (s.regs.rsp.toBitVec - 56#64) + 32#64 := by bv_omega
    have e2 : s.regs.rsp.toBitVec - 16#64 = (s.regs.rsp.toBitVec - 56#64) + 40#64 := by bv_omega
    have e3 : s.regs.rsp.toBitVec - 8#64 = (s.regs.rsp.toBitVec - 56#64) + 48#64 := by bv_omega
    have e4 : s.regs.rsp.toBitVec - 56#64 + 56#64 = s.regs.rsp.toBitVec := by bv_omega
    have e5 : s.regs.rsp.toBitVec - 40#64 = (s.regs.rsp.toBitVec - 56#64) + 16#64 := by bv_omega
    have e6 : s.regs.rsp.toBitVec - 48#64 = (s.regs.rsp.toBitVec - 56#64) + 8#64 := by bv_omega
    rw [e, e1, e2, e3, e5, e6, region_top_split (r := s.regs.rsp.toBitVec - 56#64) (n := 8) (by omega) (by omega),
      show dc + 8 - 8 = dc by omega] at hm
    simp only [ConLecheX86.F2.Prove.Twin.psLinesCT, MachineData.noMem] at hm
    simp only [LoopMem]
    rw [e4, ← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15]
    rw [← h14, ← h15] at hm
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left (ConLecheX86.Hand.Prove.F1.PsLinesPred2.p2Cells_entry _))))))) ?_
    xsep hm
  · omega

/-! ## The loop head: the fast paths, the general path, and the return -/

/-- **The twin of `r_next`**: at the end of the lines the epilogue and the return
with `linesM` of all the lines; otherwise the 8-byte word at the cursor picks `app`, `ie` or `forallE`, else the
general reader. The four `xcut`s into a line pass the ghost unchanged and hand the invariant over whole as `hL`,
so the new conjunct travels inside it; the RETURN is where it is spent, as `hres`' sixth component. -/
theorem r_nextT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W) :
    (cutsT room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t) (.next j p q) := by
  xenter hk
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hidk, hLA, hrL, hrN, hstk,
    hdc, hP⟩ := hpre
  rcases Nat.lt_or_ge j x.ls.length with hj | hj
  · have hne : s.regs.rbx.toBitVec ≠ s.regs.rbp.toBitVec := by
      rw [hbx, hbp]; intro h; have := (cursor_eq_iff hLA hjl x.base).1 h; omega
    have hin := in_bytes hLA hj (Nat.zero_le _) (show 8 ≤ 64 by omega)
    have r0 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rbx.toBitVec)
      (off x.ls j) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hbx
    have hrd : X86WP.RdOK s.regs.rbx.toBitVec 8 :=
      X86WP.RdOK.within hrL (by rw [hbx, off_toNat (by have := hLA.2.2.2; omega)]; omega)
    have hL : LoopRegsT room dc x t j p q s :=
      ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hidk, hLA, hrL, hrN, hstk, hdc, hP⟩
    have hw8 : (List.take 8 (List.drop (off x.ls j) x.L)).length = 8 := by
      simp only [List.length_take, List.length_drop]; omega
    have hD8 : (D x j).take 8 = bytesU (List.take 8 (List.drop (off x.ls j) x.L)) := by
      simp only [D, bytesU_take]
    xrun hk
    ·
      rename_i hc
      xcut (.app j p q)
      · refine ⟨hL, hj, ?_⟩
        rw [hD8]
        exact wob_eq (w := .W64) hw8 (by decide) (by rw [hc]; decide)
      · exact hm
      · omega
    ·
      rename_i hc
      xcut (.ie j p q)
      · refine ⟨hL, hj, ?_⟩
        have h4 : (D x j).take 4 = bytesU ((List.take 8 (List.drop (off x.ls j) x.L)).take 4) := by
          rw [bytesU_take, ← hD8, List.take_take]; simp
        rw [h4]
        exact wob_eq (w := .W32) (by simp only [List.length_take, hw8]; decide) (by decide)
          (by rw [← wob_low32 hw8, hc]; decide)
      · exact hm
      · omega
    ·
      rename_i hc
      xcut (.pi j p q)
      · refine ⟨hL, hj, ?_⟩
        rw [hD8]
        exact wob_eq (w := .W64) hw8 (by decide) (by rw [hc]; decide)
      · exact hm
      · omega
    ·
      xcut (.gen j p q)
      · exact ⟨hL, hj⟩
      · exact hm
      · omega
  · have hjl' : j = x.ls.length := by omega
    have heq : s.regs.rbx.toBitVec = s.regs.rbp.toBitVec := by
      rw [hbx, hbp, (cursor_eq_iff hLA hjl x.base).2 hjl']
    obtain ⟨hsr, hsw⟩ := hstk
    rw [hsp] at hsr hsw
    simp only [LoopMem]
    xrun hk
    xend
    refine ps_retT (r := s.regs.rsp.toBitVec) hdc p q hsp rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨by rw [hjl', List.take_length] at hlm; exact hlm, hok, hacc, hgr, hkp, hidk⟩ ?_
    simp only [LoopMem]
    exact hm

/-! ## The general path: the one site that composes all three keep-facts -/

/-- **The twin of `r_gen`**: `pg_line(line, 0)` by `Twin.pgLineCT`, then the loop head
before line `k + 1`. The callee's post has SIX pure components now, the sixth being `IdKeep x.q.ids q'.ids`, and
the advancing cut composes it with `Twin.IdKeep.trans' hidk hidk'`. -/
theorem r_genT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hpg : (ConLecheX86.F2.Prove.Twin.pgLineCT V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W) :
    (cutsT room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t) (.gen j p q) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hidk, hLA, hrL, hrN, hstk,
    hdc, hP⟩, hj⟩ := hpre
  have hoL : off x.ls j ≤ x.L.length := by have := off_lt hj; have := hLA.2.2.1; omega
  simp only [LoopMem]
  rw [lend_split x.base x.L hoL, ← h14, ← h15]
  xrun hk
  xcallHe hpg with (⟨p, q, x.base + BitVec.ofNat 64 (off x.ls j), x.L.drop (off x.ls j), false⟩ : PgArgs V W)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Twin.pgLineCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    exact ⟨hbx, rfl, lineAt_off hLA hj, hok⟩
  case hacc =>
    refine ⟨hrL.within ?_, by rw [h14, h15]; exact hacc⟩
    rw [List.length_drop, off_toNat (by have := hLA.2.2.2; omega)]; omega
  case hstk => exact stk_call hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ps_endT h14 h15 hkept hends (drop7 hm')))
  case hret =>
    intro s' hres
    simp only [ConLecheX86.F2.Prove.Twin.pgLineCT]
    refine wpS_open2 (fun p' q' hφ => ?_)
    obtain ⟨hst, hok', hacc', hgr', hkp', hidk'⟩ := hφ
    have hst' : lineStep room p x.ls[j] = .ok p' := by
      rw [← line_off hLA hj]; exact hst
    xrun hk
    xcut (.next (j + 1) p' q')
    · refine ⟨hsp, hal, h14, h15, rfl, hkept, hbp, ?_, by omega, linesM_take_succ hj hlm hst', hok',
        by rw [← h14, ← h15]; exact hacc', Grow2.trans' hgr hgr', W.keep_trans hkp hkp',
        Twin.IdKeep.trans' hidk hidk', hLA, hrL, hrN, hstk, hdc, hP⟩
      have hres' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j) +
          BitVec.ofNat 64 ((line (x.L.drop (off x.ls j))).length + 1) := hres
      show s'.regs.rdx.toBitVec = _
      rw [hres', line_off hLA hj, off_succ hj, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    · simp only [LoopMem]
      rw [lend_split x.base x.L hoL, ← h14, ← h15]
      xsep hm
    · omega

end ConLecheX86.F2.Prove.F1.PsLines
