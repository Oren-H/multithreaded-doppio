import ConLecheX86.F2.Prove.F1.Gap.PsDefs
import ConLecheX86.F2.Prove.F1.Gap.PsStep
import ConLecheX86.F2.Prove.F1.PsLines2GenB
import ConLecheX86.F2.Prove.F1.PsLines2Entry
import ConLecheX86.F2.Prove.F1.Gap.PsGapsCuts
import ConLecheX86.F2.Prove.F1.Gap.Tail
import ConLecheX86.Hand.Prove.F1.PsLinesInlineSep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

open ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.F2.Prove.F1.Gap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost] {LG : LGT}

/-- The reader's tables where the loop is left. -/
theorem RdShape.of {p : PState} {m : ConLecheX86.Prove.F1.Apply.IdImg} {g : Rd} (h : RdSt LG p m (gNorm g)) (w : BitVec 32) (c : BitVec 64) (a : BitVec 32) : RdShape { g with w20 := w, cnt := c, macc := a } := by
  have e : (gNorm g).kn = g.kn ∧ (gNorm g).km = g.km ∧ (gNorm g).kl = g.kl ∧ (gNorm g).vn = g.vn ∧ (gNorm g).vm = g.vm ∧ (gNorm g).vl = g.vl ∧ (gNorm g).lim = g.lim ∧ (gNorm g).mn = g.mn ∧ (gNorm g).ml = g.ml := by
    unfold gNorm; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e
  have a1 := h.num.lk; have a2 := h.nam.lk; have a3 := h.lst.lk; have a4 := h.num.lv; have a5 := h.nam.lv; have a6 := h.lst.lv; have a7 := h.num.lm; have a8 := h.lst.lm
  have hb := h.bare
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4; rw [e5] at a5; rw [e6] at a6; rw [e8] at a7; rw [e9] at a8
  rw [e1, e2, e3, e7] at hb
  refine ⟨a1, a2, a3, a4, a5, a6, ⟨a7, a8⟩, fun h0 => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hb h0
  exact ⟨⟨_, b1.trans (set0 4095 _ _)⟩, ⟨_, b2.trans (set0 1023 _ _)⟩, ⟨_, b3.trans (set0 1023 _ _)⟩, a4, a5, a6, ⟨a7, a8⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`ps_lines__gen`**: `pg_line(line, 0)` with the reader's tables in the frame, then the next line, or the next image first when the line
made an expression. -/
theorem r_genG {k : Nat} (hk : XInfixAt PsLines2.code k) (room : Room) (dc : Nat) (hLG : LGKeep LG)
    (hpg : (withScr (pgLineN V W room)).Meets dc (Kraken.Labels.label! "pg_line"))
    (x : LsArgsG V (withTab W)) (hx : ConLecheX86.Link.Renum.DenseAt x.p x.k.m) (hcR : ∀ c ∈ x.k.cs, RdOK c.1 c.2.length) (hin : LineIn x.k.cs x.base x.L) (R : SepProp) (ra : Int64) (t : MachineData) (hgaps : GapsStatement V W)
    {T : MachineState → Prop} (hT : ∀ st, (psLinesN V (withTab W) room).Outcome (dc + 80) x R ra t st → T st) (hH : HandH room dc x R ra t T)
    (j : Nat) (p : PState) (q : PImg V (withTab (farView (gapWord false) x.k.cs W))) (g : Rd) :
    (cuts (W := farView (gapWord false) x.k.cs W) LG room dc (gapArgs false x) R ra t).Region T
      (.gen j p q g) := by
  xenter hk
  obtain ⟨⟨hC, hbx, h11, hP⟩, hj⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hidk, hLA, hrL, hrN, hstk, hdc, hst⟩ := hC
  obtain ⟨q, F, rfl⟩ : ∃ (q0 : PImg V (withTab W)) (F : FarImg), q = gapImg F q0 := ⟨⟨q.img, q.vi, q.ids, q.wi.1⟩, q.wi.2, rfl⟩
  obtain ⟨ho1, ho2, ho3, hF⟩ := hok
  obtain ⟨hc1, hc2, hc3, ⟨hc4, hFa⟩, hc5⟩ := hacc
  replace hF : FarFree F := hF
  replace hFa : F.acc ∧ ConLecheX86.Prove.F1.Apply.NamAcc s.regs.r14.toBitVec := by rw [h14]; exact hFa
  have hok : POK V (withTab W) p q := ⟨ho1, ho2, ho3⟩
  have hacc : PAcc V (withTab W) t.regs.r15.toBitVec t.regs.r14.toBitVec q := ⟨hc1, hc2, hc3, hc4, hc5⟩
  replace hj : j < x.ls.length := hj
  replace hbx : s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j) := hbx
  replace hjl : j ≤ x.ls.length := hjl
  replace hlm : linesM room x.p (x.ls.take j) = .ok p := hlm
  replace hLA : LinesAt x.ls x.L := hLA
  replace hrL : RdOK x.base x.L.length := hrL
  replace hgr : Grow2 x.q.img q.img := hgr
  obtain ⟨hkp, hFb, hFl⟩ := hkp
  replace hkp : W.keep x.q.wi q.wi := hkp
  replace hFb : F.base = x.k.F.base := hFb
  replace hFl : F.ws.length = x.k.F.ws.length := hFl
  replace hidk : ConLecheX86.Prove.Twin.IdKeepW x.q.ids q.ids := hidk
  have hoL : off x.ls j ≤ x.L.length := by have := off_lt hj; have := hLA.2.2.1; lia
  have hsz := hok.1.ex.size
  have hle := hok.1.ex.le
  have hcap := hok.1.cap
  have hnle := hok.1.nm.le
  have hS := hacc.1.state
  rw [← h14] at hS
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  have w1 : WrOK (s.regs.r14.toBitVec + 2424864#64) 8 := rdTab_wr hwT 2424864 8 (by decide) (by decide)
  have w2 : WrOK (s.regs.r14.toBitVec + 2424832#64) 8 := rdTab_wr hwT 2424832 8 (by decide) (by decide)
  have w3 : WrOK (s.regs.r14.toBitVec + 2424840#64) 8 := rdTab_wr hwT 2424840 8 (by decide) (by decide)
  have w4 : WrOK (s.regs.r14.toBitVec + 2424848#64) 4 := rdTab_wr hwT 2424848 4 (by decide) (by decide)
  clear hwT
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  rw [loopMem_rd, rdCells_gen, ← h14]
  refine wpS_weak (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (scr_out _ _))))))) ?_
  rw [loopF_gap]
  generalize hTb : RdT s.regs.r14.toBitVec g = Tb
  simp only [PCells, IdCells, toW]
  rw [lend_split x.base x.L hoL, ← h14, ← h15]
  xrun hk
  have hgp : GapOK p (denseOf p) q.img q.ids false := .ofImg hok.1
  xcallHe hpg with (⟨p, ⟨denseOf p, denseOf p, false, x.k.cs, F, turnFars q.ids⟩, toW q, x.base + BitVec.ofNat 64 (off x.ls j), x.L.drop (off x.ls j), false⟩ : PgArgsG V W)
    (frame := FR)
  case hd => lia
  case hmem =>
    simp only [withScr, pgLineN, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PCellsN, PCells, IdCells, toW]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hbx, rfl, lineAt_off hLA hj, ⟨hgp, hok.2.1, hok.2.2, hF.ok hgp _⟩, hin.drop hoL⟩
  case hacc =>
    refine ⟨hrL.within ?_, ?_⟩
    · rw [List.length_drop, off_toNat (by have := hLA.2.2.2; lia)]; lia
    · refine ⟨?_, hcR, hFa⟩
      show PAcc V W s.regs.r15.toBitVec s.regs.r14.toBitVec (toW q)
      rw [h14, h15]; exact ⟨hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1⟩
  case hstk => exact stk_call2 hsp hstk0 hdc
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (hT _ (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩, ?_⟩)))
    have h0 := ConLecheX86.Prove.F1.Apply.any_frame hm'; xdrop_s h0
  case hret =>
    intro s' hres
    simp only [withScr, pgLineN]
    refine wpS_open3S (fun p' k' q1 hφ mac => ?_)
    obtain ⟨hst', hok', ⟨hacc', -, hFs⟩, hgr', hkp', hidk', hfar'⟩ := hφ
    have hFa' : k'.F.acc ∧ ConLecheX86.Prove.F1.Apply.NamAcc t.regs.r14.toBitVec := ⟨hFs.1, by rw [← h14]; exact hFs.2⟩
    obtain ⟨m', r', b', cs', F', fs'⟩ := k'
    obtain ⟨rfl, hFb', hFl'⟩ := hfar'
    have hfar2 : x.k.keep ⟨m', r', b', x.k.cs, F', fs'⟩ := ⟨rfl, hFb'.trans hFb, hFl'.trans hFl⟩
    have hdA : ConLecheX86.Link.Renum.DenseAt p (denseOf p) := (GapOK.ofImg hok.1).denseAt
    have hS' := hacc'.1.state
    have hacc2 : PAcc V (withTab W) t.regs.r15.toBitVec t.regs.r14.toBitVec (ofW q1) := ⟨by rw [← h14, ← h15]; exact hacc'.1, by rw [← h14]; exact hacc'.2.1, hacc'.2.2.1,
        by rw [← h14]; exact hacc'.2.2.2, hacc.2.2.2.2⟩
    have hst1 : ConLecheX86.Prove.F1.RenumLines.lineStepR (applyLineMF2 room) (p, denseOf p) x.ls[j] = .ok (p', m') := by rw [← line_off hLA hj]; exact hst'
    have hbx' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) := by
      have hres' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j) +
          BitVec.ofNat 64 ((line (x.L.drop (off x.ls j))).length + 1) := hres
      rw [hres', line_off hLA hj, off_succ hj, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    cases b' with
    | true =>
      obtain ⟨m0, hl0, hm0⟩ := RenumLines.linesR_of_linesM hx hlm
      rw [hm0.1] at hl0
      have hsh : RdShape { g with w20 := BitVec.setWidth 32 (BitVec.ofNat 64 q.ids.ne), cnt := 0#64, macc := mac } := .of hst _ _ _
      simp only [PCellsN, show gapWord true = 1#32 from rfl]
      xrun hk stops ["ps_lines__gaps"]
      refine fun m hm => runs_trans (hgaps room dc hpg x R ra t T hT hH (j + 1) (p', ⟨m', r', true, x.k.cs, F', fs'⟩) (ofW q1) { g with w20 := BitVec.setWidth 32 (BitVec.ofNat 64 q.ids.ne), cnt := 0#64, macc := mac } _ ?_ ?_)
        fun _ h => Runs.done (Or.inl h)
      · exact ⟨hsp, hal, h14, h15, rfl, hkept, hbx', hj, linesR_take hj hl0 hst1, hok', ⟨hacc2, hcR, hFa'⟩, Grow2.trans' hgr hgr', W.keep_trans hkp hkp',
          ConLecheX86.Prove.Twin.IdKeepW.trans' hidk hidk', hfar2, hLA, hrL, hstk0, hdc, hsh, hin⟩
      · unfold GapsMem
        rw [loopMem_rd, rdCells_gen, ← h14]
        show m ⊨ (((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ g.nimg) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ g.pimg) ∗
          ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ g.noff) ∗ memRegion (s.regs.r14.toBitVec + 2424864#64) 8 ∗
          (((s.regs.r14.toBitVec + 4032#64) ↦₃₂ mac) ∗ memRegion (s.regs.r14.toBitVec + 4040#64) 8) ∗ RdT s.regs.r14.toBitVec g) ∗ _
        rw [hTb, loopF_gap]
        simp only [PCellsN, show gapWord true = 1#32 from rfl, toW, ofW]
        rw [lend_split x.base x.L hoL, ← h14, ← h15]
        xsep hm
    | false =>
    obtain ⟨hmr, -, hF'⟩ := FarOK.free hok'.2.2.2
    dsimp only at hmr hF'
    subst hmr
    have hmd : m' = denseOf p' := hok'.1.dense.2
    replace hok' : POK V W p' q1 := ⟨hok'.1.dense.1, hok'.2.1, hok'.2.2.1⟩
    have hG : GenOK (W := farView (gapWord false) x.k.cs W) room (gapArgs false x) t j p (gapImg F q) p' (gapImg F' (ofW q1)) :=
      ⟨hj, lineStep_of_lineStepR hdA hmd hst1, ⟨hok'.1, hok'.2.1, hok'.2.2, hF'⟩, ⟨hacc2.1, hacc2.2.1, hacc2.2.2.1, ⟨hacc2.2.2.2.1, hFa'⟩, hacc2.2.2.2.2⟩, hgr',
        ⟨hkp', hFb', hFl'⟩, hidk'⟩
    have hsz' := hok'.1.ex.size
    have hle' := hok'.1.ex.le
    have hcap' := hok'.1.cap
    have hnle' := hok'.1.nm.le
    have hEx' := hacc'.2.2.1.2.2
    simp only [PCellsN, show gapWord false = 0#32 from rfl, PCells, IdCells]
    have hsub := (lineStep_ext hG.step).2.size
    have hgn : (gNorm g).off = g.off ∧ (gNorm g).ie = g.ie ∧ (gNorm g).fn = g.fn := by unfold gNorm; split <;> exact ⟨rfl, rfl, rfl⟩
    rw [hgn.1, hgn.2.1, hgn.2.2] at hP
    have hw : BitVec.setWidth 32 (BitVec.ofNat 64 q.ids.ne) = BitVec.ofNat 32 p.exprs.size := by
      rw [hsz]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    xrun hk stops ["ps_lines__gen_n"]
    ·
      rename_i e1 e2
      have e1' : q1.ids.nn = q.ids.nn := by
        have := congrArg BitVec.toNat e1
        simp only [BitVec.toNat_ofNat] at this; have := hok.1.nm.le; lia
      xcut (.genn (j + 1) p' (gapImg F' (ofW q1)) { g with w20 := BitVec.ofNat 32 p.exprs.size, cnt := 0#64, nimg := g.nimg, pimg := g.pimg, noff := g.noff, macc := mac } p.exprs.size)
      · exact ⟨hG.core hLG hC0 _ _ _ _ _ (Or.inr ⟨e1', by simpa using e2, rfl, rfl, rfl⟩) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, CntOK.zero .., hbx', hsub, fun h => (h11 h).1, hP, rfl⟩
      · rw [loopMem_rd, rdCells_gen, ← h14]
        show m ⊨ (((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ g.nimg) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ g.pimg) ∗
          ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ g.noff) ∗ memRegion (s.regs.r14.toBitVec + 2424864#64) 8 ∗
          (((s.regs.r14.toBitVec + 4032#64) ↦₃₂ mac) ∗ memRegion (s.regs.r14.toBitVec + 4040#64) 8) ∗ RdT s.regs.r14.toBitVec g) ∗ _
        rw [hTb]
        rw [loopF_gap]
        simp only [PCellsN, show gapWord false = 0#32 from rfl, PCells, IdCells, toW, ofW]
        rw [lend_split x.base x.L hoL, ← h14, ← h15]
        rw [hw] at hm
        xsep hm
      · show 10 * (x.ls.length - (j + 1)) + 1012 < 10 * (x.ls.length - j) + 1006
        lia
    ·
      xcut (.genn (j + 1) p' (gapImg F' (ofW q1)) { g with w20 := BitVec.ofNat 32 p.exprs.size, cnt := 0#64, nimg := 0#64, pimg := 0#64, noff := BitVec.ofInt 32 (-6), macc := mac } p.exprs.size)
      · exact ⟨hG.core hLG hC0 _ _ _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, CntOK.zero .., hbx', hsub, fun h => (h11 h).1, hP, rfl⟩
      · rw [loopMem_rd, rdCells_gen, ← h14]
        show m ⊨ (((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ 0#64) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ 0#64) ∗
          ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ 4294967290#32) ∗ memRegion (s.regs.r14.toBitVec + 2424864#64) 8 ∗
          (((s.regs.r14.toBitVec + 4032#64) ↦₃₂ mac) ∗ memRegion (s.regs.r14.toBitVec + 4040#64) 8) ∗ RdT s.regs.r14.toBitVec g) ∗ _
        rw [hTb]
        rw [loopF_gap]
        simp only [PCellsN, show gapWord false = 0#32 from rfl, PCells, IdCells, toW, ofW]
        rw [lend_split x.base x.L hoL, ← h14, ← h15]
        rw [hw] at hm
        xsep hm
      · show 10 * (x.ls.length - (j + 1)) + 1012 < 10 * (x.ls.length - j) + 1006
        lia
    ·
      xcut (.genn (j + 1) p' (gapImg F' (ofW q1)) { g with w20 := BitVec.ofNat 32 p.exprs.size, cnt := 0#64, nimg := 0#64, pimg := 0#64, noff := BitVec.ofInt 32 (-6), macc := mac } p.exprs.size)
      · exact ⟨hG.core hLG hC0 _ _ _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, CntOK.zero .., hbx', hsub, fun h => (h11 h).1, hP, rfl⟩
      · rw [loopMem_rd, rdCells_gen, ← h14]
        show m ⊨ (((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ 0#64) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ 0#64) ∗
          ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ 4294967290#32) ∗ memRegion (s.regs.r14.toBitVec + 2424864#64) 8 ∗
          (((s.regs.r14.toBitVec + 4032#64) ↦₃₂ mac) ∗ memRegion (s.regs.r14.toBitVec + 4040#64) 8) ∗ RdT s.regs.r14.toBitVec g) ∗ _
        rw [hTb]
        rw [loopF_gap]
        simp only [PCellsN, show gapWord false = 0#32 from rfl, PCells, IdCells, toW, ofW]
        rw [lend_split x.base x.L hoL, ← h14, ← h15]
        rw [hw] at hm
        xsep hm
      · show 10 * (x.ls.length - (j + 1)) + 1012 < 10 * (x.ls.length - j) + 1006
        lia

end ConLecheX86.F2.Prove.F1.Gap
