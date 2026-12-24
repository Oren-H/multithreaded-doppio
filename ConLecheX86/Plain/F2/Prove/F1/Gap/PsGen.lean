import ConLecheX86.Plain.F2.Prove.F1.Gap.PsDefs
import ConLecheX86.F2.Prove.F1.Gap.PsStep
import ConLecheX86.Plain.F2.Prove.F1.PsLines2GenB
import ConLecheX86.Plain.F2.Prove.F1.PsLines2Entry
import ConLecheX86.Plain.F2.Prove.F1.Gap.PsGapsCuts
import ConLecheX86.F2.Prove.F1.Gap.Tail
import ConLecheX86.Hand.Prove.F1.PsLinesInlineSep

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

open ConLecheX86.F2.Prove.F1.PsLines2 _root_.ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.F2.Prove.F1.Gap
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost] {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop}

/-- The loop's memory but for the reader's tables, over the view with the word `S_GAPS` and the list. -/
theorem loopF_gap (dc : Nat) (x : LsArgsG V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (b : Bool) (F : FarImg) (q : PImg V (withTab W)) (g : Rd) (r : BitVec 64) :
    LoopF dc (gapArgs b x) R ra t (gapImg F q) g r = (
      ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (r ↦₆₄ g.fn) ∗ ((r + 8#64) ↦₆₄ g.ie) ∗ ((r + 16#64) ↦₃₂ g.off) ∗
      ((r + 20#64) ↦₃₂ g.w20) ∗ ((r + 24#64) ↦₆₄ g.cnt) ∗
      ((r + 32#64) ↦₆₄ (x.base + BitVec.ofNat 64 (enc x.ls).length)) ∗
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
      (x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ (W.ro ∗ chunkCells x.k.cs) ∗
      (PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec (toW q) ∗ ((t.regs.r14.toBitVec + 3696#64) ↦₃₂ gapWord b) ∗ FarCells t.regs.r14.toBitVec F) ∗ R) := by
  unfold LoopF
  rw [cells_gap]; rfl

/-- The reader's tables where the loop is left. -/
theorem RdShape.of {p : PState} {m : ConLecheX86.Prove.F1.Apply.IdImg} {g : Rd} (h : RdSt LG p m (gNorm g)) (w : BitVec 32) (c : BitVec 64) : RdShape { g with w20 := w, cnt := c } := by
  have e : (gNorm g).kn = g.kn ∧ (gNorm g).km = g.km ∧ (gNorm g).kl = g.kl ∧ (gNorm g).vn = g.vn ∧ (gNorm g).vm = g.vm ∧ (gNorm g).vl = g.vl ∧ (gNorm g).lim = g.lim := by
    unfold gNorm; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  have a1 := h.num.lk; have a2 := h.nam.lk; have a3 := h.lst.lk; have a4 := h.num.lv; have a5 := h.nam.lv; have a6 := h.lst.lv
  have hb := h.bare
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4; rw [e5] at a5; rw [e6] at a6
  rw [e1, e2, e3, e7] at hb
  refine ⟨a1, a2, a3, a4, a5, a6, fun h0 => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hb h0
  exact ⟨⟨_, b1.trans (set0 4095 _ _)⟩, ⟨_, b2.trans (set0 1023 _ _)⟩, ⟨_, b3.trans (set0 1023 _ _)⟩, a4, a5, a6⟩

set_option maxHeartbeats 4000000 in
/-- **`ps_plain__gen`**: `pg_line(line, 0)` with the reader's tables in the frame, then the next line, or the next image first when the line
made an expression. -/
theorem r_genG {k : Nat} (hk : XInfixAt PsLines2.code k) (room : Room) (dc : Nat) (hLG : LGKeep LG)
    (hpg : (pgLineG V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (x : LsArgsG V (withTab W)) (hx : ConLecheX86.Link.Renum.DenseAt x.p x.k.m) (hcR : ∀ c ∈ x.k.cs, RdOK c.1 c.2.length) (hin : LineIn x.k.cs x.base x.L) (R : SepProp) (ra : Int64) (t : MachineData) (hgaps : GapsStatement V W)
    (j : Nat) (p : PState) (q : PImg V (withTab (farView (gapWord false) x.k.cs W))) (g : Rd) :
    (cuts (W := farView (gapWord false) x.k.cs W) LG room dc (gapArgs false x) R ra t).Region ((psLinesG V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.gen j p q g) := by
  xenter hk
  obtain ⟨⟨hC, hbx, h11, hP⟩, hj⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hidk, hLA, hrL, hrN, hstk, hdc, hst⟩ := hC
  obtain ⟨q, F, rfl⟩ : ∃ (q0 : PImg V (withTab W)) (F : FarImg), q = gapImg F q0 := ⟨⟨q.img, q.vi, q.ids, q.wi.1⟩, q.wi.2, rfl⟩
  obtain ⟨ho1, ho2, ho3, hF⟩ := hok
  obtain ⟨hc1, hc2, hc3, ⟨hc4, hFa⟩, hc5⟩ := hacc
  replace hF : FarFree F := hF
  replace hFa : F.acc := hFa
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
  replace hidk : ConLecheX86.Prove.Twin.IdKeep x.q.ids q.ids := hidk
  have hoL : off x.ls j ≤ x.L.length := by have := off_lt hj; have := hLA.2.2.1; omega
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
  rw [loopF_gap]
  generalize hT : RdT s.regs.r14.toBitVec g = T
  simp only [PCells, IdCells, toW]
  rw [lend_split x.base x.L hoL, ← h14, ← h15]
  xrun hk
  have hgp : GapOK p (denseOf p) q.img q.ids false := .ofImg hok.1
  xcallHe hpg with (⟨p, ⟨denseOf p, denseOf p, false, x.k.cs, F, turnFars q.ids⟩, toW q, x.base + BitVec.ofNat 64 (off x.ls j), x.L.drop (off x.ls j), false⟩ : PgArgsG V W)
    (frame := FR)
  case hd => omega
  case hmem =>
    simp only [pgLineG, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PCellsG, PCells, IdCells, toW]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hbx, rfl, lineAt_off hLA hj, ⟨hgp, hok.2.1, hok.2.2, hF.ok hgp _⟩, LineIn.drop hin hoL⟩
  case hacc =>
    refine ⟨hrL.within ?_, ?_⟩
    · rw [List.length_drop, off_toNat (by have := hLA.2.2.2; omega)]; omega
    · refine ⟨?_, hcR, hFa⟩
      show PAcc V W s.regs.r15.toBitVec s.regs.r14.toBitVec (toW q)
      rw [h14, h15]; exact ⟨hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1⟩
  case hstk => exact stk_call2 hsp hstk0 hdc
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩, ?_⟩))
    have h0 := ConLecheX86.Prove.F1.Apply.any_frame hm'; xdrop_s h0
  case hret =>
    intro s' hres
    simp only [pgLineG]
    refine wpS_open3 (fun p' k' q1 hφ => ?_)
    obtain ⟨hst', hok', ⟨hacc', -, hFa'⟩, hgr', hkp', hidk', hfar'⟩ := hφ
    replace hidk' := keep0 hidk' (hidk.xl.trans x.x0)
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
      have hsh : RdShape { g with w20 := BitVec.setWidth 32 (BitVec.ofNat 64 q.ids.ne), cnt := 0#64 } := .of hst _ _
      simp only [PCellsG, show gapWord true = 1#32 from rfl]
      xrun hk stops ["ps_plain__gaps"]
      refine fun m hm => runs_trans (hgaps room dc hpg x R ra t (j + 1) (p', ⟨m', r', true, x.k.cs, F', fs'⟩) (ofW q1) { g with w20 := BitVec.setWidth 32 (BitVec.ofNat 64 q.ids.ne), cnt := 0#64 } _ ?_ ?_)
        fun _ h => Runs.done (Or.inl h)
      · exact ⟨hsp, hal, h14, h15, rfl, hkept, hbx', hj, linesR_take hj hl0 hst1, hok', ⟨hacc2, hcR, hFa'⟩, Grow2.trans' hgr hgr', W.keep_trans hkp hkp',
          ConLecheX86.Prove.Twin.IdKeep.trans' hidk hidk', hfar2, hLA, hrL, hstk0, hdc, hsh, hin⟩
      · unfold GapsMem
        rw [loopMem_rd, rdCells_gen, ← h14]
        show m ⊨ (((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ g.nimg) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ g.pimg) ∗
          ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ g.noff) ∗ memRegion (s.regs.r14.toBitVec + 2424864#64) 8 ∗ RdT s.regs.r14.toBitVec g) ∗ _
        rw [hT, loopF_gap]
        simp only [PCellsG, show gapWord true = 1#32 from rfl, toW, ofW]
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
    have hEx' := hacc'.2.2.1.2.2.1
    simp only [PCellsG, show gapWord false = 0#32 from rfl, PCells, IdCells]
    have hsub := (lineStep_ext hG.step).2.size
    have hgn : (gNorm g).off = g.off ∧ (gNorm g).ie = g.ie ∧ (gNorm g).fn = g.fn := by unfold gNorm; split <;> exact ⟨rfl, rfl, rfl⟩
    rw [hgn.1, hgn.2.1, hgn.2.2] at hP
    have hw : BitVec.setWidth 32 (BitVec.ofNat 64 q.ids.ne) = BitVec.ofNat 32 p.exprs.size := by
      rw [hsz]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    xrun hk stops ["ps_plain__gen_n"]
    ·
      rename_i e1 e2
      have e1' : q1.ids.nn = q.ids.nn := by
        have := congrArg BitVec.toNat e1
        simp only [BitVec.toNat_ofNat] at this; have := hok.1.nm.le; omega
      xcut (.genn (j + 1) p' (gapImg F' (ofW q1)) { g with w20 := BitVec.ofNat 32 p.exprs.size, cnt := 0#64, nimg := g.nimg, pimg := g.pimg, noff := g.noff } p.exprs.size)
      · exact ⟨hG.core hLG hC0 _ _ _ _ (Or.inr ⟨e1', by simpa using e2, rfl, rfl, rfl⟩) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, CntOK.zero .., hbx', hsub, fun h => (h11 h).1, hP, rfl⟩
      · rw [loopMem_rd, rdCells_gen, ← h14]
        show m ⊨ (((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ g.nimg) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ g.pimg) ∗
          ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ g.noff) ∗ memRegion (s.regs.r14.toBitVec + 2424864#64) 8 ∗ RdT s.regs.r14.toBitVec g) ∗ _
        rw [hT]
        rw [loopF_gap]
        simp only [PCellsG, show gapWord false = 0#32 from rfl, PCells, IdCells, toW, ofW]
        rw [lend_split x.base x.L hoL, ← h14, ← h15]
        rw [hw] at hm
        xsep hm
      · show 10 * (x.ls.length - (j + 1)) + 1012 < 10 * (x.ls.length - j) + 1006
        omega
    ·
      xcut (.genn (j + 1) p' (gapImg F' (ofW q1)) { g with w20 := BitVec.ofNat 32 p.exprs.size, cnt := 0#64, nimg := 0#64, pimg := 0#64, noff := BitVec.ofInt 32 (-6) } p.exprs.size)
      · exact ⟨hG.core hLG hC0 _ _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, CntOK.zero .., hbx', hsub, fun h => (h11 h).1, hP, rfl⟩
      · rw [loopMem_rd, rdCells_gen, ← h14]
        show m ⊨ (((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ 0#64) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ 0#64) ∗
          ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ 4294967290#32) ∗ memRegion (s.regs.r14.toBitVec + 2424864#64) 8 ∗ RdT s.regs.r14.toBitVec g) ∗ _
        rw [hT]
        rw [loopF_gap]
        simp only [PCellsG, show gapWord false = 0#32 from rfl, PCells, IdCells, toW, ofW]
        rw [lend_split x.base x.L hoL, ← h14, ← h15]
        rw [hw] at hm
        xsep hm
      · show 10 * (x.ls.length - (j + 1)) + 1012 < 10 * (x.ls.length - j) + 1006
        omega
    ·
      xcut (.genn (j + 1) p' (gapImg F' (ofW q1)) { g with w20 := BitVec.ofNat 32 p.exprs.size, cnt := 0#64, nimg := 0#64, pimg := 0#64, noff := BitVec.ofInt 32 (-6) } p.exprs.size)
      · exact ⟨hG.core hLG hC0 _ _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, CntOK.zero .., hbx', hsub, fun h => (h11 h).1, hP, rfl⟩
      · rw [loopMem_rd, rdCells_gen, ← h14]
        show m ⊨ (((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ 0#64) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ 0#64) ∗
          ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ 4294967290#32) ∗ memRegion (s.regs.r14.toBitVec + 2424864#64) 8 ∗ RdT s.regs.r14.toBitVec g) ∗ _
        rw [hT]
        rw [loopF_gap]
        simp only [PCellsG, show gapWord false = 0#32 from rfl, PCells, IdCells, toW, ofW]
        rw [lend_split x.base x.L hoL, ← h14, ← h15]
        rw [hw] at hm
        xsep hm
      · show 10 * (x.ls.length - (j + 1)) + 1012 < 10 * (x.ls.length - j) + 1006
        omega

end ConLecheX86.F2.Prove.F1.Gap

end ConLecheX86.Plain
