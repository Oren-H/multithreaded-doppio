import ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
import ConLecheX86.F2.Prove.F1.PaApp
import ConLecheX86.F2.Prove.F10.TwinC
import ConLecheX86.F2.Prove.F1.PsLinesTwin

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
open ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs
open ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsLines (off off_lt Win win_cmp stk_call drop7 wpS_open4 nat_in_line in_bytes rd_at_off
  cursor_eq_iff wob_eq wob_low32 bytesU_take)
open ConLecheX86.Prove.F1.PsNat (not_isDigit_of)
open ConLecheX86.Prove.F1.PfNat (nilAddr)
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs LoopMem LoopRegsT ps_retT)
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (NumOrHit.resolve)

variable {V : Tables2} {W : RestView} [XHost]

/-- The twin loop invariant at line `j + 1`, at a state whose registers are those of a state `s` of line `j` but
`rbx`, which holds the next line's address. -/
theorem loopRegsT_succ {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p p' : PState}
    {q q' : PImg V W} {s s' : MachineData} (hL : LoopRegs room dc x t j p q s)
    (hsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) (hkept : Kept t s') (hbp : s'.regs.rbp = s.regs.rbp)
    (hbx : s'.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)))
    (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13) (hj : j < x.ls.length)
    (hlm : linesM room x.p (x.ls.take (j + 1)) = .ok p') (hok : POK V W p' q')
    (hacc : PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q') (hgr : Grow2 x.q.img q'.img)
    (hkp : W.keep x.q.wi q'.wi) (hidk : IdKeep x.q.ids q'.ids) : LoopRegsT room dc x t (j + 1) p' q' s' := by
  obtain ⟨hsp0, hal, h140, h150, -, -, hbp0, -, -, -, -, -, -, -, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  refine ⟨by rw [hsp]; exact hsp0, by rw [hsp]; exact hal, h14.trans h140, h15.trans h150, hdf, hkept,
    by rw [hbp]; exact hbp0, hbx, by omega, hlm, hok, hacc, hgr, hkp, hidk, hLA, hrL, hrN, hstk, hdc, ?_⟩
  rw [h12, h13]; exact hP

set_option maxHeartbeats 4000000 in
/-- The region at the index's join at the twin loop invariant, given `IdKeep` from the loop's entry image to
`q`. -/
theorem r_ajT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (hV : TablesKeep2 V) (hmk : MkApp.mkAppC2.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hidk : IdKeep x.q.ids q.ids) (hgen : GenH room dc x R ra t j p q T)
    (hend : EndH R t T)
    (hcut : ∀ (c : ConLecheX86.F2.Prove.F1.PsLines.Cut V W) (s : MachineData),
      (ConLecheX86.F2.Prove.F1.PsLines.cutsT room dc x R ra t).pre c s →
      (ConLecheX86.F2.Prove.F1.PsLines.cutsT room dc x R ra t).mem c s s.dmem →
      (ConLecheX86.F2.Prove.F1.PsLines.cutsT room dc x R ra t).meas c s < 10 * (x.ls.length - j) + 8 →
      Runs ((ConLecheX86.F2.Prove.F1.PsLines.cutsT room dc x R ra t).addr c) s T)
    (hpost : ∀ st, (ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t st → T st)
    (n1 v1 n2 v2 : Nat) :
    (scuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.aj n1 v1 n2 v2) := by
  xenter hk
  obtain ⟨hB3, hres⟩ := hpre
  have hL0 := hB3.1.1.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hB3.1.1.1
  have hj : j < x.ls.length := hB3.1.1.2.1
  have hLlt := hLA.2.2.2
  have hJ0 := hB3.len
  rcases hres with ⟨n, v, hdx, hax, hv, hn, hno, hnh⟩ | ⟨hdx, hax, -⟩
  ·
    have hn' : n ≤ (x.L.drop (off x.ls j + (14 + n1 + 6 + n2 + 7))).length := by
      have := hn; simp only [a3, List.length_drop] at this ⊢; omega
    have hno' : 0x0A#8 ∉ (x.L.drop (off x.ls j + (14 + n1 + 6 + n2 + 7))).take n := by
      rw [show off x.ls j + (14 + n1 + 6 + n2 + 7) = off x.ls j + 14 + n1 + 6 + n2 + 7 by omega]; exact hno
    have hJ := nat_in_line hLA hj (J := 14 + n1 + 6 + n2 + 7) hJ0 hn' hno'
    have hb := in_bytes hLA hj hJ (show 2 ≤ 64 by omega)
    have hdx' : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6 + n2 + 7 + n) := by
      rw [hdx]; show x.base + _ + _ = _; simp only [BitVec.ofNat_add]; try ac_rfl
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (off x.ls j + 14 + n1 + 6 + n2 + 7 + n) .W16 (by simp only [LoopMem]; xent)
      (by simp only [Width.bytes]; omega) hdx'
    have hrd1 : X86WP.RdOK s.regs.rdx.toBitVec 2 :=
      rd_at_off hrL (o := off x.ls j + 14 + n1 + 6 + n2 + 7 + n) (by omega) hLlt hdx'
    xstep 3
    · exact exit_end fun m hm =>
        hgen _ (ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm
    rename_i hc
    have wE : Win (bytesU x.L) (off x.ls j + 14 + n1 + 6 + n2 + 7 + n) (kEnd1 ++ [10]) :=
      win_cmp (w := .W16) (n := 2) (by omega) rfl rfl hc (by decide)
    have hlA3 : (a3 x j n1 n2).L.length = x.L.length - (off x.ls j + 14 + n1 + 6 + n2 + 7) := List.length_drop ..
    have hnA : n < (a3 x j n1 n2).L.length := by omega
    have wEa : Win (bytesU (a3 x j n1 n2).L) n (kEnd1 ++ [10]) := win_fld wE
    have hpN := NumOrHit.resolve hnh hnA (not_isDigit_of (nd_win hnA wEa (by decide) (by decide)))
      (nlf_win hnA wEa (by decide) (by decide))
    obtain ⟨-, hj2, hax3, h9, h8, hv1, hv2, hv3, hst, hdx2⟩ := sepF_of hB3 ⟨hv, hn, hno, hpN⟩ hax hdx wE
    have h64 : (10 : Nat) ^ 19 < 2 ^ 64 := by decide
    have hio := hok.1
    have hlen := hio.ex.len
    have hle := hio.ex.le
    have hcap := hio.cap
    have hsz := hio.ex.size
    have hra : s.regs.rax.toBitVec.toNat = v := by rw [hax3, BitVec.toNat_ofNat]; omega
    have hr9 : s.regs.r9.toBitVec.toNat = v2 := by rw [h9, BitVec.toNat_ofNat]; omega
    have hr8 : s.regs.r8.toBitVec.toNat = v1 := by rw [h8, BitVec.toNat_ofNat]; omega
    have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
    have hS := hsa.state
    have hNm := hacc.2.2.1.1
    have hLv := hacc.2.2.1.2.1
    have hEx := hacc.2.2.1.2.2
    simp only [LoopMem, PCells, IdCells]
    rw [← h14, ← h15]
    xrun hk stops ["ps_lines__gen", "ps_lines__next"]
    rotate_left 4
    rename_i hne hcp hfn har
    have hfn' : s.regs.r9.toBitVec.toNat < q.ids.ne := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hfn; omega
    have har' : s.regs.r8.toBitVec.toNat < q.ids.ne := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at har; omega
    xrun hk stops ["ps_lines__gen", "ps_lines__next"]
    have hf : v2 < p.exprs.size := by omega
    have ha : v1 < p.exprs.size := by omega
    xcallHe hmk with (⟨p.st, q.img, p.exprs[v2], p.exprs[v1]⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
      (frame := F4)
    case hd => omega
    case hmem =>
      simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => first | rfl | exact hdf
    case hacc => exact hsa
    case hstk => exact stk_call hsp hstk hdc
    case hargs =>
      have i1 : (s.regs.r9.toBitVec * 4#64).toNat / 4 = v2 := by
        rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
      have i2 : (s.regs.r8.toBitVec * 4#64).toNat / 4 = v1 := by
        rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
      refine ⟨hio.st, hio.exDec _ (Array.getElem_mem hf), hio.exDec _ (Array.getElem_mem ha), ?_, ?_⟩
      · show (BitVec.setWidth 64 (q.ids.ex.cells.getD ((s.regs.r9.toBitVec * 4#64).toNat / 4) 0#32)).toNat =
          p.exprs[v2]
        rw [i1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (q.ids.ex.cells.getD v2 0#32).isLt; omega)]
        exact hio.ex.cell v2 hf
      · show (BitVec.setWidth 64 (q.ids.ex.cells.getD ((s.regs.r8.toBitVec * 4#64).toNat / 4) 0#32)).toNat =
          p.exprs[v1]
        rw [i2, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (q.ids.ex.cells.getD v1 0#32).isLt; omega)]
        exact hio.ex.cell v1 ha
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (hend a' s' ⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14,
        hends.2.2.2.1.trans h15, hends.2.2.2.2.1, Kept.trans' hkept hends.2.2.2.2.2⟩ (by xdrop_s hm')))
    case hret =>
      intro s4 _
      refine ConLecheX86.Prove.F1.Apply.wpS_open2 (fun st' img' hφ => ?_)
      obtain ⟨hmk2, hok', hgr'⟩ := hφ
      have hnc : q.ids.ne < q.ids.cap := by
        rw [hne] at hcp
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
        exact hcp
      simp only [afterCall] at hmk2
      have hie : v = p.exprs.size := by
        rw [← hra, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
      obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 (hio.exDec _ (Array.getElem_mem hf))
      obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 (hio.exDec _ (Array.getElem_mem ha))
      obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hio.st.wf hef hea hmk2
      have hdec' : (st'.decodeE s4.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
      have h32 := (MkApp.kid_facts2 hok' hdec').2.2
      have hv32 : (BitVec.setWidth 32 s4.regs.rax.toBitVec).toNat = s4.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
      have hentry := ConLecheX86.F2.Prove.F1.Apply.exprEntryF2_app hie (by omega) hf ha hmk2
      obtain ⟨p', hp'⟩ : ∃ p' : PState, p' = { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat } :=
        ⟨_, rfl⟩
      obtain ⟨q', hq'⟩ : ∃ q' : PImg V W, q' = ⟨img', q.vi, { q.ids with ex := ⟨q.ids.ex.base,
          q.ids.ex.cells.set q.ids.ne (BitVec.setWidth 32 s4.regs.rax.toBitVec)⟩, ne := q.ids.ne + 1 },
          q.wi⟩ := ⟨_, rfl⟩
      have hlm' : linesM room x.p (x.ls.take (j + 1)) = .ok p' := by
        subst hp'; exact ConLecheX86.F2.Prove.F1.PsLines.linesM_take_succ hj hlm (hst.trans hentry)
      have hok2 : POK V W p' q' := by
        subst hp' hq'
        exact ⟨ConLecheX86.F2.Prove.F1.Apply.ImgOK.pushE hio hX hok' hdec' hnc hv32,
          hV.app hmk2 hio.st hok' hgr' hok.2.1, W.keepE hok.2.2 hentry⟩
      have hacc2 : PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' := by
        subst hq'; exact ⟨StoreAcc2.of_grow hacc.1 hgr', hacc.2.1, hacc.2.2.1, hacc.2.2.2⟩
      have hgr2 : Grow2 x.q.img q'.img := by subst hq'; exact Grow2.trans' hgr hgr'
      have hkp2 : W.keep x.q.wi q'.wi := by subst hq'; exact hkp
      have hidk2 : IdKeep x.q.ids q'.ids := by subst hq'; exact IdKeep.trans' hidk ⟨rfl, rfl, rfl, rfl⟩
      xstep 4
      refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t q' s.regs.rsp.toBitVec)) ?_ ?_
      · intro m hm
        have i4 : (BitVec.ofNat 64 q.ids.ne * 4#64).toNat / 4 = q.ids.ne := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have i1 : BitVec.ofNat 64 q.ids.ne + 1#64 = BitVec.ofNat 64 (q.ids.ne + 1) := by
          rw [BitVec.ofNat_add]
        rw [i4, i1] at hm
        subst hq'
        simp only [LoopMem, PCells, IdCells]; rw [← h14, ← h15]; xsep hm
      have hj1' : j + 1 ≤ x.ls.length := by omega
      rcases Nat.lt_or_ge (j + 1) x.ls.length with hj1 | hj1
      · have hne1 : s.regs.rdx.toBitVec + 2#64 ≠ s.regs.rbp.toBitVec := by
          rw [hdx2, hbp]; intro h; have := (cursor_eq_iff hLA hj1' x.base).1 h; omega
        have hin := in_bytes hLA hj1 (Nat.zero_le _) (show 8 ≤ 64 by omega)
        have r0 := rd_at (Q := LoopMem dc x R ra t q' s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec + 2#64)
          (off x.ls (j + 1)) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdx2
        have hrd : X86WP.RdOK (s.regs.rdx.toBitVec + 2#64) 8 :=
          X86WP.RdOK.within hrL (by rw [hdx2, off_toNat (by have := hLA.2.2.2; omega)]; omega)
        have hw8 : (List.take 8 (List.drop (off x.ls (j + 1)) x.L)).length = 8 := by
          simp only [List.length_take, List.length_drop]; omega
        have hD8 : (ConLecheX86.F2.Prove.F1.PsLines.D x (j + 1)).take 8 =
            bytesU (List.take 8 (List.drop (off x.ls (j + 1)) x.L)) := by
          simp only [ConLecheX86.F2.Prove.F1.PsLines.D, bytesU_take]
        xrun hk stops ["ps_lines__gen", "ps_lines__app", "ps_lines__ie", "ps_lines__pi"]
        ·
          rename_i hc
          refine exit_end fun m hm => hcut (.app (j + 1) p' q') _ ⟨loopRegsT_succ hL0 rfl rfl rfl rfl hkept rfl hdx2
            rfl rfl hj hlm' hok2 hacc2 hgr2 hkp2 hidk2, hj1, ?_⟩ hm
            (show 10 * (x.ls.length - (j + 1)) + 8 < 10 * (x.ls.length - j) + 8 by omega)
          rw [hD8]
          exact wob_eq (w := .W64) hw8 (by decide) (by rw [hc]; decide)
        ·
          rename_i hc
          refine exit_end fun m hm => hcut (.ie (j + 1) p' q') _ ⟨loopRegsT_succ hL0 rfl rfl rfl rfl hkept rfl hdx2
            rfl rfl hj hlm' hok2 hacc2 hgr2 hkp2 hidk2, hj1, ?_⟩ hm
            (show 10 * (x.ls.length - (j + 1)) + 8 < 10 * (x.ls.length - j) + 8 by omega)
          have h4 : (ConLecheX86.F2.Prove.F1.PsLines.D x (j + 1)).take 4 =
              bytesU ((List.take 8 (List.drop (off x.ls (j + 1)) x.L)).take 4) := by
            rw [bytesU_take, ← hD8, List.take_take]; simp
          rw [h4]
          exact wob_eq (w := .W32) (by simp only [List.length_take, hw8]; decide) (by decide)
            (by rw [← wob_low32 hw8, hc]; decide)
        ·
          rename_i hc
          refine exit_end fun m hm => hcut (.pi (j + 1) p' q') _ ⟨loopRegsT_succ hL0 rfl rfl rfl rfl hkept rfl hdx2
            rfl rfl hj hlm' hok2 hacc2 hgr2 hkp2 hidk2, hj1, ?_⟩ hm
            (show 10 * (x.ls.length - (j + 1)) + 8 < 10 * (x.ls.length - j) + 8 by omega)
          rw [hD8]
          exact wob_eq (w := .W64) hw8 (by decide) (by rw [hc]; decide)
        ·
          exact exit_end fun m hm => hcut (.gen (j + 1) p' q') _ ⟨loopRegsT_succ hL0 rfl rfl rfl rfl hkept rfl hdx2
            rfl rfl hj hlm' hok2 hacc2 hgr2 hkp2 hidk2, hj1⟩ hm
            (show 10 * (x.ls.length - (j + 1)) + 6 < 10 * (x.ls.length - j) + 8 by omega)
      ·
        have hjl' : j + 1 = x.ls.length := by omega
        have heq : s.regs.rdx.toBitVec + 2#64 = s.regs.rbp.toBitVec := by
          rw [hdx2, hbp, (cursor_eq_iff hLA hj1' x.base).2 hjl']
        obtain ⟨hsr, hsw⟩ := hstk
        rw [hsp] at hsr hsw
        simp only [LoopMem]
        xrun hk
        xend
        refine Runs.done (hpost _ (ps_retT (r := s.regs.rsp.toBitVec) hdc p' q' hsp rfl rfl
          ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨by rw [hjl', List.take_length] at hlm'; exact hlm', hok2, hacc2, hgr2,
            hkp2, hidk2⟩ ?_))
        simp only [LoopMem]
        exact hm
      all_goals omega
    all_goals
      xend
      exact hend _ _ (giveUpAt_of hL0
        (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) rfl rfl hdf
        ⟨rfl, rfl, rfl, rfl⟩) (by have h0 := ConLecheX86.Prove.F1.Apply.any_frame hm; xdrop_s h0)
  ·
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (a := nilAddr) (L := nilBytes) 0 .W16 (by simp only [LoopMem]; xent) (by decide) (by rw [hdx]; simp)
    have hrd1 : X86WP.RdOK s.regs.rdx.toBitVec 2 :=
      rd_at_off hrN (o := 0) (by omega) (by omega) (by rw [hdx]; simp)
    have hne : wordOfBytes Width.W16 (List.take 2 (List.drop 0 nilBytes)) ≠ 2685#16 := by decide
    xrun hk stops ["ps_lines__gen", "ps_lines__next"]
    exact exit_end fun m hm =>
        hgen _ (ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm

/-- From the index's join every run reaches `T`, given `IdKeep` from the loop's entry image to `q`, if every run
from the general path of line `j`, from each cut of the twin table at line `j + 1` (below the measure of line `j`'s
application cut) and from the twin contract's outcome does (`st_mk_app`'s contract). -/
theorem sep_runsT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (hV : TablesKeep2 V) (hmk : MkApp.mkAppC2.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hidk : IdKeep x.q.ids q.ids) (hgen : GenH room dc x R ra t j p q T)
    (hend : EndH R t T)
    (hcut : ∀ (c : ConLecheX86.F2.Prove.F1.PsLines.Cut V W) (s : MachineData),
      (ConLecheX86.F2.Prove.F1.PsLines.cutsT room dc x R ra t).pre c s →
      (ConLecheX86.F2.Prove.F1.PsLines.cutsT room dc x R ra t).mem c s s.dmem →
      (ConLecheX86.F2.Prove.F1.PsLines.cutsT room dc x R ra t).meas c s < 10 * (x.ls.length - j) + 8 →
      Runs ((ConLecheX86.F2.Prove.F1.PsLines.cutsT room dc x R ra t).addr c) s T)
    (hpost : ∀ st, (ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t st → T st) :
    AjH room dc x R ra t j p q T := by
  intro n1 v1 n2 v2 s hF hm
  have hreg : ∀ i, (scuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) i
    | .aj n1 v1 n2 v2 => r_ajT hk room dc hV hmk x R ra t j p q hidk hgen hend hcut hpost n1 v1 n2 v2
  exact runs_trans ((scuts room dc x R ra t j p q).runs_label hreg (.aj n1 v1 n2 v2) rfl hF hm) fun _ h => h

end ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
