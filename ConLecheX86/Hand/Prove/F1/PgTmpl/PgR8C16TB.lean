import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR8C16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16TB
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.F2.Prove.Twin (pgLineCT)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- The give-up of `pg_line` at `cl_reject`. -/
theorem pg_give_r8' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t st : MachineData} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

/-- A give-up of a callee whose end state is read through `noMem`. -/
theorem pg_end2_r8' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {a : Int64} (hends : GiveUpAt s a st.noMem) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, kept_trans_r8 hkept hends.2.2.2.2⟩,
    hm⟩

theorem post_f_r8 {room : Room} {x : RArgs V cap pre} (h : x.ro = false) (t s : MachineData) :
    (pgLineRT V cap pre room).post x t s = (pgLineCT V (W cap pre) room).post x.toPgArgs t s := by
  obtain ⟨y, ro⟩ := x; cases h; rfl

theorem post_t_r8 {room : Room} {x : RArgs V cap pre} (h : x.ro = true) (t s : MachineData) :
    (pgLineRT V cap pre room).post x t s =
      (∃∗ wi : LImg, ∃∗ pl : LinePayload, ∃∗ idx : Option (IdxKey × Nat),
        ⌜ReadR V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec wi pl idx⌝ ∗
        ((x.base ↦ᵣ x.L) ∗ (W cap pre).ro ∗ PCells V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec
          (qw V cap pre x wi))) := by
  obtain ⟨y, ro⟩ := x; cases h; rfl

/-- A return of `pg_line`: what the contract's outcome asks, from the cuts' memory at the cut's `rsp` `r`. -/
theorem pg_ret_r8' {room : Room} {dc : Nat} (hdc : dc + 88 < 2 ^ 64) {x : RArgs V cap pre} {R : SepProp}
    {ra : Int64} {t st : MachineData} {r : BitVec 64} (p' : PState) (q' : PImg V (W cap pre)) (nx s24 : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 72#64) (hrsp : st.regs.rsp.toBitVec = r + 80#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrdx : st.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 ((line x.L).length + 1))
    (hres : StepR room x p' ∧ POK V (W cap pre) p' q' ∧
      PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧
      LKeepCB x.q.wi q'.wi ∧ IdKeep x.q.ids q'.ids)
    (hm : st.dmem ⊨ FMem V cap pre dc x R ra t q' nx s24 r) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; bv_omega, hdf, hsaved, ?_⟩, hkept, hrdx⟩
  apply sysv_ret_mem (by omega)
  rw [hr, grant_frame_r8 r dc (by omega)]
  rw [post_f_r8 hres.1.1]
  simp only [pgLineCT, MachineData.noMem]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (Entails.sepExists_right p' (Entails.sepExists_right q' (SepProp.pure_intro ⟨hres.1.2, hres.2⟩)))))) ?_
  simp only [FMem] at hm
  refine Satisfies.mono ?_ hm
  simp only [sepConj_assoc]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_refl _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
          (entails_refl _))))))))

/-- A return of a call of `pg_line` that only reads. -/
theorem pg_retR_r8' {room : Room} {dc : Nat} (hdc : dc + 88 < 2 ^ 64) {x : RArgs V cap pre} {R : SepProp}
    {ra : Int64} {t st : MachineData} {r : BitVec 64} (g : LS) (nx s24 : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 72#64) (hrsp : st.regs.rsp.toBitVec = r + 80#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrdx : st.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 ((line x.L).length + 1))
    (hro : x.ro = true) (hres : ReadR V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g.wi g.pl g.idx)
    (hm : st.dmem ⊨ FMem V cap pre dc x R ra t (qw V cap pre x g.wi) nx s24 r) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; bv_omega, hdf, hsaved, ?_⟩, hkept, hrdx⟩
  apply sysv_ret_mem (by omega)
  rw [hr, grant_frame_r8 r dc (by omega)]
  rw [post_t_r8 hro]
  simp only [MachineData.noMem]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (Entails.sepExists_right g.wi (Entails.sepExists_right g.pl (Entails.sepExists_right g.idx
      (SepProp.pure_intro hres))))))) ?_
  simp only [FMem] at hm
  refine Satisfies.mono ?_ hm
  simp only [sepConj_assoc]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_refl _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
          (entails_refl _))))))))

omit [XHost] in
/-- A record that is not the header may stand on every line but the first. -/
theorem placed_r8 {pl : LinePayload} {idx : Option (IdxKey × Nat)} (h0 : plCode pl ≠ 0) (h : plCode pl ≠ 23) :
    (recOf pl idx).placed false = true := by
  cases pl <;> simp_all [recOf, LineRec.placed, plCode]

/-- What the class check knows is what a call that only reads leaves. -/
theorem readR_r8 {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} (hinv : LInv V cap pre x B S g)
    (hpl : PlAt x.base x.L g.wi g.wi.lr g.pl) (hd : LDone V cap pre x g)
    (hp : (recOf g.pl g.idx).placed x.first = true) : ReadR V cap pre x B S g.wi g.pl g.idx := by
  refine ⟨hd.1, hp, hpl, fun hs => hinv.2.2.2.1.1 hs (fun h22 => ?_), hd.2.2.2, hd.2.2.1, hinv.1, hinv.2.1,
    hinv.2.2.2.2.2.2⟩
  have hc := hd.2.2.2
  rw [h22] at hc
  revert hs hc
  rcases g.idx with _ | ⟨_ | _ | _, _⟩ <;> simp [idxCode, clsOf]

/-- Region `lend`: `}` at the cursor, LREC word 0 not 0, the class of the payload's code into ecx, to `cls`. -/
theorem r_lend' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (c1 : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.lend g c1) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hka, hws1, hcc1, hc1L, hno1,
    hbx⟩ := hpre
  have hstk' := hstk
  obtain ⟨hsr, hsw⟩ := hstk'
  rw [hsp] at hsr hsw
  have hl12 : g.wi.lr.length = 12 := hinv.1.2.2.2.lr
  have hS : WrOK t.regs.r14.toBitVec 4096 := hinv.2.1.2.2.2.2.1
  simp only [FMem] at hmem ⊢
  rw [pcells_qw_r8, LCellsC_def, LCells_def] at hmem ⊢
  rw [← h14] at hS ⊢
  have hLR : RdOK (s.regs.r14.toBitVec + 1280#64) 96 := RdOK.of_wr (hS.sub 1280 96 (by omega))
  refine wpS_rd_r8 (a := x.base) (L := x.L) c1 .W8 (addr := s.regs.rbx.toBitVec)
    (by xent) (by simp only [Width.bytes]; omega) hbx (fun r1 => ?_)
  have hrd1 : RdOK s.regs.rbx.toBitVec 1 := by rw [hbx]; exact hrL.sub c1 1 (by omega)
  xrun hk
  · xend
    exact pg_give_r8' h14 h15 hdf hkept (by have h1 := give_mem_r8 hm; xdrop_r8 h1)
  · rename_i hc
    have hb7 : x.L[c1]? = some 0x7D#8 := by
      rw [byte_at_r8 (by omega)] at hc
      rw [List.getElem?_eq_getElem (by omega), hc]
    have hpv := lend_close_r8 hka hws1 hb7
    have hinv' : LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec { g with c := c1 } :=
      ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hc1L, hno1, hinv.2.2.2.2.2.2⟩
    generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hLR ⊢
    xrun hk
    · xend
      exact pg_give_r8' h14 h15 hdf hkept (by have h1 := give_mem_r8 hm; xdrop_r8 h1)
    all_goals
      xcut (.cls { g with c := c1 })
      all_goals try (simp only [FMem]; rw [pcells_qw_r8, LCellsC_def, LCells_def, ← h14]; subst hlq; exact hm)
      all_goals try (simp only [pm]; omega)
    · exact ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv', hpl, h12⟩, hb7, hpv,
        ne0_r8 (by assumption), cls1_r8 (by assumption), hbx⟩
    · exact ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv', hpl, h12⟩, hb7, hpv,
        ne0_r8 (by assumption), cls2_r8 (by assumption) (by assumption), hbx⟩
    · exact ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv', hpl, h12⟩, hb7, hpv,
        ne0_r8 (by assumption), cls3_r8 (by assumption) (by assumption) (by assumption), hbx⟩
    · exact ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv', hpl, h12⟩, hb7, hpv,
        ne0_r8 (by assumption), cls24_r8 (by assumption), hbx⟩
    · exact ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv', hpl, h12⟩, hb7, hpv,
        ne0_r8 (by assumption), cls0_r8 (by assumption) (by assumption) (by assumption) (by assumption), hbx⟩

/-- Region `cls`: the class check, `skipWs` to the LF, slot 16 = the next line, the dispatch to `hdr`, `expr`,
`aind`, or `pa_decl` and to `ret`. -/
theorem r_cls' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hdecl : PaDecl.declC.Meets dc (Kraken.Labels.label! "pa_decl"))
    (hroom : ∀ ds dh, room ds dh = true)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.cls g) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hb7, hpv, hw0ne, hcx,
    hbx⟩ := hpre
  have hstk' := hstk
  obtain ⟨hsr, hsw⟩ := hstk'
  rw [hsp] at hsr hsw
  have hl12 : g.wi.lr.length = 12 := hinv.1.2.2.2.lr
  have hS : WrOK t.regs.r14.toBitVec 4096 := hinv.2.1.2.2.2.2.1
  have hcL : g.c < x.L.length := hinv.2.2.2.2.1
  have hno : 0x0A#8 ∉ x.L.take g.c := hinv.2.2.2.2.2.1
  have hno1 : 0x0A#8 ∉ x.L.take (g.c + 1) := nolf_succ_pj hno hb7 (by decide)
  simp only [FMem] at hmem ⊢
  rw [pcells_qw_r8, LCellsC_def, LCells_def] at hmem ⊢
  rw [← h14] at hS ⊢
  have hLR : RdOK (s.regs.r14.toBitVec + 1280#64) 96 := RdOK.of_wr (hS.sub 1280 96 (by omega))
  xrun hk
  · xend
    exact pg_give_r8' h14 h15 hdf hkept (by have h1 := give_mem_r8 hm; xdrop_r8 h1)
  rename_i hcmp
  have hic : idxCode g.idx = clsOf (PgLine.wn g.wi.lr 0) := by
    have h12' : s.regs.r12.toBitVec = BitVec.ofNat 64 (idxCode g.idx + 256 * x.fl) := h12
    rw [h12', hcx] at hcmp
    exact idx_cls_r8 (idxCode_lt_r8 _) (clsOf_lt_r8 _) x.fl_lt hcmp
  rw [lend_split_r8 x.base x.L (j := g.c + 1) (by omega)]
  xcallHe hws with (⟨x.base + BitVec.ofNat 64 (g.c + 1), x.L.drop (g.c + 1)⟩ : LineArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r8 hLA hno1⟩
    show s.regs.rbx.toBitVec + 1#64 = _
    rw [hbx, addr_add_r8]
  case hacc => exact rd_drop_r8 hrL (by omega)
  case hstk => exact stk_call_r8 hsp hstk hdc
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    obtain ⟨k1, hdx, hk1, hnoK, hsk, -⟩ := ws_step_pj (by omega) hno1 hres
    have hdx' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (g.c + 1) + BitVec.ofNat 64 k1 := hdx
    simp only [SkipWs.skipWsC, X86WP.afterCall, Reg64s.get64, MachineData.noMem]
    xnormt
    refine wpS_rd_r8 (a := x.base + BitVec.ofNat 64 (g.c + 1)) (L := x.L.drop (g.c + 1)) k1 .W8
      (addr := s'.regs.rdx.toBitVec) (by xent) (by simp only [Width.bytes, List.length_drop]; omega) hdx'
      (fun r1 => ?_)
    have hrd1 : RdOK s'.regs.rdx.toBitVec 1 := by
      rw [hdx', addr_add_r8]; exact hrL.sub (g.c + 1 + k1) 1 (by omega)
    xrun hk
    · xend
      exact pg_give_r8' h14 h15 (by first | exact hdf | rfl) hkept (by have h1 := give_mem_r8 hm; xdrop_r8 h1)
    rename_i hc
    have hlf : x.L[g.c + 1 + k1] = 0x0A#8 := by rw [byte_drop_r8 hk1] at hc; exact hc
    have hlen : (line x.L).length = g.c + 1 + k1 := line_len_r8 hk1 hnoK hlf
    have hs16 : s'.regs.rdx.toBitVec + 1#64 = x.base + BitVec.ofNat 64 ((line x.L).length + 1) := by
      rw [hdx', hlen, addr_add_r8, addr_add_r8, show g.c + 1 + (k1 + 1) = g.c + 1 + k1 + 1 by omega]
    have hne : plCode g.pl ≠ 0 := by rw [← plAt_code_pj hpl]; exact hw0ne
    have hic' : idxCode g.idx = clsOf (plCode g.pl) := by rw [← plAt_code_pj hpl]; exact hic
    have hrec : lineRecord (line x.L) = some (recOf g.pl g.idx) :=
      lineRecord_pj (text_r8 hpv hsk hk1 hlf) hinv.2.2.1 hne hic'
    have hdone : LDone V cap pre x { g with s16 := s'.regs.rdx.toBitVec + 1#64 } := ⟨hrec, hs16, hne, hic'⟩
    generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hLR ⊢
    xrun hk
    · xcut (.hdr { g with s16 := s'.regs.rdx.toBitVec + 1#64 })
      all_goals try (simp only [FMem]; rw [pcells_qw_r8, LCellsC_def, LCells_def, ← h14,
        lend_split_r8 x.base x.L (j := g.c + 1) (by omega)]; subst hlq; xsep hm)
      all_goals try (simp only [pm]; omega)
      exact ⟨⟨⟨hsp, hal, h14, h15, (by first | exact hdf | rfl), hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hdone,
        toNat_of_eq_r8 (by assumption) (by omega)⟩
    · have hfl : x.fl ≠ 0 := fl_of_r12_r8 (idxCode_lt_r8 g.idx) h12 (by assumption)
      have hc23 : (g.wi.lr.getD 0 0#64 == 23#64) = false := by assumption
      have h23' : plCode g.pl ≠ 23 := by rw [← plAt_code_pj hpl]; exact ne_of_beq_r8 hc23 (by omega)
      xcut (.bits { g with s16 := s'.regs.rdx.toBitVec + 1#64 })
      all_goals try (simp only [FMem]; rw [pcells_qw_r8, LCellsC_def, LCells_def, ← h14,
        lend_split_r8 x.base x.L (j := g.c + 1) (by omega)]; subst hlq; xsep hm)
      all_goals try (simp only [pm]; omega)
      exact ⟨⟨⟨hsp, hal, h14, h15, (by first | exact hdf | rfl), hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hdone,
        h23', hfl⟩
    · have hf : x.fl = 0 := fl0_of_r12_r8 (idxCode_lt_r8 g.idx) h12 (by assumption)
      xcut (.expr { g with s16 := s'.regs.rdx.toBitVec + 1#64 })
      all_goals try (simp only [FMem]; rw [pcells_qw_r8, LCellsC_def, LCells_def, ← h14,
        lend_split_r8 x.base x.L (j := g.c + 1) (by omega)]; subst hlq; xsep hm)
      all_goals try (simp only [pm]; omega)
      exact ⟨⟨⟨hsp, hal, h14, h15, (by first | exact hdf | rfl), hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hdone,
        Or.inl (lt_of_ult_r8 (by assumption) (by omega)), hf, hlq.symm, rfl⟩
    · have hf : x.fl = 0 := fl0_of_r12_r8 (idxCode_lt_r8 g.idx) h12 (by assumption)
      xcut (.expr { g with s16 := s'.regs.rdx.toBitVec + 1#64 })
      all_goals try (simp only [FMem]; rw [pcells_qw_r8, LCellsC_def, LCells_def, ← h14,
        lend_split_r8 x.base x.L (j := g.c + 1) (by omega)]; subst hlq; xsep hm)
      all_goals try (simp only [pm]; omega)
      exact ⟨⟨⟨hsp, hal, h14, h15, (by first | exact hdf | rfl), hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hdone,
        Or.inr (toNat_of_eq_r8 (by assumption) (by omega)), hf, hlq.symm, rfl⟩
    · have hf : x.fl = 0 := fl0_of_r12_r8 (idxCode_lt_r8 g.idx) h12 (by assumption)
      xcut (.aind { g with s16 := s'.regs.rdx.toBitVec + 1#64 })
      all_goals try (simp only [FMem]; rw [pcells_qw_r8, LCellsC_def, LCells_def, ← h14,
        lend_split_r8 x.base x.L (j := g.c + 1) (by omega)]; subst hlq; xsep hm)
      all_goals try (simp only [pm]; omega)
      exact ⟨⟨⟨hsp, hal, h14, h15, (by first | exact hdf | rfl), hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hdone,
        toNat_of_eq_r8 (by assumption) (by omega), hf, hlq.symm⟩
    · have hc23 : (g.wi.lr.getD 0 0#64 == 23#64) = false := by assumption
      have he : BitVec.setWidth 32 s.regs.r12.toBitVec &&& 768#32 = 0#32 := by assumption
      have hu17 : (g.wi.lr.getD 0 0#64).ult 17#64 = false := by assumption
      have hc22 : (g.wi.lr.getD 0 0#64 == 22#64) = false := by assumption
      have hc24 : (g.wi.lr.getD 0 0#64 == 24#64) = false := by assumption
      have hw := plAt_code_pj hpl
      have h24' : plCode g.pl ≠ 24 := by rw [← hw]; exact ne_of_beq_r8 hc24 (by omega)
      have h23' : plCode g.pl ≠ 23 := by rw [← hw]; exact ne_of_beq_r8 hc23 (by omega)
      have h22' : plCode g.pl ≠ 22 := by rw [← hw]; exact ne_of_beq_r8 hc22 (by omega)
      have h17' : 17 ≤ plCode g.pl := by rw [← hw]; exact ge_of_ult_r8 hu17 (by omega)
      have hf : x.fl = 0 := fl0_of_r12_r8 (idxCode_lt_r8 g.idx) h12 he
      obtain ⟨d, hd⟩ := decl_of_code_r8 h17' h22' h23' h24'
      have hpl' : PlAt x.base x.L g.wi g.wi.lr (.decl d) := hd ▸ hpl
      have h22d : plCode (.decl d) ≠ 22 := hd ▸ h22'
      have hcv := decl_cv_r8 hpl' h22d
      obtain ⟨hcnt, hlt, o, hptr, hle, hW⟩ := hcv.2.1
      have hleW : o + (PaDecl.recCV d).levelParams.length ≤ g.wi.c.LA.W.length := by
        have h1 : g.wi.c.LA.n ≤ g.wi.c.LA.W.length := hinv.1.2.2.2.areas.1.1
        have h2 : o + (PaDecl.recCV d).levelParams.length ≤ g.wi.c.LA.n := hle
        omega
      obtain ⟨sb, Lent, X, hK, hrdS, hLend, hSX, hdupX⟩ :=
        decl_ghost_r8 hpl' h22d hinv.1.2.2.2.sbuf hinv.1.2.2.2.cap28 hrL hinv.2.1.2.2.2.2.2.2.1
      have hptr' : g.wi.lr.getD 3 0#64 = g.wi.c.LA.b + BitVec.ofNat 64 (8 * o) := hptr
      have hDA : Decl.DeclAcc s.regs.r14.toBitVec g.wi.d := by rw [h14]; exact hinv.2.1.2.2.2.1
      have hLAw : WrOK g.wi.c.LA.b (8 * g.wi.c.LA.W.length) := hinv.2.1.2.2.2.2.2.1.2.2.1.1
      rw [Obj.ObjCells_def, Obj.AreaCells_def, Obj.AreaCells_def, Obj.AreaCells_def,
        words_window_r8 g.wi.c.LA.b g.wi.c.LA.W o _ hleW, ← hptr', hW]
      refine wpS_ins_r8
        (P := (x.base ↦ᵣ x.L.take (g.c + 1)) ∗ ((x.base + BitVec.ofNat 64 (g.c + 1)) ↦ᵣ x.L.drop (g.c + 1)))
        (X := X) (by xent) (by xent) (by rw [← lend_split_r8 x.base x.L (by omega)]; exact hdupX) ?_
      xcallHe (declL_meets_r8 hdecl (g.wi.sbase ↦ₛ g.wi.sbuf) Lent X
          ⟨x.p, x.q.ids, g.wi.d, pre ++ x.p.decls, g.wi.lr, d, (PaDecl.recCV d).levelParams.map (BitVec.ofNat 64),
            sb⟩ hLend hSX) with () (frame := F2)
      case hd => omega
      case hmem =>
        simp only [declL_r8, lendC, declQ_r8, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PaDecl.wd]
        xent
      case hal => exact hal
      case hdf => first | exact hdf | rfl
      case hargs =>
        simp only [declL_r8, lendC, fixC_r8, PaDecl.declC]
        refine ⟨⟨hl12, hcv.1, ?_, map_toNat_r8 hlt, hcv.2.2, hK⟩, hinv.1.1.nm, hinv.1.1.ex, hinv.1.1.cap,
          hinv.1.2.2.1⟩
        rw [List.length_map]; exact hcnt
      case hacc =>
        simp only [declL_r8, lendC, fixC_r8, PaDecl.declC, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        refine ⟨hDA, RdOK.of_wr hinv.2.1.2.2.1.1, RdOK.of_wr hinv.2.1.2.2.1.2.2, hLR, ?_, hrdS⟩
        rw [List.length_map]
        show RdOK (g.wi.lr.getD 3 0#64) _
        rw [hptr']; exact RdOK.of_wr (hLAw.sub (8 * o) _ (by omega))
      case hstk => exact stk_call_r8 hsp hstk hdc
      case hend =>
        intro ra' a' s3 hends hm3
        exact X86WP.Runs.done (Or.inl (pg_end2_r8' hends (by exact h14) (by exact h15) (by exact hkept)
          (by first | xdrop_r8 hm3 | exact any_drop_r8 (by xent) hm3)))
      case hret =>
        intro s3 _
        simp only [declL_r8, lendC, declQ'_r8]
        refine wpS_openO_r8 (fun d' hstep => ?_)
        obtain ⟨dh, hdh, hDOK', hdb, hcap', hbb, hbcap⟩ := hstep
        dsimp only at hdh hDOK' hdb hcap' hbb hbcap
        simp only [X86WP.afterCall, Reg64s.get64, callEntry, Reg64s.set64, PaDecl.wd]
        xrun hk
        xcut (.ret (qw V cap pre x { g.wi with d := d' }) { x.p with decls := x.p.decls.push dh }
          (s'.regs.rdx.toBitVec + 1#64) g.s24)
        case mem =>
          simp only [FMem]
          rw [pcells_qw_r8, LCellsC_def, LCells_def]
          dsimp only
          rw [show LImg.xcap { g.wi with d := d' } = g.wi.xcap from rfl, ← h14]
          rw [lend_split_r8 x.base x.L (j := g.c + 1) (by omega)]
          rw [Obj.ObjCells_def, Obj.AreaCells_def, Obj.AreaCells_def, Obj.AreaCells_def]
          rw [words_window_r8 g.wi.c.LA.b g.wi.c.LA.W o _ hleW]
          rw [← hptr', hW]
          subst hlq
          xsep hm
        all_goals try (simp only [pm]; omega)
        have hI := hinv.1.1
        have hok := hinv.1.2.2
        have hda : Decl.DeclAcc t.regs.r14.toBitVec g.wi.d := hinv.2.1.2.2.2.1
        have hdok : Decl.DeclsOK (pre ++ x.p.decls) g.wi.d := hinv.1.2.2.1
        refine ⟨⟨hsp, hal, h14, h15, (by first | exact hdf | rfl), hkept, hLA, hrL, hstk, hdc⟩, hs16, ?_,
          ⟨⟨hI.st, hI.nm, hI.lv, hI.ex, hI.cap, hI.nmDec, hI.lvDec, hI.exDec⟩, hinv.1.2.1, ?_, ?_⟩,
          ⟨hinv.2.1.1, hinv.2.1.2.1, hinv.2.1.2.2.1, ?_, hinv.2.1.2.2.2.2⟩, Grow2.refl _,
          ⟨⟨hinv.2.2.2.2.2.2.1.1, hcap'.trans hinv.2.2.2.2.2.2.1.2.1, hbcap.trans hinv.2.2.2.2.2.2.1.2.2.1, hinv.2.2.2.2.2.2.1.2.2.2⟩,
            hdb.trans hinv.2.2.2.2.2.2.2.1, hbb.trans hinv.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2⟩,
          IdKeep.refl' _⟩
        · rw [hd] at hrec
          refine ⟨(x.fl_zero hf).2, ?_⟩
          simp [stepOf, (x.fl_zero hf).1, ConLecheX86.F2.Prove.F1.Lines.lineStep, hrec, recOf, applyLineMF2, LineRec.placed, hdh, hroom, bind, Except.bind]
          all_goals rfl
        · show Decl.DeclsOK (pre ++ x.p.decls.push dh) d'
          rw [Array.append_push]; exact hDOK'
        · exact ⟨hok.2.lit, hok.2.lr, hok.2.areas, hok.2.sbuf, hok.2.cap28, hok.2.xle, hok.2.ord, hok.2.lw32, hok.2.nn0, hok.2.ib0,
            by show d'.bb.toNat + 8 * d'.bcap < 2 ^ 64; rw [hbb, hbcap]; exact hok.2.bb64,
            by show d'.db.toNat + 32 * d'.cap < 2 ^ 64; rw [hdb, hcap']; exact hok.2.db64,
            by show d'.cap < 2 ^ 32; rw [hcap']; exact hok.2.dcap32⟩
        · show Decl.DeclAcc t.regs.r14.toBitVec d'
          obtain ⟨h1, h2, h3⟩ := hda
          refine ⟨h1, ?_, ?_⟩
          · rw [hdb, hDOK'.dlen, hcap', ← hdok.dlen]; exact h2
          · rw [hbb, hDOK'.blen, hbcap, ← hdok.blen]; exact h3

/-- Region `hdr`: the header line (`first` set), to `ret`, or to `retR` when the call only reads. -/
theorem r_hdr' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.hdr g) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hdone, hw0⟩ := hpre
  simp only [FMem] at hmem ⊢
  xrun hk
  · xend
    exact pg_give_r8' h14 h15 hdf hkept (by have h1 := give_mem_r8 hm; xdrop_r8 h1)
  · rename_i hne
    have hf : x.first = true := first_of_r12_r8 (idxCode_lt_r8 g.idx) h12 hne
    obtain ⟨hrec, hs16, hne0, hcls⟩ := hdone
    have hhd : g.pl = .header := pl_header_r8 (by rw [← plAt_code_pj hpl]; exact hw0)
    cases hro : x.ro with
    | false =>
      xcut (.ret (qw V cap pre x g.wi) x.p g.s16 g.s24)
      · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hs16, ⟨hro, ?_⟩, hinv.1, hinv.2.1, Grow2.refl _,
          hinv.2.2.2.2.2.2, IdKeep.refl' _⟩
        simp [stepOf, hf, ConLecheX86.F2.Prove.F1.Lines.headStep, hrec, hhd, recOf, applyLineMF2, LineRec.placed]
      · simp only [FMem]; exact hm
    | true =>
      xcut (.retR g)
      · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hs16, hro,
          readR_r8 hinv hpl ⟨hrec, hs16, hne0, hcls⟩ (by rw [hf, hhd]; rfl)⟩
      · simp only [FMem]; exact hm

/-- Region `bits`: a line that is not the header with `first` set is a reject; with `ro` alone it is read, to `retR`. -/
theorem r_bits' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.bits g) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hdone, h23, hfl⟩ := hpre
  simp only [FMem] at hmem ⊢
  xrun hk
  · xend
    exact pg_give_r8' h14 h15 hdf hkept (by have h1 := give_mem_r8 hm; xdrop_r8 h1)
  · rename_i he
    have hf : x.first = false := nfirst_of_r12_r8 (idxCode_lt_r8 g.idx) h12 he
    have hro : x.ro = true := by
      cases h : x.ro with
      | true => rfl
      | false => exact absurd (by unfold RArgs.fl; rw [hf, h]; rfl) hfl
    xcut (.retR g)
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hdone.2.1, hro,
        readR_r8 hinv hpl hdone (by rw [hf]; exact placed_r8 hdone.2.2.1 h23)⟩
    · simp only [FMem]; exact hm

/-- Region `ret`: the frame popped, `rdx` = the next line's first byte, the return to the contract's post. -/
theorem r_ret' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (W cap pre)) (p' : PState)
    (nx s24 : BitVec 64) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.ret q p' nx s24) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hnx, hstep, hok, hacc, hgr⟩ := hpre
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [FMem] at hmem ⊢
  xrun hk
  xend
  refine pg_ret_r8' (r := s.regs.rsp.toBitVec) (by omega) p' q nx s24 hsp rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    hkept hnx ⟨hstep, hok, hacc, hgr⟩ ?_
  simp only [FMem]
  exact hm

/-- Region `ret` of a call that only reads. -/
theorem r_retR' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.retR g) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hnx, hro, hread⟩ := hpre
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [FMem] at hmem ⊢
  xrun hk
  xend
  refine pg_retR_r8' (r := s.regs.rsp.toBitVec) (by omega) g g.s16 g.s24 hsp rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    hkept hnx hro hread ?_
  simp only [FMem]
  exact hm
end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
