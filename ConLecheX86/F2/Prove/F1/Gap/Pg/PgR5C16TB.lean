import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR5C16TB
import ConLecheX86.F2.Prove.F1.Gap.ObjStep
import ConLecheX86.F2.Prove.F1.Gap.ListPack
import ConLecheX86.F2.Prove.F1.Gap.IdPack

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
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- `wiL_r5` of the reader's cells, the maps' image as it is. -/
abbrev wiL_r5 (wi : GImg) (w : Nat) (ptr cnt f : BitVec 64) (xs : List Nat) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.wiL_r5 wi.toLImg w ptr cnt f xs, wi.ids⟩

/-- `wiS_r5` of the reader's cells, the maps' image as it is. -/
abbrev wiS_r5 (wi : GImg) (w : Nat) (ptr cnt : BitVec 64) (buf' : List (BitVec 8)) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.wiS_r5 wi.toLImg w ptr cnt buf', wi.ids⟩

/-- A give-up at `cl_reject` from a cut state `s` of `pg_line`. -/
theorem give_r5' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

/-- `LInv` with new reader cells (`wi'`) and slot 24: the image's facts for `wi'`, DECL/BLOCK and LREC word 1
unchanged. -/
theorem linv_wi_r5 {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} (h : LInv V cap pre x B S g) {wi' : GImg}
    (s24 : BitVec 64) (hok : LOKc cap x.p wi') (hacc : LAccC cap S wi') (hd : wi'.d = g.wi.d)
    (h1 : wd wi'.lr 1 = wd g.wi.lr 1) (hk : LKeepC g.wi wi' := by first | exact LKeepC.refl _ | exact ⟨⟨rfl, rfl, Nat.le_refl _⟩, rfl, rfl, rfl, rfl⟩)
    (hsb : wi'.sbase = g.wi.sbase := by exact rfl) (hids : wi'.ids = g.wi.ids := by exact rfl) :
    LInv V cap pre x B S { g with wi := wi', s24 := s24 } := by
  obtain ⟨⟨hi, hv, hdo, -⟩, ⟨ha1, ha2, ha3, ⟨hda, -⟩, hna⟩, hdl, ⟨hix, hiz⟩, hc, hnl, hkp⟩ := h
  have hi' : ImgOK x.p x.q.img wi'.ids := by rw [hids]; exact hi
  have ha3' : IdAcc wi'.ids := by rw [hids]; exact ha3
  have hdl' : DecG wi'.ids g.kvs g.idx g.pl := by rw [hids]; exact hdl
  refine ⟨⟨hi', hv, ?_, hok⟩, ⟨ha1, ha2, ha3', ⟨?_, hacc⟩, hna⟩, hdl', ⟨fun a b => ?_, fun a => h1.trans (hiz a)⟩, hc,
    hnl, LKeepCB.transC hkp.1 hk ⟨congrArg (·.db) hd, congrArg (·.bb) hd, hsb⟩, by rw [hids]; exact hkp.2.1, hkp.2.2⟩
  · show Decl.DeclsOK _ wi'.d ∧ ConLecheX86.F2.Prove.F1.Masks.OwnL _ wi'.d
    rw [hd]; exact hdo
  · show Decl.DeclAcc _ wi'.d
    rw [hd]; exact hda
  · show (wd wi'.lr 1).toNat = _
    rw [h1]; exact hix a b

theorem obase_step_r5 {x : RArgs V cap pre} {g : LS} {o : OS} {s s' : MachineData} (h : OBase V cap pre x g o s)
    (wi' : GImg) (s24 : BitVec 64) (c' : Nat) (okvs' : List (String × Json)) (seen' : Nat)
    (st' : (okind o.k).σ) (hc1 : o.c < c') (hc2 : c' < x.L.length) (hnl : 0x0A#8 ∉ x.L.take c')
    (hw0 : PgLine.wn wi'.lr 0 = PgLine.wn g.wi.lr 0)
    (henc : OEnc o.k x.base x.L wi' wi'.lr st' seen' o.fresh)
    (hdm : ObjG wi'.ids o.k okvs' seen' st')
    (hlt : seen' < 2 ^ nrows o.k)
    (hs24 : ∀ j < nrows o.k, seen'.testBit j = true → drowVk o.k j = 4 →
      ∃ sb str rest, s24 = x.base + BitVec.ofNat 64 sb ∧ (okind o.k).get st' j = .str str ∧ sb ≤ x.L.length ∧
        0x0A#8 ∉ x.L.take sb ∧ parseStringRest (line (x.L.drop sb)) = some (str, rest))
    (hbp : s'.regs.rbp = s.regs.rbp) :
    OBase V cap pre x { g with wi := wi', s24 := s24 } ⟨o.k, o.r, o.cv, c', okvs', seen', st', o.fresh⟩ s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, -, -, -, -, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by show o.cv < c'; omega, hc2, hnl, hw0.trans h12, henc, hdm, hlt, hs24,
    by rw [hbp]; exact h17⟩

/-- The measure goes down when the cursor moves forward. -/
theorem pm_lt_r5 {x : RArgs V cap pre} {a b r1 r2 : Nat} (hab : a < b)
    (hb : b ≤ x.L.length) (hr : r1 < 2 ^ 29) : pm V cap pre x b r1 < pm V cap pre x a r2 := by
  unfold pm K
  have h1 : x.L.length + 1 - a = (x.L.length + 1 - b) + 1 + (b - a - 1) := by omega
  rw [h1, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

omit [XHost] in
/-- Two words of a word list around index `i`, the addresses as the code computes them. -/
theorem words_two_r5 (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i + 1 < ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take i) ∗ ((a + BitVec.ofNat 64 (8 * i)) ↦₆₄ ws.getD i 0#64) ∗
      ((a + BitVec.ofNat 64 (8 * i) + 8#64) ↦₆₄ ws.getD (i + 1) 0#64) ∗
      ((a + BitVec.ofNat 64 (8 * i) + 8#64 + 8#64) ↦₆₄* ws.drop (i + 2)) := by
  rw [NatList.words_at a ws i (by omega)]
  have hd : ws.drop (i + 1) = ws.getD (i + 1) 0#64 :: ws.drop (i + 2) := by
    rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  rw [hd, pointsToWords64_cons]

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end. -/
theorem pg_end_r5' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hkept : Kept t s) (hends : ConLecheX86.Prove.Exit.GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨hends.trans h14 h15 hkept, hm⟩

omit [XHost] in
/-- The kinds of the numbers in the rows that hold one number or a list of them. -/
theorem drowId_l_r5 : ∀ k ∈ List.range 32, ∀ j ∈ List.range 7, j < nrows k → (drowVk k j = 1 → drowId k j ≤ 3) ∧ (drowVk k j = 3 → 1 ≤ drowId k j ∧ drowId k j ≤ 3) := by decide +kernel

omit [XHost] in
theorem drowId_r5 {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) : (drowVk k j = 1 → drowId k j ≤ 3) ∧ (drowVk k j = 3 → 1 ≤ drowId k j ∧ drowId k j ≤ 3) := by
  have h7 := ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.nrows_le_r6 hk
  refine drowId_l_r5 k (List.mem_range.mpr ?_) j (List.mem_range.mpr (by omega)) hj
  rcases objKind_cases_pk hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Region `oval 1` (`pg_line__onat`): the row's kind says whether the value is an id (`ps_id` gives its place: to `ostore`) or a plain number (to `onum`). -/
theorem r_oval1' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat) (hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval 1 g o j cv') := by
  xenter hk
  obtain ⟨hfr, hinv, h12, hob, hov, hvk, -, -, h13, hrdx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hov' := hov
  obtain ⟨hj, hsj, homem, hcv, hat, hdi, hsi, hs16⟩ := hov'
  have hat' := hat
  obtain ⟨hcvL, hnlcv, -⟩ := hat'
  have hko : IsObjKind o.k := hob.2.2.2.2.1
  have hle : drowId o.k j ≤ 3 := (drowId_r5 hko hj).1 hvk
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.1.2
  simp only [FMem, PCells, qw]
  rw [← h14]
  rw [← h14] at hlacc
  xrunH hk
  ·
    rename_i hk0
    have hk0' : drowId o.k j = 0 := by
      have := congrArg BitVec.toNat hk0
      rw [hrdx] at this
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
    xcut (.onum g o j cv')
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, ⟨hj, hsj, homem, hcv, hat, hdi, hs16⟩, hvk, hk0', h13⟩
    · simp only [FMem, PCells, qw]
      rw [← h14]
      xsep hm
    · simp only [pm]; omega
  ·
    rename_i hk1
    have hk1' : drowId o.k j ≠ 0 := by
      intro h; rw [hrdx, h] at hk1; exact absurd hk1 (by decide)
    xcallHe hid with (⟨x.p, x.q.img, g.wi.ids, x.base, x.L, cv', drowId o.k j⟩ : IdPA) (frame := Fid)
    case hd => omega
    case hmem =>
      simp only [psIdOpC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hdi, hLA, hnlcv, Nat.le_of_lt hcvL, Nat.pos_of_ne_zero hk1', hle, ?_, hinv.1.1, hinv.2.2.2.2.2.2.has⟩
      show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) = BitVec.ofNat 64 (drowId o.k j + 0)
      rw [hrdx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    case hacc => exact ⟨hrL, hlacc.1, hinv.2.1.2.2.1⟩
    case hstk => exact stk_call_r5 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (pg_end_r5' h14 h15 hkept hends (by xdrop_r5 hm')))
    case hret =>
      intro s' hres
      obtain ⟨n, v, hn, hst⟩ := hres
      have hn1 := hn.num
      have hpos := hn1.pos
      simp only [psIdOpC]
      xrunH hk
      xcut (.ostore g o j cv' (cv' + n) (.num (v : Int)) (.nat s'.regs.rax.toBitVec.toNat))
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, hj, hsj, Or.inl hvk, homem,
          hcv, hat, hn1.value, by omega, hn1.le, hn1.nolf, ⟨.nat v, by rw [hvk]; simp [rvOf, Json.nat?], ?_⟩, ?_, ?_, hn.rdx, hs16, h13⟩
        · show if drowId o.k j = 0 then v = s'.regs.rax.toBitVec.toNat else _
          rw [ite_eq_right hk1']; exact hst
        · intro n' hn'
          cases hn'
          exact s'.regs.rax.toBitVec.isLt
        · show s'.regs.rax.toBitVec = BitVec.ofNat 64 s'.regs.rax.toBitVec.toNat
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · simp only [FMem, PCells, qw]
        rw [← h14]
        xsep hm
      · exact pm_lt_r5 (by omega) hn1.le (by decide)

/-- Region `onum`: a plain number (`ps_nat`), to `ostore` with it in rax. -/
theorem r_onum' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.onum g o j cv') := by
  xenter hk
  obtain ⟨hfr, hinv, h12, hob, hov, hvk, hid0, h13⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hj, hsj, homem, hcv, hat, hdi, hs16⟩ := hov
  have hat' := hat
  obtain ⟨hcvL, hnlcv, -⟩ := hat'
  have hcv65 := cur_lt_r5 hLA hnlcv
  simp only [FMem] at hmem ⊢
  rw [lend_split_r5 x.base x.L (j := cv') (by omega)] at hmem ⊢
  xrun hk
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 cv', x.L.drop cv'⟩ : LineArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdi, lineInv_drop_r5 hLA hnlcv⟩
  case hacc =>
    show RdOK (x.base + BitVec.ofNat 64 cv') (x.L.drop cv').length
    rw [List.length_drop]; exact hrL.sub cv' (x.L.length - cv') (by omega)
  case hstk => exact stk_call_r5 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r5' h14 h15 hkept hends (by xdrop_r5 hm')))
  case hret =>
    intro s' hres
    obtain ⟨hnr, -, -, -, -, -, -⟩ := hres
    obtain ⟨n, v, hdx, hax, hv, hn0, hnL, hnlf, hpv⟩ := nat_step_pj (L := x.L) (a := cv') (by omega) hnlcv hnr
    xrun hk
    xcut (.ostore g o j cv' (cv' + n) (.num (v : Int)) (.nat v))
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, hj, hsj, Or.inl hvk, homem,
        hcv, hat, hpv, by omega, hnL, hnlf, ?_, ?_, hax, ?_, hs16, h13⟩
      · exact ⟨.nat v, by rw [hvk]; simp [rvOf, Json.nat?], by rw [hid0]; exact rfl⟩
      · intro n' hn'
        cases hn'
        exact Nat.lt_trans hv (by decide)
      · show s'.regs.rdx.toBitVec = _
        rw [← addr_add_r5]; exact hdx
    · simp only [FMem, PsNat.psNatC] at hm ⊢
      rw [lend_split_r5 x.base x.L (j := cv') (by omega)]
      xsep hm
    · exact pm_lt_r5 (by omega) hnL (by decide)

/-- Region `oval 2` (`pg_line__obool`): `pi_bool` at the value, to `ostore` with the BOOL in rax. -/
theorem r_oval2' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hbool : piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval 2 g o j cv') := by
  xenter hk
  obtain ⟨hfr, hinv, h12, hob, hov, hvk, -, -, h13, hrdx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hj, hsj, homem, hcv, hat, hdi, hsi, hs16⟩ := hov
  have hat' := hat
  obtain ⟨hcvL, hnlcv, -⟩ := hat'
  have hcv65 := cur_lt_r5 hLA hnlcv
  simp only [FMem] at hmem ⊢
  rw [lend_split_r5 x.base x.L (j := cv') (by omega)] at hmem ⊢
  xrun hk
  xcallHe hbool with (⟨x.base + BitVec.ofNat 64 cv', x.L.drop cv'⟩ : LineArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [piBoolC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdi, lineInv_drop_r5 hLA hnlcv⟩
  case hacc =>
    show RdOK (x.base + BitVec.ofNat 64 cv') (x.L.drop cv').length
    rw [List.length_drop]; exact hrL.sub cv' (x.L.length - cv') (by omega)
  case hstk => exact stk_call_r5 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r5' h14 h15 hkept hends (by xdrop_r5 hm')))
  case hret =>
    intro s' hres
    obtain ⟨n, b, hdx, hax, hn0, hnL, hnlf, hpv⟩ := bool_step_pj (L := x.L) (a := cv') (by omega) hnlcv hres
    xrun hk
    xcut (.ostore g o j cv' (cv' + n) (.bool b) (.bool b))
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, hj, hsj, Or.inr (Or.inl hvk),
        homem, hcv, hat, hpv, by omega, hnL, hnlf, ?_, ?_, hax, ?_, hs16, h13⟩
      · exact ⟨.bool b, by rw [hvk]; simp [rvOf, Json.bool?], rfl⟩
      · intro n' hn'
        cases hn'
      · show s'.regs.rdx.toBitVec = _
        rw [← addr_add_r5]; exact hdx
    · simp only [FMem, piBoolC] at hm ⊢
      rw [lend_split_r5 x.base x.L (j := cv') (by omega)]
      xsep hm
    · exact pm_lt_r5 (by omega) hnL (by decide)

/-- Region `oval 3` (`pg_line__olist`): `pi_natlist` at the value into the row's LREC words, to `oafter`. -/
theorem r_oval3' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hlist : idListG.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval 3 g o j cv') := by
  xenter hk
  obtain ⟨hfr, hinv, h12, hob, hov, hvk, -, -, h13, hrdx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hj, hsj, homem, hcv, hat, hdi, hsi, hs16⟩ := hov
  have hat' := hat
  obtain ⟨hcvL, hnlcv, -⟩ := hat'
  have hcv65 := cur_lt_r5 hLA hnlcv
  have hko : IsObjKind o.k := hob.2.2.2.2.1
  obtain ⟨-, -, -, hoff, hrw, -⟩ := desc_row_pk hko hj
  have hrw' : rowWords o.k j = [drowW o.k j, drowW o.k j + 1] := by simp [rowWords, hvk]
  have hw2 : 2 ≤ drowW o.k j := (hrw _ (by rw [hrw']; simp)).1
  have hw11 : drowW o.k j + 1 < 12 := (hrw _ (by rw [hrw']; simp)).2
  have hlok : LOKc cap x.p g.wi := hinv.1.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.1.2
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [wcells_r5, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, Obj.AreaCells_def, Obj.AreaCells_def] at hmem ⊢
  rw [lend_split_r5 x.base x.L (j := cv') (by omega),
    words_two_r5 (t.regs.r14.toBitVec + 1280#64) g.wi.lr (drowW o.k j) (by rw [hlok.lr]; omega)] at hmem ⊢
  xrun hk
  obtain ⟨hκ1, hκ3⟩ := (drowId_r5 hko hj).2 hvk
  xcallHe hlist with (⟨⟨x.base + BitVec.ofNat 64 cv', x.L.drop cv',
      t.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (8 * drowW o.k j),
      g.wi.lr.getD (drowW o.k j) 0#64, g.wi.lr.getD (drowW o.k j + 1) 0#64,
      t.regs.r14.toBitVec, g.wi.c.LA.b, g.wi.c.LA.W, g.wi.c.LA.n, g.wi.c.fuel⟩, drowId o.k j, g.wi.ids⟩ : ListGA) (frame := F)
  case hd => omega
  case hmem =>
    simp only [idListG, NatList.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hdi, lineInv_drop_r5 hLA hnlcv, ?_, by show s.regs.r14.toBitVec = _; rw [h14], hlok.areas.1.1,
      by show 8 * g.wi.c.LA.W.length < 2 ^ 64; have := hlok.areas.1.2; omega, hκ1, hκ3, ?_, hinv.1.1.2, LineIn.drop hinv.2.2.2.2.2.2.has (by omega)⟩
    · show s.regs.rsi.toBitVec = _
      rw [hsi, hoff, h14]
    · show s.regs.rdx.toBitVec.setWidth 32 = _
      rw [hrdx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  case hacc =>
    obtain ⟨hS, ⟨-, h64, ⟨hlw, h760⟩, -⟩, -⟩ := hlacc
    refine ⟨⟨?_, ?_, hlw, ?_, ?_, h64⟩, hinv.2.1.2.2.1.2.1, hS, hinv.2.1.2.2.1.2.2⟩
    · show RdOK (x.base + BitVec.ofNat 64 cv') (x.L.drop cv').length
      rw [List.length_drop]; exact hrL.sub cv' (x.L.length - cv') (by omega)
    · show WrOK (t.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (8 * drowW o.k j)) 16
      have := hS.sub (1280 + 8 * drowW o.k j) 16 (by omega)
      rwa [← addr_add_r5] at this
    · show WrOK (t.regs.r14.toBitVec + 760#64) 8
      exact h760.within (by simp)
    · show RdOK (t.regs.r14.toBitVec + 768#64) 8
      have := h760.sub 8 8 (by omega)
      rw [addr_add_r5] at this
      exact RdOK.of_wr this
  case hstk => exact stk_call_r5 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r5' h14 h15 hkept hends (by xdrop_r5 hm')))
  case hret =>
    intro s' hres
    simp only [idListG]
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun us xs f hφ => ?_)
    obtain ⟨n, hdx, hnL0, hnlf0, hpv0, hst, hlen, hv64, htop, hf⟩ := hφ
    have hnL : n ≤ (x.L.drop cv').length := hnL0
    have hnlf : 0x0A#8 ∉ (x.L.drop cv').take n := hnlf0
    have hpv : parseValue (line (x.L.drop cv')) =
        some (.arr (us.map NatList.numJ), (line (x.L.drop cv')).drop n) := hpv0
    have hnL' : cv' + n ≤ x.L.length := by
      have := hnL
      rw [List.length_drop] at this; omega
    have htop' : g.wi.c.LA.n + xs.length ≤ g.wi.c.LA.W.length := htop
    have hnlf' : 0x0A#8 ∉ x.L.take (cv' + n) := nolf_add_pj hnlcv hnlf
    have hce := cur_lt_r5 hLA hnlf'
    rw [line_drop_eq_pj (L := x.L.drop cv') hnL hnlf, List.drop_drop] at hpv
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        have := parseValue_shorter_pj hpv
        simp at this
      · exact h0
    have hxl : xs.length < 2 ^ 64 := by have := hlok.areas.1.2; omega
    have hob' := hob
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hoenc, hodm, holt, hsrc, -⟩ := hob'
    obtain ⟨okvsP, hP⟩ := hodm.2
    obtain ⟨st', henc', hP', hget', hsame', hlt'⟩ := oenc_list_po hko hj hoenc hP holt hsj hlok.lr hvk
      (natList_map_r5 xs) hxl
      (natsAt_put_po (wi' := wiL_r5 g.wi (drowW o.k j) (g.wi.c.LA.b + BitVec.ofNat 64 (8 * g.wi.c.LA.n))
        (BitVec.ofNat 64 xs.length) f xs) htop' hv64 rfl)
      (keep_put_po g.wi.c.LA xs (g.wi.c.LA.n + xs.length) (Nat.le_add_right _ _) htop') rfl rfl
    have hdm' := hodm.step hko hj hsj holt (v := .arr (us.map NatList.numJ)) (rvN := .nats us) (by rw [hvk]; show (Json.natList? _).map RV.nats = _; rw [natList_map_r5 us]; rfl) (rv := .nats xs) (show StandsP g.wi.ids (drowId o.k j) us xs from hst) hP' hget' hsame'
    xrun hk
    xcut (.oafter
      { g with
        wi := wiL_r5 g.wi (drowW o.k j) (g.wi.c.LA.b + BitVec.ofNat 64 (8 * g.wi.c.LA.n))
          (BitVec.ofNat 64 xs.length) f xs
        s24 := g.s24 }
      ⟨o.k, o.r, o.cv, cv' + n, o.okvs ++ [(descSpell o.k j, .arr (us.map NatList.numJ))], o.seen ||| 2 ^ j, st',
        o.fresh⟩)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩,
        linv_wi_r5 hinv _ (lok_list_r5 hlok _ _ _ _ htop') (lacc_list_r5 hlacc _ _ _ _ htop') rfl ?_ (hk := ⟨⟨rfl, rfl, by show f.toNat ≤ g.wi.c.fuel.toNat; dsimp only at hf; omega⟩, rfl, rfl, rfl, rfl⟩), h12,
        obase_step_r5 hob _ _ _ _ _ _ (by omega) (by omega) hnlf' ?_ henc' hdm' hlt'
          (src_step_po hsrc (by omega) hsame') rfl, h13, homem _ _ (by omega) hnL' hnlf' hpv, ?_⟩
      · show wd ((g.wi.lr.set (drowW o.k j) _).set (drowW o.k j + 1) _) 1 = wd g.wi.lr 1
        unfold wd; rw [lr2_getD_r5 g.wi.lr (w := drowW o.k j) (i := 1) _ _ (by omega) (by omega)]
      · show PgLine.wn ((g.wi.lr.set (drowW o.k j) _).set (drowW o.k j + 1) _) 0 = PgLine.wn g.wi.lr 0
        unfold PgLine.wn PgLine.wd; rw [lr2_getD_r5 g.wi.lr (w := drowW o.k j) (i := 0) _ _ (by omega) (by omega)]
      · show s'.regs.rdx.toBitVec = _
        rw [← addr_add_r5]; exact hdx
    · simp only [FMem, PCells, qw, NatList.Cells] at hm ⊢
      rw [wcells_r5, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, Obj.AreaCells_def, Obj.AreaCells_def,
        xcap_wiL_r5]
      simp only [Twin.wiL_r5]
      rw [lend_split_r5 x.base x.L (j := cv') (by omega),
        words_two_r5 (t.regs.r14.toBitVec + 1280#64)
          ((g.wi.lr.set (drowW o.k j) (g.wi.c.LA.b + BitVec.ofNat 64 (8 * g.wi.c.LA.n))).set (drowW o.k j + 1)
            (BitVec.ofNat 64 xs.length)) (drowW o.k j)
          (by rw [List.length_set, List.length_set, hlok.lr]; omega), lr2_take_r5,
        lr2_get0_r5 g.wi.lr (drowW o.k j) _ _ (by rw [hlok.lr]; omega),
        lr2_get1_r5 g.wi.lr (drowW o.k j) _ _ (by rw [hlok.lr]; omega), lr2_drop_r5,
        NatList.put_length htop', add88_r5]
      xsep hm
    · exact pm_lt_r5 (by omega) hnL' (by decide)

/-- Region `oval 4` (`pg_line__ostr`): `"`, the body's address into slot 24, `ps_str` into the row's LREC
words, to `oafter`. -/
theorem r_oval4' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval 4 g o j cv') := by
  xenter hk
  obtain ⟨hfr, hinv, h12, hob, hov, hvk, -, -, h13, hrdx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hj, hsj, homem, hcv, hat, hdi, hsi, hs16⟩ := hov
  have hat' := hat
  obtain ⟨hcvL, hnlcv, -⟩ := hat'
  have hcv65 := cur_lt_r5 hLA hnlcv
  have hL64 : x.L.length < 2 ^ 64 := hLA.2
  have hko : IsObjKind o.k := hob.2.2.2.2.1
  obtain ⟨-, -, -, hoff, hrw, -⟩ := desc_row_pk hko hj
  have hrw' : rowWords o.k j = [drowW o.k j, drowW o.k j + 1] := by simp [rowWords, hvk]
  have hw2 : 2 ≤ drowW o.k j := (hrw _ (by rw [hrw']; simp)).1
  have hw11 : drowW o.k j + 1 < 12 := (hrw _ (by rw [hrw']; simp)).2
  have hlok : LOKc cap x.p g.wi := hinv.1.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.1.2
  have hstrL := strL_r5 hstr
  refine wpS_rd_r5 (a := x.base) (L := x.L) cv' .W8 (addr := s.regs.rdi.toBitVec)
    (by simp only [FMem]; xent) (by simp only [Width.bytes]; omega) hdi (fun r0 => ?_)
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hrL.sub cv' 1 (by omega)
  have hw24 : WrOK (s.regs.rsp.toBitVec + 24#64) 8 := slot24_r5 hsp hstk
  xrun hk
  · xend
    simp only [FMem] at hm
    exact give_r5' h14 h15 hdf hkept (by have h1 := give_mem_r5 hm; xdrop_r5 h1)
  rename_i hq
  have hq' : x.L[cv']? = some 0x22#8 := byte_eq_r5 hcvL hq
  have hnl1 : 0x0A#8 ∉ x.L.take (cv' + 1) := nolf_succ_pj hnlcv hq' (by decide)
  simp only [FMem, PCells, qw, wcells_r5, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def] at hmem ⊢
  rw [lend_split_r5 x.base x.L (j := cv' + 1) (by omega),
    words_two_r5 (t.regs.r14.toBitVec + 1280#64) g.wi.lr (drowW o.k j) (by rw [hlok.lr]; omega)] at hmem ⊢
  xrun hk
  xcallHe hstrL with (⟨x.base + BitVec.ofNat 64 (cv' + 1), x.L.drop (cv' + 1),
      t.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (8 * drowW o.k j),
      g.wi.lr.getD (drowW o.k j) 0#64, g.wi.lr.getD (drowW o.k j + 1) 0#64, t.regs.r14.toBitVec,
      g.wi.sbase, g.wi.sbuf, cap⟩ : PsStrC16.StrArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [strLC_r5, lendC, strOwn_r5, strQ_r5, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, ?_, by show s.regs.r14.toBitVec = _; rw [h14], lineInv_drop_r5 hLA hnl1, hlok.sbuf, hlok.cap28⟩
    · show s.regs.rdi.toBitVec + 1#64 = _
      rw [hdi, addr_one_r5]
    · show s.regs.rsi.toBitVec = _
      rw [hsi, hoff, h14]
  case hacc =>
    have hS := hlacc.1
    refine ⟨?_, hlacc.2.2.2.2.2.2, ?_, ?_, hlacc.2.2.1, hlacc.rd_strbytes⟩
    · show RdOK (x.base + BitVec.ofNat 64 (cv' + 1)) (x.L.drop (cv' + 1)).length
      rw [List.length_drop]; exact hrL.sub (cv' + 1) (x.L.length - (cv' + 1)) (by omega)
    · exact RdOK.of_wr (hS.sub 1616 8 (by omega))
    · show WrOK (t.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (8 * drowW o.k j)) 16
      have := hS.sub (1280 + 8 * drowW o.k j) 16 (by omega)
      rwa [← addr_add_r5] at this
  case hstk => exact stk_call_r5 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r5' h14 h15 hkept hends (by xdrop_r5 hm')))
  case hret =>
    intro s' hres
    simp only [strLC_r5, lendC, strQ'_r5]
    refine wpS_open2o_r5 (fun ptr buf' hsr => ?_)
    obtain ⟨n, str, hdx, hax, hn0, hnL, hnl2, hps, hpv, hsat⟩ :=
      str_step_r5 (wi := wiS_r5 g.wi (drowW o.k j) ptr 0#64 buf') rfl rfl hcvL hq' hnlcv hsr rfl rfl
    have hsb' : buf'.length = cap := by
      obtain ⟨n', str', -, hwh⟩ := hsr
      rcases hwh with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · rw [hb]; exact hlok.sbuf
      · exact hb
    have hsat' : StrAt x.base x.L (wiS_r5 g.wi (drowW o.k j) ptr (BitVec.ofNat 64 str.utf8ByteSize) buf') ptr str :=
      hsat
    have hsz := strAt_size_r5 hsat' hL64 hsb' hlok.cap28
    have hce := cur_lt_r5 hLA hnl2
    have hob' := hob
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hoenc, hodm, holt, -, -⟩ := hob'
    obtain ⟨okvsP, hP⟩ := hodm.2
    obtain ⟨st', henc', hP', hget', hsame', hlt'⟩ :=
      oenc_str_po (wi' := wiS_r5 g.wi (drowW o.k j) ptr (BitVec.ofNat 64 str.utf8ByteSize) buf') hko hj hoenc
        hP holt hsj hlok.lr hvk hsz (fun _ => hsat') rfl
    have hdm' := hodm.step hko hj hsj holt (v := .str str) (rvN := .str str) (by rw [hvk]; rfl) rfl hP' hget' hsame'
    have hsrc' := src_str_po (seen := o.seen) (s24 := x.base + BitVec.ofNat 64 (cv' + 1)) hko hj hvk rfl hget'
      (by omega) hnl1 hps
    xrun hk
    xcut (.oafter
      { g with
        wi := wiS_r5 g.wi (drowW o.k j) ptr (BitVec.ofNat 64 str.utf8ByteSize) buf'
        s24 := x.base + BitVec.ofNat 64 (cv' + 1) }
      ⟨o.k, o.r, o.cv, cv' + 1 + n, o.okvs ++ [(descSpell o.k j, .str str)], o.seen ||| 2 ^ j, st', o.fresh⟩)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩,
        linv_wi_r5 hinv _ (lok_str_r5 hlok _ _ _ hsb') (lacc_str_r5 hlacc _ _ _) rfl ?_, h12,
        obase_step_r5 hob _ _ _ _ _ _ (by omega) (by omega) hnl2 ?_ henc' hdm' hlt' hsrc' rfl, h13,
        homem _ _ (by omega) hnL hnl2 hpv, ?_⟩
      · show wd ((g.wi.lr.set (drowW o.k j) _).set (drowW o.k j + 1) _) 1 = wd g.wi.lr 1
        unfold wd; rw [lr2_getD_r5 g.wi.lr (w := drowW o.k j) (i := 1) _ _ (by omega) (by omega)]
      · show PgLine.wn ((g.wi.lr.set (drowW o.k j) _).set (drowW o.k j + 1) _) 0 = PgLine.wn g.wi.lr 0
        unfold PgLine.wn PgLine.wd; rw [lr2_getD_r5 g.wi.lr (w := drowW o.k j) (i := 0) _ _ (by omega) (by omega)]
      · show s'.regs.rdx.toBitVec = _
        rw [← addr_add_r5]; exact hdx
    · simp only [FMem, PCells, qw, wcells_r5, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        xcap_wiS_r5]
      simp only [Twin.wiS_r5]
      simp only [strOwn_r5, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp] at hm
      rw [lend_split_r5 x.base x.L (j := cv' + 1) (by omega),
        words_two_r5 (t.regs.r14.toBitVec + 1280#64)
          ((g.wi.lr.set (drowW o.k j) ptr).set (drowW o.k j + 1) (BitVec.ofNat 64 str.utf8ByteSize)) (drowW o.k j)
          (by rw [List.length_set, List.length_set, hlok.lr]; omega), lr2_take_r5,
        lr2_get0_r5 g.wi.lr (drowW o.k j) _ _ (by rw [hlok.lr]; omega),
        lr2_get1_r5 g.wi.lr (drowW o.k j) _ _ (by rw [hlok.lr]; omega), lr2_drop_r5, add88_r5]
      have hax' : s'.regs.rax.toBitVec = BitVec.ofNat 64 str.utf8ByteSize := hax
      rw [hax'] at hm
      rw [hdi, addr_one_r5] at hm
      xsep hm
    · exact pm_lt_r5 (by omega) hnL (by decide)

end ConLecheX86.F2.Prove.F1.Gap.PgL
