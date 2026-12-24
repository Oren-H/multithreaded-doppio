import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR3BaseB
import ConLecheX86.F2.Prove.F1.Gap.DecStep
import ConLecheX86.F2.Prove.F1.Gap.ListPack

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

/-- Region `numd`: the number, itself or its place, into LREC word 2, to `rdx`. -/
theorem r_numd' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv n v : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.numd g r cv n v) := by
  xenter hk
  obtain ⟨hfr, hli, h12, hpl, h0, hr, hlm, hgc, ha2, hn, hsn, hdx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hlok : LOKc cap x.p g.wi := hli.1.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hli.2.1.2.2.2.1.2
  have hwS : WrOK (s.regs.r14.toBitVec + 1280#64) 96 := by
    rw [h14]; exact hlacc.1.sub 1280 96 (by omega)
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hlr⟩ := len12_r3 hlok.lr
  have hcode := (line_nat_pk hr ha2 (nat_num_r3 v) none).2
  have hn0 := hn.pos
  simp only [FMem, pcells_r3, LCellsC_def, LCells_def]
  rw [hlr, ← h14]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  xrunH hk
  rw [lrec_cells_r3 s.regs.r14.toBitVec]
  generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hwS ⊢
  xrunH hk
  xcut (.rdx
    { g with
      c := cv + n, kvs := g.kvs ++ [(keySpell r, .num (v : Int))], pl := natPl (keyCode r) s.regs.rax.toBitVec.toNat,
      wi := { g.wi with lr := [l0, l1, s.regs.rax.toBitVec, l3, l4, l5, l6, l7, l8, l9, l10, l11] } })
  · refine ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩, ⟨pok_lr_r3 hli.1 rfl, pacc_lr_r3 hli.2.1,
        hli.2.2.1.snoc hpl (fun j => (line_nat_pk hr ha2 (nat_num_r3 v) j).1) (SamePl.nat hr ha2 hsn), ?_, lt_of_nolf_r3 hlineat hn.nolf, hn.nolf, hli.2.2.2.2.2.2⟩, ?_, h12⟩,
      hlm (.num (v : Int)) (cv + n) (by omega) hn.le hn.nolf hn.value, hdx⟩
    · have h4 := hli.2.2.2.1
      rw [hlr] at h4
      exact ⟨fun h _ => h4.1 h (by rw [hpl]; decide), h4.2⟩
    · rw [hlr] at h0
      exact plat_natpl_r3 hcode h0 rfl
  · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r3]
    xnormt
    rw [← h14, lrec_cells_r3, hlq]
    xsep hm
  · exact pm_lt_r3 (by omega) hn.le (by omega)

/-- Region `num`: a plain number (`ps_nat`), to `numd`. -/
theorem r_num' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.num g r cv) := by
  xenter hk
  obtain ⟨⟨hfr, hli, h12, hpl, h0, hz, hr, hlm, hgc, hat, hdi, hbx, hbp⟩, ha2, hk0⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hcvL, hcvnl, hcvws⟩ := hat
  simp only [FMem]
  rw [lend_split_r3 x.base x.L (j := cv) (by omega)]
  xstep 1
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 cv, x.L.drop cv⟩ : LineArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdi, lineInv_drop_r3 hlineat hcvnl⟩
  case hacc => exact rd_drop_r3 hrL (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (cend_r3' h14 h15 hkept hends (by xdrop_r3 hm')))
  case hret =>
    intro s' hres
    obtain ⟨hnr, hrsi, hrdi, -, -, -, -⟩ := hres
    simp only [PsNat.psNatC]
    have hnr' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 cv, x.L.drop cv⟩ s'.regs.rax.toBitVec
      s'.regs.rdx.toBitVec := hnr
    obtain ⟨n, v, hn, hdx, hax, hv⟩ := numAt_nat (by omega) hcvnl hnr'
    xnormt
    xrunH hk
    xcut (.numd g r cv n v)
    · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, hli, h12, hpl, h0, hr, hlm, hgc, ha2, hn,
        ⟨fun _ => by show v = (s'.regs.rax.toBitVec).toNat; rw [hax, BitVec.toNat_ofNat]; omega, fun h => absurd hk0 h⟩,
        by show s'.regs.rdx.toBitVec = _; rw [hdx, addr_add_r3]⟩
    · simp only [FMem]
      rw [lend_split_r3 x.base x.L (j := cv) (by omega)]
      xsep hm
    · simp only [pm]; omega

/-- Region `nat`: the row's kind says whether the value is an id (`ps_id` gives its place: to `numd`) or a plain number (to `num`). -/
theorem r_nat' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat) (hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.nat g r cv) := by
  xenter hk
  obtain ⟨⟨hfr, hli, h12, hpl, h0, hz, hr, hlm, hgc, hat, hdi, hbx, hbp⟩, ha2⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hli.2.1.2.2.2.1.2
  have hkle := keyKind_le hr ha2
  have hrk : RdOK (s.regs.rbp.toBitVec + 28#64) 4 := by
    rw [hbp, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact (tab_rdok_pk hlacc.2.2.2.2.2.1).1 r hr 28 (by omega)
  simp only [FMem, pcells_r3]
  rw [ro_split_r1, ← h14]
  rw [← h14] at hlacc
  refine wpS_keykind hr (by xent) hbp (fun rk => ?_)
  xrunH hk
  ·
    rename_i hk0
    have hk0' : keyKind r = 0 := by
      have := congrArg BitVec.toNat hk0
      simp only [BitVec.toNat_ofNat] at this; omega
    xcut (.num g r cv)
    · exact ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩, hli, h12, hpl, h0, hz, hr, hlm, hgc, hat, hdi, hbx, hbp⟩, ha2, hk0'⟩
    · simp only [FMem, pcells_r3]
      rw [ro_split_r1, ← h14]
      xsep hm
    · simp only [pm]; omega
  ·
    rename_i hk1
    have hk1' : keyKind r ≠ 0 := by
      intro h; rw [h] at hk1; exact absurd hk1 (by decide)
    xcallHe hid with (⟨x.p, x.q.img, g.wi.ids, x.base, x.L, cv, keyKind r⟩ : IdPA) (frame := Fid)
    case hd => omega
    case hmem =>
      simp only [psIdOpC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      have hlen := hat.1
      refine ⟨hdi, hlineat, hat.2.1, Nat.le_of_lt hlen, Nat.pos_of_ne_zero hk1', Nat.le_trans hkle (by decide), ?_, hli.1.1, hli.2.2.2.2.2.2.has⟩
      show BitVec.setWidth 64 (BitVec.ofNat 32 (keyKind r)) = BitVec.ofNat 64 (keyKind r + 0)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    case hacc => exact ⟨hrL, hlacc.1, hli.2.1.2.2.1⟩
    case hstk => exact stk_call_r3 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (cend_r3' h14 h15 hkept hends (by xdrop_r3 hm')))
    case hret =>
      intro s' hres
      obtain ⟨n, v, hn, hst⟩ := hres
      simp only [psIdOpC]
      xrunH hk
      xcut (.numd g r cv n v)
      · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, hli, h12, hpl, h0, hr, hlm, hgc, ha2, hn.num, ⟨fun h => absurd h hk1', fun _ => hst⟩, hn.rdx⟩
      · simp only [FMem, pcells_r3]
        rw [ro_split_r1, ← h14]
        xsep hm
      · simp only [pm]; omega

set_option maxHeartbeats 800000 in  
/-- Region `pair`: `pi_natlist` at the value, the two levels' places into LREC words 2 and 3, LISTBUF's top given back,
to `rdx`. -/
theorem r_pair' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hlist : idListG.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.pair g r cv) := by
  xenter hk
  obtain ⟨⟨hfr, hli, h12, hpl, h0, hz, hr, hlm, hgc, hat, hdi, hbx, hbp⟩, ha3⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hlok : LOKc cap x.p g.wi := hli.1.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hli.2.1.2.2.2.1.2
  have hat' := hat
  obtain ⟨hcvL, hcvnl, hcvws⟩ := hat'
  have hW := hlacc.1
  rw [← h14] at hW
  have hwS : WrOK (s.regs.r14.toBitVec + 1280#64) 96 := hW.sub 1280 96 (by omega)
  have hw760 : WrOK (s.regs.r14.toBitVec + 760#64) 8 := hW.sub 760 8 (by omega)
  have hLAok := hlok.areas.1
  have hlbw : WrOK g.wi.c.LA.b (8 * g.wi.c.LA.W.length) := hlacc.2.1.2.2.1.1
  have hslot : WrOK s.regs.rsp.toBitVec 16 := stk_slot_r3 hsp hstk hdc
  have hslotR : RdOK s.regs.rsp.toBitVec 16 := RdOK.of_wr hslot
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hlr⟩ := len12_r3 hlok.lr
  simp only [FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, mr16_r3]
  rw [lend_split_r3 x.base x.L (j := cv) (by omega), hlr, ← h14]
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_sepExists, sepExists_sepConj]
  refine wpS_ex_r3 (fun d0 => wpS_ex_r3 (fun d1 => ?_))
  xnormt
  xrunH hk
  xcallHe hlist with (⟨⟨x.base + BitVec.ofNat 64 cv, x.L.drop cv, s.regs.rsp.toBitVec, d0, d1,
    s.regs.r14.toBitVec, g.wi.c.LA.b, g.wi.c.LA.W, g.wi.c.LA.n, g.wi.c.fuel⟩, 2, g.wi.ids⟩ : ListGA) (frame := F)
  case hd => omega
  case hmem =>
    simp only [idListG, NatList.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hdi, lineInv_drop_r3 hlineat hcvnl, rfl, rfl, hLAok.1, ?_, (by decide : 1 ≤ 2), (by decide : 2 ≤ 3), ?_, hli.1.1.2,
      LineIn.drop (KeepG.has hli.2.2.2.2.2.2) (by omega)⟩
    · show 8 * g.wi.c.LA.W.length < 2 ^ 64
      have := hLAok.2; omega
    · rfl
  case hacc =>
    exact ⟨⟨rd_drop_r3 hrL (by omega), hslot, hlbw, hw760, RdOK.of_wr (hW.sub 768 8 (by omega)),
      hW.sub 64 8 (by omega)⟩, hli.2.1.2.2.1.2.1, hW, hli.2.1.2.2.1.2.2⟩
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (cend_r3' h14 h15 hkept hends (by xdrop_r3 hm')))
  case hret =>
    intro s' hres
    simp only [idListG]
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun us xs f hres2 => ?_)
    obtain ⟨n, hdx, hnL, hnnl, hpv, hst, hlen, hxs64, hxsl, hf⟩ := hres2
    simp only [NatList.Cells]
    xrunH hk
    · xend
      refine give_r3' h14 h15 rfl hkept ?_
      have h1 := give_mem_r3 hm
      simp only [sepConj_assoc] at h1
      xdrop_r3 h1
    · rename_i heq2
      have hlw : 8 * g.wi.c.LA.W.length < 2 ^ 64 := by have := hLAok.2; omega
      have hxsl' : g.wi.c.LA.n + xs.length ≤ g.wi.c.LA.W.length := hxsl
      have hl2 : xs.length = 2 := by
        have := congrArg BitVec.toNat heq2
        simp only [BitVec.toNat_ofNat] at this
        omega
      obtain ⟨a, b, rfl⟩ : ∃ a b, xs = [a, b] := by
        match xs, hl2 with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      obtain ⟨u, v, rfl⟩ : ∃ u v, us = [u, v] := by
        match us, hlen with
        | [u, v], _ => exact ⟨u, v, rfl⟩
      obtain ⟨hsu, hsv, -⟩ := hst
      have ha64 : a < 2 ^ 64 := hxs64 a (by simp)
      have hb64 : b < 2 ^ 64 := hxs64 b (by simp)
      have htop : g.wi.c.LA.n + 2 ≤ g.wi.c.LA.W.length := by simpa using hxsl'
      have hra : WrOK (g.wi.c.LA.b + BitVec.ofNat 64 (8 * g.wi.c.LA.n)) 16 := hlbw.sub _ 16 (by omega)
      have hrr : RdOK (g.wi.c.LA.b + BitVec.ofNat 64 (8 * g.wi.c.LA.n)) 16 := RdOK.of_wr hra
      rw [put2_r3 _ _ _ a b htop]
      rw [lrec_cells_r3 s.regs.r14.toBitVec]
      generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hwS ⊢
      generalize hla : g.wi.c.LA.b + BitVec.ofNat 64 (8 * g.wi.c.LA.n) = la at hra hrr ⊢
      xrunH hk
      obtain ⟨hpos, hnL', hnnl', hpv'⟩ := arr_step_r3 (L := x.L) (a := cv) (by omega) hcvnl hnL hnnl hpv
      have hcode := (line_pair_pk hr ha3 (natlist2_r3 u v) none).2
      have hWl : (NatList.put g.wi.c.LA.W g.wi.c.LA.n [a, b]).length = g.wi.c.LA.W.length :=
        put_length_r3 _ _ _ htop
      xcut (.rdx
        { g with
          c := cv + n, kvs := g.kvs ++ [(keySpell r, .arr ([u, v].map NatList.numJ))],
          pl := pairPl (keyCode r) a b,
          wi := pairImg_r3 g.wi [l0, l1, BitVec.ofNat 64 a, BitVec.ofNat 64 b, l4, l5, l6, l7, l8, l9, l10, l11] f
            (NatList.put g.wi.c.LA.W g.wi.c.LA.n [a, b]) })
      · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩,
          ⟨pok_pair_r3 hli.1 rfl hWl, pacc_pair_r3 hli.2.1 hWl,
            hli.2.2.1.snoc hpl (fun j => (line_pair_pk hr ha3 (natlist2_r3 u v) j).1) (SamePl.pair hsu hsv), ?_, lt_of_nolf_r3 hlineat hnnl', hnnl',
            LKeepCB.transC hli.2.2.2.2.2.2.1 ⟨⟨rfl, rfl, by show f.toNat ≤ g.wi.c.fuel.toNat; dsimp only at hf; omega⟩, rfl, rfl, rfl, rfl⟩, hli.2.2.2.2.2.2.2⟩, ?_, h12⟩,
          hlm (.arr ([u, v].map NatList.numJ)) (cv + n) (by omega) hnL' hnnl' hpv', ?_⟩
        · have h4 := hli.2.2.2.1
          rw [hlr] at h4
          first
            | exact h4
            | exact fun h _ => h4 h (by rw [hpl]; decide)
            | exact ⟨fun h _ => h4.1 h (by rw [hpl]; decide), h4.2⟩
        · rw [hlr] at h0
          refine plat_pair_r3 hcode h0 ?_ ?_
          · show (BitVec.ofNat 64 a).toNat = a
            rw [BitVec.toNat_ofNat]; omega
          · show (BitVec.ofNat 64 b).toNat = b
            rw [BitVec.toNat_ofNat]; omega
        · exact hdx.trans (addr_add_r3 _ _ _)
      · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, xcap_pair_r3, mr16_r3]
        simp only [Twin.pairImg_r3, pointsToWords64_cons, pointsToWords64_nil, sepConj_sepExists, sepExists_sepConj]
        xnormt
        rw [put2_r3 _ _ _ a b htop, hWl, hla, ← h14, lrec_cells_r3, hlq,
          lend_split_r3 x.base x.L (j := cv) (by omega)]
        rw [show la + 8#64 + 8#64 = la + 16#64 by rw [BitVec.add_assoc]; rfl]
        refine sat_ex_r3 la (sat_ex_r3 (BitVec.ofNat 64 [a, b].length) ?_)
        xsep hm
      · exact pm_lt_r3 (by omega) hnL' (by omega)

/-- Region `qnat`: `"`, `ps_str` (pointer and length at LREC words 2 and 3), to `qdig`; an empty string gives
up. -/
theorem r_qnat' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.qnat g r cv) := by
  xenter hk
  obtain ⟨⟨hfr, hli, h12, hpl, h0, hz, hr, hlm, hgc, hat, hdi, hbx, hbp⟩, ha5⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hlok : LOKc cap x.p g.wi := hli.1.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hli.2.1.2.2.2.1.2
  have hat' := hat
  obtain ⟨hcvL, hcvnl, hcvws⟩ := hat'
  have hL64 : x.L.length < 2 ^ 64 := hlineat.2
  have hc15 : keyCode r = 15 := (act5_l_pk r (List.mem_range.mpr hr) ha5).1
  have hstrL := strL_r3 hstr
  have hwS : WrOK (s.regs.r14.toBitVec + 1280#64) 96 := by
    rw [h14]; exact hlacc.1.sub 1280 96 (by omega)
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hlr⟩ := len12_r3 hlok.lr
  refine wpS_rd_r3 (a := x.base) (L := x.L) cv .W8 (addr := s.regs.rdi.toBitVec)
    (by simp only [FMem]; xent) (by simp only [Width.bytes]; omega) hdi (fun r0 => ?_)
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hrL.sub cv 1 (by omega)
  xrunH hk
  · xend
    exact give_r3' h14 h15 hdf hkept (fmem_give_r3 hm)
  rename_i hq
  have hq' : x.L[cv]? = some 0x22#8 := byte_eq_r3 hcvL hq
  have hnl1 : 0x0A#8 ∉ x.L.take (cv + 1) := nolf_succ_pj hcvnl hq' (by decide)
  simp only [FMem, pcells_r3, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
  rw [lend_split_r3 x.base x.L (j := cv + 1) (by omega), hlr, ← h14]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  xcallHe hstrL with (⟨x.base + BitVec.ofNat 64 (cv + 1), x.L.drop (cv + 1), s.regs.r14.toBitVec + 1296#64,
    l2, l3, s.regs.r14.toBitVec, g.wi.sbase, g.wi.sbuf, cap⟩ : PsStrC16.StrArgs) (frame := Fq)
  case hd => omega
  case hmem =>
    simp only [strLC_r3, lendC, strOwn_r3, strQ_r3, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, rfl, rfl, lineInv_drop_r3 hlineat hnl1, hlok.sbuf, hlok.cap28⟩
    show s.regs.rdi.toBitVec + 1#64 = _
    rw [hdi, addr_add_r3]
  case hacc =>
    have hW := hlacc.1
    rw [← h14] at hW
    refine ⟨rd_drop_r3 hrL (by omega), hlacc.2.2.2.2.2.2, RdOK.of_wr (hW.sub 1616 8 (by omega)),
      hW.sub 1296 16 (by omega), hlacc.2.2.1, RdOK.of_wr (hW.sub 2176 8 (by omega))⟩
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    simp only [sepConj_assoc] at hm'
    repeat (replace hm' := any_absorb_r3 hm')
    simp only [strLC_r3, lendC, PsStrC16.psStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
    have hg : GiveUpAt s a' s' := by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hends
      exact ⟨g1, g2, g3, g4, g5⟩
    exact Runs.done (Or.inl (cend_r3' h14 h15 hkept hg hm'))
  case hret =>
    intro s' hres
    simp only [strLC_r3, lendC, strQ'_r3]
    refine wpS_open2o_r3 (fun ptr buf' hsr => ?_)
    obtain ⟨n, str, hdx, hax, hn0, hnL, hnl2, hps, hpv, hsat⟩ :=
      str_step_r3 (wi := strImg_r3 g.wi [l0, l1, ptr, s'.regs.rax.toBitVec, l4, l5, l6, l7, l8, l9, l10, l11] buf')
        rfl rfl hcvL hq' hcvnl hsr rfl rfl
    have hsb' : buf'.length = cap := strres_len_r3 hsr hlok.sbuf
    have hsz : str.utf8ByteSize ≤ x.L.length + 2 ^ 28 := strat_le_r3 hsat hsb' hlok.cap28
    simp only [strOwn_r3, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    xnormt
    xrunH hk
    · xend
      refine give_r3' h14 h15 rfl hkept ?_
      have h1 := give_mem_r3 hm
      simp only [sepConj_assoc] at h1
      xdrop_r3 h1
    · rename_i hne
      have hax' : s'.regs.rax.toBitVec = BitVec.ofNat 64 str.utf8ByteSize := hax
      have hdx' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (cv + 1) + BitVec.ofNat 64 n := hdx
      have hsz64 : str.utf8ByteSize < 2 ^ 64 := strat_size_r3 hsat hL64 hsb' hlok.cap28
      have hpos : 0 < str.utf8ByteSize := by
        rcases Nat.eq_zero_or_pos str.utf8ByteSize with h | h
        · exfalso; rw [hax', h] at hne; exact absurd hne (by decide)
        · exact h
      rw [show s.regs.r14.toBitVec + 1296#64 = s.regs.r14.toBitVec + 1280#64 + 16#64 by
        rw [BitVec.add_assoc]; rfl]
      generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hwS ⊢
      xrunH hk
      subst hlq
      xcut (.qdig { g with wi := strImg_r3 g.wi [l0, l1, ptr, s'.regs.rax.toBitVec, l4, l5, l6, l7, l8, l9, l10, l11] buf' }
        r cv str (cv + 1 + n) 0)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩,
          ⟨pok_sb_r3 hli.1 rfl hsb', pacc_sb_r3 hli.2.1, hli.2.2.1, ?_, hli.2.2.2.2⟩,
          h12, hpl, hr, ha5, hlm, hgc, hat, ?_, ?_, hsat, ?_, hpv, by omega, hnL, hnl2, hpos, by simp, ?_, ?_, ?_⟩
        · have h4 := hli.2.2.2.1
          rw [hlr] at h4
          exact h4
        · rw [hlr, hc15] at h0; exact h0
        · show (s'.regs.rax.toBitVec).toNat = _
          rw [hax', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
        · intro j hj4 hj12
          have := hz j (by omega) hj12
          rw [hlr] at this
          obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
              j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
          all_goals exact this
        · simp [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.strImg_r3, wd]
        · show s'.regs.rax.toBitVec = BitVec.ofNat 64 (str.utf8ByteSize - 0)
          rw [Nat.sub_zero]; exact hax'
        · show s'.regs.rdx.toBitVec = _
          rw [hdx']; exact addr_add_r3 _ _ _
      · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, xcap_sb_r3]
        simp only [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.strImg_r3, pointsToWords64_cons, pointsToWords64_nil]
        xnormt
        rw [lend_split_r3 x.base x.L (j := cv + 1) (by omega), ← h14]
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
        xsep hm
      · exact pm_lt_r3 (by omega) hnL (by omega)

/-- Region `qdig`: one digit checked; to `qdig` (one digit fewer left) or, after the last, to `rdx`. -/
theorem r_qdig' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat)
    (str : String) (e i : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.qdig g r cv str e i) := by
  xenter hk
  obtain ⟨hfr, hli, h12, hpl, hr, ha5, hlm, hgc, hat, h0, h3, hsa, hz, hpv, hce, hel, hnle, hi, hdig, hcx, hax,
    hdx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hlok : LOKc cap x.p g.wi := hli.1.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hli.2.1.2.2.2.1.2
  obtain ⟨b, hrd, hrdok, hb⟩ := str_byte_r3 (M := FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24
    s.regs.rsp.toBitVec) hsa hi (by simp only [FMem]; xent) (by simp only [FMem, pcells_r3, LCellsC_def, LCells_def]; xent)
    hrL hlacc.2.2.1 hlok.sbuf
  rw [← hcx] at hrd hrdok
  have hsz : str.utf8ByteSize < 2 ^ 64 := strat_size_r3 hsa hlineat.2 hlok.sbuf hlok.cap28
  xrunH hk
  ·
    xend
    exact give_r3' h14 h15 hdf hkept (fmem_give_r3 hm)
  ·
    rename_i hnd hne
    have hne' : str.utf8ByteSize - i ≠ 1 := by
      intro h1; rw [hax, h1] at hne; exact absurd hne (by decide)
    xcut (.qdig g r cv str e (i + 1))
    · refine ⟨hfr, hli, h12, hpl, hr, ha5, hlm, hgc, hat, h0, h3, hsa, hz, hpv, hce, hel, hnle, by omega,
        dig_take_r3 hdig hb (dig_r3 hnd), ?_, ?_, hdx⟩
      · show s.regs.rcx.toBitVec + 1#64 = _
        rw [hcx, BitVec.add_assoc, BitVec.ofNat_add]
      · show s.regs.rax.toBitVec - 1#64 = _
        rw [hax, show str.utf8ByteSize - i = (str.utf8ByteSize - (i + 1)) + 1 by omega, ofNat_pred_r3]
    · exact hm
    · simp only [pm]; omega
  ·
    rename_i hnd hone
    have hi1 : str.utf8ByteSize - i = 1 := by
      rw [hax] at hone
      have := congrArg BitVec.toNat hone
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hall : ∀ u ∈ str.toUTF8.toList, 48 ≤ u ∧ u ≤ 57 := by
      have := dig_take_r3 hdig hb (dig_r3 hnd)
      rwa [show i + 1 = str.toUTF8.toList.length by rw [utf8_len_r3]; omega, List.take_length] at this
    obtain ⟨n, hn⟩ := digits_natval_pj (by omega) hall
    xcut (.rdx { g with c := e, kvs := g.kvs ++ [(keySpell r, .str str)], pl := .expr (.natVal n) })
    · refine ⟨⟨hfr, ⟨hli.1, hli.2.1, ?_, ?_, lt_of_nolf_r3 hlineat hnle, hnle, hli.2.2.2.2.2.2⟩, ⟨h0, str, hn, h3, hsa⟩, h12⟩,
        hlm (.str str) e (Nat.le_of_lt hce) hel hnle hpv, hdx⟩
      · exact hli.2.2.1.snoc hpl (fun j => (line_natval_pk hr ha5 hn j).1) rfl
      · first
          | exact hli.2.2.2.1
          | exact fun h _ => hli.2.2.2.1 h (by rw [hpl]; decide)
          | exact ⟨fun h _ => hli.2.2.2.1.1 h (by rw [hpl]; decide), hli.2.2.2.1.2⟩
    · exact hm
    · simp only [pm]; omega

end ConLecheX86.F2.Prove.F1.Gap.PgL
