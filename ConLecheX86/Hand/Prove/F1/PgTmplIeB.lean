import ConLecheX86.Hand.Prove.F1.PgTmplIeDefsB
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_app win_sub)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-! ## The parts -/

/-! ## Helpers of the parts -/

omit [XHost] in
theorem lr_wiZ_tie (wi : LImg) : (wiZ wi).lr = lr0 := rfl

set_option hygiene false in
/-- The memory `FMem` of a part (or of a cut it leaves for) with LREC's 12 words as cells at `rbp` (`s` the part's
start state, `h14`, `hbp` its `r14` and `rbp` facts). -/
macro "tmem_tie" : tactic => `(tactic| (
  simp only [FMem, pcells_r3, LCellsC_def, LCells_def, wiT_tie, xcap_lr_r3, lrT_tie, lr_wiZ_tie, lr0];
  rw [← h14];
  simp only [pointsToWords64_cons, pointsToWords64_nil];
  xnormt;
  rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]))

theorem fregs_mv_tie {dc : Nat} {x : RArgs V cap pre} {t s s' : MachineData} (h : FRegs V cap pre dc x t s)
    (hsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) : FRegs V cap pre dc x t s' := by
  obtain ⟨hsp0, hal, h140, h150, -, hkept, hLA, hrL, hstk, hdc⟩ := h
  exact ⟨by rw [hsp]; exact hsp0, by rw [hsp]; exact hal, h14.trans h140, h15.trans h150, hdf, hkept, hLA, hrL,
    hstk, hdc⟩

/-- **Part 6.** -/
theorem p6_tie : P6_tie (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hnat hbool x R ra t T hlend hend wi w16 w24 s hc I B N Ty Vv c1 a D w1 w2 w3 w5 w6
    hw1 hw2 hw3 hw5 hw6 hlm hok hc1 hnl hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 2 := by rw [hdx]; exact hrL.sub a 2 (by omega)
  unfold G_tie rest6_tie
  tmem_tie
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) a .W16 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  xrun hk stops ["pg_line__end"]
  · xcut (.rz (wiT_tie wi (lrT_tie 0#64 w1 w2 w3 s.regs.rax.toBitVec w5 w6)) w16 w24)
    · exact rz_pre_tie hc _ rfl rfl rfl rfl rfl rfl hdf
    · tmem_tie
      xsep hm
  · rename_i hcmp _
    have hwz : Win (bytesU x.L) a [0x7D, 0x7D] :=
      win_cmp (w := .W16) (o := a) (n := 2) (by omega) rfl rfl hcmp (by decide)
    obtain ⟨hla, hnl1, hlt1, hsk1⟩ := lconta_close2_tie hlm hok hwz hnl hc1
    refine exit_end (fun m hm => ?_)
    refine hlend ⟨a + 1, [("ie", .num (I : Int)), ("letE", .obj [("body", .num (B : Int)), ("name", .num (N : Int)),
        ("nondep", .bool D), ("type", .num (Ty : Int)), ("value", .num (Vv : Int))])], some (.ie, I),
        .expr (.letE N Ty Vv B D), wiT_tie wi (lrT_tie 13#64 w1 w2 w3 s.regs.rax.toBitVec w5 w6), w16, w24⟩ (a + 1) _
      ⟨⟨fregs_mv_tie hfr rfl rfl rfl hdf, ⟨(zimg_tie hzi rfl).1, (zimg_tie hzi rfl).2.1, dlm_tie I B N Ty Vv D,
        ⟨fun _ _ => hw1, fun h => absurd h (by simp)⟩, hlt1, hnl1, hzi.2.2⟩,
        ⟨rfl, hw2, hw3, hax, hw5, hw6⟩, ?_⟩, hla, hsk1, Nat.le_refl _, hlt1, hnl1, ?_⟩ ?_
    · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec ||| 3#32) = _
      rw [h12, hfirst]
      show BitVec.setWidth 64 (BitVec.setWidth 32 0#64 ||| 3#32) = BitVec.ofNat 64 (3 + 256 * 0)
      decide
    · show s.regs.rdx.toBitVec + 1#64 = _
      rw [hdx, addr_add_r3]
    · tmem_tie
      xsep hm

/-- A WP goal on a memory that implies another, pointwise. -/
theorem wpS_ent2_tie {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B : SepProp} (hAB : ∀ m, Satisfies A m → Satisfies B m)
    (h : wpS p Q E s (Satisfies B)) : wpS p Q E s (Satisfies A) :=
  fun m hm => h m (hAB m hm)

/-- `omem_comma_tie` with the value's offset named. -/
theorem omem_comma_at_tie {L : List (BitVec 8)} {c1 : Nat} {okvs : List (String × Json)} {c : Nat}
    {kb : List UInt8} {k : String} {cv : Nat} (hcv : c + 1 + kb.length + 3 = cv)
    (hk : OContA L c1 okvs c) (w : Win (bytesU L) c (0x2C :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c)
    (hv : skipWs (line (L.drop cv)) = line (L.drop cv)) (hlt : cv < L.length) :
    OMem L c1 okvs k cv ∧ 0x0A#8 ∉ L.take cv := by
  subst hcv
  exact omem_comma_tie hk w h10 hks hno hv hlt

set_option maxHeartbeats 4000000 in
/-- **Part 5.** -/
theorem p5_tie : P5_tie (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hnat hbool x R ra t T hlend hend wi w16 w24 s hc I B N Ty c1 a D w1 w2 w5 w6
    hw1 hw2 hw5 hw6 hlm hok hc1 hnl hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub a 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 1 := by rw [hdx, addr_add_r3]; exact hrL.sub (a + 8) 1 (by omega)
  have hrd9 : RdOK (s.regs.rdx.toBitVec + 9#64) 1 := by rw [hdx, addr_add_r3]; exact hrL.sub (a + 9) 1 (by omega)
  unfold G_tie rest5_tie
  tmem_tie
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) a .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 8) .W8 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 9) .W8 (addr := s.regs.rdx.toBitVec + 9#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r2 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rz (wiT_tie wi (lrT_tie 0#64 w1 w2 s.regs.rax.toBitVec 0#64 w5 w6)) w16 w24)
    · exact rz_pre_tie hc _ rfl rfl rfl rfl rfl rfl hdf
    · tmem_tie
      xsep hm)
  rename_i hc0 hc8 hc9
  have hw0 : Win (bytesU x.L) a [0x2C, 0x22, 0x76, 0x61, 0x6C, 0x75, 0x65, 0x22] :=
    win_cmp (w := .W64) (o := a) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hw8 : Win (bytesU x.L) (a + 8) [0x3A] :=
    win_cmp (w := .W8) (o := a + 8) (n := 1) (by omega) rfl rfl hc8 (by decide)
  have hw : Win (bytesU x.L) a ([0x2C, 0x22, 0x76, 0x61, 0x6C, 0x75, 0x65, 0x22] ++ [0x3A]) := win_app hw0 hw8
  have hws := byte_ws_tie (o := a + 9) (n := 48) (by omega) (by decide) (by decide) hc9
  obtain ⟨hom, hnl9⟩ := omem_comma_at_tie (kb := [0x76, 0x61, 0x6C, 0x75, 0x65]) (cv := a + 9) (by simp) hok hw
    (by decide) psr_value_tie hnl hws (by omega)
  rw [lend_split_r3 x.base x.L (j := a + 9) (by omega)]
  xnormt
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 (a + 9), x.L.drop (a + 9)⟩ : LineArgs) (frame := Fc5)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hLA hnl9⟩
    show s.regs.rdx.toBitVec + 9#64 = _
    rw [hdx, addr_add_r3]
  case hacc => exact rd_drop_r3 hrL (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
      (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    obtain ⟨hnr, -, -, -, -, -, -⟩ := hres
    simp only [PsNat.psNatC]
    have hnr' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 (a + 9), x.L.drop (a + 9)⟩ s1.regs.rax.toBitVec
      s1.regs.rdx.toBitVec := hnr
    obtain ⟨n6, Vv, hdx6, hax6, hV19, hn6, hn6L, hn6nl, hpv6⟩ := nat_step_pj (by omega) hnl9 hnr'
    have hok6 := hom (.num (Vv : Int)) (a + 9 + n6) (by omega) hn6L hn6nl hpv6
    xnormt
    refine wpS_ent2_tie (fun m hm => ?_) (p6_tie hk room dc hnat hbool x R ra t hlend hend wi w16 w24
      (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) hw1 hw2 hax hw5 hw6 hlm hok6
      (by omega) hn6nl
      (by show s1.regs.rax.toBitVec.toNat = Vv; rw [hax6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by show s1.regs.rdx.toBitVec = _; rw [hdx6, addr_add_r3]))
    tmem_tie
    rw [lend_split_r3 x.base x.L (j := a + 9) (by omega)]
    xsep hm

/-- `lmem_comma_tie` with the value's offset named. -/
theorem lmem_comma_at_tie {L : List (BitVec 8)} {kvs : List (String × Json)} {c : Nat} {kb : List UInt8}
    {k : String} {cv : Nat} (hcv : c + 1 + kb.length + 3 = cv)
    (hk : LContA L kvs c) (w : Win (bytesU L) c (0x2C :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c)
    (hv : skipWs (line (L.drop cv)) = line (L.drop cv)) (hlt : cv < L.length) :
    LMem L kvs k cv ∧ 0x0A#8 ∉ L.take cv := by
  subst hcv
  exact lmem_comma_tie hk w h10 hks hno hv hlt

/-- `omem_open_tie` with the value's offset named. -/
theorem omem_open_at_tie {L : List (BitVec 8)} {c1 : Nat} {kb : List UInt8} {k : String} {cv : Nat}
    (hcv : c1 + 1 + kb.length + 3 = cv)
    (w : Win (bytesU L) c1 (0x7B :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c1)
    (hv : skipWs (line (L.drop cv)) = line (L.drop cv)) (hlt : cv < L.length) :
    OMem L c1 [] k cv ∧ 0x0A#8 ∉ L.take cv := by
  subst hcv
  exact omem_open_tie w h10 hks hno hv hlt

set_option maxHeartbeats 4000000 in
/-- **Part 4.** -/
theorem p4_tie : P4_tie (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hnat hbool x R ra t T hlend hend wi w16 w24 s hc I B N c1 a D w1 w2 w5
    hw1 hw2 hw5 hlm hok hc1 hnl hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub a 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (a + 8) 1 (by omega)
  unfold G_tie rest4_tie
  tmem_tie
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) a .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 8) .W8 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rz (wiT_tie wi (lrT_tie 0#64 w1 w2 0#64 0#64 w5 s.regs.rax.toBitVec)) w16 w24)
    · exact rz_pre_tie hc _ rfl rfl rfl rfl rfl rfl hdf
    · tmem_tie
      xsep hm)
  rename_i hc0 hc8
  have hw0 : Win (bytesU x.L) a [0x2C, 0x22, 0x74, 0x79, 0x70, 0x65, 0x22, 0x3A] :=
    win_cmp (w := .W64) (o := a) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hws := byte_ws_tie (o := a + 8) (n := 48) (by omega) (by decide) (by decide) hc8
  obtain ⟨hom, hnl8⟩ := omem_comma_at_tie (kb := [0x74, 0x79, 0x70, 0x65]) (cv := a + 8) (by simp) hok hw0
    (by decide) psr_type_tie hnl hws (by omega)
  rw [lend_split_r3 x.base x.L (j := a + 8) (by omega)]
  xnormt
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 (a + 8), x.L.drop (a + 8)⟩ : LineArgs) (frame := Fc4)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hLA hnl8⟩
    show s.regs.rdx.toBitVec + 8#64 = _
    rw [hdx, addr_add_r3]
  case hacc => exact rd_drop_r3 hrL (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
      (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    obtain ⟨hnr, -, -, -, -, -, -⟩ := hres
    simp only [PsNat.psNatC]
    have hnr' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 (a + 8), x.L.drop (a + 8)⟩ s1.regs.rax.toBitVec
      s1.regs.rdx.toBitVec := hnr
    obtain ⟨n', v', hdx', hax', hv19, hn', hn'L, hn'nl, hpv'⟩ := nat_step_pj (by omega) hnl8 hnr'
    have hok' := hom (.num (v' : Int)) (a + 8 + n') (by omega) hn'L hn'nl hpv'
    xnormt
    refine wpS_ent2_tie (fun m hm => ?_) (p5_tie hk room dc hnat hbool x R ra t hlend hend wi w16 w24
      (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) hw1 hw2 hw5 hax hlm hok' (by omega) hn'nl
      (by show s1.regs.rax.toBitVec.toNat = v'; rw [hax', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by show s1.regs.rdx.toBitVec = _; rw [hdx', addr_add_r3]))
    tmem_tie
    rw [lend_split_r3 x.base x.L (j := a + 8) (by omega)]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **Part 3.** -/
theorem p3_tie : P3_tie (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hnat hbool x R ra t T hlend hend wi w16 w24 s hc I B N c1 a w1 w5
    hw1 hw5 hlm hok hc1 hnl hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub a 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 2 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (a + 8) 2 (by omega)
  have hrd10 : RdOK (s.regs.rdx.toBitVec + 10#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (a + 10) 1 (by omega)
  unfold G_tie rest3_tie
  tmem_tie
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) a .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 8) .W16 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 10) .W8 (addr := s.regs.rdx.toBitVec + 10#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r2 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rz (wiT_tie wi (lrT_tie 0#64 w1 s.regs.rax.toBitVec 0#64 0#64 w5 0#64)) w16 w24)
    · exact rz_pre_tie hc _ rfl rfl rfl rfl rfl rfl hdf
    · tmem_tie
      xsep hm)
  rename_i hc0 hc8 hc10
  have hw0 : Win (bytesU x.L) a [0x2C, 0x22, 0x6E, 0x6F, 0x6E, 0x64, 0x65, 0x70] :=
    win_cmp (w := .W64) (o := a) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hw8 : Win (bytesU x.L) (a + 8) [0x22, 0x3A] :=
    win_cmp (w := .W16) (o := a + 8) (n := 2) (by omega) rfl rfl hc8 (by decide)
  have hw : Win (bytesU x.L) a ([0x2C, 0x22, 0x6E, 0x6F, 0x6E, 0x64, 0x65, 0x70] ++ [0x22, 0x3A]) := win_app hw0 hw8
  have hws := byte_ws_tie (o := a + 10) (n := 33) (by omega) (by decide) (by decide) hc10
  obtain ⟨hom, hnl10⟩ := omem_comma_at_tie (kb := [0x6E, 0x6F, 0x6E, 0x64, 0x65, 0x70]) (cv := a + 10) (by simp)
    hok hw (by decide) psr_nondep_tie hnl hws (by omega)
  rw [lend_split_r3 x.base x.L (j := a + 10) (by omega)]
  xnormt
  xcallHe hbool with (⟨x.base + BitVec.ofNat 64 (a + 10), x.L.drop (a + 10)⟩ : LineArgs) (frame := Fc3)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.Prove.F1.piBoolC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hLA hnl10⟩
    show s.regs.rdx.toBitVec + 10#64 = _
    rw [hdx, addr_add_r3]
  case hacc => exact rd_drop_r3 hrL (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
      (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    have hbr : ConLecheX86.Prove.F1.BoolRes ⟨x.base + BitVec.ofNat 64 (a + 10), x.L.drop (a + 10)⟩
      s1.regs.rax.toBitVec s1.regs.rdx.toBitVec := hres
    simp only [ConLecheX86.Prove.F1.piBoolC]
    obtain ⟨n', b', hdx', hax', hn', hn'L, hn'nl, hpv'⟩ := bool_step_pj (L := x.L) (a := a + 10) (by omega) hnl10 hbr
    have hok' := hom (.bool b') (a + 10 + n') (by omega) hn'L hn'nl hpv'
    xnormt
    refine wpS_ent2_tie (fun m hm => ?_) (p4_tie hk room dc hnat hbool x R ra t hlend hend wi w16 w24
      (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) hw1 hax hw5 hlm hok' (by omega) hn'nl
      (by show s1.regs.rax.toBitVec.toNat = b'.toNat; rw [hax', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases b' <;> decide)])
      (by show s1.regs.rdx.toBitVec = _; rw [hdx', addr_add_r3]))
    tmem_tie
    rw [lend_split_r3 x.base x.L (j := a + 10) (by omega)]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **Part 2.** -/
theorem p2_tie : P2_tie (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hnat hbool x R ra t T hlend hend wi w16 w24 s hc I B c1 a w1
    hw1 hlm hok hc1 hnl hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub a 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (a + 8) 1 (by omega)
  unfold G_tie rest2_tie
  tmem_tie
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) a .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 8) .W8 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rz (wiT_tie wi (lrT_tie 0#64 w1 0#64 0#64 0#64 s.regs.rax.toBitVec 0#64)) w16 w24)
    · exact rz_pre_tie hc _ rfl rfl rfl rfl rfl rfl hdf
    · tmem_tie
      xsep hm)
  rename_i hc0 hc8
  have hw0 : Win (bytesU x.L) a [0x2C, 0x22, 0x6E, 0x61, 0x6D, 0x65, 0x22, 0x3A] :=
    win_cmp (w := .W64) (o := a) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hws := byte_ws_tie (o := a + 8) (n := 48) (by omega) (by decide) (by decide) hc8
  obtain ⟨hom, hnl8⟩ := omem_comma_at_tie (kb := [0x6E, 0x61, 0x6D, 0x65]) (cv := a + 8) (by simp) hok hw0
    (by decide) psr_name_tie hnl hws (by omega)
  rw [lend_split_r3 x.base x.L (j := a + 8) (by omega)]
  xnormt
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 (a + 8), x.L.drop (a + 8)⟩ : LineArgs) (frame := Fc2)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hLA hnl8⟩
    show s.regs.rdx.toBitVec + 8#64 = _
    rw [hdx, addr_add_r3]
  case hacc => exact rd_drop_r3 hrL (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
      (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    obtain ⟨hnr, -, -, -, -, -, -⟩ := hres
    simp only [PsNat.psNatC]
    have hnr' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 (a + 8), x.L.drop (a + 8)⟩ s1.regs.rax.toBitVec
      s1.regs.rdx.toBitVec := hnr
    obtain ⟨n', v', hdx', hax', hv19, hn', hn'L, hn'nl, hpv'⟩ := nat_step_pj (by omega) hnl8 hnr'
    have hok' := hom (.num (v' : Int)) (a + 8 + n') (by omega) hn'L hn'nl hpv'
    xnormt
    refine wpS_ent2_tie (fun m hm => ?_) (p3_tie hk room dc hnat hbool x R ra t hlend hend wi w16 w24
      (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) hw1 hax hlm hok' (by omega) hn'nl
      (by show s1.regs.rax.toBitVec.toNat = v'; rw [hax', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by show s1.regs.rdx.toBitVec = _; rw [hdx', addr_add_r3]))
    tmem_tie
    rw [lend_split_r3 x.base x.L (j := a + 8) (by omega)]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **Part 1.** -/
theorem p1_tie : P1_tie (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hnat hbool x R ra t T hlend hend wi w16 w24 s hc I a hlc hnl hax hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub a 8 (by omega)
  have hrd8 : RdOK (s.regs.rdx.toBitVec + 8#64) 8 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (a + 8) 8 (by omega)
  have hrd16 : RdOK (s.regs.rdx.toBitVec + 16#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (a + 16) 1 (by omega)
  unfold G_tie rest1_tie
  tmem_tie
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) a .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 8) .W64 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (a + 16) .W8 (addr := s.regs.rdx.toBitVec + 16#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r2 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rz (wiT_tie wi (lrT_tie 0#64 s.regs.rax.toBitVec 0#64 0#64 0#64 0#64 0#64)) w16 w24)
    · exact rz_pre_tie hc _ rfl rfl rfl rfl rfl rfl hdf
    · tmem_tie
      xsep hm)
  rename_i hc0 hc8 hc16
  have hw0 : Win (bytesU x.L) a [0x2C, 0x22, 0x6C, 0x65, 0x74, 0x45, 0x22, 0x3A] :=
    win_cmp (w := .W64) (o := a) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hw8 : Win (bytesU x.L) (a + 8) [0x7B, 0x22, 0x62, 0x6F, 0x64, 0x79, 0x22, 0x3A] :=
    win_cmp (w := .W64) (o := a + 8) (n := 8) (by omega) rfl rfl hc8 (by decide)
  have hws := byte_ws_tie (o := a + 16) (n := 48) (by omega) (by decide) (by decide) hc16
  have hv8 : skipWs (line (x.L.drop (a + 8))) = line (x.L.drop (a + 8)) :=
    skip_cons_tie (b := 0x7B) (by rw [line_win_tie hw8 (by decide)]; rfl) (by decide)
  obtain ⟨hlm, hnl8⟩ := lmem_comma_at_tie (kb := [0x6C, 0x65, 0x74, 0x45]) (cv := a + 8) (by simp) hlc hw0
    (by decide) psr_letE_tie hnl hv8 (by omega)
  obtain ⟨hom, hnl16⟩ := omem_open_at_tie (kb := [0x62, 0x6F, 0x64, 0x79]) (cv := a + 16) (by simp) hw8
    (by decide) psr_body_tie hnl8 hws (by omega)
  rw [lend_split_r3 x.base x.L (j := a + 16) (by omega)]
  xnormt
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 (a + 16), x.L.drop (a + 16)⟩ : LineArgs) (frame := Fc1)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hLA hnl16⟩
    show s.regs.rdx.toBitVec + 16#64 = _
    rw [hdx, addr_add_r3]
  case hacc => exact rd_drop_r3 hrL (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
      (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    obtain ⟨hnr, -, -, -, -, -, -⟩ := hres
    simp only [PsNat.psNatC]
    have hnr' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 (a + 16), x.L.drop (a + 16)⟩ s1.regs.rax.toBitVec
      s1.regs.rdx.toBitVec := hnr
    obtain ⟨n', v', hdx', hax', hv19, hn', hn'L, hn'nl, hpv'⟩ := nat_step_pj (by omega) hnl16 hnr'
    have hok' := hom (.num (v' : Int)) (a + 16 + n') (by omega) hn'L hn'nl hpv'
    xnormt
    refine wpS_ent2_tie (fun m hm => ?_) (p2_tie hk room dc hnat hbool x R ra t hlend hend wi w16 w24
      (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)) hax hlm hok' (by omega) hn'nl
      (by show s1.regs.rax.toBitVec.toNat = v'; rw [hax', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by show s1.regs.rdx.toBitVec = _; rw [hdx', addr_add_r3]))
    tmem_tie
    rw [lend_split_r3 x.base x.L (j := a + 16) (by omega)]
    xsep hm

/-! ## The region -/

set_option maxHeartbeats 4000000 in
theorem r_tie_of (p1_tie : P1_tie (V := V) (cap := cap) (pre := pre))
    {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tie wi w16 w24) := by
  xenter hk
  obtain ⟨⟨hfr, hzi, hfirst, hbx, h12, h13, hbp⟩, hw0⟩ := hpre
  have hc0 : HC_tie dc x t wi s := ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hL65 : 0 + 65 ≤ x.L.length := lf65_tie hLA (by simp)
  have hrd4 : RdOK (s.regs.rbx.toBitVec + 4#64) 2 := by rw [hbx]; exact hrL.sub 4 2 (by omega)
  have hrd6 : RdOK (s.regs.rbx.toBitVec + 6#64) 1 := by rw [hbx]; exact hrL.sub 6 1 (by omega)
  simp only [FMem]
  refine wpS_rd_r3 (a := x.base) (L := x.L) 4 .W16 (addr := s.regs.rbx.toBitVec + 4#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hbx]) (fun r4 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) 6 .W8 (addr := s.regs.rbx.toBitVec + 6#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hbx]) (fun r6 => ?_)
  xrun hk
  · xcut (.gen wi w16 w24)
    · exact ⟨hfr, hzi, hbx, by rw [h12, hfirst]⟩
    · simp only [FMem]; exact hm
  · xcut (.gen wi w16 w24)
    · exact ⟨hfr, hzi, hbx, by rw [h12, hfirst]⟩
    · simp only [FMem]; exact hm
  rename_i hc4 hc6
  have hw4 : Win (bytesU x.L) 4 [34, 58] :=
    win_cmp (w := .W16) (o := 4) (n := 2) (by omega) rfl rfl hc4 (by decide)
  have hw : Win (bytesU x.L) 0 ([123, 34, 105, 101] ++ [34, 58]) := win_app hw0 hw4
  have hws6 := byte_ws_tie (o := 6) (n := 48) (by omega) (by decide) (by decide) hc6
  obtain ⟨hlm, hnl6⟩ := lmem_open_tie (kb := [0x69, 0x65]) hw (by decide) psr_ie_tie hws6 (by simp; omega)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hlm hnl6
  rw [lend_split_r3 x.base x.L (j := 6) (by omega)]
  xnormt
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 6, x.L.drop 6⟩ : LineArgs) (frame := Fc1)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hLA hnl6⟩
    show s.regs.rbx.toBitVec + 6#64 = _
    rw [hbx]
  case hacc => exact rd_drop_r3 hrL (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
      (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    obtain ⟨hnr, hrsi, hrdi, -, -, -, -⟩ := hres
    simp only [PsNat.psNatC]
    have hnr' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 6, x.L.drop 6⟩ s1.regs.rax.toBitVec
      s1.regs.rdx.toBitVec := hnr
    obtain ⟨n1, I, hdx1, hax1, hI19, hn1, hn1L, hn1nl, hpv1⟩ := nat_step_pj (by omega) hnl6 hnr'
    have hlc := hlm (.num (I : Int)) (6 + n1) (by omega) hn1L hn1nl hpv1
    xnormt
    refine wpS_ent_tie ?_ (p1_tie hk room dc hnat hbool x R ra t hlend hend wi w16 w24
      (hc_mv_tie hc0 rfl rfl rfl rfl rfl rfl rfl) hlc hn1nl
      (by show s1.regs.rax.toBitVec.toNat = I; rw [hax1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by show s1.regs.rdx.toBitVec = _; rw [hdx1, addr_add_r3]))
    simp only [FMem]
    rw [lend_split_r3 x.base x.L (j := 6) (by omega)]
    xent

theorem r_tie {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tie wi w16 w24) :=
  r_tie_of p1_tie hk room dc hnat hbool x R ra t hlend hend wi w16 w24

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
