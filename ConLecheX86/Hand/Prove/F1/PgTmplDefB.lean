import ConLecheX86.Hand.Prove.F1.PgTmplDefDefsB
import ConLecheX86.Hand.Prove.F1.PgTmplDefP2rB
import ConLecheX86.Hand.Prove.F1.PgTmplDefP3B
import ConLecheX86.Hand.Prove.F1.PgTmplDefP6B
import ConLecheX86.Hand.Prove.F1.PgTmplThmB
import ConLeche.Verify.Scan.Proof.JsonParseCorrect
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

omit [XHost] in
/-- An address `b + x + y + z` with `x + y + z = w`, folded. -/
theorem addr3_td (b : BitVec 64) {x y z w : Nat} (h : x + y + z = w) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y + BitVec.ofNat 64 z = b + BitVec.ofNat 64 w := by
  rw [addr_add_r3, addr_add_r3, ← Nat.add_assoc, h]

/-- The bytes `,"hints":` after `all`'s list, from the two compares of the block `hTDef`. -/
theorem win_hints_td {L : List (BitVec 8)} {na : Nat} (hl : 14 + na + 9 ≤ L.length)
    (h0 : wordOfBytes Width.W64 (List.take 8 (List.drop na (List.drop 14 L))) = 2482455837174932012#64)
    (h8 : wordOfBytes Width.W8 (List.take 1 (List.drop (na + 8) (List.drop 14 L))) = 58#8) :
    Win (bytesU L) (14 + na) [44, 34, 104, 105, 110, 116, 115, 34, 58] := by
  have w0 : Win (bytesU (L.drop 14)) na [44, 34, 104, 105, 110, 116, 115, 34] :=
    win_cmp (w := .W64) (o := na) (n := 8) (by simp only [List.length_drop]; omega) rfl rfl h0 (by decide)
  have w8 : Win (bytesU (L.drop 14)) (na + 8) [58] :=
    win_cmp (w := .W8) (o := na + 8) (n := 1) (by simp only [List.length_drop]; omega) rfl rfl h8 (by decide)
  exact win_drop_th (win_app_at_th w0 w8 (by simp only [List.length_cons, List.length_nil] <;> omega))

/-- The bytes of a hints string (`"opaque"`, `"abbrev"`) at `14 + na + 9`, from the compare of the block `hTDef`. -/
theorem win_hstr_td {L : List (BitVec 8)} {na : Nat} {v : BitVec 64} {c : List UInt8} (hl : 14 + na + 17 ≤ L.length)
    (hc : c.length = 8) (hv : wordOfBytes Width.W64 (c.map UInt8.toBitVec) = v)
    (h9 : wordOfBytes Width.W64 (List.take 8 (List.drop (na + 9) (List.drop 14 L))) = v) :
    Win (bytesU L) (14 + na + 9) c := by
  have w9 : Win (bytesU (L.drop 14)) (na + 9) c :=
    win_cmp (w := .W64) (o := na + 9) (n := 8) (by simp only [List.length_drop]; omega) rfl hc h9 hv
  have := win_drop_th w9
  rwa [← Nat.add_assoc] at this

/-- The bytes `{"regular":` at `14 + na + 9`, from the two compares of the block `hTDefHr`. -/
theorem win_hreg_td {L : List (BitVec 8)} {na : Nat} (hl : 14 + na + 20 ≤ L.length)
    (h9 : wordOfBytes Width.W64 (List.take 8 (List.drop (na + 9) (List.drop 14 L))) = 7020115006107820667#64)
    (h16 : wordOfBytes Width.W32 (List.take 4 (List.drop (na + 16) (List.drop 14 L))) = 975336033#32) :
    Win (bytesU L) (14 + na + 9) [123, 34, 114, 101, 103, 117, 108, 97, 114, 34, 58] := by
  have w9 : Win (bytesU (L.drop 14)) (na + 9) [123, 34, 114, 101, 103, 117, 108, 97] :=
    win_cmp (w := .W64) (o := na + 9) (n := 8) (by simp only [List.length_drop]; omega) rfl rfl h9 (by decide)
  have w16 : Win (bytesU (L.drop 14)) (na + 16) [97, 114, 34, 58] :=
    win_cmp (w := .W32) (o := na + 16) (n := 4) (by simp only [List.length_drop]; omega) rfl rfl h16 (by decide)
  have w17 : Win (bytesU (L.drop 14)) (na + 16 + 1) [114, 34, 58] := win_sub w16 1 _ rfl (by decide)
  have := win_drop_th (win_app_at_th w9 w17 (by simp only [List.length_cons, List.length_nil] <;> omega))
  rwa [← Nat.add_assoc] at this

omit [XHost] in
/-- No LF up to the end of a window after a run without LF, the end in any form. -/
theorem nolf_win_at_td {L : List (BitVec 8)} {o e : Nat} {c : List UInt8} (h : 0x0A#8 ∉ L.take o)
    (hw : Win (bytesU L) o c) (hc : (10 : UInt8) ∉ c) (he : e = o + c.length) : 0x0A#8 ∉ L.take e := by
  subst he; exact nolf_win_th h hw hc

set_option maxHeartbeats 4000000 in
/-- The region `tdef` from part 2r (`P2r_def`) and the block `pg_line__t_def_lp` (`Plp_def`): the head, `all`'s
`pi_natlist`, LISTBUF's top put back, the key `hints` and its value: `"opaque"` / `"abbrev"` to
`pg_line__t_def_lp`, `{"regular":` and `R`'s `ps_nat`, then part 2r. -/
theorem r_tdef_of (p2r : P2r_def (V := V) (cap := cap) (pre := pre)) (lp : Plp_def (V := V) (cap := cap) (pre := pre))
    (jop : HJop_td) (jab : HJab_td) {k : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (hlist : NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tdef wi w16 w24) := by
  xenter hk
  obtain ⟨⟨hfr, hzi, hfirst, hbx, h12, h13, hbp⟩, hw0⟩ := hpre
  have hc : HC_tie dc x t wi s := ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hlok : LOKc cap x.p (wiZ wi) := hzi.1.2.2.2
  have hL65 : 0 + 65 ≤ x.L.length := lf65_tie hLA (by simp)
  have hrd8 : RdOK (s.regs.rbx.toBitVec + 8#64) 4 := by rw [hbx]; exact hrL.sub 8 4 (by omega)
  have hrd12 : RdOK (s.regs.rbx.toBitVec + 12#64) 2 := by rw [hbx]; exact hrL.sub 12 2 (by omega)
  have hrd14 : RdOK (s.regs.rbx.toBitVec + 14#64) 1 := by rw [hbx]; exact hrL.sub 14 1 (by omega)
  have hW := hlacc.1
  rw [← h14] at hW
  have hr64 : RdOK (s.regs.r14.toBitVec + 64#64) 8 := RdOK.of_wr (hW.sub 64 8 (by omega))
  have hw64 : WrOK (s.regs.r14.toBitVec + 64#64) 8 := hW.sub 64 8 (by omega)
  have hw760 : WrOK (s.regs.r14.toBitVec + 760#64) 8 := hW.sub 760 8 (by omega)
  have hw1336 : WrOK (s.regs.rbp.toBitVec + 56#64) 8 := by
    rw [hbp, BitVec.add_assoc]; exact hW.sub 1336 8 (by omega)
  have hw32 : WrOK (s.regs.rsp.toBitVec + 32#64) 8 := by
    have h := hstk.2.sub (dc + 40) 8 (by omega)
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 80) + BitVec.ofNat 64 (dc + 40) =
        s.regs.rsp.toBitVec + 32#64 := by
      rw [hsp, BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
    rwa [e] at h
  have hslot : WrOK s.regs.rsp.toBitVec 16 := stk_slot_r3 hsp hstk hdc
  have hLAok := hlok.areas.1
  have hlbw : WrOK (wiZ wi).c.LA.b (8 * (wiZ wi).c.LA.W.length) := hlacc.2.1.2.2.1.1
  simp only [FMem]
  refine wpS_rd_r3 (a := x.base) (L := x.L) 8 .W32 (addr := s.regs.rbx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hbx]) (fun r8 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) 12 .W16 (addr := s.regs.rbx.toBitVec + 12#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hbx]) (fun r12' => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) 14 .W8 (addr := s.regs.rbx.toBitVec + 14#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hbx]) (fun r14' => ?_)
  xrun hk
  all_goals try (
    xcut (.gen wi w16 w24)
    · exact ⟨hfr, hzi, hbx, by rw [h12, hfirst]⟩
    · simp only [FMem]; exact hm)
  rename_i hc8 hc12 hc14
  simp only [pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, mr16_r3, lr_wiZ_th, lr0]
  rw [memRegion_eight (s.regs.rsp.toBitVec + 32#64), ← h14]
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_sepExists, sepExists_sepConj]
  refine wpS_ex_r3 (fun d0 => wpS_ex_r3 (fun d1 => wpS_ex_r3 (fun v32 => ?_)))
  xnormt
  rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
  have hw14 : Win (bytesU x.L) 0 [123, 34, 100, 101, 102, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91] := by
    have a8 : Win (bytesU x.L) 8 [34, 97, 108, 108] :=
      win_cmp (w := .W32) (o := 8) (n := 4) (by omega) rfl rfl hc8 (by decide)
    have a12 : Win (bytesU x.L) 12 [34, 58] :=
      win_cmp (w := .W16) (o := 12) (n := 2) (by omega) rfl rfl hc12 (by decide)
    have a14 : Win (bytesU x.L) 14 [91] :=
      win_cmp (w := .W8) (o := 14) (n := 1) (by omega) rfl rfl hc14 (by decide)
    exact win_app (win_app (win_app hw0 a8) a12) a14
  have hnl14 : 0x0A#8 ∉ x.L.take 14 := by
    have := nolf_win_th (L := x.L) (o := 0) (by simp) hw14 (by decide)
    exact nolf_le_th (by simp) this
  clear r8 r12' r14'
  rw [lend_split_r3 x.base x.L (j := 14) (by omega)]
  xnormt
  xrun hk
  xcallHe hlist with (⟨x.base + BitVec.ofNat 64 14, x.L.drop 14, s.regs.rsp.toBitVec, d0, d1,
    s.regs.r14.toBitVec, (wiZ wi).c.LA.b, (wiZ wi).c.LA.W, (wiZ wi).c.LA.n, (wiZ wi).c.fuel⟩ : NatList.Args)
    (frame := Fa)
  case hd => omega
  case hmem =>
    simp only [NatList.natListC, NatList.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hLA hnl14, rfl, rfl, hLAok.1, ?_⟩
    · show s.regs.rbx.toBitVec + 14#64 = _
      rw [hbx]
    · show 8 * (wiZ wi).c.LA.W.length < 2 ^ 64
      have := hLAok.2; omega
  case hacc =>
    exact ⟨rd_drop_r3 hrL (by omega), hslot, hlbw, hw760, RdOK.of_wr (hW.sub 768 8 (by omega)), hw64⟩
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
      (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    simp only [NatList.natListC]
    refine wpS_open2_th (fun as f1 hres2 => ?_)
    obtain ⟨na, hdxa, hnaL, hnanl, hpva, has19, hasl, hf1⟩ := hres2
    simp only [NatList.Cells]
    xnormt
    have hdx1 : s1.regs.rdx.toBitVec = x.base + 14#64 + BitVec.ofNat 64 na := hdxa
    have hnaL' : na ≤ (x.L.drop 14).length := hnaL
    have hnanl' : 0x0A#8 ∉ (x.L.drop 14).take na := hnanl
    have hpva' : parseValue (line (x.L.drop 14)) =
        some (.arr (as.map NatList.numJ), (line (x.L.drop 14)).drop na) := hpva
    have hasl' : (wiZ wi).c.LA.n + as.length ≤ (wiZ wi).c.LA.W.length := hasl
    have hf1' : f1.toNat + (as.length - 1) = (wiZ wi).c.fuel.toNat := hf1
    clear hdxa hnaL hnanl hpva hasl hf1 hres
    obtain ⟨hposA, hnLA, hnlA, hpvA⟩ := arr_step_r3 (L := x.L) (a := 14) (by omega) hnl14 hnaL' hnanl' hpva'
    have h80 : 14 + na + 65 ≤ x.L.length := lf65_tie hLA hnlA
    have hrq0 : RdOK s1.regs.rdx.toBitVec 8 := by
      rw [hdx1, addr_add_r3]; exact hrL.sub (14 + na) 8 (by omega)
    have hrq8 : RdOK (s1.regs.rdx.toBitVec + 8#64) 1 := by
      rw [hdx1, addr_add_r3, addr_add_r3]; exact hrL.sub (14 + na + 8) 1 (by omega)
    have hrq9 : RdOK (s1.regs.rdx.toBitVec + 9#64) 8 := by
      rw [hdx1, addr_add_r3, addr_add_r3]; exact hrL.sub (14 + na + 9) 8 (by omega)
    have hrq16 : RdOK (s1.regs.rdx.toBitVec + 16#64) 4 := by
      rw [hdx1, addr_add_r3, addr_add_r3]; exact hrL.sub (14 + na + 16) 4 (by omega)
    have hrq20 : RdOK (s1.regs.rdx.toBitVec + 20#64) 1 := by
      rw [hdx1, addr_add_r3, addr_add_r3]; exact hrL.sub (14 + na + 20) 1 (by omega)
    have hWA : (NatList.put (wiZ wi).c.LA.W (wiZ wi).c.LA.n as).length = (wiZ wi).c.LA.W.length :=
      put_length_r3 _ _ _ hasl'
    have hasl0 : as.length ≤ wi.c.LA.W.length := by
      have := hasl'; rw [lan_wiZ_th, Nat.zero_add] at this; exact this
    have hf10 : f1.toNat ≤ wi.c.fuel.toNat := by
      show f1.toNat ≤ (wiZ wi).c.fuel.toNat; omega
    xrun hk
    refine wpS_rd_r3 (a := x.base + 14#64) (L := x.L.drop 14) na .W64 (addr := s1.regs.rdx.toBitVec) (by xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hdx1 (fun q0 => ?_)
    refine wpS_rd_r3 (a := x.base + 14#64) (L := x.L.drop 14) (na + 8) .W8 (addr := s1.regs.rdx.toBitVec + 8#64)
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) (by rw [hdx1, addr_add_r3]) (fun q8 => ?_)
    refine wpS_rd_r3 (a := x.base + 14#64) (L := x.L.drop 14) (na + 9) .W64 (addr := s1.regs.rdx.toBitVec + 9#64)
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) (by rw [hdx1, addr_add_r3]) (fun q9 => ?_)
    refine wpS_rd_r3 (a := x.base + 14#64) (L := x.L.drop 14) (na + 16) .W32
      (addr := s1.regs.rdx.toBitVec + 16#64)
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) (by rw [hdx1, addr_add_r3]) (fun q16 => ?_)
    refine wpS_rd_r3 (a := x.base + 14#64) (L := x.L.drop 14) (na + 20) .W8
      (addr := s1.regs.rdx.toBitVec + 20#64)
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) (by rw [hdx1, addr_add_r3]) (fun q20 => ?_)
    have hWA0 : (NatList.put (wiZ wi).c.LA.W 0 as).length = (wiZ wi).c.LA.W.length := hWA
    xrun hk stops ["pg_line__t_def_lp"]
    all_goals try (
      xcut (.rzf (thmImg_th wi lr0 f1 (NatList.put (wiZ wi).c.LA.W (wiZ wi).c.LA.n as) (wiZ wi).c.LA.n) w16 w24
        (wiZ wi).c.fuel)
      · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩,
          zimg_thm_th (f := (wiZ wi).c.fuel) hzi rfl hWA (by rw [hWA]; exact hLAok.1) (Nat.le_refl _), hfirst, hbx,
          h12⟩
      · tmem32_th
        rw [hWA, lend_split_r3 x.base x.L (j := 14) (by omega)]
        xnormt
        refine sat_ex_r3 ((wiZ wi).c.LA.b + BitVec.ofNat 64 (8 * (wiZ wi).c.LA.n))
          (sat_ex_r3 (BitVec.ofNat 64 as.length) ?_)
        xsep hm)
    all_goals try (
      have hq9 : wordOfBytes Width.W64 (List.take 8 (List.drop (na + 9) (List.drop 14 x.L))) =
          2478516299763838754#64 := by assumption
      have hq0 : wordOfBytes Width.W64 (List.take 8 (List.drop na (List.drop 14 x.L))) = 2482455837174932012#64 := by
        assumption
      have hq8 : wordOfBytes Width.W8 (List.take 1 (List.drop (na + 8) (List.drop 14 x.L))) = 58#8 := by assumption
      have hwH := win_hints_td (by omega) hq0 hq8
      have hwO : Win (bytesU x.L) (14 + na + 9) [34, 111, 112, 97, 113, 117, 101, 34] :=
        win_hstr_td (by omega) rfl (by decide) hq9
      have hnlH : 0x0A#8 ∉ x.L.take (14 + na + 9) := nolf_win_at_td hnlA hwH (by decide) rfl
      have hnlO : 0x0A#8 ∉ x.L.take (14 + na + 9 + 8) := nolf_win_at_td hnlH hwO (by decide) rfl
      obtain ⟨hpvO, hskO⟩ := jop hwO (by omega) hnlO
      refine exitS_ent_td (fun m hm => ?_) (lp hk room dc hnat hstr hlist x R ra t hlend hend wi w16 w24
        (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by first | rfl | exact hdf))
        hw14 (by omega) hpvA hwH (by omega) hpvO hskO (hints_hintsJ_td .opaque) hnlO (by decide) hasl0 hf10
        (w7 := 0#64) (w8 := 0#64) rfl rfl
        (by show s1.regs.rdx.toBitVec + 17#64 = _; rw [hdx1]; exact addr3_td x.base (by omega)))
      rw [lan_wiZ_th wi, Nat.mul_zero, bvz_th] at hm
      (simp only [FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, xcap_thm_th, mr16_r3];
       simp only [thmImg_th, lrD_td, lr0];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_sepExists, sepExists_sepConj];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      rw [hWA0, lend_split_r3 x.base x.L (j := 14) (by omega)]
      xnormt
      refine sat_ex_r3 (wiZ wi).c.LA.b (sat_ex_r3 (BitVec.ofNat 64 as.length) ?_)
      xsep hm)
    rotate_left
    have hq9 : wordOfBytes Width.W64 (List.take 8 (List.drop (na + 9) (List.drop 14 x.L))) =
        2483283786492698914#64 := by assumption
    have hq0 : wordOfBytes Width.W64 (List.take 8 (List.drop na (List.drop 14 x.L))) = 2482455837174932012#64 := by
      assumption
    have hq8 : wordOfBytes Width.W8 (List.take 1 (List.drop (na + 8) (List.drop 14 x.L))) = 58#8 := by assumption
    have hwH := win_hints_td (by omega) hq0 hq8
    have hwO : Win (bytesU x.L) (14 + na + 9) [34, 97, 98, 98, 114, 101, 118, 34] :=
      win_hstr_td (by omega) rfl (by decide) hq9
    have hnlH : 0x0A#8 ∉ x.L.take (14 + na + 9) := nolf_win_at_td hnlA hwH (by decide) rfl
    have hnlO : 0x0A#8 ∉ x.L.take (14 + na + 9 + 8) := nolf_win_at_td hnlH hwO (by decide) rfl
    obtain ⟨hpvO, hskO⟩ := jab hwO (by omega) hnlO
    refine exitS_ent_td (fun m hm => ?_) (lp hk room dc hnat hstr hlist x R ra t hlend hend wi w16 w24
      (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by first | rfl | exact hdf))
      hw14 (by omega) hpvA hwH (by omega) hpvO hskO (hints_hintsJ_td .abbrev) hnlO (by decide) hasl0 hf10
      (w7 := 1#64) (w8 := 0#64) rfl rfl
      (by show s1.regs.rdx.toBitVec + 17#64 = _; rw [hdx1]; exact addr3_td x.base (by omega)))
    rw [lan_wiZ_th wi, Nat.mul_zero, bvz_th] at hm
    (simp only [FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, xcap_thm_th, mr16_r3];
     simp only [thmImg_th, lrD_td, lr0];
     rw [← h14];
     simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_sepExists, sepExists_sepConj];
     xnormt;
     rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
    rw [hWA0, lend_split_r3 x.base x.L (j := 14) (by omega)]
    xnormt
    refine sat_ex_r3 (wiZ wi).c.LA.b (sat_ex_r3 (BitVec.ofNat 64 as.length) ?_)
    xsep hm
    have hq9 : wordOfBytes Width.W64 (List.take 8 (List.drop (na + 9) (List.drop 14 x.L))) =
        7020115006107820667#64 := by assumption
    have hq16 : wordOfBytes Width.W32 (List.take 4 (List.drop (na + 16) (List.drop 14 x.L))) = 975336033#32 := by
      assumption
    have hq0 : wordOfBytes Width.W64 (List.take 8 (List.drop na (List.drop 14 x.L))) = 2482455837174932012#64 := by
      assumption
    have hq8 : wordOfBytes Width.W8 (List.take 1 (List.drop (na + 8) (List.drop 14 x.L))) = 58#8 := by assumption
    have hq20 : BitVec.ult (wordOfBytes Width.W8 (List.take 1 (List.drop (na + 20) (List.drop 14 x.L)))) 48#8 =
        false := by assumption
    have hwH := win_hints_td (by omega) hq0 hq8
    have hwR := win_hreg_td (by omega) hq9 hq16
    have hnlH : 0x0A#8 ∉ x.L.take (14 + na + 9) := nolf_win_at_td hnlA hwH (by decide) rfl
    have hnl20 : 0x0A#8 ∉ x.L.take (14 + na + 20) := nolf_win_at_td hnlH hwR (by decide) rfl
    have hq20' : BitVec.ult (wordOfBytes .W8 (List.take 1 (List.drop (14 + na + 20) x.L))) (BitVec.ofNat 8 48) =
        false := by
      rw [List.drop_drop, show 14 + (na + 20) = 14 + na + 20 by omega] at hq20; exact hq20
    have hwsR := byte_ws_tie (o := 14 + na + 20) (n := 48) (by omega) (by decide) (by decide) hq20'
    clear q0 q8 q9 q16 q20
    rw [lend_split_r3 (x.base + 14#64) (x.L.drop 14) (j := na + 20) (by simp only [List.length_drop]; omega),
      List.drop_drop, addr_add_r3 x.base 14 (na + 20), show 14 + (na + 20) = 14 + na + 20 by omega]
    xnormt
    xcallHe hnat with (⟨x.base + BitVec.ofNat 64 (14 + na + 20), x.L.drop (14 + na + 20)⟩ : LineArgs) (frame := Fc)
    case hd => omega
    case hmem =>
      simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => first | exact hdf | rfl
    case hargs =>
      refine ⟨?_, lineInv_drop_r3 hLA hnl20⟩
      show s1.regs.rdx.toBitVec + 20#64 = _
      rw [hdx1]; exact addr3_td x.base (by omega)
    case hacc => exact rd_drop_r3 hrL (by omega)
    case hstk => exact stk_call_r3 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
        (by xdrop_r3 hm')))
    case hret =>
      intro s2 hres
      obtain ⟨hnr, -, -, -, -, -, -⟩ := hres
      simp only [PsNat.psNatC]
      have hnr' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 (14 + na + 20), x.L.drop (14 + na + 20)⟩
        s2.regs.rax.toBitVec s2.regs.rdx.toBitVec := hnr
      obtain ⟨nR, Rh, hdxR, haxR, hR19, hnR, hnRL, hnRnl, hpvR⟩ := nat_step_pj (by omega) hnl20 hnr'
      xnormt
      refine wpS_ent2_th (fun m hm => ?_) (p2r hk room dc hnat hstr hlist x R ra t hlend hend wi w16 w24
        (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by first | rfl | exact hdf))
        hw14 (by omega) hpvA hwH hwR (by omega) hpvR hwsR hnRnl hR19 hasl0 hf10
        (by show s2.regs.rax.toBitVec.toNat = Rh; rw [haxR, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        (by show s2.regs.rdx.toBitVec = _; rw [hdxR, addr_add_r3]))
      rw [lan_wiZ_th wi, Nat.mul_zero, bvz_th] at hm
      (simp only [FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, xcap_thm_th, mr16_r3];
       simp only [thmImg_th, lrD_td, lr0];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_sepExists, sepExists_sepConj];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      rw [hWA0, lend_split_r3 x.base x.L (j := 14) (by omega),
        lend_split_r3 (x.base + 14#64) (x.L.drop 14) (j := na + 20) (by simp only [List.length_drop]; omega),
        List.drop_drop, addr_add_r3 x.base 14 (na + 20), show 14 + (na + 20) = 14 + na + 20 by omega]
      xnormt
      refine sat_ex_r3 (wiZ wi).c.LA.b (sat_ex_r3 (BitVec.ofNat 64 as.length) ?_)
      xsep hm

theorem r_tdef {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (hlist : NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tdef wi w16 w24) :=
  r_tdef_of (p2r_def_of hjreg_td (plp_def_of p3_def)) (plp_def_of p3_def) hjop_td hjab_td hk room dc hnat hstr hlist x R
    ra t hlend hend wi w16 w24

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
