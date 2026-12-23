import ConLecheX86.Hand.Prove.F1.PgTmplThmJB
import ConLecheX86.Hand.Prove.F1.PgTmplThmDefsB
import ConLecheX86.Hand.Prove.F1.PgTmplThmP3B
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
theorem lan_wiZ_th (wi : LImg) : (wiZ wi).c.LA.n = 0 := rfl

omit [XHost] in
theorem lr_wiZ_th (wi : LImg) : (wiZ wi).lr = lr0 := rfl

/-- A call's post with two ghost values in front of the frame: opened. -/
theorem wpS_open2_th {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

/-- A WP goal on a memory that implies another, pointwise. -/
theorem wpS_ent2_th {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B : SepProp} (hAB : ∀ m, Satisfies A m → Satisfies B m)
    (h : wpS p Q E s (Satisfies B)) : wpS p Q E s (Satisfies A) :=
  fun m hm => h m (hAB m hm)

/-- Two windows side by side, the second's offset in any form. -/
theorem win_app_at_th {Z : List UInt8} {o o' : Nat} {c d : List UInt8} (h1 : Win Z o c) (h2 : Win Z o' d)
    (ho : o' = o + c.length) : Win Z o (c ++ d) := by
  subst ho; exact win_app h1 h2

omit [XHost] in
theorem bvz_th (b : BitVec 64) : b + BitVec.ofNat 64 0 = b := BitVec.add_zero b

set_option hygiene false in
/-- `tmem32_th`: the goal `FMem32` of the cells `thmImg_th ..` unfolded into the cells in the form the stepping
leaves (LREC's cells at `rbp`). -/
macro "tmem32_th" : tactic => `(tactic| (
  simp only [FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, xcap_thm_th, mr16_r3];
  simp only [thmImg_th, lrT_tie, lr0];
  rw [← h14];
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_sepExists, sepExists_sepConj];
  xnormt;
  rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]))

set_option maxHeartbeats 4000000 in
/-- The region `tthm` from part 3 (`P3_thm`): the head, `all`'s `pi_natlist`, LISTBUF's top put back, the key
`levelParams` and its `pi_natlist`, then part 3. -/
theorem r_tthm_of (p3 : P3_thm (V := V) (cap := cap) (pre := pre)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hlist : NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tthm wi w16 w24) := by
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
  have hw14 : Win (bytesU x.L) 0 [123, 34, 116, 104, 109, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91] := by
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
    have hrq7 : RdOK (s1.regs.rdx.toBitVec + 7#64) 8 := by
      rw [hdx1, addr_add_r3, addr_add_r3]; exact hrL.sub (14 + na + 7) 8 (by omega)
    have hrq15 : RdOK (s1.regs.rdx.toBitVec + 15#64) 1 := by
      rw [hdx1, addr_add_r3, addr_add_r3]; exact hrL.sub (14 + na + 15) 1 (by omega)
    have hWA : (NatList.put (wiZ wi).c.LA.W (wiZ wi).c.LA.n as).length = (wiZ wi).c.LA.W.length :=
      put_length_r3 _ _ _ hasl'
    xrun hk
    refine wpS_rd_r3 (a := x.base + 14#64) (L := x.L.drop 14) na .W64 (addr := s1.regs.rdx.toBitVec) (by xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hdx1 (fun q0 => ?_)
    refine wpS_rd_r3 (a := x.base + 14#64) (L := x.L.drop 14) (na + 7) .W64 (addr := s1.regs.rdx.toBitVec + 7#64)
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) (by rw [hdx1, addr_add_r3]) (fun q7 => ?_)
    refine wpS_rd_r3 (a := x.base + 14#64) (L := x.L.drop 14) (na + 15) .W8
      (addr := s1.regs.rdx.toBitVec + 15#64)
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) (by rw [hdx1, addr_add_r3]) (fun q15 => ?_)
    xrun hk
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
    rename_i hq0 hq7 hq15
    clear q0 q7 q15
    have hwL : Win (bytesU x.L) (14 + na)
        [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91] := by
      have w0 : Win (bytesU (x.L.drop 14)) na [44, 34, 108, 101, 118, 101, 108, 80] :=
        win_cmp (w := .W64) (o := na) (n := 8) (by simp only [List.length_drop]; omega) rfl rfl hq0 (by decide)
      have w7 : Win (bytesU (x.L.drop 14)) (na + 7) [80, 97, 114, 97, 109, 115, 34, 58] :=
        win_cmp (w := .W64) (o := na + 7) (n := 8) (by simp only [List.length_drop]; omega) rfl rfl hq7
          (by decide)
      have w8 : Win (bytesU (x.L.drop 14)) (na + 7 + 1) [97, 114, 97, 109, 115, 34, 58] :=
        win_sub w7 1 _ rfl (by decide)
      have w15 : Win (bytesU (x.L.drop 14)) (na + 15) [91] :=
        win_cmp (w := .W8) (o := na + 15) (n := 1) (by simp only [List.length_drop]; omega) rfl rfl hq15
          (by decide)
      have w := win_app_at_th (win_app_at_th w0 w8 (by simp only [List.length_cons, List.length_nil] <;> omega))
        w15 (by simp only [List.length_cons, List.length_nil, List.length_append] <;> omega)
      exact win_drop_th w
    have hnlB : 0x0A#8 ∉ x.L.take (14 + na + 15) := by
      have := nolf_win_th hnlA hwL (by decide)
      exact nolf_le_th (by simp only [List.length_cons, List.length_nil]; omega) this
    rw [lend_split_r3 (x.base + 14#64) (x.L.drop 14) (j := na + 15) (by simp only [List.length_drop]; omega),
      List.drop_drop, addr_add_r3 x.base 14 (na + 15), show 14 + (na + 15) = 14 + na + 15 by omega]
    xnormt
    xcallHe hlist with (⟨x.base + BitVec.ofNat 64 (14 + na + 15), x.L.drop (14 + na + 15),
      s.regs.rbp.toBitVec + 24#64, 0#64, 0#64, s.regs.r14.toBitVec, (wiZ wi).c.LA.b,
      NatList.put (wiZ wi).c.LA.W (wiZ wi).c.LA.n as, (wiZ wi).c.LA.n, f1⟩ : NatList.Args) (frame := Fb)
    case hd => omega
    case hmem =>
      simp only [NatList.natListC, NatList.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hWA]
      xnormt
      xent
    case hal => exact hal
    case hdf => first | exact hdf | rfl
    case hargs =>
      refine ⟨?_, lineInv_drop_r3 hLA hnlB, rfl, rfl, by rw [hWA]; exact hLAok.1, ?_⟩
      · show s1.regs.rdx.toBitVec + 15#64 = _
        rw [hdx1, addr_add_r3, addr_add_r3, show 14 + (na + 15) = 14 + na + 15 by omega]
      · show 8 * (NatList.put (wiZ wi).c.LA.W (wiZ wi).c.LA.n as).length < 2 ^ 64
        rw [hWA]; have := hLAok.2; omega
    case hacc =>
      refine ⟨rd_drop_r3 hrL (by omega), ?_, by rw [hWA]; exact hlbw, hw760,
        RdOK.of_wr (hW.sub 768 8 (by omega)), hw64⟩
      rw [hbp, addr_add_r3]; exact hW.sub (1280 + 24) 16 (by omega)
    case hstk => exact stk_call_r3 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
        (by xdrop_r3 hm')))
    case hret =>
      intro s2 hres
      simp only [NatList.natListC]
      refine wpS_open2_th (fun ps f2 hres2 => ?_)
      obtain ⟨nb, hdxb, hnbL, hnbnl, hpvb, hps19, hpsl, hf2⟩ := hres2
      simp only [NatList.Cells]
      xnormt
      have hdx2 : s2.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (14 + na + 15) + BitVec.ofNat 64 nb := hdxb
      have hnbL' : nb ≤ (x.L.drop (14 + na + 15)).length := hnbL
      have hnbnl' : 0x0A#8 ∉ (x.L.drop (14 + na + 15)).take nb := hnbnl
      have hpvb' : parseValue (line (x.L.drop (14 + na + 15))) =
          some (.arr (ps.map NatList.numJ), (line (x.L.drop (14 + na + 15))).drop nb) := hpvb
      have hpsl' : (wiZ wi).c.LA.n + ps.length ≤ (NatList.put (wiZ wi).c.LA.W (wiZ wi).c.LA.n as).length := hpsl
      have hf2' : f2.toNat + (ps.length - 1) = f1.toNat := hf2
      clear hdxb hnbL hnbnl hpvb hpsl hf2 hres
      obtain ⟨hposB, hnLB, hnlB2, hpvB⟩ :=
        arr_step_r3 (L := x.L) (a := 14 + na + 15) (by omega) hnlB hnbL' hnbnl' hpvb'
      have hasl0 : as.length ≤ wi.c.LA.W.length := by
        have := hasl'; rw [lan_wiZ_th, Nat.zero_add] at this; exact this
      have hpsl0 : ps.length ≤ wi.c.LA.W.length := by
        have := hpsl'; rw [hWA, lan_wiZ_th, Nat.zero_add] at this; exact this
      refine wpS_ent2_th (fun m hm => ?_) (p3 hk room dc hnat x R ra t hlend hend wi w16 w24
        (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by first | rfl | exact hdf))
        hw14 (by omega) hpvA hwL (by omega) hpvB hnlB2 hps19 hasl0 hpsl0
        (by show f2.toNat ≤ (wiZ wi).c.fuel.toNat; omega)
        (by show s2.regs.rdx.toBitVec = _; rw [hdx2, addr_add_r3]))
      rw [hWA, lan_wiZ_th wi, Nat.mul_zero, Nat.zero_add, bvz_th] at hm
      tmem32_th
      rw [thmW_len_th wi as ps hasl0 hpsl0, lend_split_r3 x.base x.L (j := 14) (by omega),
        lend_split_r3 (x.base + 14#64) (x.L.drop 14) (j := na + 15) (by simp only [List.length_drop]; omega),
        List.drop_drop, addr_add_r3 x.base 14 (na + 15), show 14 + (na + 15) = 14 + na + 15 by omega]
      xnormt
      refine sat_ex_r3 (wiZ wi).c.LA.b (sat_ex_r3 (BitVec.ofNat 64 as.length) ?_)
      xsep hm

theorem r_tthm {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hlist : NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tthm wi w16 w24) :=
  r_tthm_of p3_thm hk room dc hnat hlist x R ra t hlend hend wi w16 w24

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
