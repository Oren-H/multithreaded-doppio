import ConLecheX86.Hand.Prove.F1.PgTmplDefsB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
import ConLecheX86.Prove.F1.PgJson
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.Hand.Prove.F1.PgTmplConstMidB
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText parseNumber)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

omit [XHost] in
/-- No LF among the first `c` bytes of a line: 64 bytes past `c` are still in `L` (the reader's margin). -/
theorem room_tc {L : List (BitVec 8)} {c : Nat} (hL : LineAt L) (hno : 0x0A#8 ∉ L.take c) : c + 64 < L.length := by
  obtain ⟨⟨eL, heL, hlen⟩, -⟩ := hL
  have := cur_le_r3 heL hno
  omega

omit [XHost] in
/-- The lend of the line from `i`, split at `j`. -/
theorem lend_split2_tc (a : BitVec 64) (L : List (BitVec 8)) {i j : Nat} (hij : i ≤ j) (hj : j ≤ L.length) :
    ((a + BitVec.ofNat 64 i) ↦ᵣ L.drop i) =
      ((a + BitVec.ofNat 64 i) ↦ᵣ (L.drop i).take (j - i)) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  rw [lend_split_r3 (a + BitVec.ofNat 64 i) (L.drop i) (j := j - i) (by rw [List.length_drop]; omega),
    addr_add_r3, List.drop_drop, show i + (j - i) = j by omega]

omit [XHost] in
/-- A window at 0 is the line's first bytes. -/
theorem take_of_win_tc {L : List (BitVec 8)} {P : List UInt8} (h : PsLines.Win (bytesU L) 0 P) :
    L.take P.length = P.map UInt8.toBitVec := by
  unfold PsLines.Win bytesU at h
  rw [List.drop_zero, ← List.map_take] at h
  have h2 := congrArg (List.map UInt8.toBitVec) h
  rw [List.map_map] at h2
  simpa [Function.comp_def] using h2

set_option maxHeartbeats 4000000 in
theorem r_tconst {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hlist : NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T)
    (hcall : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 9) cConst T) (wi : LImg) (w16 w24 : BitVec 64) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tconst wi w16 w24) := by
  xenter hk
  obtain ⟨⟨hfr, hzi, hfirst, hbx, h12, h13, hbp⟩, hwin⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hlineat' := hlineat
  obtain ⟨⟨e, he, hel⟩, hL64⟩ := hlineat'
  simp only [FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, wiZ, lr0]
  rw [← h14]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  refine wpS_rd_r3 (a := x.base) (L := x.L) 8 .W64 (addr := s.regs.rbx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hbx]) (fun hr8 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) 16 .W8 (addr := s.regs.rbx.toBitVec + 16#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hbx]) (fun hr16 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) 17 .W8 (addr := s.regs.rbx.toBitVec + 17#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hbx]) (fun hr17 => ?_)
  have hrd8 : RdOK (s.regs.rbx.toBitVec + 8#64) 8 := by rw [hbx]; exact hrL.sub 8 8 (by omega)
  have hrd16 : RdOK (s.regs.rbx.toBitVec + 16#64) 1 := by rw [hbx]; exact hrL.sub 16 1 (by omega)
  have hrd17 : RdOK (s.regs.rbx.toBitVec + 17#64) 1 := by rw [hbx]; exact hrL.sub 17 1 (by omega)
  xrun hk
  · xcut (.gen wi w16 w24)
    · exact ⟨hfr, hzi, hbx, by simp only [hfirst, Bool.toNat_false, Nat.mul_zero]; exact h12⟩
    · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, wiZ, lr0]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      xsep hm
  · xcut (.gen wi w16 w24)
    · exact ⟨hfr, hzi, hbx, by simp only [hfirst, Bool.toNat_false, Nat.mul_zero]; exact h12⟩
    · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, wiZ, lr0]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      xsep hm
  · xcut (.gen wi w16 w24)
    · exact ⟨hfr, hzi, hbx, by simp only [hfirst, Bool.toNat_false, Nat.mul_zero]; exact h12⟩
    · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, wiZ, lr0]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      xsep hm
  rename_i hc8 hc16 hc17
  clear hr8 hr16 hr17
  have hw8 : PsLines.Win (bytesU x.L) 8 [58, 123, 34, 110, 97, 109, 101, 34] :=
    PsLines.win_cmp (n := 8) (w := .W64) (by omega) rfl rfl hc8 (by decide)
  have hw16 : PsLines.Win (bytesU x.L) 16 [58] := PsLines.win_cmp (n := 1) (w := .W8) (by omega) rfl rfl hc16 (by decide)
  have hw17 : PsLines.Win (bytesU x.L) 0
      [123, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58] :=
    PsLines.win_app (PsLines.win_app (c := [123, 34, 99, 111, 110, 115, 116, 34]) hwin hw8) hw16
  have ht17 := take_of_win_tc hw17
  have hnl17 : 0x0A#8 ∉ x.L.take 17 := by
    rw [show (17 : Nat) = List.length [(123 : UInt8), 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109,
      101, 34, 58] from rfl, ht17]; decide
  rw [lend_split_r3 x.base x.L (j := 17) (by omega)]
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 17, x.L.drop 17⟩ : LineArgs) (frame := Fc1)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hlineat hnl17⟩
    first | (rw [hbx]; done) | (rw [hbx]; rfl) | simp [hbx]
  case hacc => exact rd_drop_r3 hrL (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept) (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    obtain ⟨hnr, hrsi, hrdi, -, -, -, -⟩ := hres
    simp only [PsNat.psNatC]
    have hnr' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 17, x.L.drop 17⟩ s1.regs.rax.toBitVec
      s1.regs.rdx.toBitVec := hnr
    have hNs : skipWs (line (x.L.drop 17)) = line (x.L.drop 17) := by
      obtain ⟨_, _, _, _, _, _, _, hp⟩ := hnr'
      exact ws_num_tc hp
    obtain ⟨n1, N, hdx1, hax1, hN19, hn1, hn1L, hn1nl, hpvN⟩ := nat_step_pj (by omega) hnl17 hnr'
    have hroom1 : 17 + n1 + 64 < x.L.length := room_tc hlineat hn1nl
    have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
    have hW := hlacc.1
    rw [← h14] at hW
    have hwR : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp]; exact hW.sub 1280 96 (by omega)
    have hr64 : RdOK (s.regs.r14.toBitVec + 64#64) 8 := RdOK.of_wr (hW.sub 64 8 (by omega))
    rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
    xrun hk
    have hrdA : RdOK s1.regs.rdx.toBitVec 4 := by
      rw [hdx1, addr_add_r3]; exact hrL.sub (17 + n1) 4 (by omega)
    have hrdB : RdOK (s1.regs.rdx.toBitVec + 4#64) 2 := by
      rw [hdx1, addr_add_r3, addr_add_r3]; exact hrL.sub (17 + n1 + 4) 2 (by omega)
    have hrdC : RdOK (s1.regs.rdx.toBitVec + 6#64) 1 := by
      rw [hdx1, addr_add_r3, addr_add_r3]; exact hrL.sub (17 + n1 + 6) 1 (by omega)
    refine wpS_rd_r3 (a := x.base + BitVec.ofNat 64 17) (L := x.L.drop 17) n1 .W32 (addr := s1.regs.rdx.toBitVec)
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) hdx1 (fun r0 => ?_)
    refine wpS_rd_r3 (a := x.base + BitVec.ofNat 64 17) (L := x.L.drop 17) (n1 + 4) .W16
      (addr := s1.regs.rdx.toBitVec + 4#64) (by xent) (by simp only [Width.bytes, List.length_drop]; omega)
      (by rw [hdx1, addr_add_r3]) (fun r1 => ?_)
    refine wpS_rd_r3 (a := x.base + BitVec.ofNat 64 17) (L := x.L.drop 17) (n1 + 6) .W8
      (addr := s1.regs.rdx.toBitVec + 6#64) (by xent) (by simp only [Width.bytes, List.length_drop]; omega)
      (by rw [hdx1, addr_add_r3]) (fun r2 => ?_)
    xrun hk
    · xcut (.rz { wiZ wi with lr := [0#64, 0#64, s1.regs.rax.toBitVec, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
          0#64, 0#64] } w16 w24)
      · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, ⟨pok_lr_r3 hzi.1 rfl, pacc_lr_r3 hzi.2.1,
          hzi.2.2⟩, hfirst, hbx, h12⟩
      · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, wiZ, lr0]
        rw [← h14]
        simp only [pointsToWords64_cons, pointsToWords64_nil]
        xnormt
        rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp, lend_split_r3 x.base x.L (j := 17) (by omega)]
        simp only [LImg.xcap] at hm ⊢
        xsep hm
    · xcut (.rz { wiZ wi with lr := [0#64, 0#64, s1.regs.rax.toBitVec, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
          0#64, 0#64] } w16 w24)
      · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, ⟨pok_lr_r3 hzi.1 rfl, pacc_lr_r3 hzi.2.1,
          hzi.2.2⟩, hfirst, hbx, h12⟩
      · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, wiZ, lr0]
        rw [← h14]
        simp only [pointsToWords64_cons, pointsToWords64_nil]
        xnormt
        rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp, lend_split_r3 x.base x.L (j := 17) (by omega)]
        simp only [LImg.xcap] at hm ⊢
        xsep hm
    · xcut (.rz { wiZ wi with lr := [0#64, 0#64, s1.regs.rax.toBitVec, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
          0#64, 0#64] } w16 w24)
      · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlineat, hrL, hstk, hdc⟩, ⟨pok_lr_r3 hzi.1 rfl, pacc_lr_r3 hzi.2.1,
          hzi.2.2⟩, hfirst, hbx, h12⟩
      · simp only [FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, wiZ, lr0]
        rw [← h14]
        simp only [pointsToWords64_cons, pointsToWords64_nil]
        xnormt
        rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp, lend_split_r3 x.base x.L (j := 17) (by omega)]
        simp only [LImg.xcap] at hm ⊢
        xsep hm
    rename_i hcA hcB hcC
    have hwA : PsLines.Win (bytesU x.L) (17 + n1) [44, 34, 117, 115] :=
      win_drop_tc (i := 17) (PsLines.win_cmp (L := x.L.drop 17) (o := n1) (n := 4) (w := .W32)
        (by simp only [List.length_drop]; omega) rfl rfl hcA (by decide))
    have hwB : PsLines.Win (bytesU x.L) (17 + n1 + 4) [34, 58] := by
      have h := win_drop_tc (i := 17) (PsLines.win_cmp (L := x.L.drop 17) (o := n1 + 4) (n := 2) (w := .W16) (c := [34, 58])
        (by simp only [List.length_drop]; omega) rfl rfl hcB (by decide))
      rwa [show 17 + (n1 + 4) = 17 + n1 + 4 by omega] at h
    have hwC : PsLines.Win (bytesU x.L) (17 + n1 + 6) [91] := by
      have h := win_drop_tc (i := 17) (PsLines.win_cmp (L := x.L.drop 17) (o := n1 + 6) (n := 1) (w := .W8) (c := [91])
        (by simp only [List.length_drop]; omega) rfl rfl hcC (by decide))
      rwa [show 17 + (n1 + 6) = 17 + n1 + 6 by omega] at h
    have hwAB : PsLines.Win (bytesU x.L) (17 + n1) [44, 34, 117, 115, 34, 58] :=
      PsLines.win_app (c := [44, 34, 117, 115]) hwA hwB
    have hwU : PsLines.Win (bytesU x.L) (17 + n1) [44, 34, 117, 115, 34, 58, 91] :=
      PsLines.win_app (c := [44, 34, 117, 115, 34, 58]) hwAB hwC
    have hnl23 : 0x0A#8 ∉ x.L.take (17 + n1 + 6) := nolf_win_tc hn1nl hwAB (by decide)
    have e32 : t.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 80) + BitVec.ofNat 64 (dc + 40) =
        s.regs.rsp.toBitVec + 32#64 := by
      rw [hsp, BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
    have hw32 : WrOK (s.regs.rsp.toBitVec + 32#64) 8 := by
      have h := hstk.2.sub (dc + 40) 8 (by omega); rwa [e32] at h
    have hlok : LOKc cap x.p (wiZ wi) := hzi.1.2.2.2
    have hLAok := hlok.areas.1
    have hlbw : WrOK wi.c.LA.b (8 * wi.c.LA.W.length) := hlacc.2.1.2.2.1.1
    rw [memRegion_eight (s.regs.rsp.toBitVec + 32#64)]
    simp only [sepConj_sepExists, sepExists_sepConj]
    refine wpS_ex_r3 (fun v32 => ?_)
    xrun hk
    rw [lend_split2_tc x.base x.L (i := 17) (j := 17 + n1 + 6) (by omega) (by omega)]
    xcallHe hlist with (⟨x.base + BitVec.ofNat 64 (17 + n1 + 6), x.L.drop (17 + n1 + 6),
      s.regs.rbp.toBitVec + 24#64, 0#64, 0#64, s.regs.r14.toBitVec, wi.c.LA.b, wi.c.LA.W, 0, wi.c.fuel⟩ :
      NatList.Args) (frame := Fc2)
    case hd => omega
    case hmem =>
      simp only [NatList.natListC, NatList.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero, BitVec.add_zero]
      xent
    case hal => exact hal
    case hdf => first | exact hdf | rfl
    case hargs =>
      refine ⟨?_, lineInv_drop_r3 hlineat hnl23, rfl, rfl, Nat.zero_le _, ?_⟩
      · show s1.regs.rdx.toBitVec + 6#64 = _
        rw [hdx1, addr_add_r3, addr_add_r3, ← Nat.add_assoc]
      · have h2 : wi.c.LA.b.toNat + 8 * wi.c.LA.W.length < 2 ^ 64 := hLAok.2
        show 8 * wi.c.LA.W.length < 2 ^ 64
        omega
    case hacc =>
      exact ⟨rd_drop_r3 hrL (by omega), hwR.sub 24 16 (by omega), hlbw, hW.sub 760 8 (by omega),
        RdOK.of_wr (hW.sub 768 8 (by omega)), hW.sub 64 8 (by omega)⟩
    case hstk => exact stk_call_r3 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
        (by xdrop_r3 hm')))
    case hret =>
      intro s2 hres2
      simp only [NatList.natListC]
      refine wpS_open2 (fun xs f hR => ?_)
      obtain ⟨n2, hdx2, hn2L, hn2nl, hpv2, hxs19, hxsl, hf⟩ := hR
      have hdx2' : s2.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (17 + n1 + 6) + BitVec.ofNat 64 n2 := hdx2
      have hxsl0 : 0 + xs.length ≤ wi.c.LA.W.length := hxsl
      have hxsl' : xs.length ≤ wi.c.LA.W.length := by omega
      have hf0 : f.toNat + (xs.length - 1) = wi.c.fuel.toNat := hf
      have hf' : f.toNat ≤ wi.c.fuel.toNat := by omega
      obtain ⟨hn2p, hb2L, hb2nl, hpvU⟩ := arr_step_r3 (L := x.L) (a := 17 + n1 + 6) (by omega) hnl23 hn2L hn2nl hpv2
      have hWl : (NatList.put wi.c.LA.W 0 xs).length = wi.c.LA.W.length := put_len_te _ 0 xs (by omega)
      refine wpS_conseq ?hM (pn_tc hk room dc hnat x R ra t hlend hend hcall wi w16 w24 ?hc hw17 (by omega) hpvN hNs hwU
        (by omega) hpvU hb2nl hN19 hxs19 hxsl' hf' hax1 (hdx2'.trans (addr_add_r3 _ _ _)))
      case hc => exact ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩, hzi,
        hfirst, hbx, h12, hbp⟩
      case hM =>
        intro m hm
        simp only [NatList.Cells, Reg64s.get64] at hm
        simp only [afterCall, FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def,
          wiSet, wiZ]
        rw [← h14]
        simp only [pointsToWords64_cons, pointsToWords64_nil]
        xnormt
        rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp, lend_split_r3 x.base x.L (j := 17) (by omega),
          lend_split2_tc x.base x.L (i := 17) (j := 17 + n1 + 6) (by omega) (by omega)]
        simp only [LImg.xcap, hWl, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero, BitVec.add_zero, Nat.zero_add]
          at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
