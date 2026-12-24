import ConLecheX86.F2.Prove.PinsC16.Blob.Num

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Blob
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding DeclLive EntArgs Env EnvCells StoreEnvOK StoreOK TabDec WGeo
open_if_ns ConLecheX86.F2.Prove.Pins
open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16

open ConLecheX86.Prove.F1.PsNat (psNatC NatRes)
open ConLecheX86.F2.Compose.Bridge (FreshFrom)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_entry {k dL dN : Nat} (hk : XInfixAt code k) (G : Nat) (hD : G + 40 < 2 ^ 64) (hdL : 8 + dL ≤ G)
    (hdN : 8 + dN ≤ G)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, ⟨hdi, hsi, hend, hstore, hsenv, heok, -⟩,
    ⟨hrL, hwacc, heacc, hrlit⟩, hsr, hsw⟩ := hpre
  obtain ⟨hrG, hwG, hrF, hwF⟩ := frame_acc hD hsr hsw
  have hm16 : x.m + 16 ≤ x.L.length := hend.1
  have hL64 : x.L.length < 2 ^ 64 := hend.2.2
  have hwl : (win x).length = x.m + 16 := win_length hend
  have hwlf : (win x)[x.m]? = some 0x0A#8 := win_lf hend
  xrun hk
  refine X86WP.wpS_conseq (M' := Satisfies (memRegion (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 G) G ∗
      memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (dat x s.regs.r15.toBitVec s.regs.r14.toBitVec x.w x.e ∗ R)))
    (fun m hm => ?_) ?_
  · rw [room_split _ G hD, hbx, hbp, h12, h13] at hm
    simp only [pnBlobC, MachineData.noMem, ← h14, ← h15] at hm
    rw [ro_cut x.p x.L (c := x.m + 16) hm16] at hm
    simp only [dat, win]
    xsep hm
  refine X86WP.Mech.wpS_callR' (x := (⟨x.p, (win x).take x.m, (Kraken.Labels.label! "pn_blob__lits").toBitVec, lit0⟩ :
    Lit.Args)) (F := ?frame) (D := G)
    (by xtgt) hlit ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hroom => exact hdL
  case hD => lia
  case hmem =>
    simp only [Lit.litC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, dat]
    rw [ro_cut x.p (win x) (c := x.m) (by lia), lits_split]
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine ⟨hdi, ?_, by simp only [List.length_take]; lia, by rfl, by rfl, by show lit0.length < 2 ^ 32; decide⟩
    show s.regs.rsi.toBitVec = x.p + BitVec.ofNat 64 ((win x).take x.m).length
    rw [List.length_take, Nat.min_eq_left (by lia), hsi]
  case hacc =>
    refine ⟨?_, hrlit.within (by simp only [BitVec.sub_self, BitVec.toNat_zero]; decide)⟩
    show X86WP.RdOK x.p ((win x).take x.m).length
    rw [List.length_take, Nat.min_eq_left (by lia)]
    exact hrL.within (by simp)
  case hstk => exact stk_room hrG hwG hdL (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (blob_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s1 hres
    obtain ⟨hT0, hrax0, -⟩ := hres
    have hrax0' : s1.regs.rax.toBitVec = x.p + 8#64 := hrax0
    have hT0' : lit0 <+: (win x).take x.m := hT0
    obtain ⟨h8m, h0⟩ := take_of_prefix hT0'
    have h8m' : 8 ≤ x.m := h8m
    have h0' : (win x).take 8 = lit0 := h0
    xrun hk
    refine X86WP.wpS_conseq (M' := Satisfies (memRegion (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 G) G ∗
        memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (dat x s.regs.r15.toBitVec s.regs.r14.toBitVec x.w x.e ∗ R)))
      (fun m hm => ?_) ?_
    · simp only [Lit.litC] at hm
      simp only [dat]
      rw [ro_cut x.p (win x) (c := x.m) (by lia), lits_split]
      xsep hm
    refine X86WP.Mech.wpS_callR' (x := (⟨x.p + 8#64, (win x).drop 8⟩ : LineArgs)) (F := ?frame2) (D := G)
      (by xtgt) hnat ?n_room ?n_D ?n_mem ?n_al ?n_df ?n_args ?n_ret ?n_end ?n_acc ?n_stk
    case n_room => exact hdN
    case n_D => lia
    case n_mem =>
      simp only [psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, dat]
      rw [ro_cut x.p (win x) (c := 8) (by lia)]
      xent
    case n_al => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case n_df => rfl
    case n_args => exact ⟨hrax0', lineInv_win hwl hwlf (by lia) h8m'⟩
    case n_acc =>
      show X86WP.RdOK (x.p + 8#64) ((win x).drop 8).length
      rw [List.length_drop, hwl]
      exact hrL.sub 8 _ (by lia)
    case n_stk => exact stk_room hrG hwG hdN (by lia)
    case n_end =>
      intro ra' a' s' hends hm'
      exact X86WP.Runs.done (Or.inl (blob_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
        (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
    case n_ret =>
      intro s2 hres
      obtain ⟨⟨n, v, hrdx, hrax, hv, hnL, hlf, hp⟩, -⟩ := hres
      have hrdx' : s2.regs.rdx.toBitVec = x.p + 8#64 + BitVec.ofNat 64 n := hrdx
      have hrax' : s2.regs.rax.toBitVec = BitVec.ofNat 64 v := hrax
      have hnL' : n ≤ ((win x).drop 8).length := hnL
      have hlf' : 0x0A#8 ∉ ((win x).drop 8).take n := hlf
      have hnm : 8 + n ≤ x.m := le_m_of_noLF hwlf h8m' hlf'
      xrun hk
      refine X86WP.wpS_conseq (M' := Satisfies (memRegion (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 G) G ∗
          ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 v) ∗
          ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          (dat x s.regs.r15.toBitVec s.regs.r14.toBitVec x.w x.e ∗ R)))
        (fun m hm => ?_) ?_
      · rw [hrax'] at hm
        simp only [psNatC] at hm
        simp only [dat]
        rw [ro_cut x.p (win x) (c := 8) (by lia)]
        xsep hm
      refine X86WP.Mech.wpS_callR' (x := (⟨x.p + BitVec.ofNat 64 (8 + n), ((win x).drop (8 + n)).take (x.m - (8 + n)),
        (Kraken.Labels.label! "pn_blob__lits").toBitVec + 8#64, lit1⟩ : Lit.Args)) (F := ?frame3) (D := G)
        (by xtgt) hlit ?l_room ?l_D ?l_mem ?l_al ?l_df ?l_args ?l_ret ?l_end ?l_acc ?l_stk
      case l_room => exact hdL
      case l_D => lia
      case l_mem =>
        simp only [Lit.litC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, dat]
        rw [ro_cut3 x.p (win x) (c := 8 + n) (d := x.m - (8 + n)) (by lia), lits_split]
        xent
      case l_al => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case l_df => rfl
      case l_args =>
        refine ⟨?_, ?_, by simp only [List.length_take]; lia, by rfl, by rfl,
          by show lit1.length < 2 ^ 32; decide⟩
        · show s2.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (8 + n)
          rw [hrdx', off_add]
        · show s.regs.rsi.toBitVec = x.p + BitVec.ofNat 64 (8 + n) +
            BitVec.ofNat 64 (((win x).drop (8 + n)).take (x.m - (8 + n))).length
          rw [List.length_take, List.length_drop, hwl, Nat.min_eq_left (by lia), off_sub _ hnm, hsi]
      case l_acc =>
        refine ⟨?_, ?_⟩
        · show X86WP.RdOK (x.p + BitVec.ofNat 64 (8 + n)) (((win x).drop (8 + n)).take (x.m - (8 + n))).length
          rw [List.length_take, List.length_drop, hwl, Nat.min_eq_left (by lia)]
          exact hrL.sub (8 + n) _ (by lia)
        · show X86WP.RdOK ((Kraken.Labels.label! "pn_blob__lits").toBitVec + 8#64) lit1.length
          exact hrlit.sub 8 13 (by decide)
      case l_stk => exact stk_room hrG hwG hdL (by lia)
      case l_end =>
        intro ra' a' s' hends hm'
        exact X86WP.Runs.done (Or.inl (blob_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
          (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
      case l_ret =>
        intro s3 hres
        obtain ⟨hT1, hrax1, -⟩ := hres
        have hT1' : lit1 <+: ((win x).drop (8 + n)).take (x.m - (8 + n)) := hT1
        have hrax1' : s3.regs.rax.toBitVec = x.p + BitVec.ofNat 64 (8 + n) + 13#64 := hrax1
        obtain ⟨h13m, h1⟩ := take_of_prefix hT1'
        have h13m' : 13 ≤ x.m - (8 + n) := h13m
        have h1' : ((win x).drop (8 + n)).take 13 = lit1 := h1
        obtain ⟨hhdr, hlines⟩ := hdr_ok h0' hnL' hlf' hp h1'
        have hr840 : X86WP.RdOK (s.regs.r14.toBitVec + 840#64) 8 := heacc.1
        simp only [EnvCells]
        xrun hk
        xcut (.loop v (8 + n + 13) x.st x.w x.e #[] [])
        · refine ⟨?_, ?_, h14, h15, rfl, hkept, hrG, hwG, hrF, hwF, hsi, rfl, rfl, ?_, hend, hrL, hrlit, hstore, hsenv,
            heok, ⟨rfl, rfl, rfl, rfl, rfl⟩, WGrow2.refl _, hwacc, heacc, ⟨by simp, fun j hj => absurd hj (by simp)⟩,
            fun j hj => absurd hj (by simp), rfl, hhdr, hv, hlines, by lia, Store.Ext.refl _,
            fresh_refl _ _, ConLecheX86.F2.Prove.Pins.WGeo.refl _, id⟩
          · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
            rw [BitVec.sub_add_cancel, hsp]
          · show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
            ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          · show s3.regs.rax.toBitVec = x.p + BitVec.ofNat 64 (8 + n + 13)
            rw [hrax1', off_add]
        · simp only [Lit.litC] at hm
          have q40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
          have q8 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have q16 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have q24 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have q32 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          simp only [frm, dat, EnvCells, q40, q8, q16, q24, q32]
          rw [ro_cut3 x.p (win x) (c := 8 + n) (d := x.m - (8 + n)) (by lia), lits_split]
          xsep hm
        · simp

set_option maxHeartbeats 4000000 in
/-- **A line that `pn_entry` reads**, its slot written. -/
theorem r_any {k dE : Nat} (hk : XInfixAt code k) (G : Nat) (hD : G + 40 < 2 ^ 64) (hdE : 8 + dE ≤ G)
    (hent : pnEntryC.Meets dE (Kraken.Labels.label! "pn_entry"))
    (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) (.any g) := by
  xenter hk
  obtain ⟨Rt, c, st, w, e, tab, pre⟩ := g
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
    heok, hkb, hwg, hwacc, heacc, htmp, htd, hepre, hhdr, hR, hlines, hcm, hext, hfr, hgeo, hpads⟩, hlt⟩ := hpre
  dsimp only at *
  have hm16 : x.m + 16 ≤ x.L.length := hend.1
  have hL64 : x.L.length < 2 ^ 64 := hend.2.2
  have hwl : (win x).length = x.m + 16 := win_length hend
  have hwlf : (win x)[x.m]? = some 0x0A#8 := win_lf hend
  simp only [frm]
  xrun hk
  refine X86WP.Mech.wpS_callR' (x := (⟨x.p + BitVec.ofNat 64 c, (win x).drop c, tab.size, st, w, x.anonH, x.lzH,
    e, tab⟩ : EntArgs)) (F := ?frame) (D := G)
    (by xtgt) hent ?e_room ?e_D ?e_mem ?e_al ?e_df ?e_args ?e_ret ?e_end ?e_acc ?e_stk
  case e_room => exact hdE
  case e_D => lia
  case e_mem =>
    simp only [pnEntryC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, dat]
    rw [ro_cut x.p (win x) (c := c) (by lia)]
    xent
  case e_al => exact hal
  case e_df => exact hdf
  case e_args =>
    refine ⟨?_, ?_, lineInv_win hwl hwlf (by lia) hcm, hstore, hsenv, heok, htmp, rfl, htd⟩
    · show s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c
      exact hbx
    · show s.regs.r13.toBitVec.toNat = tab.size
      rw [h13, BitVec.toNat_ofNat]
      lia
  case e_acc =>
    refine ⟨?_, hwacc, heacc⟩
    show X86WP.RdOK (x.p + BitVec.ofNat 64 c) ((win x).drop c).length
    rw [List.length_drop, hwl]
    exact hrL.sub c _ (by lia)
  case e_stk => exact stk_room hrG hwG hdE (by lia)
  case e_end =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (blob_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case e_ret =>
    intro s1 _
    simp only [pnEntryC]
    refine wpS_open3 (fun st' w' e' hφ => ?_)
    obtain ⟨⟨n, en, hv, hrd, hnL, hlf, hentH, hh32, htd', hrax, hrdx⟩, hso', hsenv', hwg', hwacc', heok', hkeep, hext', hfr', hgeo', hpads'⟩ := hφ
    have hrax' : s1.regs.rax.toBitVec = slotOf hv := hrax
    have hrdx' : s1.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 c + BitVec.ofNat 64 n := hrdx
    have hnL' : n ≤ ((win x).drop c).length := hnL
    have hlf' : 0x0A#8 ∉ ((win x).drop c).take n := hlf
    have hcn : c + n ≤ x.m := le_m_of_noLF hwlf hcm hlf'
    have hwacc'' : WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec w' := hwacc'
    refine X86WP.wpS_conseq (M' := Satisfies
        (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w' e'))
      (fun m hm => ?_) ?_
    · simp only [callEntry, Reg64s.get64, Reg64s.set64] at hm
      simp only [frm, dat]
      rw [ro_cut x.p (win x) (c := c) (by lia)]
      xsep hm
    have hW' : e'.W = x.e.W := hkeep.1.trans hkb.1
    have htl : e'.scr.tmp.length = 131072 := heok'.1.2
    have hea : (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 - (e'.W + 32768#64)).toNat = 8 * tab.size := by
      rw [h12, h13, hW', ConLecheX86.WordArrays.ofNat_mul8, BitVec.add_comm (x.e.W + 32768#64),
        BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      lia
    have hwT : X86WP.WrOK (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64) 8 := by
      rw [h12, h13, ← hkb.1]
      exact heacc.2.2.1.word (by rw [BitVec.toNat_ofNat]; lia)
    have hwr : X86WP.MemWr
        (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w' e'))
        (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64) .W64 s1.regs.rax.toBitVec
        (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w'
          (setTmp e' tab.size (slotOf hv)))) := by
      refine ConLecheX86.Prove.Store.MemWr.weaken (ConLecheX86.Prove.Store.MemWr.of_words64_in
        (a := e'.W + 32768#64) (ws := e'.scr.tmp)
        (by simp only [frm, dat, EnvCells, ScratchCells]; xent) hea (by lia) (by rw [htl]; lia)) ?_
      intro m hm
      rw [show 8 * tab.size / 8 = tab.size by lia, hrax'] at hm
      simp only [frm, dat, EnvCells, ScratchCells, setTmp]
      xsep hm
    have heok'' : EnvOK (setTmp e' tab.size (slotOf hv)) :=
      ⟨⟨heok'.1.1, by simp only [setTmp, List.length_set]; exact htl⟩, heok'.2.1, heok'.2.2.1, heok'.2.2.2⟩
    have hkb'' : EnvKeepB x.e (setTmp e' tab.size (slotOf hv)) :=
      ⟨hkeep.1.trans hkb.1, hkeep.2.2.1.trans hkb.2.1, hkeep.2.2.2.1.trans hkb.2.2.1, hkeep.2.2.2.2.1.trans hkb.2.2.2.1,
        hkeep.2.2.2.2.2.trans hkb.2.2.2.2⟩
    have heacc'' : EnvAcc s.regs.r14.toBitVec (setTmp e' tab.size (slotOf hv)) :=
      envAcc_of heacc hkeep.1 hkeep.2.2.1 hkeep.2.2.2.2.2
    have htmp'' : TmpOK (setTmp e' tab.size (slotOf hv)).scr.tmp (tab.push hv) :=
      TmpOK.push (by rw [hkeep.2.1]; exact htmp) hlt htl hh32
    xrun hk stops ["pn_blob__next"]
    xcut (.next ⟨Rt, c, st, w, e, tab, pre⟩ n en hv st' w' (setTmp e' tab.size (slotOf hv)))
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, ?_, hend, hrL, hrlit, hso',
          hsenv', heok'', hkb'', hwg.trans hwg', hwacc'', heacc'', htmp'', hepre, hrd, hlf', hentH, hhdr, hR, hlines,
          hcn, hext.trans hext', fresh_transW hfr hstore hext' hwg' hfr', hgeo.trans hgeo', fun hz => hpads' (hpads hz)⟩, htd', hlt⟩
      show s1.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c + n)
      rw [hrdx', off_add]
    · exact hm
    · show 16 * (131072 - tab.size) + 2 < 16 * (131072 - tab.size) + 4; lia

/-- The two halves of a slot of an expression. -/
theorem slot_halves {h : Nat} (hh : h < 2 ^ 32) (v0 : BitVec 64) {y : BitVec 32} (hy : y = BitVec.ofNat 32 h) :
    (3#32 ++ (v0.extractLsb' 32 32 ++ y).extractLsb' 0 32 : BitVec 64) = slotOf (.e h) := by
  subst hy
  show _ = ConLecheX86.Prove.Store.pack h 3
  apply BitVec.eq_of_toNat_eq
  have app : ∀ {n m : Nat} (x : BitVec n) (y : BitVec m), (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := fun x y => by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [app, BitVec.extractLsb'_toNat, app, ConLecheX86.Prove.Store.pack, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  lia

set_option maxHeartbeats 4000000 in
/-- **A short line's slot**, written as two halves. -/
theorem r_made {k : Nat} (hk : XInfixAt code k) (G : Nat)
    (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG) (n : Nat) (en : PEnt) (h : Handle) (st' : Store) (w' : WholeImg2) (e' : Env) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) (.made g n en h st' w' e') := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
    heok, hkb, hwg, hwacc, heacc, htmp, hrest⟩, htd, hlt, hh, hax⟩ := hpre
  have htl : e'.scr.tmp.length = 131072 := heok.1.2
  have ha : s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 = (e'.W + 32768#64) + BitVec.ofNat 64 (8 * g.tab.size) := by
    rw [h12, h13, ← hkb.1, ConLecheX86.WordArrays.ofNat_mul8]
  have ha4 : s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 + 4#64 = (e'.W + 32768#64) + BitVec.ofNat 64 (8 * g.tab.size + 4) := by rw [ha]; exact off_add _ _ 4
  have k0 : (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 - (e'.W + 32768#64)).toNat = 8 * g.tab.size := by
    rw [ha, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; lia
  have k4 : (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 + 4#64 - (e'.W + 32768#64)).toNat = 8 * g.tab.size + 4 := by
    rw [ha4, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; lia
  have o0 : X86WP.WrOK (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64) 4 := by rw [ha]; exact heacc.2.2.1.sub (8 * g.tab.size) 4 (by lia)
  have o4 : X86WP.WrOK (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 + 4#64) 4 := by rw [ha4]; exact heacc.2.2.1.sub (8 * g.tab.size + 4) 4 (by lia)
  obtain ⟨v1, hv1⟩ : ∃ v1 : BitVec 64, v1 = (e'.scr.tmp.getD g.tab.size 0#64).extractLsb' 32 32 ++ BitVec.setWidth 32 s.regs.rax.toBitVec := ⟨_, rfl⟩
  have hw0 : X86WP.MemWr (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R w' e')) (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64) .W32
      (BitVec.setWidth 32 s.regs.rax.toBitVec) (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R w' (setTmp e' g.tab.size v1))) := by
    refine ConLecheX86.Prove.Store.MemWr.weaken (ConLecheX86.Prove.Store.MemWr.of_words64_in_lo32 (a := e'.W + 32768#64) (ws := e'.scr.tmp)
      (by simp only [frm, dat, EnvCells, ScratchCells]; xent) k0 (by lia) (by rw [htl]; lia)) ?_
    intro m hm
    rw [show 8 * g.tab.size / 8 = g.tab.size by lia, ← hv1] at hm
    simp only [frm, dat, EnvCells, ScratchCells, setTmp]
    xsep hm
  have hset : (e'.scr.tmp.set g.tab.size v1).set g.tab.size (slotOf (.e h)) = e'.scr.tmp.set g.tab.size (slotOf (.e h)) := List.set_set ..
  have hget : (e'.scr.tmp.set g.tab.size v1).getD g.tab.size 0#64 = v1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [htl]; lia)]; rfl
  have hsl : (3#32 ++ v1.extractLsb' 0 32 : BitVec 64) = slotOf (.e h) := by rw [hv1]; exact slot_halves hh _ hax
  have hw4 : X86WP.MemWr (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R w' (setTmp e' g.tab.size v1)))
      (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 + 4#64) .W32 3#32
      (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R w' (setTmp e' g.tab.size (slotOf (.e h))))) := by
    refine ConLecheX86.Prove.Store.MemWr.weaken (ConLecheX86.Prove.Store.MemWr.of_words64_in_hi32 (a := e'.W + 32768#64) (ws := e'.scr.tmp.set g.tab.size v1)
      (by simp only [frm, dat, EnvCells, ScratchCells, setTmp]; xent) k4 (by lia) (by rw [List.length_set, htl]; lia)) ?_
    intro m hm
    rw [show (8 * g.tab.size + 4) / 8 = g.tab.size by lia, hget, hsl, hset] at hm
    simp only [frm, dat, EnvCells, ScratchCells, setTmp]
    xsep hm
  have heok'' : EnvOK (setTmp e' g.tab.size (slotOf (.e h))) := ⟨⟨heok.1.1, by simp only [setTmp, List.length_set]; exact htl⟩, heok.2.1, heok.2.2.1, heok.2.2.2⟩
  have htmp'' : TmpOK (setTmp e' g.tab.size (slotOf (.e h))).scr.tmp (g.tab.push (.e h)) := TmpOK.push htmp hlt htl hh
  xrun hk stops ["pn_blob__next"]
  xcut (.next g n en (.e h) st' w' (setTmp e' g.tab.size (slotOf (.e h))))
  · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv, heok'', hkb, hwg, hwacc, envAcc_of heacc rfl rfl rfl, htmp'', hrest⟩, htd, hlt⟩
  · exact hm
  · show 16 * (131072 - g.tab.size) + 2 < 16 * (131072 - g.tab.size) + 3; lia

set_option maxHeartbeats 4000000 in
/-- **Behind a line**: `,` and LF, the next line; no comma, the close; a comma alone or the end behind it, a give-up. -/
theorem r_next {k : Nat} (hk : XInfixAt code k) (G : Nat)
    (x : BlobArgs) (hnw : x.p.toNat + x.m + 16 ≤ 2 ^ 64) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG) (n : Nat) (en : PEnt) (hv : HVal) (st' : Store) (w' : WholeImg2) (e' : Env) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) (.next g n en hv st' w' e') := by
  xenter hk
  obtain ⟨Rt, c, st, w, e, tab, pre⟩ := g
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
    heok, hkb, hwg, hwacc, heacc, htmp, hepre, hrd, hlf, hentH, hhdr, hR, hlines, hcn, hext, hfr, hgeo, hpads⟩, htd, hlt⟩ := hpre
  dsimp only at *
  have hL64 : x.L.length < 2 ^ 64 := hend.2.2
  have hwl : (win x).length = x.m + 16 := win_length hend
  have hnL : n ≤ ((win x).drop c).length := by rw [List.length_drop, hwl]; lia
  have h13' : s.regs.r13.toBitVec + 1#64 = BitVec.ofNat 64 (tab.size + 1) := by rw [h13, BitVec.ofNat_add_ofNat]
  have l2 : X86WP.MemRd (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w' e')) s.regs.rbx.toBitVec .W16
      (wordOfBytes .W16 (((win x).drop (c + n)).take 2)) :=
    rd_at (a := x.p) (L := win x) (c + n) .W16 (by simp only [frm, dat]; xent) (by simp only [Width.bytes]; lia) hbx
  have l1 : X86WP.MemRd (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w' e')) s.regs.rbx.toBitVec .W8
      (wordOfBytes .W8 (((win x).drop (c + n)).take 1)) :=
    rd_at (a := x.p) (L := win x) (c + n) .W8 (by simp only [frm, dat]; xent) (by simp only [Width.bytes]; lia) hbx
  have r2 : X86WP.RdOK s.regs.rbx.toBitVec 2 := by rw [hbx]; exact hrL.sub (c + n) 2 (by lia)
  have r1 : X86WP.RdOK s.regs.rbx.toBitVec 1 := by rw [hbx]; exact hrL.sub (c + n) 1 (by lia)
  xrun hk stops ["pn_blob__entry", "pn_blob__close"]
  ·
    have e2 := wob_take (w := .W16) (L := (win x).drop (c + n)) (c := lit2) rfl (by rw [List.length_drop]; show 2 ≤ _; lia) (Eq.trans ‹_ = 2604#16› (by decide))
    have h2' : (((win x).drop c).drop n).take 2 = lit2 := by rw [List.drop_drop]; exact e2
    have hcomma := entry_comma hrd hnL hlf h2'
    have hl2 := linesAt_append hlines hcomma.2
    rw [List.cons_append, ← Nat.add_assoc] at hl2
    have hbh : s.regs.rbx.toBitVec + 2#64 = x.p + BitVec.ofNat 64 (c + n + 2) := by rw [hbx]; exact off_add _ _ 2
    have hne : c + n ≠ x.m := fun e => by
      have h0 : ((win x).drop (c + n)).take 1 = [0x2C#8] := by
        have := congrArg (List.take 1) e2
        rwa [List.take_take] at this
      have h1 := take1_of_lt (L := win x) (off := c + n) (by lia)
      rw [h0] at h1
      have h2 := win_lf hend
      rw [← e, List.getElem?_eq_getElem (by lia)] at h2
      rw [← (List.singleton_inj.1 h1)] at h2
      exact absurd h2 (by decide)
    have hle : c + n + 2 ≤ x.m := by
      have h' := ‹BitVec.ult _ _ = false›
      rw [hbh, hbp] at h'
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat] at h'
      lia
    xcut (.loop Rt (c + n + 2) st' w' e' (tab.push hv) (pre ++ [line ((win x).drop c)]))
    · refine ⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, ?_, hbh, hend, hrL, hrlit, hstore,
        hsenv, heok, hkb, hwg, hwacc, heacc, htmp, htd, entriesPre_snoc hcomma.1 hepre hentH, hhdr, hR, hl2, hle, hext, hfr, hgeo, hpads⟩
      show s.regs.r13.toBitVec + 1#64 = BitVec.ofNat 64 (tab.push hv).size
      rw [Array.size_push, h13']
    · exact hm
    · rw [Array.size_push]; lia
  ·
    xend
    exact blob_end (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (any_of (by simp only [frm]; xent) hm)
  ·
    xend
    exact blob_end (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (any_of (by simp only [frm]; xent) hm)
  ·
    xcut (.close Rt c n st st' w' e' tab hv en pre)
    · exact ⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13', hbx, hend, hrL, hrlit, hstore, hsenv, heok, hkb, hwg, hwacc, heacc, htmp, hepre, hrd, hlf, hentH, hhdr, hR,
        hlines, hcn, hext, hfr, hgeo, hpads⟩
    · exact hm
    · lia

set_option maxHeartbeats 4000000 in
theorem r_close {k dL : Nat} (hk : XInfixAt code k) (G : Nat) (hD : G + 40 < 2 ^ 64) (hdL : 8 + dL ≤ G)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (Rt c0 n : Nat) (st0 st : Store) (w : WholeImg2)
    (e : Env) (tab0 : Array HVal) (hv : HVal) (en : PEnt) (pre : Lines) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) (.close Rt c0 n st0 st w e tab0 hv en pre) := by
  xenter hk
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
    heok, hkb, hwg, hwacc, heacc, htmp, hepre, hrd, hlf, hentH, hhdr, hR, hlines, hcn, hext, hfr, hgeo, hpads⟩ := hpre
  have hm16 : x.m + 16 ≤ x.L.length := hend.1
  have hL64 : x.L.length < 2 ^ 64 := hend.2.2
  have hwl : (win x).length = x.m + 16 := win_length hend
  have hnL : n ≤ ((win x).drop c0).length := by rw [List.length_drop, hwl]; lia
  have htab : tab0.size + 1 ≤ 131072 := by have := htmp.1; rw [Array.size_push] at this; exact this
  simp only [frm]
  xrun hk
  refine X86WP.Mech.wpS_callR' (x := (⟨x.p + BitVec.ofNat 64 (c0 + n),
    ((win x).drop (c0 + n)).take (x.m - (c0 + n)), (Kraken.Labels.label! "pn_blob__lits").toBitVec + 23#64,
    lit3⟩ : Lit.Args)) (F := ?frame) (D := G)
    (by xtgt) hlit ?c_room ?c_D ?c_mem ?c_al ?c_df ?c_args ?c_ret ?c_end ?c_acc ?c_stk
  case c_room => exact hdL
  case c_D => lia
  case c_mem =>
    simp only [Lit.litC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, dat]
    rw [ro_cut3 x.p (win x) (c := c0 + n) (d := x.m - (c0 + n)) (by lia), lits_split]
    xent
  case c_al => exact hal
  case c_df => exact hdf
  case c_args =>
    refine ⟨hbx, ?_, by simp only [List.length_take]; lia, by rfl, by rfl, by show lit3.length < 2 ^ 32; decide⟩
    show s.regs.rbp.toBitVec = x.p + BitVec.ofNat 64 (c0 + n) +
      BitVec.ofNat 64 (((win x).drop (c0 + n)).take (x.m - (c0 + n))).length
    rw [List.length_take, List.length_drop, hwl, Nat.min_eq_left (by lia), off_sub _ hcn, hbp]
  case c_acc =>
    refine ⟨?_, ?_⟩
    · show X86WP.RdOK (x.p + BitVec.ofNat 64 (c0 + n)) (((win x).drop (c0 + n)).take (x.m - (c0 + n))).length
      rw [List.length_take, List.length_drop, hwl, Nat.min_eq_left (by lia)]
      exact hrL.sub (c0 + n) _ (by lia)
    · show X86WP.RdOK ((Kraken.Labels.label! "pn_blob__lits").toBitVec + 23#64) lit3.length
      exact hrlit.sub 23 4 (by decide)
  case c_stk => exact stk_room hrG hwG hdL (by lia)
  case c_end =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (blob_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
      hends.2.2.2.1 (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case c_ret =>
    intro s3 hres
    obtain ⟨hT3, hrax3, -⟩ := hres
    have hT3' : lit3 <+: ((win x).drop (c0 + n)).take (x.m - (c0 + n)) := hT3
    have hrax3' : s3.regs.rax.toBitVec = x.p + BitVec.ofNat 64 (c0 + n) + 4#64 := hrax3
    obtain ⟨h4m, h4⟩ := take_of_prefix hT3'
    have h3' : (((win x).drop c0).drop n).take 4 = lit3 := by rw [List.drop_drop]; exact h4
    have hlast := entry_last hrd hnL hlf h3'
    refine X86WP.wpS_conseq (M' := Satisfies
        (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w e))
      (fun m hm => ?_) ?_
    · simp only [Lit.litC, Reg64s.get64] at hm
      simp only [frm, dat]
      rw [ro_cut3 x.p (win x) (c := c0 + n) (d := x.m - (c0 + n)) (by lia), lits_split]
      xsep hm
    have hrR : X86WP.MemRd (Satisfies
        (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w e))
        s.regs.rsp.toBitVec .W64 (BitVec.ofNat 64 Rt) := MemRd.of_pts64 (by simp only [frm]; xent)
    have hrR' : X86WP.RdOK s.regs.rsp.toBitVec 8 := hrF.within (by simp)
    xrun hk
    · xend
      simp only [frm] at hm
      exact blob_end (Or.inr (Or.inr rfl)) h14 h15 rfl hkept (any_of (by xent) hm)
    · have hRlt : Rt < tab0.size + 1 := by
        have h' : (BitVec.ofNat 64 Rt).ult s.regs.r13.toBitVec = true := by assumption
        have h19 : (10 : Nat) ^ 19 < 2 ^ 64 := by decide
        simp only [BitVec.ult, decide_eq_true_eq, h13, BitVec.toNat_ofNat] at h'
        lia
      have hRs : Rt < (tab0.push hv).size := by rw [Array.size_push]; exact hRlt
      have hea : s.regs.r12.toBitVec + BitVec.ofNat 64 Rt * 8#64 = (e.W + 32768#64) + BitVec.ofNat 64 (8 * Rt) := by
        rw [h12, ← hkb.1, ConLecheX86.WordArrays.ofNat_mul8]
      have hrdT : X86WP.MemRd (Satisfies
          (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w e))
          (s.regs.r12.toBitVec + BitVec.ofNat 64 Rt * 8#64) .W64 (e.scr.tmp.getD Rt 0#64) :=
        rd_word (a := e.W + 32768#64) (ws := e.scr.tmp) (by simp only [frm, dat, EnvCells, ScratchCells]; xent) Rt
          (by rw [heok.1.2]; lia) hea
      have hrT' : X86WP.RdOK (s.regs.r12.toBitVec + BitVec.ofNat 64 Rt * 8#64) 8 := by
        rw [hea]; exact X86WP.RdOK.of_wr (heacc.2.2.1.sub (8 * Rt) 8 (by lia))
      have hsl : e.scr.tmp.getD Rt 0#64 = slotOf (tab0.push hv)[Rt] := (htmp.2 Rt hRs).1
      have hh32 := (htmp.2 Rt hRs).2
      have hso := Ref.sortOf_le (tab0.push hv)[Rt]
      xrun hk
      · xend
        simp only [frm] at hm
        exact blob_end (Or.inr (Or.inr rfl)) h14 h15 rfl hkept (any_of (by xent) hm)
      · have hsrt : e.scr.tmp.getD Rt 0#64 >>> 32 = 3#64 := by assumption
        rw [hsl, slotOf, Ref.pack_shr hh32 hso] at hsrt
        have hsort : sortOf (tab0.push hv)[Rt] = 3 := by
          have := congrArg BitVec.toNat hsrt
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
          lia
        simp only [frm]
        xrun hk
        xend
        have hes := entriesL_of_pre_last hepre hlast.1 hentH
        have hget := getEH_of_sort hRs hsort
        obtain ⟨xs, xs1, hh1, hh2, hh3⟩ := hhdr
        obtain ⟨bl, hreads, hbH⟩ := blobF_reads hh1 hh2 hh3 hes hget
        have hl := linesAt_append hlines hlast.2
        have hls : (line (win x) :: pre) ++ [line ((win x).drop c0), lit "]}"] =
            line (win x) :: (pre ++ [line ((win x).drop c0)]) ++ [lit "]}"] := by simp
        rw [hls, ← Nat.add_assoc] at hl
        have hL : LinesAt x.L (c0 + n + 4) (line (win x) :: (pre ++ [line ((win x).drop c0)]) ++ [lit "]}"]) :=
          linesAt_of_win hl (by lia) hm16
        have h4le : c0 + n + 4 ≤ x.m := by
          have h3l : lit3.length = 4 := by decide
          lia
        rw [h14, h15] at hm
        refine blob_ret (r := s.regs.rsp.toBitVec) st w e hD hm16 hsp rfl rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨⟨c0 + n + 4, _, bl, hdlOf (tab0.push hv)[Rt], h4le, hL, hreads, hbH, ?_, ?_⟩, hstore, hsenv, hwg,
            by rw [← h14, ← h15]; exact hwacc, heok, hkb, hext, hfr, hgeo, hpads⟩ hm
        · show BitVec.setWidth 64 (BitVec.setWidth 32 (e.scr.tmp.getD Rt 0#64)) = _
          rw [hsl, slotOf, Ref.pack_low hh32 hso]
        · show s3.regs.rax.toBitVec = _
          rw [hrax3', off_add]

end ConLecheX86.F2.Prove.PinsC16.Blob
