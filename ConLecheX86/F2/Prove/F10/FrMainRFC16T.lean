import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.F2.Prove.F10.FrMainREC16
import ConLecheX86.F2.Prove.F10.FrMainTwinC16
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.PgView

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16 ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F1.PsView (nilBytes LineAt LinesAt)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs biInitC BiCells NameW2)
open ConLecheX86.Prove.F10.BiInit (HCells RoCells HRel boolW)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec nflag KeyFlags)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.F2.Prove.F10.PrepC16 (prPrepC)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.F2.Prove.F10.FrMainC16.Twin
open_if_ns ConLecheX86.Prove.F10.FrMainC16.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.F2.Prove.F10.FrMain (b0 b1 b1f b2 b3 code)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.FarMem

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_flag' {T : BiTabs} {F : RestFam} {room : Room} {H : HoistSpec} {HK : H.Img → H.Img → Prop} {preB : List (BitVec 8)} {k : Nat}
    (hk : XInfixAt code k) (D dr dp : Nat) (hD : D + 16 < 2 ^ 64) (hdr : dr ≤ D) (hdp : dp ≤ D)
    (hrs : (ConLecheX86.F2.Prove.F1.Gap.frResetG (frV T)).Meets dr (Kraken.Labels.label! "fr_reset_ids"))
    (hpa : ∀ pre, (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.F1.Gap.frParseF (frV T) (F.view pre) room)).Meets dp (Kraken.Labels.label! "fr_parse"))
    (hstream : StreamInOK room) (hrestart : FRestart F)
    (x : Args T F H) (R : SepProp) (ra : Int64) (t : MachineData) (g : G1 T F) :
    (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.cutsT room preB D x R ra t).Region ((ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT T F room H preB HK).Outcome (D + 16) x R ra t) (.flag g) := by
  xenter hk
  obtain ⟨hcom, hM, hrax, hrcx, hjs, hks⟩ := hpre
  have hcom0 := hcom
  have hM0 := hM
  obtain ⟨hsp, hal, hsaved, hdf, hkept, hstk, hret8, hargs, hacc, hD'⟩ := hcom
  obtain ⟨hrun, hs0, hst0, hpok, hpacc, hhr, hn5, hsz5, hdec, hnm, hkp⟩ := hM
  obtain ⟨hbok, hbfl, hroom, hd0, hF0, hpl, hil, hoc, hneeds⟩ := hargs
  obtain ⟨hbacc, hia, hda, hfa, htr, htw, hnil, hpra, hprl, hina, hoa, hha, hpnl, hrd⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hio, ⟨hvo, hflo, he2o, hc3o, hdzo⟩, ⟨⟨hdo, hwo⟩, hfo⟩⟩ := hpok
  obtain ⟨hsa, hva, hia1, ⟨hda1, hfa1⟩⟩ := hpacc
  have hS := hda1.1
  have hDw : WrOK (F.d g.wi).db (8 * (F.d g.wi).dw.length) := hda1.2.1
  have hdl : (F.d g.wi).dw.length = 4 * (F.d g.wi).cap := hdo.dlen
  have hcap : (F.d g.wi).n ≤ (F.d g.wi).cap := hdo.nle
  have hs' : s = { s with regs := { s.regs with
      rax := ⟨(F.d g.wi).db + BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat)⟩ } } := by
    rw [← hrax]
  simp only [ConLecheX86.Prove.F10.FrMainC16.fr, body, BiCells, HCells, RoCells, StoreCells2, IdCells, DeclCells, Fixed, OrderCells, ConLecheX86.F2.Prove.F1.Gap.GapCells]
  refine wpS_congr hs' ?_
  generalize hb : (F.d g.wi).db = b at hDw ⊢
  conv => enter [1]; unfold b1f
  apply wpS_label
  xstep 1
  have hc6 : s.regs.rcx.toBitVec.toNat < g.p1.decls.size := by omega
  have i1 : (b + BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat) + 8#64 - b).toNat / 8 =
      4 * s.regs.rcx.toBitVec.toNat + 1 := by
    have e : b + BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat) + 8#64 - b =
        BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat + 8) := by
      rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat) = X; bv_omega
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have i1' : (BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat) + 8#64).toNat / 8 =
      4 * s.regs.rcx.toBitVec.toNat + 1 := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have i1'' : ((BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat)).toNat + 8) / 8 =
      4 * s.regs.rcx.toBitVec.toNat + 1 := by
    rw [BitVec.toNat_ofNat]; omega
  have i1m : ((BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat)).toNat + 8) % 8 = 0 := by
    rw [BitVec.toNat_ofNat]; omega
  simp only [i1, i1', i1'', i1m, Nat.mul_zero, BitVec.ushiftRight_zero]
  have hrdx : BitVec.setWidth 64 (BitVec.setWidth 32 ((F.d g.wi).dw.getD (4 * s.regs.rcx.toBitVec.toNat + 1) 0#64)) =
      BitVec.ofNat 64 (ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) s.regs.rcx.toBitVec.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ConLecheX86.Prove.F10.FrMainC16.w1name]
    try omega
  rw [hrdx]
  have hlive0 : ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) s.regs.rcx.toBitVec.toNat + ConLecheX86.F2.Model.Layout.NW_NAME ≤ g.img.us.length :=
    w1name_live hdo hio.st hc6 (hks _ hc6 (Nat.le_refl _))
      (hdec _ (Array.getElem_mem_toList hc6))
  have hlive : ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) s.regs.rcx.toBitVec.toNat + 6 ≤ g.img.us.length := nw_name_eq ▸ hlive0
  have hnm32 : ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) s.regs.rcx.toBitVec.toNat < 2 ^ 32 := by
    unfold ConLecheX86.Prove.F10.FrMainC16.w1name; exact Nat.mod_lt _ (by decide)
  have i2 := ConLecheX86.F2.Prove.F10.FrMainFlagRead.addr4 s.regs.r15.toBitVec
    (ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) s.regs.rcx.toBitVec.toNat) 20 hnm32 (by decide)
  have i2' : (BitVec.ofNat 64 (ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) s.regs.rcx.toBitVec.toNat) * 4#64 + 20#64).toNat =
      4 * ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) s.regs.rcx.toBitVec.toNat + 20 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  generalize hnmq : ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) s.regs.rcx.toBitVec.toNat = nm at hlive hnm32 i2 i2' ⊢
  have hnmT : (BitVec.ofNat 64 nm).toNat = nm := by rw [BitVec.toNat_ofNat]; omega
  have j1 : (4 * nm + 20) / 4 = nm + 5 := by omega
  have j2 : (4 * nm + 20) % 4 = 0 := by omega
  have hAw : RdOK s.regs.r15.toBitVec (4 * g.img.us.length) := hsa.2.1
  have hF32 : nflag g.img.us nm < 32 := by unfold nflag; exact Nat.mod_lt _ (by decide)
  have hc32 : (BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32).toNat = s.regs.rcx.toBitVec.toNat + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hc64 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32)).toNat =
      s.regs.rcx.toBitVec.toNat + 1 := by
    rw [BitVec.toNat_setWidth, hc32]; omega
  xrun hk
  ·
    rename_i hfeq hne5
    simp only [i2, i2', j1, j2, Nat.reduceMul, ConLecheX86.F2.Prove.F10.FrMainFlagRead.ra_flag_u0, ConLecheX86.F2.Prove.F10.FrMainFlagRead.ra_flag_u, hnmT] at hfeq
    have hfl : nflag g.img.us nm = s.regs.rcx.toBitVec.toNat + 1 := by
      have := congrArg BitVec.toNat hfeq
      rw [hc32, BitVec.toNat_ofNat] at this; unfold nflag; omega
    have hn5' : s.regs.rcx.toBitVec.toNat + 1 ≠ 5 := by
      intro h
      have e : BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32 = 5#32 := by
        apply BitVec.eq_of_toNat_eq; rw [hc32, h]; rfl
      simp [e] at hne5
    xcut (.key g)
    · refine ⟨hcom0, hM0, ?_, ?_, ?_, ?_⟩
      · rw [hc64, ← hb]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [hc64]; omega
      · rw [hc64]; intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact hjs j hj
        · subst hj; rw [hnmq]; exact hfl
      · rw [hc64]; intro j hj hjc
        exact hks j hj (Nat.lt_succ_iff.mp hjc)
    · simp only [ConLecheX86.Prove.F10.FrMainC16.fr, body, BiCells, HCells, RoCells, StoreCells2, IdCells, DeclCells, Fixed, OrderCells, ConLecheX86.F2.Prove.F1.Gap.GapCells]
      rw [hb]
      xsep hm
    · rw [hc64]; omega
  ·
    rename_i hfeq h5'
    simp only [i2, i2', j1, j2, Nat.reduceMul, ConLecheX86.F2.Prove.F10.FrMainFlagRead.ra_flag_u0, ConLecheX86.F2.Prove.F10.FrMainFlagRead.ra_flag_u, hnmT] at hfeq
    have hfl : nflag g.img.us nm = s.regs.rcx.toBitVec.toNat + 1 := by
      have := congrArg BitVec.toNat hfeq
      rw [hc32, BitVec.toNat_ofNat] at this; unfold nflag; omega
    have hc4 : s.regs.rcx.toBitVec.toNat = 4 := by
      have := congrArg BitVec.toNat h5'
      rw [hc32, BitVec.toNat_ofNat] at this; omega
    have hchk : ∀ j < 5, nflag g.img.us (ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) j) = j + 1 := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < 4 + 1 from hj) with hj | hj
      · exact hjs j (by omega)
      · subst hj; rw [← hc4, hnmq]; exact hfl
    have hkeys : ∀ r ∈ g.p1.decls.toList, KeyOK r := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      have hj' : j < g.p1.decls.size := by rw [Array.length_toList] at hj; exact hj
      have := hks j hj' (by omega)
      simpa only [Array.getElem_toList] using this
    clear hfeq h5' i1 i2 j1 j2 hrdx
    rw [ConLecheX86.Prove.F10.FrMainC16.stk_split (s.regs.rsp.toBitVec - 8#64) hdr (by omega)]
    xrun hk
    have hdec1 : ∀ r ∈ g.p1.decls.toList, (g.p1.st.decD r).isSome := hdec
    xcallHe hrs with (⟨g.p1.st, g.img, g.vi, g.ids, g.gp⟩ : ConLecheX86.F2.Prove.F1.Gap.ResetArgsG (frV T)) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F1.Gap.frResetG, ConLecheX86.F2.Prove.F1.Gap.GCells, frV, IdCells, StoreCells2, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hacc => exact ⟨hsa, hva, hia1⟩
    case hstk => exact StackAt.mono hstk hdr (by omega)
    case hargs => exact ⟨hio.st, ⟨hvo, hflo, he2o, hc3o, hdzo⟩, ConLecheX86.F2.Prove.F1.Gap.ResetOK.of_gap hio hnm⟩
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, h14', h15', hdf', hk'⟩ := hends
      repeat (first
        | exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.fm_end' ha (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk') hm'))
        | replace hm' := any_absorb hm')
    case hret =>
      intro s2 _
      simp only [ConLecheX86.F2.Prove.F1.Gap.frResetG]
      refine ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun p2 => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun img2 => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun vi2 => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun ids2 =>
        ConLecheX86.Prove.F10.FrMainC16.fm_openP (fun hφ => ?_)))))
      obtain ⟨hst2, himg2, hv2, hgr2, hsa2, hva2, hia2, hidk2, hgp⟩ := hφ
      rw [show g.gp = false from hgp]
      have hdecl2 := startM_decls hst2
      simp only [frV, ConLecheX86.F2.Prove.F1.Gap.GCells, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hsa2 hva2 hv2 ⊢
      have e1 : s.regs.rsp.toBitVec - (8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 := rfl
      rw [e1]
      refine ConLecheX86.Prove.F10.FrMainC16.stk_swap (G := ?G2) (s.regs.rsp.toBitVec - 8#64) hdr hdp (by omega) ?hent2 ?_
      case hent2 => xent
      xrun hk
      xcallHe (hpa g.p1.decls) with
        (⟨⟨p2, ⟨img2, vi2, ids2, g.wi⟩, x.inA, x.inB, x.tb, x.pb, x.hpb⟩, .start, x.sm⟩ : ConLecheX86.F2.Prove.F1.Gap.FrArgsF (frV T) (F.view g.p1.decls)) (frame := F3)
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F1.PsLines2.withRd, ConLecheX86.F2.Prove.F1.Gap.frParseF, ConLecheX86.F2.Prove.F1.Gap.PCellsS, PCells, frV, RestFam.view, IdCells, StoreCells2, DeclCells, callEntry, afterCall,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        try rw [e1]
        rw [hb]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨rfl, rfl, hil, himg2, hv2, ⟨?_, hwo.startM hst2⟩, hrestart _ _ _ hfo hst2⟩
        show DeclsOK (g.p1.decls ++ p2.decls) (F.d g.wi)
        rw [hdecl2, Array.append_empty]
        simpa using hdo
      case hacc =>
        refine ⟨⟨hina, ?_, ?_, htr, htw, hnil, ⟨hsa2, hva2, hia2, hda1, hfa1⟩, hrd.2⟩, hrd.1⟩
        · show RdOK (s.regs.r14.toBitVec + 744#64) 8
          xacc
        · show RdOK (s.regs.r14.toBitVec + 2168#64) 8
          xacc
      case hstk =>
        try rw [e1]
        exact StackAt.mono hstk hdp (by omega)
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨ha, h14', h15', hdf', hk'⟩ := hends
        repeat (first
          | exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.fm_end' ha (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk') hm'))
          | replace hm' := any_absorb hm')
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.F1.PsLines2.withRd, ConLecheX86.F2.Prove.F1.Gap.frParseF]
        refine ConLecheX86.F2.Prove.F10.FrMainC16.fm_openL ?_
        refine ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun p3 => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun m3 =>
          ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun q3 => ConLecheX86.Prove.F10.FrMainC16.fm_openE (fun b3 =>
          ConLecheX86.Prove.F10.FrMainC16.fm_openP (fun hφ => ?_)))))
        obtain ⟨hst3', hpok3, hpacc3, hgr3, hkp3, hidk3⟩ := hφ
        simp only [ConLecheX86.F2.Prove.F1.Gap.PCellsS, PCells, frV, RestFam.view, IdCells, StoreCells2, DeclCells, callEntry, afterCall,
          MachineData.noMem, Reg64s.get64, Reg64s.set64] at hpacc3 ⊢
        have hst3 : InputM room p2 (splitLines (bytesU x.inB)) p3 := ⟨m3, hst3'⟩
        obtain ⟨-, hle, hdec3, -⟩ := hstream g.p1.st p2 p3 x.inB hio.st.wf2 hil hst2 hst3
        obtain ⟨keys, hkeysH, hkf⟩ := keys_of hdo hsz5 hkeys hio.st hflo hdec1 hchk hle (ConLecheX86.F2.Prove.F1.Gap.GapAt.st hpok3.1)
          hpok3.2.1.2.1 hdec3
        have hdecA : ∀ r ∈ (g.p1.decls ++ p3.decls).toList, (p3.st.decD r).isSome := by
          intro r hr
          rw [Array.toList_append, List.mem_append] at hr
          rcases hr with hr | hr
          · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hdec1 r hr)
            exact Option.isSome_iff_exists.mpr ⟨v, ConLecheX86.Link.Parse.Entries.decD_mono hle r v hv⟩
          · exact hdec3 r hr
        rw [e1]
        xrun hk
        xcut (.parsed ⟨g.rN, g.p0, g.p1, p2, p3, q3.img, q3.vi, q3.ids, q3.wi, g.hs, keys, b3⟩)
        · exact ⟨⟨hsp, hal, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, hstk, hret8,
            ⟨hbok, hbfl, hroom, hd0, hF0, hpl, hil, hoc, hneeds⟩,
            ⟨hbacc, hia, hda, hfa, htr, htw, hnil, hpra, hprl, hina, hoa, hha, hpnl, hrd⟩, hD'⟩,
            hrun, hs0, hst0, hst2, hst3, hpok3, hpacc3, hhr, hsz5, hkeysH, hkf, F.keep_trans hkp.1 hkp3, hdecA,
            hkp.2.1.trans ((ConLecheX86.F2.Prove.F10.BiInit.Geom.of_grow hgr2).trans (ConLecheX86.F2.Prove.F10.BiInit.Geom.of_grow hgr3)),
            ConLecheX86.Prove.Twin.IdKeepW.trans' (ConLecheX86.Prove.Twin.IdKeepW.trans' hkp.2.2 hidk2.wide) hidk3⟩
        · simp only [ConLecheX86.Prove.F10.FrMainC16.fr, body, BiCells, HCells, RoCells, StoreCells2, IdCells, DeclCells, Fixed, OrderCells, ConLecheX86.F2.Prove.F1.Gap.GapCells]
          rw [ConLecheX86.Prove.F10.FrMainC16.stk_split (s.regs.rsp.toBitVec - 8#64) hdp (by omega)]
          xsep hm
        · omega
  ·
    intro m hm
    have hm' := any_frame hm
    repeat (first
      | exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.fm_end' ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept hm'))
      | replace hm' := any_absorb hm')

end ConLecheX86.F2.Prove.F10.FrMainC16.Twin
