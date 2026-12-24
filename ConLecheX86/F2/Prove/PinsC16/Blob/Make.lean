import ConLecheX86.F2.Prove.PinsC16.Blob.Made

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

open ConLecheX86.F2.Compose.Bridge (FreshFrom)

variable [XHost]

omit [XHost] in
/-- A handle in the low half of a register. -/
theorem handle_of_low {y : BitVec 32} {h : Nat} (e : y = BitVec.ofNat 32 h) (hh : h < 2 ^ 32) : (BitVec.setWidth 64 y).toNat = h := by
  rw [BitVec.toNat_setWidth, e, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
/-- **The second number of an application's line and the node.** -/
theorem r_v2_a {k0 dM : Nat} (hk0 : XInfixAt code k0) (G : Nat) (hD : G + 40 < 2 ^ 64) (hdM : 8 + dM ≤ G)
    (hmk : MkApp.mkAppC2.Meets dM (Kraken.Labels.label! "st_mk_app"))
    (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG) (k1 u1 : Nat) (h1 : Handle) (k : Nat) (y : BitVec 32) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) (.v2 .a g k1 u1 h1 k y) := by
  have hk := hk0
  xenter hk
  obtain ⟨K, hK⟩ : ∃ K, K = BlobShort.Kind.a := ⟨_, rfl⟩
  rw [← hK] at hpre
  obtain ⟨hin, hb, hfst, hdig, hdi, hax, h9⟩ := hpre
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
    heok, hkb, hwg, hwacc, heacc, htmp, htd, hepre, hhdr, hR, hlines, hcm, hext, hfr, hgeo, hpads⟩, hlt⟩ := id hin
  have hwl : (win x).length = x.m + 16 := win_length hend
  have ho := hb.le hend hcm
  have ho1 : g.c + K.len + k1 + 1 ≤ x.m := by
    have h1 : g.c + K.len + k1 ≤ x.m := le_m_of_noLF (win_lf hend) ho hfst.num.ref.1
    have h2 : g.c + K.len + k1 ≠ x.m := fun e => by
      have := hfst.comma
      rw [e, win_lf hend] at this
      exact absurd this (by decide)
    omega
  subst hax
  have hkm : g.c + K.len + k1 + 1 + k ≤ x.m := le_m_of_noLF (win_lf hend) ho1 hdig.noLF
  have hval := hdig.value
  obtain ⟨V, hV⟩ : ∃ V, V = (((BitVec.setWidth 32 s.regs.rax.toBitVec * 2561#32) >>> 8 &&& 16711935#32) * 6553601#32) >>> 16 := ⟨_, rfl⟩
  have hVv : ConLecheX86.F2.Prove.PinsC16.Num4.v4 (BitVec.setWidth 32 s.regs.rax.toBitVec) = V := hV.symm
  xstep 6
  rw [← hV]
  clear hV
  xstep 2
  · xcut (.any g)
    · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · exact hm
    · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 5; omega
  · rename_i hult
    have hu : V.toNat < g.tab.size := by
      simp only [BitVec.ult, decide_eq_true_eq, h13, BitVec.toNat_ofNat, BitVec.toNat_setWidth] at hult
      have := V.isLt
      omega
    obtain ⟨l4, l0, r4, r0⟩ := slot_facts (P := frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e) (W := g.e.W) (r12 := s.regs.r12.toBitVec) (X := BitVec.setWidth 64 V)
      (by simp only [frm, dat, EnvCells, ScratchCells]; xent) heok.1.2 htmp hu (by rw [h12, hkb.1]) (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]) heacc.2.2.1
    have h32 := (htmp.2 V.toNat hu).2
    have lc : X86WP.MemRd (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e)) s.regs.rdi.toBitVec .W8
        (wordOfBytes .W8 (((win x).drop (g.c + K.len + k1 + 1 + k)).take 1)) :=
      rd_at (a := x.p) (L := win x) (g.c + K.len + k1 + 1 + k) .W8 (by simp only [frm, dat]; xent) (by simp only [Width.bytes]; omega) hdi
    have rc : X86WP.RdOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hrL.sub (g.c + K.len + k1 + 1 + k) 1 (by omega)
    have hsnd0 : BitVec.setWidth 32 (slotOf g.tab[V.toNat] >>> 32) = 3#32 → wordOfBytes .W8 (((win x).drop (g.c + K.len + k1 + 1 + k)).take 1) = 93#8 →
        Snd x g K k1 k V.toNat (hdlOf g.tab[V.toNat]) := by
      intro h1 h2
      have hlt' : g.c + K.len + k1 + 1 + k < (win x).length := by omega
      have hb93 : (win x)[g.c + K.len + k1 + 1 + k] = 0x5D#8 := Entry.ArmBin.byte_of_wob hlt' h2
      have hn := hdig.num (by
        rw [List.getElem_drop, hb93]
        exact fun h => absurd h.2 (by decide))
      rw [hVv] at hn
      exact ⟨hn, hu, BlobShort.slot_expr h32 h1, by rw [List.getElem?_eq_getElem hlt', hb93]⟩
    subst hK
    xrun hk stops ["pn_blob__made", "pn_blob__any"]
    · xcut (.any g)
      · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
      · exact hm
      · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 5; omega
    · xcut (.any g)
      · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
      · exact hm
      · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 5; omega
    · have hb93 := ‹wordOfBytes .W8 (((win x).drop (g.c + BlobShort.Kind.a.len + k1 + 1 + k)).take 1) = 93#8›
      have hs3 := ‹BitVec.setWidth 32 (slotOf g.tab[V.toNat] >>> 32) = 3#32›
      have hsnd := hsnd0 hs3 hb93
      have hd1 : (g.st.decodeE h1).isSome = true := htd.eDec (BlobShort.getEH_idx hfst.lt hfst.slot)
      have hd2 : (g.st.decodeE (hdlOf g.tab[V.toNat])).isSome = true := htd.eDec (BlobShort.getEH_idx hsnd.lt hsnd.slot)
      have hk1 := MkApp.kid_facts2 hstore.1.img hd1
      have hk2 := MkApp.kid_facts2 hstore.1.img hd2
      refine X86WP.Mech.wpS_callR' (x := (⟨g.st, g.w.img, h1, hdlOf g.tab[V.toNat]⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)) (F := ?frame) (D := G)
        (by xtgt) hmk ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
      case hroom => exact hdM
      case hD => omega
      case hmem =>
        simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, frm, dat, WholeCells2]
        xent
      case hal => exact hal
      case hdf => exact hdf
      case hargs => exact ⟨hstore.1.img, hd1, hd2, handle_of_low hfst.r8 hk1.2.2, handle_of_low (BlobShort.slot_low h32) hk2.2.2⟩
      case hacc =>
        simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact hwacc.1
      case hstk => exact stk_room hrG hwG hdM (by omega)
      case hend =>
        intro ra' a' s3 hends hm'
        obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
        subst ha'
        exact X86WP.Runs.done (Or.inl (blob_end (Or.inr (Or.inr rfl)) (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hk') (any_of (by xent) hm')))
      case hret =>
        intro s3 _
        simp only [MkApp.mkAppC2]
        refine Entry.ArmBin.wpS_open2 (fun st' img' hφ => ?_)
        obtain ⟨hmk', hok', hgr'⟩ := hφ
        simp only [X86WP.afterCall] at hmk'
        xrun hk stops ["pn_blob__made"]
        xcut (.made g (BlobShort.total .a k1 k) (BlobShort.Kind.a.ent (.idx u1) (.idx V.toNat)) s3.regs.rax.toBitVec.toNat st' { g.w with img := img' } g.e)
        · refine made_pre (K := .a) hin hb hfst hsnd hmk' hok' hgr' rfl ?_ rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
          · show s.regs.rdi.toBitVec + 1#64 = _
            rw [hdi, BlobShort.total, show g.c + (BlobShort.Kind.a.len + k1 + 1 + k + 1) = g.c + BlobShort.Kind.a.len + k1 + 1 + k + 1 by omega]
            exact off_add _ _ 1
          · apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        · simp only [callEntry, Reg64s.get64, Reg64s.set64] at hm
          simp only [frm, dat, WholeCells2]
          xsep hm
        · show 16 * (131072 - g.tab.size) + 3 < 16 * (131072 - g.tab.size) + 5; omega

set_option maxHeartbeats 4000000 in
/-- **The second number of a lambda's line and the node.** -/
theorem r_v2_lam {k0 dM : Nat} (hk0 : XInfixAt code k0) (G : Nat) (hD : G + 40 < 2 ^ 64) (hdM : 8 + dM ≤ G)
    (hmk : ConLecheX86.F2.Prove.Store.mkLamC.Meets dM (Kraken.Labels.label! "st_mk_lam"))
    (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG) (k1 u1 : Nat) (h1 : Handle) (k : Nat) (y : BitVec 32) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) (.v2 .lam g k1 u1 h1 k y) := by
  have hk := hk0
  xenter hk
  obtain ⟨K, hK⟩ : ∃ K, K = BlobShort.Kind.lam := ⟨_, rfl⟩
  rw [← hK] at hpre
  obtain ⟨hin, hb, hfst, hdig, hdi, hax, h9⟩ := hpre
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
    heok, hkb, hwg, hwacc, heacc, htmp, htd, hepre, hhdr, hR, hlines, hcm, hext, hfr, hgeo, hpads⟩, hlt⟩ := id hin
  have hwl : (win x).length = x.m + 16 := win_length hend
  have ho := hb.le hend hcm
  have ho1 : g.c + K.len + k1 + 1 ≤ x.m := by
    have h1 : g.c + K.len + k1 ≤ x.m := le_m_of_noLF (win_lf hend) ho hfst.num.ref.1
    have h2 : g.c + K.len + k1 ≠ x.m := fun e => by
      have := hfst.comma
      rw [e, win_lf hend] at this
      exact absurd this (by decide)
    omega
  subst hax
  have hkm : g.c + K.len + k1 + 1 + k ≤ x.m := le_m_of_noLF (win_lf hend) ho1 hdig.noLF
  have hval := hdig.value
  obtain ⟨V, hV⟩ : ∃ V, V = (((BitVec.setWidth 32 s.regs.rax.toBitVec * 2561#32) >>> 8 &&& 16711935#32) * 6553601#32) >>> 16 := ⟨_, rfl⟩
  have hVv : ConLecheX86.F2.Prove.PinsC16.Num4.v4 (BitVec.setWidth 32 s.regs.rax.toBitVec) = V := hV.symm
  xstep 6
  rw [← hV]
  clear hV
  xstep 2
  · xcut (.any g)
    · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · exact hm
    · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 5; omega
  · rename_i hult
    have hu : V.toNat < g.tab.size := by
      simp only [BitVec.ult, decide_eq_true_eq, h13, BitVec.toNat_ofNat, BitVec.toNat_setWidth] at hult
      have := V.isLt
      omega
    obtain ⟨l4, l0, r4, r0⟩ := slot_facts (P := frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e) (W := g.e.W) (r12 := s.regs.r12.toBitVec) (X := BitVec.setWidth 64 V)
      (by simp only [frm, dat, EnvCells, ScratchCells]; xent) heok.1.2 htmp hu (by rw [h12, hkb.1]) (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]) heacc.2.2.1
    have h32 := (htmp.2 V.toNat hu).2
    have lc : X86WP.MemRd (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e)) s.regs.rdi.toBitVec .W8
        (wordOfBytes .W8 (((win x).drop (g.c + K.len + k1 + 1 + k)).take 1)) :=
      rd_at (a := x.p) (L := win x) (g.c + K.len + k1 + 1 + k) .W8 (by simp only [frm, dat]; xent) (by simp only [Width.bytes]; omega) hdi
    have rc : X86WP.RdOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hrL.sub (g.c + K.len + k1 + 1 + k) 1 (by omega)
    have hsnd0 : BitVec.setWidth 32 (slotOf g.tab[V.toNat] >>> 32) = 3#32 → wordOfBytes .W8 (((win x).drop (g.c + K.len + k1 + 1 + k)).take 1) = 93#8 →
        Snd x g K k1 k V.toNat (hdlOf g.tab[V.toNat]) := by
      intro h1 h2
      have hlt' : g.c + K.len + k1 + 1 + k < (win x).length := by omega
      have hb93 : (win x)[g.c + K.len + k1 + 1 + k] = 0x5D#8 := Entry.ArmBin.byte_of_wob hlt' h2
      have hn := hdig.num (by
        rw [List.getElem_drop, hb93]
        exact fun h => absurd h.2 (by decide))
      rw [hVv] at hn
      exact ⟨hn, hu, BlobShort.slot_expr h32 h1, by rw [List.getElem?_eq_getElem hlt', hb93]⟩
    have h9' : BitVec.setWidth 32 s.regs.r9.toBitVec = 1634476635#32 := by
      rcases h9 with h | h
      · rw [hK] at h; exact absurd h (by decide)
      · rw [hK] at h; exact h
    subst hK
    xrun hk stops ["pn_blob__made", "pn_blob__any"]
    · xcut (.any g)
      · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
      · exact hm
      · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 5; omega
    · xcut (.any g)
      · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
      · exact hm
      · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 5; omega
    · have hb93 := ‹wordOfBytes .W8 (((win x).drop (g.c + BlobShort.Kind.lam.len + k1 + 1 + k)).take 1) = 93#8›
      have hs3 := ‹BitVec.setWidth 32 (slotOf g.tab[V.toNat] >>> 32) = 3#32›
      have hsnd := hsnd0 hs3 hb93
      have hd1 : (g.st.decodeE h1).isSome = true := htd.eDec (BlobShort.getEH_idx hfst.lt hfst.slot)
      have hd2 : (g.st.decodeE (hdlOf g.tab[V.toNat])).isSome = true := htd.eDec (BlobShort.getEH_idx hsnd.lt hsnd.slot)
      have hk1 := MkApp.kid_facts2 hstore.1.img hd1
      have hk2 := MkApp.kid_facts2 hstore.1.img hd2
      refine X86WP.Mech.wpS_callR' (x := (⟨g.st, g.w.img, h1, hdlOf g.tab[V.toNat]⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)) (F := ?frame) (D := G)
        (by xtgt) hmk ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
      case hroom => exact hdM
      case hD => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, frm, dat, WholeCells2]
        xent
      case hal => exact hal
      case hdf => exact hdf
      case hargs => exact ⟨hstore.1.img, hd1, hd2, handle_of_low hfst.r8 hk1.2.2, handle_of_low (BlobShort.slot_low h32) hk2.2.2⟩
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact hwacc.1
      case hstk => exact stk_room hrG hwG hdM (by omega)
      case hend =>
        intro ra' a' s3 hends hm'
        obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
        subst ha'
        exact X86WP.Runs.done (Or.inl (blob_end (Or.inr (Or.inr rfl)) (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hk') (any_of (by xent) hm')))
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC]
        refine Entry.ArmBin.wpS_open2 (fun st' img' hφ => ?_)
        obtain ⟨hmk', hok', hgr'⟩ := hφ
        simp only [X86WP.afterCall] at hmk'
        xrun hk stops ["pn_blob__made"]
        xcut (.made g (BlobShort.total .lam k1 k) (BlobShort.Kind.lam.ent (.idx u1) (.idx V.toNat)) s3.regs.rax.toBitVec.toNat st' { g.w with img := img' } g.e)
        · refine made_pre (K := .lam) hin hb hfst hsnd hmk' hok' hgr' rfl ?_ rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
          · show s.regs.rdi.toBitVec + 1#64 = _
            rw [hdi, BlobShort.total, show g.c + (BlobShort.Kind.lam.len + k1 + 1 + k + 1) = g.c + BlobShort.Kind.lam.len + k1 + 1 + k + 1 by omega]
            exact off_add _ _ 1
          · apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        · simp only [frm, dat, WholeCells2]
          xsep hm
        · show 16 * (131072 - g.tab.size) + 3 < 16 * (131072 - g.tab.size) + 5; omega
    · exact absurd (h9'.symm.trans ‹BitVec.setWidth 32 s.regs.r9.toBitVec = 1634083419#32›) (by decide)

set_option maxHeartbeats 4000000 in
/-- **The second number of an arrow's line and the node.** -/
theorem r_v2_fa {k0 dM : Nat} (hk0 : XInfixAt code k0) (G : Nat) (hD : G + 40 < 2 ^ 64) (hdM : 8 + dM ≤ G)
    (hmk : ConLecheX86.F2.Prove.Store.mkPiC.Meets dM (Kraken.Labels.label! "st_mk_pi"))
    (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG) (k1 u1 : Nat) (h1 : Handle) (k : Nat) (y : BitVec 32) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) (.v2 .fa g k1 u1 h1 k y) := by
  have hk := hk0
  xenter hk
  obtain ⟨K, hK⟩ : ∃ K, K = BlobShort.Kind.fa := ⟨_, rfl⟩
  rw [← hK] at hpre
  obtain ⟨hin, hb, hfst, hdig, hdi, hax, h9⟩ := hpre
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
    heok, hkb, hwg, hwacc, heacc, htmp, htd, hepre, hhdr, hR, hlines, hcm, hext, hfr, hgeo, hpads⟩, hlt⟩ := id hin
  have hwl : (win x).length = x.m + 16 := win_length hend
  have ho := hb.le hend hcm
  have ho1 : g.c + K.len + k1 + 1 ≤ x.m := by
    have h1 : g.c + K.len + k1 ≤ x.m := le_m_of_noLF (win_lf hend) ho hfst.num.ref.1
    have h2 : g.c + K.len + k1 ≠ x.m := fun e => by
      have := hfst.comma
      rw [e, win_lf hend] at this
      exact absurd this (by decide)
    omega
  subst hax
  have hkm : g.c + K.len + k1 + 1 + k ≤ x.m := le_m_of_noLF (win_lf hend) ho1 hdig.noLF
  have hval := hdig.value
  obtain ⟨V, hV⟩ : ∃ V, V = (((BitVec.setWidth 32 s.regs.rax.toBitVec * 2561#32) >>> 8 &&& 16711935#32) * 6553601#32) >>> 16 := ⟨_, rfl⟩
  have hVv : ConLecheX86.F2.Prove.PinsC16.Num4.v4 (BitVec.setWidth 32 s.regs.rax.toBitVec) = V := hV.symm
  xstep 6
  rw [← hV]
  clear hV
  xstep 2
  · xcut (.any g)
    · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · exact hm
    · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 5; omega
  · rename_i hult
    have hu : V.toNat < g.tab.size := by
      simp only [BitVec.ult, decide_eq_true_eq, h13, BitVec.toNat_ofNat, BitVec.toNat_setWidth] at hult
      have := V.isLt
      omega
    obtain ⟨l4, l0, r4, r0⟩ := slot_facts (P := frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e) (W := g.e.W) (r12 := s.regs.r12.toBitVec) (X := BitVec.setWidth 64 V)
      (by simp only [frm, dat, EnvCells, ScratchCells]; xent) heok.1.2 htmp hu (by rw [h12, hkb.1]) (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]) heacc.2.2.1
    have h32 := (htmp.2 V.toNat hu).2
    have lc : X86WP.MemRd (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e)) s.regs.rdi.toBitVec .W8
        (wordOfBytes .W8 (((win x).drop (g.c + K.len + k1 + 1 + k)).take 1)) :=
      rd_at (a := x.p) (L := win x) (g.c + K.len + k1 + 1 + k) .W8 (by simp only [frm, dat]; xent) (by simp only [Width.bytes]; omega) hdi
    have rc : X86WP.RdOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hrL.sub (g.c + K.len + k1 + 1 + k) 1 (by omega)
    have hsnd0 : BitVec.setWidth 32 (slotOf g.tab[V.toNat] >>> 32) = 3#32 → wordOfBytes .W8 (((win x).drop (g.c + K.len + k1 + 1 + k)).take 1) = 93#8 →
        Snd x g K k1 k V.toNat (hdlOf g.tab[V.toNat]) := by
      intro h1 h2
      have hlt' : g.c + K.len + k1 + 1 + k < (win x).length := by omega
      have hb93 : (win x)[g.c + K.len + k1 + 1 + k] = 0x5D#8 := Entry.ArmBin.byte_of_wob hlt' h2
      have hn := hdig.num (by
        rw [List.getElem_drop, hb93]
        exact fun h => absurd h.2 (by decide))
      rw [hVv] at hn
      exact ⟨hn, hu, BlobShort.slot_expr h32 h1, by rw [List.getElem?_eq_getElem hlt', hb93]⟩
    have h9' : BitVec.setWidth 32 s.regs.r9.toBitVec = 1634083419#32 := by
      rcases h9 with h | h
      · rw [hK] at h; exact absurd h (by decide)
      · rw [hK] at h; exact h
    subst hK
    xrun hk stops ["pn_blob__made", "pn_blob__any"]
    · xcut (.any g)
      · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
      · exact hm
      · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 5; omega
    · xcut (.any g)
      · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
      · exact hm
      · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 5; omega
    · have hb93 := ‹wordOfBytes .W8 (((win x).drop (g.c + BlobShort.Kind.fa.len + k1 + 1 + k)).take 1) = 93#8›
      have hs3 := ‹BitVec.setWidth 32 (slotOf g.tab[V.toNat] >>> 32) = 3#32›
      have hsnd := hsnd0 hs3 hb93
      have hd1 : (g.st.decodeE h1).isSome = true := htd.eDec (BlobShort.getEH_idx hfst.lt hfst.slot)
      have hd2 : (g.st.decodeE (hdlOf g.tab[V.toNat])).isSome = true := htd.eDec (BlobShort.getEH_idx hsnd.lt hsnd.slot)
      have hk1 := MkApp.kid_facts2 hstore.1.img hd1
      have hk2 := MkApp.kid_facts2 hstore.1.img hd2
      refine X86WP.Mech.wpS_callR' (x := (⟨g.st, g.w.img, h1, hdlOf g.tab[V.toNat]⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)) (F := ?frame) (D := G)
        (by xtgt) hmk ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
      case hroom => exact hdM
      case hD => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, frm, dat, WholeCells2]
        xent
      case hal => exact hal
      case hdf => exact hdf
      case hargs => exact ⟨hstore.1.img, hd1, hd2, handle_of_low hfst.r8 hk1.2.2, handle_of_low (BlobShort.slot_low h32) hk2.2.2⟩
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact hwacc.1
      case hstk => exact stk_room hrG hwG hdM (by omega)
      case hend =>
        intro ra' a' s3 hends hm'
        obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
        subst ha'
        exact X86WP.Runs.done (Or.inl (blob_end (Or.inr (Or.inr rfl)) (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hk') (any_of (by xent) hm')))
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC]
        refine Entry.ArmBin.wpS_open2 (fun st' img' hφ => ?_)
        obtain ⟨hmk', hok', hgr'⟩ := hφ
        simp only [X86WP.afterCall] at hmk'
        xrun hk stops ["pn_blob__made"]
        xcut (.made g (BlobShort.total .fa k1 k) (BlobShort.Kind.fa.ent (.idx u1) (.idx V.toNat)) s3.regs.rax.toBitVec.toNat st' { g.w with img := img' } g.e)
        · refine made_pre (K := .fa) hin hb hfst hsnd hmk' hok' hgr' rfl ?_ rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
          · show s.regs.rdi.toBitVec + 1#64 = _
            rw [hdi, BlobShort.total, show g.c + (BlobShort.Kind.fa.len + k1 + 1 + k + 1) = g.c + BlobShort.Kind.fa.len + k1 + 1 + k + 1 by omega]
            exact off_add _ _ 1
          · apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        · simp only [frm, dat, WholeCells2]
          xsep hm
        · show 16 * (131072 - g.tab.size) + 3 < 16 * (131072 - g.tab.size) + 5; omega

end ConLecheX86.F2.Prove.PinsC16.Blob
