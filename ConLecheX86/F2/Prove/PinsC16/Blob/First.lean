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

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The first number of a lambda's or an arrow's line.** -/
theorem r_pair {k : Nat} (hk : XInfixAt code k) (G : Nat) (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (K : BlobShort.Kind) (g : LG) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) (.pair K g) := by
  xenter hk
  obtain ⟨hin, hK, hb, hdi, h9⟩ := hpre
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
    heok, hkb, hwg, hwacc, heacc, htmp, htd, hepre, hhdr, hR, hlines, hcm, hext, hfr, hgeo, hpads⟩, hlt⟩ := id hin
  have hwl : (win x).length = x.m + 16 := win_length hend
  have ho : g.c + K.len ≤ x.m := hb.le hend hcm
  have hDl : 4 < ((win x).drop (g.c + K.len)).length := by rw [List.length_drop]; omega
  have hl4 : X86WP.MemRd (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e)) s.regs.rdi.toBitVec .W32
      (wordOfBytes .W32 (((win x).drop (g.c + K.len)).take 4)) :=
    rd_at (a := x.p) (L := win x) (g.c + K.len) .W32 (by simp only [frm, dat]; xent) (by simp only [Width.bytes]; omega) hdi
  have hr4 : X86WP.RdOK s.regs.rdi.toBitVec 4 := by rw [hdi]; exact hrL.sub (g.c + K.len) 4 (by omega)
  have hX : wordOfBytes .W32 (((win x).drop (g.c + K.len)).take 4) ^^^ 808464432#32 = ConLecheX86.F2.Prove.PinsC16.Num4.x4 ((win x).drop (g.c + K.len)) := rfl
  obtain ⟨W0, hW0⟩ : ∃ W0, W0 = wordOfBytes .W32 (((win x).drop (g.c + K.len)).take 4) := ⟨_, rfl⟩
  rw [← hW0] at hl4 hX
  have hlab : v1Lab K = "pn_blob__h_val" := by cases K <;> first | rfl | exact absurd rfl hK
  clear hW0
  xrun hk stops ["pn_blob__h_val", "pn_blob__any"]
  · xcut (.any g)
    · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · exact hm
    · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 9; omega
  · xcut (.any g)
    · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · exact hm
    · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 9; omega
  · rename_i _ _ _ hma _ hle _ _ hk0 _ _ _ _
    obtain ⟨n, y, hdig, hy, hn⟩ := num_less hDl hX hma hle hk0
    clear hma hk0
    generalize 31#32 - (X86WP.bswap32 ((BitVec.setWidth 32 (BitVec.setWidth 64 (W0 ^^^ 808464432#32) + 1987475062#64) ||| W0 ^^^ 808464432#32) &&& 2155905152#32)).clz ^^^ 31#32 = C at hy hn ⊢
    rw [hy, hn]
    rw [← hlab]
    xcut (.v1 K g n y)
    · refine ⟨hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hb, hdig, ?_, ?_, h9⟩
      · show BitVec.ofNat 64 n + s.regs.rdi.toBitVec = _
        rw [hdi, BitVec.add_comm, off_add]
      · first | rfl | exact sw32 _
    · exact hm
    · show 16 * (131072 - g.tab.size) + 7 < 16 * (131072 - g.tab.size) + 9; omega
  · simp only [Reg64s.get64, sw32]
    exact num_nz hDl hX (by assumption)
  · xcut (.any g)
    · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · exact hm
    · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 9; omega
  · have hdig := num_four hDl hX (by assumption) (by assumption)
    rw [← hlab]
    xcut (.v1 K g 4 (W0 ^^^ 808464432#32))
    · refine ⟨hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hb, hdig, ?_, ?_, h9⟩
      · show s.regs.rdi.toBitVec + 4#64 = _
        rw [hdi]; exact off_add _ _ 4
      · first | rfl | exact sw32 _
    · exact hm
    · show 16 * (131072 - g.tab.size) + 7 < 16 * (131072 - g.tab.size) + 9; omega

set_option maxHeartbeats 4000000 in
/-- **The loop's head**: the table is full (a give-up), an application's line with its first number, the beginning of a lambda's or an arrow's line, any other line. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) (G : Nat) (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (Rt c : Nat) (st : Store) (w : WholeImg2) (e : Env)
    (tab : Array HVal) (pre : Lines) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) (.loop Rt c st w e tab pre) := by
  xenter hk
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
    heok, hkb, hwg, hwacc, heacc, htmp, htd, hepre, hhdr, hR, hlines, hcm, hext, hfr, hgeo, hpads⟩ := id hpre
  have hwl : (win x).length = x.m + 16 := win_length hend
  have htab : tab.size ≤ 131072 := htmp.1
  obtain ⟨g, hg⟩ : ∃ g : LG, g = ⟨Rt, c, st, w, e, tab, pre⟩ := ⟨_, rfl⟩
  have hgc : g.c = c := by rw [hg]
  have hinp : s.regs.r13.toBitVec.ult 131072#64 = true → InP G x t g s := fun h => by
    refine ⟨by rw [hg]; exact hpre, ?_⟩
    simp only [BitVec.ult, decide_eq_true_eq, h13, BitVec.toNat_ofNat] at h
    rw [hg]; show tab.size < 131072; omega
  have hDl : 4 < ((win x).drop (c + 5)).length := by rw [List.length_drop]; omega
  have hld : ∀ (j : Nat) (v : Width), j + v.bytes ≤ 16 → X86WP.MemRd (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w e))
      (s.regs.rbx.toBitVec + BitVec.ofNat 64 j) v (wordOfBytes v (((win x).drop (c + j)).take v.bytes)) := fun j v hj =>
    rd_at (a := x.p) (L := win x) (c + j) v (by simp only [frm, dat]; xent) (by omega) (by rw [hbx, off_add])
  have hrd : ∀ (j n : Nat), j + n ≤ 16 → X86WP.RdOK (s.regs.rbx.toBitVec + BitVec.ofNat 64 j) n := fun j n hj => by rw [hbx, off_add]; exact hrL.sub (c + j) n (by omega)
  have l0 := hld 0 .W32 (by decide)
  rw [BitVec.add_zero] at l0
  have r0 := hrd 0 4 (by decide)
  rw [BitVec.add_zero] at r0
  have l4 : X86WP.MemRd _ (s.regs.rbx.toBitVec + 4#64) .W8 _ := hld 4 .W8 (by decide)
  have r4 : X86WP.RdOK (s.regs.rbx.toBitVec + 4#64) 1 := hrd 4 1 (by decide)
  have l4w : X86WP.MemRd _ (s.regs.rbx.toBitVec + 4#64) .W16 _ := hld 4 .W16 (by decide)
  have r4w : X86WP.RdOK (s.regs.rbx.toBitVec + 4#64) 2 := hrd 4 2 (by decide)
  have l3 : X86WP.MemRd _ (s.regs.rbx.toBitVec + 3#64) .W32 _ := hld 3 .W32 (by decide)
  have r3 : X86WP.RdOK (s.regs.rbx.toBitVec + 3#64) 4 := hrd 3 4 (by decide)
  have l5 : X86WP.MemRd _ (s.regs.rbx.toBitVec + 5#64) .W32 (wordOfBytes .W32 (((win x).drop (c + 5)).take 4)) := hld 5 .W32 (by decide)
  have r5 : X86WP.RdOK (s.regs.rbx.toBitVec + 5#64) 4 := hrd 5 4 (by decide)
  clear hld hrd
  have hX : wordOfBytes .W32 (((win x).drop (c + 5)).take 4) ^^^ 808464432#32 = ConLecheX86.F2.Prove.PinsC16.Num4.x4 ((win x).drop (c + 5)) := rfl
  obtain ⟨W0, hW0⟩ : ∃ W0, W0 = wordOfBytes .W32 (((win x).drop (c + 5)).take 4) := ⟨_, rfl⟩
  rw [← hW0] at l5 hX
  clear hW0
  xrun hk stops ["pn_blob__f_val", "pn_blob__pair", "pn_blob__any"]
  · xend
    exact blob_end (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (any_of (by simp only [frm]; xent) hm)
  · xcut (.any g)
    · exact (hinp (by assumption)).same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · rw [hg]; exact hm
    · rw [hg]; show 16 * (131072 - tab.size) + 4 < 16 * (131072 - tab.size) + 15; omega
  · xcut (.any g)
    · exact (hinp (by assumption)).same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · rw [hg]; exact hm
    · rw [hg]; show 16 * (131072 - tab.size) + 4 < 16 * (131072 - tab.size) + 15; omega
  · xcut (.any g)
    · exact (hinp (by assumption)).same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · rw [hg]; exact hm
    · rw [hg]; show 16 * (131072 - tab.size) + 4 < 16 * (131072 - tab.size) + 15; omega
  · rename_i _ _ _ hma _ hle _ _ hk0 _ _ _ _
    obtain ⟨n, y, hdig, hy, hn⟩ := num_less hDl hX hma hle hk0
    clear hma hk0
    generalize 31#32 - (X86WP.bswap32 ((BitVec.setWidth 32 (BitVec.setWidth 64 (W0 ^^^ 808464432#32) + 1987475062#64) ||| W0 ^^^ 808464432#32) &&& 2155905152#32)).clz ^^^ 31#32 = C at hy hn ⊢
    rw [hy, hn]
    have hin := hinp (by assumption)
    have hb : ((win x).drop c).take 5 = BlobShort.Kind.bytes .a := beg_a (by omega) (by assumption) (by assumption)
    xcut (.v1 .a g n y)
    · refine ⟨hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [Beg, hgc]; exact hb, by rw [hgc]; exact hdig, ?_, ?_, .inl rfl⟩
      · show BitVec.ofNat 64 n + (s.regs.rbx.toBitVec + 5#64) = _
        rw [hbx, hgc, BitVec.add_comm, off_add, off_add, ← Nat.add_assoc]
        rfl
      · first | rfl | exact sw32 _
    · rw [hg]; exact hm
    · rw [hg]; show 16 * (131072 - tab.size) + 7 < 16 * (131072 - tab.size) + 15; omega
  · simp only [Reg64s.get64, sw32]
    exact num_nz hDl hX (by assumption)
  · xcut (.any g)
    · exact (hinp (by assumption)).same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · rw [hg]; exact hm
    · rw [hg]; show 16 * (131072 - tab.size) + 4 < 16 * (131072 - tab.size) + 15; omega
  · have hin := hinp (by assumption)
    have hb : ((win x).drop c).take 7 = BlobShort.Kind.bytes .lam := beg_lam (by omega) (by assumption) (by assumption)
    xcut (.pair .lam g)
    · refine ⟨hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by decide, by rw [Beg, hgc]; exact hb, ?_, .inr ?_⟩
      · show s.regs.rbx.toBitVec + 7#64 = _
        rw [hbx, hgc, ← off_add]
        rfl
      · exact (sw32 _).trans (by assumption)
    · rw [hg]; exact hm
    · rw [hg]; show 16 * (131072 - tab.size) + 9 < 16 * (131072 - tab.size) + 15; omega
  · xcut (.any g)
    · exact (hinp (by assumption)).same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · rw [hg]; exact hm
    · rw [hg]; show 16 * (131072 - tab.size) + 4 < 16 * (131072 - tab.size) + 15; omega
  · xcut (.any g)
    · exact (hinp (by assumption)).same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · rw [hg]; exact hm
    · rw [hg]; show 16 * (131072 - tab.size) + 4 < 16 * (131072 - tab.size) + 15; omega
  · have hin := hinp (by assumption)
    have hb : ((win x).drop c).take 6 = BlobShort.Kind.bytes .fa := beg_fa (by omega) (by assumption) (by assumption)
    xcut (.pair .fa g)
    · refine ⟨hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by decide, by rw [Beg, hgc]; exact hb, ?_, .inr ?_⟩
      · show s.regs.rbx.toBitVec + 6#64 = _
        rw [hbx, hgc, ← off_add]
        rfl
      · exact (sw32 _).trans (by assumption)
    · rw [hg]; exact hm
    · rw [hg]; show 16 * (131072 - tab.size) + 9 < 16 * (131072 - tab.size) + 15; omega
  · xcut (.any g)
    · exact (hinp (by assumption)).same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · rw [hg]; exact hm
    · rw [hg]; show 16 * (131072 - tab.size) + 4 < 16 * (131072 - tab.size) + 15; omega
  · have hdig := num_four hDl hX (by assumption) (by assumption)
    have hin := hinp (by assumption)
    have hb : ((win x).drop c).take 5 = BlobShort.Kind.bytes .a := beg_a (by omega) (by assumption) (by assumption)
    xcut (.v1 .a g 4 (W0 ^^^ 808464432#32))
    · refine ⟨hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [Beg, hgc]; exact hb, by rw [hgc]; exact hdig, ?_, ?_, .inl rfl⟩
      · show s.regs.rbx.toBitVec + 9#64 = _
        rw [hbx, hgc]; exact off_add _ _ 9
      · first | rfl | exact sw32 _
    · rw [hg]; exact hm
    · rw [hg]; show 16 * (131072 - tab.size) + 7 < 16 * (131072 - tab.size) + 15; omega

end ConLecheX86.F2.Prove.PinsC16.Blob
