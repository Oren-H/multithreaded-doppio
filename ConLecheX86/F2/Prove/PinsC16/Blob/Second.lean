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
/-- **The first number of a short line is done.** -/
theorem r_v1 {k0 : Nat} (hk : XInfixAt code k0) (G : Nat) (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (K : BlobShort.Kind) (g : LG) (k : Nat) (y : BitVec 32) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) (.v1 K g k y) := by
  cases K
  all_goals
    xenter hk
    first
      | (obtain ⟨K, hK, hlab⟩ : ∃ K, K = BlobShort.Kind.a ∧ v2Lab K = "pn_blob__g_val" := ⟨_, rfl, rfl⟩; rw [← hK] at hpre)
      | (obtain ⟨K, hK, hlab⟩ : ∃ K, K = BlobShort.Kind.lam ∧ v2Lab K = "pn_blob__i_val" := ⟨_, rfl, rfl⟩; rw [← hK] at hpre)
      | (obtain ⟨K, hK, hlab⟩ : ∃ K, K = BlobShort.Kind.fa ∧ v2Lab K = "pn_blob__i_val" := ⟨_, rfl, rfl⟩; rw [← hK] at hpre)
    clear hK
    obtain ⟨hin, hb, hdig, hdi, hax, h9⟩ := hpre
    obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
      heok, hkb, hwg, hwacc, heacc, htmp, htd, hepre, hhdr, hR, hlines, hcm, hext, hfr, hgeo, hpads⟩, hlt⟩ := id hin
    have hwl : (win x).length = x.m + 16 := win_length hend
    have ho := hb.le hend hcm
    subst hax
    have hkm : g.c + K.len + k ≤ x.m := le_m_of_noLF (win_lf hend) ho hdig.noLF
    have hDl : 4 < ((win x).drop (g.c + K.len + k + 1)).length := by rw [List.length_drop]; omega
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
      · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 7; omega
    · rename_i hult
      have hu : V.toNat < g.tab.size := by
        simp only [BitVec.ult, decide_eq_true_eq, h13, BitVec.toNat_ofNat, BitVec.toNat_setWidth] at hult
        have := V.isLt
        omega
      obtain ⟨l4, l0, r4, r0⟩ := slot_facts (P := frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e) (W := g.e.W) (r12 := s.regs.r12.toBitVec) (X := BitVec.setWidth 64 V)
        (by simp only [frm, dat, EnvCells, ScratchCells]; xent) heok.1.2 htmp hu (by rw [h12, hkb.1]) (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]) heacc.2.2.1
      have h32 := (htmp.2 V.toNat hu).2
      have lc : X86WP.MemRd (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e)) s.regs.rdi.toBitVec .W8
          (wordOfBytes .W8 (((win x).drop (g.c + K.len + k)).take 1)) :=
        rd_at (a := x.p) (L := win x) (g.c + K.len + k) .W8 (by simp only [frm, dat]; xent) (by simp only [Width.bytes]; omega) hdi
      have rc : X86WP.RdOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hrL.sub (g.c + K.len + k) 1 (by omega)
      have hd1 : s.regs.rdi.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (g.c + K.len + k + 1) := by rw [hdi]; exact off_add _ _ 1
      have l5 : X86WP.MemRd (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e)) (s.regs.rdi.toBitVec + 1#64) .W32
          (wordOfBytes .W32 (((win x).drop (g.c + K.len + k + 1)).take 4)) :=
        rd_at (a := x.p) (L := win x) (g.c + K.len + k + 1) .W32 (by simp only [frm, dat]; xent) (by simp only [Width.bytes]; omega) hd1
      have r5 : X86WP.RdOK (s.regs.rdi.toBitVec + 1#64) 4 := by rw [hd1]; exact hrL.sub (g.c + K.len + k + 1) 4 (by omega)
      have hX : wordOfBytes .W32 (((win x).drop (g.c + K.len + k + 1)).take 4) ^^^ 808464432#32 =
          ConLecheX86.F2.Prove.PinsC16.Num4.x4 ((win x).drop (g.c + K.len + k + 1)) := rfl
      obtain ⟨W0, hW0⟩ : ∃ W0, W0 = wordOfBytes .W32 (((win x).drop (g.c + K.len + k + 1)).take 4) := ⟨_, rfl⟩
      rw [← hW0] at l5 hX
      clear hW0
      have hfst : BitVec.setWidth 32 (slotOf g.tab[V.toNat] >>> 32) = 3#32 → wordOfBytes .W8 (((win x).drop (g.c + K.len + k)).take 1) = 44#8 → ∀ s' : MachineData,
          BitVec.setWidth 32 s'.regs.r8.toBitVec = BitVec.setWidth 32 (slotOf g.tab[V.toNat]) → Fst x g K k V.toNat (hdlOf g.tab[V.toNat]) s' := by
        intro h1 h2 s' h3
        have hlt' : g.c + K.len + k < (win x).length := by omega
        have hb44 : (win x)[g.c + K.len + k] = 0x2C#8 := Entry.ArmBin.byte_of_wob hlt' h2
        have hn := hdig.num (by
          rw [List.getElem_drop, hb44]
          exact fun h => absurd h.1 (by decide))
        rw [hVv] at hn
        exact ⟨hn, hu, BlobShort.slot_expr h32 h1, by rw [List.getElem?_eq_getElem hlt', hb44], h3.trans (BlobShort.slot_low h32)⟩
      xrun hk stops ["pn_blob__g_val", "pn_blob__i_val", "pn_blob__any"]
      · xcut (.any g)
        · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
        · exact hm
        · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 7; omega
      · xcut (.any g)
        · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
        · exact hm
        · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 7; omega
      · xcut (.any g)
        · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
        · exact hm
        · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 7; omega
      · xcut (.any g)
        · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
        · exact hm
        · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 7; omega
      · rename_i _ _ _ hma _ hle _ _ hk0 _ _ _ _
        obtain ⟨n, y, hdig2, hy, hn⟩ := num_less hDl hX hma hle hk0
        clear hma hk0
        generalize 31#32 - (X86WP.bswap32 ((BitVec.setWidth 32 (BitVec.setWidth 64 (W0 ^^^ 808464432#32) + 1987475062#64) ||| W0 ^^^ 808464432#32) &&& 2155905152#32)).clz ^^^ 31#32 = C at hy hn ⊢
        rw [hy, hn]
        rw [← hlab]
        xcut (.v2 K g k V.toNat (hdlOf g.tab[V.toNat]) n y)
        · refine ⟨hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hb, hfst (by assumption) (by assumption) _ (sw32 _), hdig2, ?_, ?_, h9⟩
          · show BitVec.ofNat 64 n + (s.regs.rdi.toBitVec + 1#64) = _
            rw [hd1, BitVec.add_comm, off_add]
          · first | rfl | exact sw32 _
        · exact hm
        · show 16 * (131072 - g.tab.size) + 5 < 16 * (131072 - g.tab.size) + 7; omega
      · simp only [Reg64s.get64, sw32]
        exact num_nz hDl hX (by assumption)
      · xcut (.any g)
        · exact hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
        · exact hm
        · show 16 * (131072 - g.tab.size) + 4 < 16 * (131072 - g.tab.size) + 7; omega
      · rename_i _ _ _ hma _ hle
        have hdig2 := num_four hDl hX hma hle
        rw [← hlab]
        xcut (.v2 K g k V.toNat (hdlOf g.tab[V.toNat]) 4 (W0 ^^^ 808464432#32))
        · refine ⟨hin.same rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hb, hfst (by assumption) (by assumption) _ (sw32 _), hdig2, ?_, ?_, h9⟩
          · show s.regs.rdi.toBitVec + 5#64 = _
            rw [hdi]; exact off_add _ _ 5
          · first | rfl | exact sw32 _
        · exact hm
        · show 16 * (131072 - g.tab.size) + 5 < 16 * (131072 - g.tab.size) + 7; omega

end ConLecheX86.F2.Prove.PinsC16.Blob
