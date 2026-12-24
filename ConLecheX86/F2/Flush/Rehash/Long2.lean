import ConLecheX86.F2.Flush.Rehash.Hash2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

variable [XHost]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- Which hash a chunk has, and the start of the four chains. -/
theorem r_vlen {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz q e : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.vlen img g h sz q e v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hunits, hlt, ⟨hrdx, hrsi, hvar, hends, hoff, hiq, hsmall⟩, hnls⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have htopi : x.img.top = x.st.top := hok.1.top
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hspan : h + entv.node.units ≤ x.P := Tiles2.le (Tiles2.at_node htiles hlt hentv)
  have hue : entv.node.units = sz := by rw [hnodev]; exact hunits
  have hjq : s.regs.rdx.toBitVec.toNat + 3 < img.us.length := by rw [hrdx]; have := var_span hvar; have := var_klen_pos hvar; have := units_not_small (small_false_of_var hvar); omega
  have hns : v.small = false := small_false_of_var hvar
  have hsz : sz = 2 * v.words := by rw [← hunits]; exact units_not_small hns
  have hvs := var_span hvar
  have hklpos : 0 < (genKeyWords v).length := var_klen_pos hvar
  have hkl : e = q + 2 + 2 * (genKeyWords v).length := by omega
  have htag0 : fld (hdrAt img.us h) 0 8 = tagOf v := by
    have hhd := (hinv.arena_at entv hentv).1.tag
    rw [hnodev] at hhd
    exact hhd
  have hbig : ∀ n, v = .e (.natLit n) → u64At img.us (h + 6) = 29#64 := by
    intro n hvn
    have hn : 2 ^ 64 ≤ n := by
      have hvv := hvar
      rw [hvn] at hvv
      simpa [genVar] using hvv
    have hv' : x.st.node? h = some (.e (.natLit n)) := by rw [← hvn]; exact hv
    have hoff6 : q = h + 6 := by rw [hvn] at hoff; exact hoff
    rw [u64At_congr (hinv.arena.high (h + 6) (by omega)) (hinv.arena.high (h + 6 + 1) (by omega))]
    exact (hok.2.2.bigLink2 h n hv' hn).2
  have hktag : (img.us.getD q 0).toNat % 256 = genKeyTag v := by
    rw [hoff]
    exact keytag_of2 hvar htag0 hbig
  have hseed : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD q 0#32))) * 11400714819323198485#64 = hpart v 0 := by
    have hw : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD q 0#32))) = BitVec.ofNat 64 (genKeyTag v) := by
      apply BitVec.eq_of_toNat_eq
      have hk' : (img.us.getD q 0#32).toNat % 256 = genKeyTag v := hktag
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have := (img.us.getD q 0#32).isLt
      omega
    rw [hw, BitVec.mul_comm]
    rfl
  have hkey : ChunkKeyAt2 x.img.us h v := hok.2.2.key2 h v hv hvar
  have hword : img.us.getD (q + 3) 0#32 ++ img.us.getD (q + 2) 0#32 = (genKeyWords v).getD 0 0#64 := by
    have hk' := hkey 0 hklpos
    rw [show h + 2 * (genOff v + 1 + 0) = q + 2 from by omega] at hk'
    rw [← hk']
    exact u64At_congr (hinv.arena.high (q + 2) (by omega)) (hinv.arena.high (q + 2 + 1) (by omega))
  simp only [cutCells2, StoreCells2]
  xrun hk
  ·
    rename_i hlt32
    have hw16 : v.words < 16 := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt32
      rw [hrsi, BitVec.toNat_ofNat] at hlt32; omega
    have hshort : keyLong v = false := by
      cases hkl2 : keyLong v with
      | false => rfl
      | true => exact absurd ((keyLong_iff hnls).mp hkl2) (by omega)
    xcut (Cut2.var img g h sz q e v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hunits, hlt,
        { rdx := hrdx, rsi := hrsi, isVar := hvar, ends := hends, off := hoff, hiq := hiq, small := hsmall }, hshort⟩
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2] at hm ⊢; xsep hm)
    · omega
  ·
    rename_i hge32 _
    have hw16 : 16 ≤ v.words := by
      have h1 : (s.regs.rsi.toBitVec).ult 32#64 = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not] at h1
      rw [hrsi, BitVec.toNat_ofNat] at h1; omega
    have hlong : keyLong v = true := (keyLong_iff hnls).mpr hw16
    have hoff3 : genOff v ≤ 3 := by
      rcases var_cases hvar with ⟨n, hvn, -⟩ | ⟨ls, hvn⟩ | ⟨y, hvn⟩ | ⟨b, hvn⟩ <;> rw [hvn] <;> first | exact Nat.le_refl 3 | exact Nat.zero_le 3
    have hstart := KeyRest4.start hvar hlong
    rw [← hpart_succ v hklpos, ← hword, ← hseed] at hstart
    rw [hrdx]
    obtain ⟨a0, ha0⟩ : ∃ a0, (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD q 0#32))) * 11400714819323198485#64 ^^^
        img.us.getD (q + 3) 0#32 ++ img.us.getD (q + 2) 0#32) * 11400714819323198485#64 = a0 := ⟨_, rfl⟩
    rw [ha0] at hstart
    rw [show q + 2 + 1 = q + 3 from rfl, ha0]
    xcut (Cut2.vhash4 img g h sz q e (q + 4) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hunits, hlt,
        { chains := ?_, rdx := ?_, r11 := ?_, r10 := rfl, rsi := hrsi, ends := hends, isVar := hvar, off := hoff, lo := by omega, even := by omega, hi := by omega, small := hsmall }⟩
      · rw [show (q + 4 - (q + 2)) / 2 = 1 by omega]; exact hstart
      · have h1 : (s.regs.rdx.toBitVec + 4#64).toNat = q + 4 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hrdx]; omega
        exact h1
      · have h1 : (s.regs.rdi.toBitVec + s.regs.rsi.toBitVec - 8#64).toNat = e - 8 := by
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hrdi, hrsi]; omega
        exact h1
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2] at hm ⊢; xsep hm)
    · have h1 := hash_start_room (P := x.P) (h := h) (e := e) (j := q + 4) hsmall
      omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- A round of the four chains. -/
theorem r_vhash4 {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz q e j : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.vhash4 img g h sz q e j v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hunits, hlt, ⟨hch, hrdx, hr11, hr10, hrsi, hends, hvar, hoff, hlo, heven, hhi, hsmall⟩⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have htopi : x.img.top = x.st.top := hok.1.top
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hspan : h + entv.node.units ≤ x.P := Tiles2.le (Tiles2.at_node htiles hlt hentv)
  have hue : entv.node.units = sz := by rw [hnodev]; exact hunits
  have hns : v.small = false := small_false_of_var hvar
  have hsz : sz = 2 * v.words := by rw [← hunits]; exact units_not_small hns
  have hvs := var_span hvar
  have hkl : e = q + 2 + 2 * (genKeyWords v).length := by omega
  have hj1 : s.regs.rdx.toBitVec.toNat + 7 < img.us.length := by rw [hrdx]; omega
  have hkey : ChunkKeyAt2 x.img.us h v := hok.2.2.key2 h v hv hvar
  obtain ⟨i, hi⟩ : ∃ i, (j - (q + 2)) / 2 = i := ⟨_, rfl⟩
  have hji : j = q + 2 + 2 * i := by omega
  have hiw : i + 4 ≤ (genKeyWords v).length := by omega
  have hw : ∀ n, n < 4 → img.us.getD (j + 2 * n + 1) 0#32 ++ img.us.getD (j + 2 * n) 0#32 = (genKeyWords v).getD (i + n) 0#64 := by
    intro n hn
    have hk' := hkey (i + n) (by omega)
    rw [show h + 2 * (genOff v + 1 + (i + n)) = j + 2 * n from by omega] at hk'
    rw [← hk']
    exact u64At_congr (hinv.arena.high (j + 2 * n) (by omega)) (hinv.arena.high (j + 2 * n + 1) (by omega))
  have hr10' : s.regs.r10.toBitVec = 11400714819323198485#64 := hr10
  rw [hi] at hch
  have hstep := hch.step hiw
  have w0 : img.us.getD (j + 1) 0#32 ++ img.us.getD j 0#32 = (genKeyWords v).getD i 0#64 := hw 0 (by omega)
  have w1 : img.us.getD (j + 2 + 1) 0#32 ++ img.us.getD (j + 2) 0#32 = (genKeyWords v).getD (i + 1) 0#64 := hw 1 (by omega)
  have w2 : img.us.getD (j + 4 + 1) 0#32 ++ img.us.getD (j + 4) 0#32 = (genKeyWords v).getD (i + 2) 0#64 := hw 2 (by omega)
  have w3 : img.us.getD (j + 6 + 1) 0#32 ++ img.us.getD (j + 6) 0#32 = (genKeyWords v).getD (i + 3) 0#64 := hw 3 (by omega)
  rw [← w0, ← w1, ← w2, ← w3] at hstep
  simp only [cutCells2, StoreCells2, TierCells, O_PROMO_TOP, O_SCR_BASE]
  xrun hk
  all_goals rw [hrdx, hr10']
  all_goals
    obtain ⟨A, hA⟩ : ∃ A, (s.regs.rax.toBitVec ^^^ img.us.getD (j + 1) 0#32 ++ img.us.getD j 0#32) * 11400714819323198485#64 = A := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, (s.regs.rcx.toBitVec ^^^ img.us.getD (j + 2 + 1) 0#32 ++ img.us.getD (j + 2) 0#32) * 11400714819323198485#64 = B := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C, (s.regs.r8.toBitVec ^^^ img.us.getD (j + 4 + 1) 0#32 ++ img.us.getD (j + 4) 0#32) * 11400714819323198485#64 = C := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, (s.regs.r9.toBitVec ^^^ img.us.getD (j + 6 + 1) 0#32 ++ img.us.getD (j + 6) 0#32) * 11400714819323198485#64 = D := ⟨_, rfl⟩
    rw [hA, hB, hC, hD] at hstep
    have hj8 : (s.regs.rdx.toBitVec + 8#64).toNat = j + 8 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hrdx]; omega
  ·
    rename_i hbe
    have hle8 : j + 8 ≤ e - 8 := by
      have h1 : ¬ (s.regs.r11.toBitVec).ult (s.regs.rdx.toBitVec + 8#64) = true := by simpa using hbe
      simp only [BitVec.ult, decide_eq_true_eq] at h1
      rw [hj8, hr11] at h1; omega
    rw [hA, hB, hC, hD]
    xcut (Cut2.vhash4 img g h sz q e (j + 8) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hunits, hlt,
        { chains := ?_, rdx := hj8, r11 := hr11, r10 := hr10, rsi := hrsi, ends := hends, isVar := hvar, off := hoff, lo := by omega, even := by omega, hi := by omega, small := hsmall }⟩
      rw [show (j + 8 - (q + 2)) / 2 = i + 4 by omega]; exact hstep
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2, TierCells, O_PROMO_TOP, O_SCR_BASE] at hm ⊢; xsep hm)
    · omega
  all_goals
    have hgt8 : e < j + 16 := by
      have h1 : (s.regs.r11.toBitVec).ult (s.regs.rdx.toBitVec + 8#64) = true := by
        first
          | assumption
          | (have h2 : ¬ (s.regs.r11.toBitVec).ult (s.regs.rdx.toBitVec + 8#64) = false := by assumption
             simpa using h2)
      simp only [BitVec.ult, decide_eq_true_eq] at h1
      rw [hj8, hr11] at h1; omega
    have hr8 := hstep.fold (by omega)
    obtain ⟨a, ha⟩ : ∃ a, (((A ^^^ B) * 11400714819323198485#64 ^^^ C) * 11400714819323198485#64 ^^^ D) * 11400714819323198485#64 = a := ⟨_, rfl⟩
    rw [ha] at hr8
    rw [hA, hB, hC, hD, ha]
    have hr118 : (s.regs.r11.toBitVec + 8#64).toNat = e := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hr11]; omega
    have hPn : (BitVec.ofNat 64 x.P).toNat = x.P := by rw [BitVec.toNat_ofNat]; omega
    have hsbn : (BitVec.ofNat 64 x.sb).toNat = x.sb := by rw [BitVec.toNat_ofNat]; omega
  ·
    rename_i hltj
    have hlte : j + 8 < e := by
      simp only [BitVec.ult, decide_eq_true_eq] at hltj
      rw [hj8, hr118] at hltj; exact hltj
    xcut (Cut2.vhash img g h sz q e (j + 8) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hPn, hsbn, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hunits, hlt,
        { rax := ?_, rdx := hj8, r11 := hr118, r10 := hr10, rsi := hrsi, ends := hends, isVar := hvar, off := hoff, lo := by omega, even := by omega, hi := hlte, small := hsmall }⟩
      rw [show (j + 8 - (q + 2)) / 2 = i + 4 by omega]; exact hr8
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2, TierCells, O_PROMO_TOP, O_SCR_BASE] at hm ⊢; xsep hm)
    · omega
  ·
    rename_i hltj
    have hlte : e ≤ j + 8 := by
      have h1 : (s.regs.rdx.toBitVec + 8#64).ult (s.regs.r11.toBitVec + 8#64) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not] at h1
      rw [hj8, hr118] at h1; omega
    have hdone := hr8.done (by omega)
    subst hdone
    xcut (Cut2.vhashed img g h sz q e v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hPn, hsbn, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hunits, hlt,
        { rax := rfl, rsi := hrsi, ends := hends, isVar := hvar, off := hoff, hiq := by omega, small := hsmall }⟩
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2, TierCells, O_PROMO_TOP, O_SCR_BASE] at hm ⊢; xsep hm)
    · omega

end ConLecheX86.F2.Flush.Rehash
