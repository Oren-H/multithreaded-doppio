import ConLecheX86.F2.Flush.Rehash.Gen2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16
open ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left left_succ left_low4 left_above left_lo)

namespace ConLecheX86.F2.Flush.Rehash

variable [XHost]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- **The fold over a chunk's key words**, one word a turn. -/
theorem r_gtwo {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz n i : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.gtwo img g h sz n i v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hwords, hlt, ⟨⟨hrdx, hrsi, hrcx, hinGen, hpos, h16, hsl, hmiss⟩, hnf⟩, hvar, hi, hrax, hr10⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP1, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have htopi : x.img.top = x.st.top := hok.1.top
  have hcap32 : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hspan : h + entv.node.units ≤ x.P := Tiles2.le (Tiles2.at_node htiles hlt hentv)
  have hue : entv.node.units = sz := by rw [hnodev]; exact hwords
  have hvc : (cutTo x.st (h + sz)).node? h = some v := by
    rw [cutTo_node?, if_pos (show h < h + sz by have := units_ge_three v; omega)]
    exact hv
  obtain ⟨hfix, hkey, hbig, hnat⟩ := payload_at_cut2 hok.2.2 hv hvc hinv.arena
  have hsz : sz = 2 * v.words := by rw [← hwords]; exact units_not_small (small_false_of_var hvar)
  have hvs := var_span hvar
  have hq : (s.regs.r10.toBitVec + 2#64).toNat = h + 2 * (genOff v + 1 + i) := by
    rw [BitVec.toNat_add, hr10, show (2#64).toNat = 2 from rfl]; omega
  have hj1 : (s.regs.r10.toBitVec + 2#64).toNat + 1 < img.us.length := by omega
  have hword : img.us.getD ((s.regs.r10.toBitVec + 2#64).toNat + 1) 0#32 ++ img.us.getD (s.regs.r10.toBitVec + 2#64).toNat 0#32 = (genKeyWords v).getD i 0#64 := by
    rw [hq]; exact hkey hvar i hi
  have hlast : BitVec.ult (s.regs.r10.toBitVec + 4#64 - s.regs.rdi.toBitVec) s.regs.rsi.toBitVec = true ↔ i + 1 < (genKeyWords v).length := by
    have e : (s.regs.r10.toBitVec + 4#64 - s.regs.rdi.toBitVec).toNat = 2 * genOff v + 2 * i + 4 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hr10, hrdi, show (4#64).toNat = 4 from rfl]; omega
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, e, hrsi]
    omega
  simp only [cutCells2, StoreCells2]
  xrun hk
  ·
    have hc : BitVec.ult (s.regs.r10.toBitVec + 4#64 - s.regs.rdi.toBitVec) s.regs.rsi.toBitVec = true := by with_reducible assumption
    have hi1 := hlast.mp hc
    rw [hword, foldW_reg, hrax, ← fold_take_succ hi]
    xcut (Cut2.gtwo img g h sz n (i + 1) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hwords, hlt,
        { rdx := hrdx, rsi := hrsi, rcx := hrcx, inGen := hinGen, pos := hpos, ends := h16, lt := hsl, miss := hmiss, far := hnf }, hvar, hi1, rfl, ?_⟩
      exact hq.trans (by omega)
    · simp only [cutCells2, StoreCells2]
      xsep hm
    · exact room_lt (by omega)
  ·
    have hc : BitVec.ult (s.regs.r10.toBitVec + 4#64 - s.regs.rdi.toBitVec) s.regs.rsi.toBitVec = false := by with_reducible assumption
    have hi1 : i + 1 = (genKeyWords v).length := by
      have : ¬ i + 1 < (genKeyWords v).length := fun h1 => by rw [hlast.mpr h1] at hc; cases hc
      omega
    rw [hword, foldW_reg, hrax, ← fold_take_succ hi, hi1, List.take_length, show genKeyWords v = wayWords v from (ite_eq_left hvar).symm]
    xcut (Cut2.gplace img g h sz n v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hwords, hlt,
        { rdx := hrdx, rsi := hrsi, rcx := hrcx, inGen := hinGen, pos := hpos, ends := h16, lt := hsl, miss := hmiss, far := hnf }, rfl⟩
    · simp only [cutCells2, StoreCells2]
      xsep hm
    · exact room_lt (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- **A node of fixed size**: word 3 is added to the number of the home where it is key. -/
theorem r_gfix {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz n : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.gfix img g h sz n v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hwords, hlt, ⟨⟨hrdx, hrsi, hrcx, hinGen, hpos, h16, hsl, hmiss⟩, hnf⟩, hfixed, hrax⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP1, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have htopi : x.img.top = x.st.top := hok.1.top
  have hcap32 : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hspan : h + entv.node.units ≤ x.P := Tiles2.le (Tiles2.at_node htiles hlt hentv)
  have hue : entv.node.units = sz := by rw [hnodev]; exact hwords
  have hvc : (cutTo x.st (h + sz)).node? h = some v := by
    rw [cutTo_node?, if_pos (show h < h + sz by have := units_ge_three v; omega)]
    exact hv
  have htag0 : fld (hdrAt img.us h) 0 8 = tagOf v := by
    have hhd := (hinv.arena_at entv hentv).1.tag
    rw [hnodev] at hhd
    exact hhd
  have htag8 : BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 (tagOf v) := tagByte htag0
  have hu3 := units_ge_three v
  have hj0 : s.regs.rdi.toBitVec.toNat < img.us.length := by rw [hrdi]; omega
  obtain ⟨hfix, hkey, hbig, hnat⟩ := payload_at_cut2 hok.2.2 hv hvc hinv.arena
  have hu4 : 4 ≤ v.units := units_ge_four (small_false_of_fixed hfixed)
  have htag32 : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 (tagOf v) := by
    rw [hrdi, htag8]
    have := tagOf_lt8 v
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [cutCells2, StoreCells2]
  by_cases hk3 : genKey3 v = true
  ·
    have := units_of_key3 hk3
    have hj6 : s.regs.rdi.toBitVec.toNat + 6 < img.us.length := by rw [hrdi]; omega
    have hj7 : s.regs.rdi.toBitVec.toNat + 7 < img.us.length := by rw [hrdi]; omega
    have hw3 : img.us.getD (s.regs.rdi.toBitVec.toNat + 6 + 1) 0#32 ++ img.us.getD (s.regs.rdi.toBitVec.toNat + 6) 0#32 = genW3 v := by
      rw [hrdi]; exact (hfix hfixed).2 hk3
    xrun hk
    ·
      exfalso
      have h1 : (BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 8#32) = false := by with_reducible assumption
      have h2 : (BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 11#32) = false := by with_reducible assumption
      have h3 : (BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 26#32) = false := by with_reducible assumption
      rw [htag32] at h1 h2 h3
      rw [key3_by_tag] at hk3
      rcases (by simpa using hk3 : (tagOf v = 8 ∨ tagOf v = 11) ∨ tagOf v = 26) with (h | h) | h
      · rw [h] at h1; exact absurd h1 (by decide)
      · rw [h] at h2; exact absurd h2 (by decide)
      · rw [h] at h3; exact absurd h3 (by decide)
    all_goals
      rw [hw3, BitVec.add_comm, hrax]
      xcut (Cut2.gfw1 img g h sz n v)
      · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hwords, hlt,
          { rdx := hrdx, rsi := hrsi, rcx := hrcx, inGen := hinGen, pos := hpos, ends := h16, lt := hsl, miss := hmiss, far := hnf }, hfixed, rfl⟩
      · simp only [cutCells2, StoreCells2]
        xsep hm
      · exact room_lt (by omega)
  ·
    xrun hk
    · xcut (Cut2.gfw1 img g h sz n v)
      · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hwords, hlt,
          { rdx := hrdx, rsi := hrsi, rcx := hrcx, inGen := hinGen, pos := hpos, ends := h16, lt := hsl, miss := hmiss, far := hnf }, hfixed,
          by rw [genW3_of_not_key (Bool.not_eq_true _ ▸ hk3), BitVec.add_zero]; exact hrax⟩
      · simp only [cutCells2, StoreCells2]
        xsep hm
      · exact room_lt (by omega)
    all_goals
      exfalso
      have h1 := tagOf_lt8 v
      have h2 : ∀ c : Nat, c < 256 → BitVec.ofNat 32 (tagOf v) = BitVec.ofNat 32 c → tagOf v = c := by
        intro c hc he
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
      apply hk3
      rw [key3_by_tag]
      first
        | (have h : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 8#32 := by with_reducible assumption
           rw [htag32] at h; rw [h2 8 (by omega) h]; rfl)
        | (have h : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 11#32 := by with_reducible assumption
           rw [htag32] at h; rw [h2 11 (by omega) h]; rfl)
        | (have h : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 26#32 := by with_reducible assumption
           rw [htag32] at h; rw [h2 26 (by omega) h]; rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- **The two words of a node of fixed size.** -/
theorem r_gfw1 {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz n : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.gfw1 img g h sz n v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hwords, hlt, ⟨⟨hrdx, hrsi, hrcx, hinGen, hpos, h16, hsl, hmiss⟩, hnf⟩, hfixed, hrax⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP1, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have htopi : x.img.top = x.st.top := hok.1.top
  have hcap32 : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hspan : h + entv.node.units ≤ x.P := Tiles2.le (Tiles2.at_node htiles hlt hentv)
  have hue : entv.node.units = sz := by rw [hnodev]; exact hwords
  have hvc : (cutTo x.st (h + sz)).node? h = some v := by
    rw [cutTo_node?, if_pos (show h < h + sz by have := units_ge_three v; omega)]
    exact hv
  obtain ⟨hfix, hkey, hbig, hnat⟩ := payload_at_cut2 hok.2.2 hv hvc hinv.arena
  have hu4 : 4 ≤ v.units := units_ge_four (small_false_of_fixed hfixed)
  have hj2 : s.regs.rdi.toBitVec.toNat + 2 < img.us.length := by rw [hrdi]; omega
  have hj3 : s.regs.rdi.toBitVec.toNat + 3 < img.us.length := by rw [hrdi]; omega
  simp only [cutCells2, StoreCells2]
  xrun hk
  have hw1 : img.us.getD (s.regs.rdi.toBitVec.toNat + 2 + 1) 0#32 ++ img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = genW1 v := by
    rw [hrdi]; exact (hfix hfixed).1
  have hnv : genVar v = false := by
    cases hg : genVar v with
    | false => rfl
    | true =>
      exfalso
      rcases var_cases hg with ⟨a, rfl, ha⟩ | ⟨ls, rfl⟩ | ⟨y, rfl⟩ | ⟨b, rfl⟩
      · have := of_decide_eq_true hfixed; omega
      all_goals cases hfixed
  rw [hw1, hrax, BitVec.add_comm (BitVec.ofNat 64 (placeOf n)), foldW_reg, foldW_reg, ← fold_fix hnv]
  xcut (Cut2.gplace img g h sz n v)
  · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hwords, hlt,
      { rdx := hrdx, rsi := hrsi, rcx := hrcx, inGen := hinGen, pos := hpos, ends := h16, lt := hsl, miss := hmiss, far := hnf }, rfl⟩
  · simp only [cutCells2, StoreCells2]
    xsep hm
  · exact room_lt (by omega)

end ConLecheX86.F2.Flush.Rehash
