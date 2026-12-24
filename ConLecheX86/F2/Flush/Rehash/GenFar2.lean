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
/-- **Sixteen slots seen**: when the 65 further homes are used up, slot after slot round the table; else the number of the next home, and the node's words. -/
theorem r_gfar {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz d : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.gfar img g h sz d v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hwords, hlt, ⟨hrax, hr11⟩, ⟨hrdx, hrsi, hrcx, hinGen, hpos, h16, hsl, hmiss⟩⟩ := hpre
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
  have hd32 := hinv.tables.tgen.seqLen_lt
  have hfar : (512#32).ult (BitVec.setWidth 32 s.regs.rcx.toBitVec) = true ↔ 528 ≤ d + 1 := by
    rw [hrcx, BitVec.ult_eq_decide, decide_eq_true_eq]
    exact left_above h16 hpos (by omega)
  have hseed : d + 1 < 528 → BitVec.setWidth 64 ((520#32 - BitVec.setWidth 32 s.regs.rcx.toBitVec) >>> 3) = BitVec.ofNat 64 (placeOf (d + 1)) := by
    intro hn
    rw [hrcx]
    exact left_seed (by omega) h16
  have hsgn := hash_sign v hrdx
  simp only [cutCells2, StoreCells2, GenCells]
  xrun hk
  ·
    have ha : (512#32).ult (BitVec.setWidth 32 s.regs.rcx.toBitVec) = false := by with_reducible assumption
    have hm1 : (BitVec.setWidth 32 s.regs.rdx.toBitVec).msb = false := by with_reducible assumption
    have hn : d + 1 < 528 := Nat.lt_of_not_le fun hc => by rw [hfar.mpr hc] at ha; cases ha
    have hf : genVar v = false := by rw [← hsgn]; exact hm1
    have hfixed : genFixed v = true := by
      have hi := hinGen
      unfold inGen at hi
      rw [hf, Bool.or_false] at hi
      exact hi
    xcut (Cut2.gfix img g h sz (d + 1) v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hwords, hlt,
        { rdx := hrdx, rsi := hrsi, rcx := hrcx, inGen := hinGen, pos := hpos, ends := h16, lt := hsl, miss := hmiss, far := hn }, hfixed, hseed hn⟩
    · simp only [cutCells2, StoreCells2, GenCells]
      xsep hm
    · exact room_lt (Nat.lt_of_le_of_lt (by omega) (gfar_room (c := 0) h16 hn hsl (by omega)))
  ·
    have ha : (512#32).ult (BitVec.setWidth 32 s.regs.rcx.toBitVec) = false := by with_reducible assumption
    have hm1 : (BitVec.setWidth 32 s.regs.rdx.toBitVec).msb = true := by with_reducible assumption
    have hq : (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 9#8) = false := by with_reducible assumption
    have hn : d + 1 < 528 := Nat.lt_of_not_le fun hc => by rw [hfar.mpr hc] at ha; cases ha
    have hvar : genVar v = true := by rw [← hsgn]; exact hm1
    have hoff : genOff v = 0 := by
      rw [off_of_tag hvar]
      refine ite_eq_right fun h9 => ?_
      rw [hrdi, htag8, h9] at hq
      exact absurd hq (by decide)
    have hvs := var_span hvar
    have hsz : sz = 2 * v.words := by rw [← hwords]; exact units_not_small (small_false_of_var hvar)
    xcut (Cut2.gtwo img g h sz (d + 1) 0 v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hwords, hlt,
        { rdx := hrdx, rsi := hrsi, rcx := hrcx, inGen := hinGen, pos := hpos, ends := h16, lt := hsl, miss := hmiss, far := hn }, hvar,
        var_klen_pos hvar, hseed hn, by rw [hoff]; exact hrdi⟩
    · simp only [cutCells2, StoreCells2, GenCells]
      xsep hm
    · exact room_lt (Nat.lt_of_le_of_lt (by omega) (gfar_room (c := (genKeyWords v).length) h16 hn hsl (by omega)))
  ·
    have ha : (512#32).ult (BitVec.setWidth 32 s.regs.rcx.toBitVec) = false := by with_reducible assumption
    have hm1 : (BitVec.setWidth 32 s.regs.rdx.toBitVec).msb = true := by with_reducible assumption
    have hq : BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 9#8 := by with_reducible assumption
    have hn : d + 1 < 528 := Nat.lt_of_not_le fun hc => by rw [hfar.mpr hc] at ha; cases ha
    have hvar : genVar v = true := by rw [← hsgn]; exact hm1
    have hoff : genOff v = 3 := by
      rw [off_of_tag hvar]
      refine ite_eq_left ?_
      rw [hrdi, htag8] at hq
      have h1 := congrArg BitVec.toNat hq
      have h2 := tagOf_lt8 v
      rw [BitVec.toNat_ofNat, show (9#8).toNat = 9 from rfl] at h1
      omega
    have hvs := var_span hvar
    have hsz : sz = 2 * v.words := by rw [← hwords]; exact units_not_small (small_false_of_var hvar)
    xcut (Cut2.gtwo img g h sz (d + 1) 0 v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hwords, hlt,
        { rdx := hrdx, rsi := hrsi, rcx := hrcx, inGen := hinGen, pos := hpos, ends := h16, lt := hsl, miss := hmiss, far := hn }, hvar,
        var_klen_pos hvar, hseed hn, ?_⟩
      show (s.regs.rdi.toBitVec + 6#64).toNat = _
      rw [BitVec.toNat_add, hrdi, hoff, show (6#64).toNat = 6 from rfl]
      omega
    · simp only [cutCells2, StoreCells2, GenCells]
      xsep hm
    · exact room_lt (Nat.lt_of_le_of_lt (by omega) (gfar_room (c := (genKeyWords v).length) h16 hn hsl (by omega)))
  ·
    have ha : (512#32).ult (BitVec.setWidth 32 s.regs.rcx.toBitVec) = true := by with_reducible assumption
    have hn := hfar.mp ha
    xcut (Cut2.gprobe img g h sz (d + 1) v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hwords, hlt,
        { rax := hinv.tables.tgen.on_step hrax (Or.inr hn), r11 := hr11, rdx := hrdx, rsi := hrsi, rcx := hrcx, inGen := hinGen, miss := hmiss }⟩
    · simp only [cutCells2, StoreCells2, GenCells]
      xsep hm
    · exact room_lt (gprobe_on_room hsl)

end ConLecheX86.F2.Flush.Rehash
