import ConLecheX86.F2.Flush.Rehash.Llist2
import ConLecheX86.FlushCone.Prove.Cap16.RehashNatLit

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-- A natural literal is never a 12-byte node. -/
theorem natlit_not_small {v : Node} (h9 : tagOf v = 9) : v.small = false :=
  not_small_of_tag (by omega)

/-- A big literal's limb count is its first key word, at unit `h + 8`, and the node is `10 + 2 k` units. The count
is a NUMBER. -/
theorem natlit_units2 {us : List (BitVec 32)} {h : Nat} {w : BitVec 64} {v : Node} (h9 : tagOf v = 9)
    (hnb : NatBitOK w v) (hbit : ConLecheX86.Prove.Store.fld w 11 1 = 1) (hkey : ChunkKeyAt2 us h v) :
    ∃ m, u64At us (h + 8) = BitVec.ofNat 64 m ∧ v.units = 10 + 2 * m := by
  cases v with
  | e e =>
    cases e <;>
      first
        | (simp only [tagOf] at h9 <;> omega)
        | (rename_i n
           simp only [NatBitOK] at hnb
           have hge : 2 ^ 64 ≤ n := by rw [← hnb]; exact hbit
           refine ⟨limbs n, ?_, ?_⟩
           · have hk0 := hkey 0 (by simp [genKeyWords])
             rw [show h + 2 * (genOff (Node.e (.natLit n)) + 1 + 0) = h + 8 from by simp [genOff]] at hk0
             simpa [genKeyWords] using hk0
           · rw [units_not_small rfl]
             simp [Node.words, Nat.not_lt.mpr hge]
             omega)
  | l l => cases l <;> simp only [tagOf] at h9 <;> omega
  | ls us => simp only [tagOf] at h9; omega
  | n n => cases n <;> simp only [tagOf] at h9 <;> omega
  | s y => simp only [tagOf] at h9; omega
  | bs y => simp only [tagOf] at h9; omega

/-- `leaq 10(%rsi,%rsi)` on 64 bits, when it does not wrap. -/
theorem lea10_toNat {m : Nat} (hm : 10 + 2 * m < 2 ^ 64) :
    (BitVec.ofNat 64 m + BitVec.ofNat 64 m + 10#64).toNat = 10 + 2 * m := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega)]
  omega

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_natlit2 {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.natlit img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnra, hnrc⟩, hrsi, hrdx, h9⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hnat : NatBitOK (hdrAt x.img.us h) v := hok.2.2.natBit2 h v hv
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have hcap : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  have htopi : x.img.top = x.st.top := hok.1.top
  have hspan : h + v.units ≤ x.P := by
    have ht := Tiles2.le (Tiles2.at_node htiles hlt hentv)
    rw [hnodev] at ht
    exact ht
  have hns : v.small = false := natlit_not_small h9
  xrun hk
  ·
    have hzero : BitVec.setWidth 32 s.regs.rax.toBitVec &&& 2048#32 = 0#32 := by assumption
    have hbit : ConLecheX86.Prove.Store.fld (hdrAt x.img.us h) 11 1 = 0 := by
      rw [← hnra]
      exact test2048_fld.mp hzero
    obtain ⟨hfixed, hw3, hwords⟩ := natlit_small h9 hnat hbit
    have hu6 : v.units = 6 := by rw [units_not_small hns, hwords]
    xcut (Cut2.fix img g h 6 v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, ⟨hv, letBehindB_tag (by omega)⟩, hu6, hlt, { rdx := by rw [hw3]; exact hrdx, rcx := hnrc, rsi := hrsi, fixed := hfixed }⟩
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2] at hm ⊢; xsep hm)
    · exact room_lt (by omega)
  ·
    have hset : (BitVec.setWidth 32 s.regs.rax.toBitVec &&& 2048#32 == 0#32) = false := by assumption
    have hbit : ConLecheX86.Prove.Store.fld (hdrAt x.img.us h) 11 1 = 1 := by
      have hne : ¬ (BitVec.setWidth 32 s.regs.rax.toBitVec &&& 2048#32 = 0#32) := by
        simpa using hset
      have h0 : ¬ (ConLecheX86.Prove.Store.fld s.regs.rax.toBitVec 11 1 = 0) := fun hc => hne (test2048_fld.mpr hc)
      rw [← hnra]
      simp only [ConLecheX86.Prove.Store.fld] at h0 ⊢
      omega
    obtain ⟨hvar, hoff⟩ := natlit_var h9 hnat hbit
    have hkey : ChunkKeyAt2 x.img.us h v := hok.2.2.key2 h v hv hvar
    obtain ⟨m0, hw8, hunits⟩ := natlit_units2 h9 hnat hbit hkey
    have hhigh8 : u64At img.us (h + 8) = u64At x.img.us (h + 8) :=
      u64At_congr (hinv.arena.high (h + 8) (by omega)) (hinv.arena.high (h + 9) (by omega))
    have hm10 : 10 + 2 * m0 < 2 ^ 64 := by omega
    have hrd : X86WP.MemRd (SepProp.Satisfies (cutCells2 x ra R img g s))
        (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 32#64) .W64 (u64At img.us (h + 8)) :=
      MemRd.of_words32_u64_ix (c := 32) (cutCells2_arena x ra R img g s) (by rw [hrdi]) rfl (by omega)
    xrun hk
    xcut (Cut2.vlen img g h v.units (h + 6) (h + v.units) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, ⟨hv, letBehindB_tag (by omega)⟩, rfl, hlt,
        { rdx := ?_, rsi := ?_, isVar := hvar, ends := rfl, off := by rw [hoff], hiq := by omega,
          small := by omega }, fun us hu => by rw [hu] at h9; exact absurd (show (21 : Nat) = 9 from h9) (by decide)⟩
      · have hq : (s.regs.rdi.toBitVec + 6#64).toNat = h + 6 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hrdi]
          omega
        exact hq
      · rw [hhigh8, hw8, hunits]
        exact lea10_toNat hm10
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2] at hm ⊢; xsep hm)
    · exact room_lt (by omega)

end ConLecheX86.F2.Flush.Rehash
