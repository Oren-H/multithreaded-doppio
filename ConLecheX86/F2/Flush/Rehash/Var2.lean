import ConLecheX86.F2.Flush.Rehash.Fix2
import ConLecheX86.FlushCone.Prove.Cap16.RehashVar

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-- **The low byte of a chunk's key-tag unit is its key tag**. -/
theorem keytag_of2 {us : List (BitVec 32)} {h : Nat} {v : Node} (hvar : genVar v = true)
    (htag0 : fld (hdrAt us h) 0 8 = tagOf v)
    (hbig : ∀ n, v = .e (.natLit n) → u64At us (h + 6) = 29#64) :
    (us.getD (h + 2 * genOff v) 0).toNat % 256 = genKeyTag v := by
  rcases var_cases hvar with ⟨n, rfl, hn⟩ | ⟨ls, rfl⟩ | ⟨y, rfl⟩ | ⟨b, rfl⟩
  · have h29 := hbig n rfl
    have hl := u64At_low us (h + 6)
    rw [h29] at hl
    show (us.getD (h + 2 * 3) 0).toNat % 256 = 29
    rw [show h + 2 * 3 = h + 6 from rfl, ← hl]
    rfl
  · simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one, Nat.reducePow] at htag0
    show (us.getD (h + 2 * 0) 0).toNat % 256 = 21
    have := (us.getD h 0).isLt
    rw [show h + 2 * 0 = h from rfl]
    have ht : tagOf (Node.ls ls) = 21 := rfl
    rw [ht] at htag0
    omega
  · simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one, Nat.reducePow] at htag0
    show (us.getD (h + 2 * 0) 0).toNat % 256 = 28
    have := (us.getD h 0).isLt
    rw [show h + 2 * 0 = h from rfl]
    have ht : tagOf (Node.s y) = 28 := rfl
    rw [ht] at htag0
    omega
  · simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one, Nat.reducePow] at htag0
    show (us.getD (h + 2 * 0) 0).toNat % 256 = 28
    have := (us.getD h 0).isLt
    rw [show h + 2 * 0 = h from rfl]
    have ht : tagOf (Node.bs b) = 28 := rfl
    rw [ht] at htag0
    omega

variable [XHost]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The chunk hash's first value. -/
theorem r_var {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz q e : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.var img g h sz q e v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hunits, hlt, ⟨hrdx, hrsi, hvar, hends, hoff, hiq, hsmall⟩, hshort⟩ := hpre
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
  have hjq : s.regs.rdx.toBitVec.toNat < img.us.length := by rw [hrdx]; omega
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
  have hseed : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD q 0#32))) *
      11400714819323198485#64 = hpart v 0 := by
    have hw : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD q 0#32))) =
        BitVec.ofNat 64 (genKeyTag v) := by
      apply BitVec.eq_of_toNat_eq
      have hk' : (img.us.getD q 0#32).toNat % 256 = genKeyTag v := hktag
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have := (img.us.getD q 0#32).isLt
      omega
    rw [hw, BitVec.mul_comm]
    rfl
  simp only [cutCells2, StoreCells2]
  xrun hk
  rw [hrdx, hseed]
  xcut (Cut2.vhash img g h sz q e (q + 2) v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hunits, hlt,
      { rax := ?_, rdx := ?_, r11 := ?_, r10 := ?_, rsi := hrsi, ends := hends, isVar := hvar,
        off := hoff, lo := Nat.le_refl _, even := ?_, hi := by omega, small := hsmall }⟩
    · rw [Nat.sub_self]; exact KeyRest.of_hpart hvar hshort 0
    · have hq1 : (s.regs.rdx.toBitVec + 2#64).toNat = q + 2 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hrdx]
        omega
      exact hq1
    · have h1 : (s.regs.rdi.toBitVec + s.regs.rsi.toBitVec).toNat = e := by
        simp only [BitVec.toNat_add, hrdi, hrsi]
        omega
      exact h1
    · rfl
    · omega
  · first
      | exact hm
      | (simp only [cutCells2, StoreCells2] at hm ⊢
         first
           | exact hm
           | xsep hm)
      | (simp only [cutCells2, StoreCells2]
         xsep hm)
  · exact hash_start_room hsmall

end ConLecheX86.F2.Flush.Rehash
