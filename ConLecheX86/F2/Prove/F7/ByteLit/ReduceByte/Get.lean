import ConLecheX86.F2.Prove.F7.ByteLit.ReduceByte.Frame

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ReduceByte
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F7.ReduceNat (CPre name_facts ls_facts tag8_eq tag8_ne)
open ConLecheX86.Prove.F7.ReduceNat (FrameC t_of_s sub24_nat sub24_8 sub24_al const_kids tag_const_iff
  tag_natLit_iff slot_eq slot_ne)
open ConLecheX86.Prove.F7.RecEtaTele (to_any2)

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The byte at the index `n` of the bytes at the unit `tb`, read at the address of the code. -/
theorem byte_rd {P F : SepProp} {B c r : BitVec 64} {us : List (BitVec 32)} {tn n : Nat} {bs : List UInt8}
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hspan : tn + 4 + 2 * ((bs.length + 7) / 8) ≤ us.length)
    (hn : n < bs.length)
    (hbyte : ∀ i (hi : i < bs.length),
      ((us.getD (tn + 4 + i / 4) 0#32 >>> (8 * (i % 4))).setWidth 8).toNat = (bs[i]'hi).toNat)
    (hc : c = B + BitVec.ofNat 64 (4 * tn + 16)) (hr : r = BitVec.ofNat 64 n) :
    ∃ v : BitVec 8, v.toNat = (bs[n]'hn).toNat ∧ MemRd (Satisfies P) (c + r) .W8 v := by
  have hrd := MemRd.of_words32_unitU (j := (4 * tn + 16 + n) / 4) (o := (4 * tn + 16 + n) % 4) (w := .W8) h
    (by simp [Width.bytes]; omega) (by omega)
  have e : B + BitVec.ofNat 64 (4 * ((4 * tn + 16 + n) / 4)) + BitVec.ofNat 64 ((4 * tn + 16 + n) % 4) = c + r := by
    rw [hc, hr, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; omega
  rw [e] at hrd
  refine ⟨_, ?_, hrd⟩
  have e1 : (4 * tn + 16 + n) / 4 = tn + 4 + n / 4 := by omega
  have e2 : (4 * tn + 16 + n) % 4 = n % 4 := by omega
  rw [e1, e2]; exact hbyte n hn

theorem byte_rdok {B c r : BitVec 64} {L tn n len : Nat} (hB : RdOK B (4 * L)) (hL : L ≤ 2 ^ 32)
    (hspan : tn + 4 + 2 * ((len + 7) / 8) ≤ L) (hn : n < len)
    (hc : c = B + BitVec.ofNat 64 (4 * tn + 16)) (hr : r = BitVec.ofNat 64 n) : RdOK (c + r) 1 :=
  hB.within (by
    rw [hc, hr, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega)

set_option maxHeartbeats 2000000 in
theorem get_end {kk : Nat} (hk : XInfixAt code kk) {nc : Nat} (hnc : nc ≤ 65536)
    (hmk : (mkNatLitK V nc).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    {f : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s : MachineData} {σc : RState}
    {xc : KImg V} {φc : Nat} (hpre : CPre V f x t σc xc φc s) {tb : Handle} {n : Nat} {bs : ByteArray} {ok : Bool}
    (hbx : s.regs.rbx.toBitVec.toNat = tb) (hbp : Idx s.regs.rbp.toBitVec n) (hb : σc.store.viewB? tb = some bs)
    (hax : s.regs.rax.toBitVec.toNat = ok.toNat)
    (hno : ok = false → rbM V K f x x.σ = .ok (none, σc))
    (hyes : ok = true → ∀ r σ2, mkNatLitHF2 (ConLeche.byteGetAsNat bs n) σc = .ok (r, σ2) →
      rbM V K f x x.σ = .ok (some r, σ2)) :
    wpS (⸨prog|
        testl %eax, %eax
        je reduce_byte__none
        xorl %edi, %edi
        cmpq 8(%r15,%rbx,4), %rbp
        jae reduce_byte__mk
        leaq 16(%r15,%rbx,4), %rcx
        movzbl (%rcx,%rbp), %edi⸩)
      (fun s' => Runs (Host.addrOf (kk + List.length b0 + List.length b1 + List.length b2)) s'
        ((cuts V K f x R ra t).Tgt ((reduceByteC V K f).Outcome 0 x R ra t) 1))
      (fun a s' => Runs a s' ((cuts V K f x R ra t).Tgt ((reduceByteC V K f).Outcome 0 x R ra t) 1)) s
      (SepProp.Satisfies (CMem V x R ra t xc φc)) := by
  have hBr := rdB hpre
  have hrep := krep hpre
  obtain ⟨hlenw, hspan, hn32, hbyte⟩ := ByteLit.bytes_at hrep.1 (V.payload hrep.2.1) hb
  have hus : xc.img.us.length ≤ 2 ^ 32 := by rw [hrep.1.arena.len]; exact hrep.1.wf2.cap_le
  have hbx4 : s.regs.rbx.toBitVec.toNat + 4 ≤ xc.img.us.length := by rw [hbx]; simp only [Handle] at *; omega
  simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← S_eq hpre, ← B_eq hpre]
  xrun hk
  · have hok := ok_false hax (by assumption)
    xcut (.none σc xc φc)
    · exact ⟨hpre, hno hok⟩
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← S_eq hpre, ← B_eq hpre]
      xsep hm
  · have hlt : s.regs.rbp.toBitVec.ult (u64At xc.img.us (s.regs.rbx.toBitVec.toNat + 2)) = true := by assumption
    have hok := ok_true hax (by assumption)
    rw [hbx, hlenw] at hlt
    have hltn : s.regs.rbp.toBitVec.toNat < bs.data.toList.length := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hlt
      rwa [Nat.mod_eq_of_lt (Nat.lt_trans hn32 (by decide))] at hlt
    have hn := (hbp.lt_iff hn32).1 hltn
    have hr : s.regs.rbp.toBitVec = BitVec.ofNat 64 n := by
      rw [← hbp.eq_of_lt hn32 hltn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hc : s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + 16#64 =
        s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * tb + 16) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hbx]
      omega
    obtain ⟨v, hv, hrd⟩ := byte_rd (P := CMem V x R ra t xc φc) (B := s.regs.r15.toBitVec)
      (by rw [B_eq hpre]; simp only [CMem, KCells, StoreCells2]; xent) hspan hn hbyte hc hr
    have hrok := byte_rdok hBr hus hspan hn hc hr
    simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2] at hrd
    rw [← S_eq hpre, ← B_eq hpre] at hrd
    clear hbyte
    xrun hk
    refine wpS_ent ?_ (mk_go V K hk hnc hmk (by exact hpre) (ConLeche.byteGetAsNat bs n) ?_ (hyes hok))
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← S_eq hpre, ← B_eq hpre]
      xent
    · rw [get_lt hn, ← hv]; simp only [BitVec.toNat_setWidth]; have := v.isLt; omega
  · have hlt : s.regs.rbp.toBitVec.ult (u64At xc.img.us (s.regs.rbx.toBitVec.toNat + 2)) = false := by assumption
    have hok := ok_true hax (by assumption)
    rw [hbx, hlenw] at hlt
    have hltn : ¬ s.regs.rbp.toBitVec.toNat < bs.data.toList.length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hlt
      rwa [Nat.mod_eq_of_lt (Nat.lt_trans hn32 (by decide))] at hlt
    have hn : bs.data.toList.length ≤ n := Nat.le_of_not_lt fun h => hltn ((hbp.lt_iff hn32).2 h)
    refine wpS_ent ?_ (mk_go V K hk hnc hmk (by exact hpre) (ConLeche.byteGetAsNat bs n) ?_ (hyes hok))
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← S_eq hpre, ← B_eq hpre]
      xent
    · rw [get_ge hn]; rfl

set_option maxHeartbeats 2000000 in
/-- **The label `reduce_byte__get`**. -/
theorem r_get {kk : Nat} (hk : XInfixAt code kk) {nc : Nat} (hnc : nc ≤ 65536)
    (hlit : (litByteK V nc).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hmk : (mkNatLitK V nc).Meets 0 (Kraken.Labels.label! "st_mk_natlit")) (f : Nat)
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σc : RState) (xc : KImg V) (φc : Nat) (tb : Handle) (n : Nat) :
    (cuts V K f x R ra t).Region ((reduceByteC V K f).Outcome 0 x R ra t) (.get σc xc φc tb n) := by
  xenter hk
  obtain ⟨hpre, hbx, hbp, hb, hrun⟩ := hpre
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hb
  xrun hk
  refine call_go V K (by xtgt) hlit () hnc (by exact hpre) (fuel_top hpre) (by rfl) ?_
  intro s2 lv σ2 x2 φ2 hm2 hres2 hpre2 hbx2 hbp2 hext2
  have hb2 := ByteLit.viewB_ext hext2 hbs
  refine get_end V K hk hnc hmk hpre2 (tb := tb) (n := n) (by rw [hbx2]; exact hbx) (by rw [hbp2]; exact hbp) hb2 hres2
    ?_ ?_
  · intro h; subst h; exact hrun.trans (get_no hm2)
  · intro h r σ3 hm3; subst h; exact hrun.trans (get_ok hm2 hb2 hm3)

end Region
end
end ConLecheX86.F2.Prove.F7.ReduceByte
