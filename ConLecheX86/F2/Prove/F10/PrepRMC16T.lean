import ConLecheX86.F2.Prove.F10.PrepRMC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Prove.F10.PrepCutsC16T
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenSlots

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep ConLecheX86.F2.Prove.F10.PrepPure
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.PrepareC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.PrepareC16

variable [XHost]

set_option maxHeartbeats 2000000 in
theorem r_aMemT {H : HoistSpec} (K : H.Img → H.Img → Prop) {k : Nat} (hk : XInfixAt code k) (dh : Nat) (x : Args H) (R : SepProp)
    (ra : Int64) (t : MachineData) (cs : List (BitVec 32)) (blk : List CInfoH) (nm : List Handle) :
    (cuts dh x R ra t).Region ((F2.Prove.F10.PrepTwinC16.prPrepCK H K).Outcome (dh + 48) x R ra t) (.aMem cs blk nm) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
    ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h9, h10, h11, h12, h13⟩, hr6, hrN, ⟨hcl, hcd⟩, hpk,
    ⟨nP, hd0⟩, hnm, hnml, hrdi, hb18, ⟨p, hrsi, hpt, hr8, hmems⟩⟩ := hpre
  have hS := hsa.1
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hDw : WrOK x.d.db (8 * x.d.dw.length) := hda.2.1
  have hKw : WrOK x.d.bb (8 * x.d.bw.length) := hda.2.2
  have hOw : WrOK x.o.ob (4 * cs.length) := by rw [hcl]; exact hoa
  have hnc := hds.nle
  have hc58 := hds.cap58
  have htb := hds.tle
  have hb32 := hds.bcap32
  have hdl := hds.dlen
  have hbl := hds.blen
  have hcs6 : x.d.n ≤ cs.length := by rw [hcl]; exact Nat.le_trans hds.nle hcap.1
  simp only [fr, body, StoreCells2, DeclCells, OrderCells]
  rw [← h11] at hOw ⊢
  rw [← h12] at hKw hrsi ⊢
  rw [← h9] at hDw ⊢
  have a0 := rm_addr0 _ _ p hrsi (by omega)
  have a8 := rm_addr _ _ p 8 hrsi (by omega)
  have a20 := rm_addr _ _ p 20 hrsi (by omega)
  have hRs : WrOK s.regs.rsi.toBitVec (8 * x.d.bw.length - 8 * p) := hKw.within (by rw [a0]; omega)
  xstep 5
  rotate_left
  · xend; exact prep_endT (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by give_mem hm)
  · rename_i hz h4
    have h4' : 4 ≤ s.regs.r8.toBitVec.toNat := by
      simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h4; omega
    have hz1 : s.regs.rdi.toBitVec ≠ 0#64 := by simpa using hz
    have hz2 : s.regs.rdi.toBitVec.toNat ≠ 0 := fun h => hz1 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have hlt : nm.length < blk.length := by omega
    rw [List.drop_eq_getElem_cons hlt] at hmems
    obtain ⟨hm0, hmems'⟩ := hmems
    have hnm' := rm_nm_next blk nm hnm hlt
    have hW := rm_mem_words hm0
    have hname := rm_mem_name hm0
    have hd0mem : DeclH.indDecl blk nP ∈ x.ds.toList := List.mem_of_getElem? hd0
    obtain ⟨hn3, hfl⟩ := hkf _ hd0mem blk[nm.length].cv.name
      (show _ ∈ blk.map (·.cv.name) from List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩)
    have j8 : (8 * p + 8) / 8 = p + 1 := by omega
    xstep 1
    simp only [a8, j8]
    have hrdx : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD (p + 1) 0#64)) =
        BitVec.ofNat 64 blk[nm.length].cv.name := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [← hname]
      try omega
    rw [hrdx]
    have hnm32 : blk[nm.length].cv.name < 2 ^ 32 := by rw [← hname]; exact Nat.mod_lt _ (by decide)
    obtain ⟨n, hN⟩ : ∃ n : Nat, blk[nm.length].cv.name = n := ⟨_, rfl⟩
    rw [hN] at hnm' hfl hn3 hname hnm32 ⊢
    have i2 := addr4 s.regs.r15.toBitVec n 20 hnm32 (by decide)
    have hkl := ra_keys_len x hpre5 hkeys
    have hnext := rm_step_next x.keys x.ds.toList cs s.regs.rbx.toBitVec.toNat (nflag x.img.us n) n nm
      (by omega) hr6 (by omega) hkl hfl hpk
    have hF32 : nflag x.img.us n < 32 := Nat.mod_lt _ (by decide)
    have j1 : (4 * n + 20) / 4 = n + 5 := by omega
    have j2 : (4 * n + 20) % 4 = 0 := by omega
    have hnmN : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
    have hn3' : n + 6 ≤ x.img.us.length := hn3
    have j0 : 8 * p / 8 = p := by omega
    have j20 : (8 * p + 20) / 8 = p + 2 := by omega
    have j20m : (8 * p + 20) % 8 = 4 := by omega
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hBw (fun hU => ?_)
    obtain ⟨rf, af⟩ := hU.low8 (BitVec.ofNat 64 n) 20 5 rfl (by rw [hnmN]; omega)
    xstep 5
    rotate_left
    · rename_i hja
      simp only [i2, j1, j2, hnmN, Nat.reduceMul, ra_flag] at hja ⊢
      obtain ⟨hF1, hF6⟩ := ra_ja _ hF32 hja
      rw [ra_rcx _ hF1 hF6]
      have hi4 : (BitVec.ofNat 64 (nflag x.img.us n - 1) * 4#64).toNat / 4 = nflag x.img.us n - 1 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have hsw1 : BitVec.setWidth 32 (s.regs.rbx.toBitVec + 1#64) =
          BitVec.ofNat 32 (s.regs.rbx.toBitVec.toNat + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      xrun hk
      all_goals first
        | (xend; exact prep_endT (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by give_mem hm))
        | (rename_i hz hkind hjb
           rw [hi4] at hz
           have hset := ra_stepT_set cs _ s.regs.rbx.toBitVec.toNat hF1 hF6 hz
           have hnx := hnext
           rw [hset] at hnx
           have hl6 : (cs.set (nflag x.img.us n - 1) (BitVec.ofNat 32 (s.regs.rbx.toBitVec.toNat + 1))).length =
               x.o.cells.length := by rw [List.length_set, hcl]
           have hd6 : (cs.set (nflag x.img.us n - 1) (BitVec.ofNat 32 (s.regs.rbx.toBitVec.toNat + 1))).drop 5 =
               x.o.cells.drop 5 := by rw [← hset, stepT_drop5, hcd]
           simp only [hi4, hsw1]
           rm_leaf (cs.set (nflag x.img.us n - 1) (BitVec.ofNat 32 (s.regs.rbx.toBitVec.toNat + 1))))
        | (rename_i hz hkind hjb
           rw [hi4] at hz
           have hz' : cs.getD (nflag x.img.us n - 1) 0#32 ≠ 0#32 := by simpa using hz
           have hnx := hnext
           rw [ra_stepT_full cs _ _ hz'] at hnx
           have hl6 := hcl
           have hd6 := hcd
           rm_leaf cs)
    xrun hk
    all_goals first
      | (xend; exact prep_endT (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by give_mem hm))
      | (rename_i hja hkind hjb
         simp only [i2, j1, j2, hnmN, Nat.reduceMul, ra_flag] at hja
         have hnx := hnext
         rw [ra_stepT_skip cs (nflag x.img.us n) s.regs.rbx.toBitVec.toNat (ra_ja_t _ hF32 hja)] at hnx
         have hl6 := hcl
         have hd6 := hcd
         rm_leaf cs)
  · xrun hk
    rename_i hz
    have hz2 : s.regs.rdi.toBitVec.toNat = 0 := by rw [hz]; rfl
    have hl : nm.length = blk.length := by omega
    rw [hl, List.take_length] at hnm
    have hrb : (s.regs.rbx.toBitVec + 1#64).toNat = s.regs.rbx.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hnext := rm_done x.keys x.ds.toList cs _ blk nP nm hd0 hnm hr6 hpk
    xcut (.aRec cs)
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
        ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h9, h10, h11, h12, h13⟩, ?_, ?_, ⟨hcl, hcd⟩, ?_⟩
      · rw [hrb]; omega
      · rw [hrb]; omega
      · rw [hrb]; exact hnext
    · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
      rw [← h9, ← h11, ← h12]
      xnormt
      xsep hm
    · rw [hrb]; omega

end ConLecheX86.F2.Prove.F10.PrepareC16
