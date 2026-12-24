import ConLecheX86.F2.Prove.Store.MkLamCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLam

open ConLecheX86.F2.Prove.Store (binC mkLamC mkLamRC AppKeep AppKeep.refl bin_exhR bin_retR bin_slot_facts)
open ConLecheX86.F2.Prove.Store.MkApp (Args NotApp kid_facts2 slot_ne_of_beq zext_toNat sw32_ofNat put_base put_lg put_count put_limit put_slots)

open ConLecheX86.Hand.Prove.Store.HotSeq (seqLen left runKey)
open ConLecheX86.Hand.Prove.Store.HotWay (Way)

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (mkLamRC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hfd, had, hdi, hsi⟩, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [mkLamC_pre]
  rw [← h14, ← h15]
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hkey := key_regs_add hdi hsi hf32 ha32
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have htopn : x.img.top < 2 ^ 64 := by
    have h1 := hok.top; have h2 := hok.wf2.top_le; have h3 := hok.wf2.cap_le; omega
  have hsi' := shl32_toNat hsi ha32
  simp only [StoreCells2]
  xstep 6
  have hM := max_reg hdi hsi hf32 ha32
  generalize BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rdi.toBitVec).ult (BitVec.setWidth 32 s.regs.rsi.toBitVec) = true
    then BitVec.setWidth 32 s.regs.rsi.toBitVec else BitVec.setWidth 32 s.regs.rdi.toBitVec) = M at hM ⊢
  generalize s.regs.rsi.toBitVec <<< 32 + s.regs.rdi.toBitVec = K at hkey ⊢
  have hM3 : (M + 3#64).toNat = max x.f x.a + 3 := by
    rw [BitVec.toNat_add, hM]; simp only [BitVec.toNat_ofNat]; omega
  clear hf2 ha2
  xstep 3
  ·
    have htop : max x.f x.a + 3 = x.img.top := by
      have h := congrArg BitVec.toNat (by assumption : M + 3#64 = BitVec.ofNat 64 x.img.top)
      rwa [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn] at h
    xcut .new
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi', hkey⟩, htop, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
    · simp only [StoreCells2]
      xsep hm
  · have hne : max x.f x.a + 3 ≠ x.img.top := by
      intro h
      have h0 : (M + 3#64 == BitVec.ofNat 64 x.img.top) = false := by assumption
      have h1 : M + 3#64 = BitVec.ofNat 64 x.img.top := BitVec.eq_of_toNat_eq (by
        rw [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn, h])
      rw [h1] at h0; simp at h0
    have keep : PLift (s.regs.rdi.toBitVec.toNat = x.f ∧ (s.regs.rsi.toBitVec <<< 32).toNat = x.a * 2 ^ 32) := ⟨hdi, hsi'⟩
    clear hdi hsi hsi'
    have hrd := Behind.behind_read hok hfd had hne
    have hb64 : (M + 3#64).toNat + 1 + 1 < x.img.us.length := by rw [hM3]; omega
    have hb0 : (M + 3#64).toNat < x.img.us.length := by omega
    xstep 2
    ·
      have hz : u64At x.img.us (BitVec.toNat (M + 3#64) + 1) = K := by assumption
      rw [hkey] at hz
      obtain ⟨h1, h2⟩ := (u64At_key_iff (a := x.a) hf32).1 hz
      rw [hM3] at h1 h2
      xcut .beh
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, keep.down.1, keep.down.2, hkey⟩, hM3, hne, ⟨h1, h2⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
      · simp only [StoreCells2]
        xsep hm
    ·
      have hz : (u64At x.img.us (BitVec.toNat (M + 3#64) + 1) == K) = false := by assumption
      xrun hk
      have hna := notApp_of_ne64 hkey hf32 hz
      xcut .tab
      · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, keep.down.1, keep.down.2, hkey⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS,
          Behind.behind_miss_of Behind.two_lam hok hfd had (fun h => hna ?_)⟩
        rw [hM3]; exact h.2.2
      · simp only [StoreCells2]
        xsep hm

set_option maxHeartbeats 1000000 in
theorem r_tab {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : StoreImgOK2 x.st x.img) :
    (cuts x R ra t).Region (mkLamRC.Outcome 0 x R ra t) .tab := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hkey⟩, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  have hpow : x.img.tlam.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tlam.lg_le
  xrun hk
  xcut (.probe 0)
  · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hkey, rfl, ?_, ?_,
      fun e he => absurd he (Nat.not_lt_zero e)⟩, by first | trivial | rfl⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
    · show (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
          (BitVec.ofNat 64 x.img.tlam.near).unsigned) >>> 64)).toNat = Way.bin.seq x.img.tlam x.k 0
      rw [hkey]
      exact hok.tlam.first_bin x.k
    · show 0 < seqLen x.img.tlam
      unfold seqLen; omega
  · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
    xsep hm
  · show 2 * (seqLen x.img.tlam - 0) + 1 < 2 ^ 64
    have := hok.tlam.seqLen_lt
    omega

end ConLecheX86.F2.Prove.Store.MkLam
