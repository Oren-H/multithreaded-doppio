import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkApp2Cuts
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Loop.Tactic
import X86WP.Heap.FieldBytes
import ConLecheX86.Hand.F2.HdrMask5

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkApp

variable [XHost]

/-- `movl %edi, %ecx; cmpl %esi, %ecx; cmovbl %esi, %ecx` leave the younger child, zero-extended. -/
theorem max_reg {x y : BitVec 64} {f a : Nat} (hx : x.toNat = f) (hy : y.toNat = a) (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (if (BitVec.setWidth 32 x).ult (BitVec.setWidth 32 y) = true then BitVec.setWidth 32 y
      else BitVec.setWidth 32 x)).toNat = max f a := by
  have h1 : (BitVec.setWidth 32 x).toNat = f := by rw [BitVec.toNat_setWidth, hx, Nat.mod_eq_of_lt hf]
  have h2 : (BitVec.setWidth 32 y).toNat = a := by rw [BitVec.toNat_setWidth, hy, Nat.mod_eq_of_lt ha]
  rw [BitVec.ult_eq_decide, h1, h2, BitVec.toNat_setWidth]
  simp only [decide_eq_true_eq]
  split
  · rw [h2, Nat.max_eq_right (by omega)]; omega
  · rw [h1, Nat.max_eq_left (by omega)]; omega

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (mkAppRC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hfd, had, hdi, hsi⟩, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [mkAppC2_pre]
  rw [← h14, ← h15]
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hkey := key_regs_add hdi hsi hf32 ha32
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have htopn : x.img.top < 2 ^ 64 := by
    have h1 := hok.top; have h2 := hok.wf2.top_le; have h3 := hok.wf2.cap_le; omega
  have hsi' := shl32_toNat hsi ha32
  simp only [StoreCells2, HotCellsApp2, HotCells]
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
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkey⟩, htop, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
    · simp only [StoreCells2, HotCellsApp2, HotCells]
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
    have hMl : M.toNat < x.img.us.length := by rw [hM]; omega
    xstep 2
    ·
      have hz : u64At x.img.us (BitVec.toNat (M + 3#64) + 1) = K := by assumption
      rw [hkey] at hz
      obtain ⟨h1, h2⟩ := (u64At_key_iff (a := x.a) hf32).1 hz
      rw [hM3] at h1 h2
      xcut .beh
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkey⟩, keep.down.1, keep.down.2, hM3, hne, ⟨h1, h2⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
      · simp only [StoreCells2, HotCellsApp2, HotCells]
        xsep hm
    ·
      have hz : (u64At x.img.us (BitVec.toNat (M + 3#64) + 1) == K) = false := by assumption
      have hna := notApp_of_ne64 hkey hf32 hz
      xrun hk
      xcut .tab
      · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkey⟩, keep.down.1, keep.down.2, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS,
          Behind.behind_miss hok hfd had (fun h => hna ?_)⟩
        rw [hM3]; exact h.2.2
      · simp only [StoreCells2, HotCellsApp2, HotCells]
        xsep hm

set_option maxHeartbeats 1000000 in
theorem r_tab {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : StoreImgOK2 x.st x.img) :
    (cuts x R ra t).Region (mkAppRC.Outcome 0 x R ra t) .tab := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hkey⟩, hdi, hsi, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  simp only [StoreCells2, HotCellsApp2, HotCells]
  xrun hk
  xcut .probe
  · refine ⟨⟨hsp, hsaved, hdf, hkept, hkey, rfl⟩, hdi, hsi, ?_, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
    show (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 x.img.tapp.limit).unsigned) >>> 64)).toNat = x.slotAt 0
    rw [hkey, ConLecheX86.Hand.Prove.Store.HomeRange.home_rdx_limit _ _ (Nat.le_of_lt hok.tapp.limit_lt) hok.tapp.lg_le]
    simp only [Args.slotAt, Args.k, HotImg.walk, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (HotImg.home_lt _ _ hok.tapp.lg_pos hok.tapp.lg_le)]
  · simp only [StoreCells2, HotCellsApp2, HotCells]
    xsep hm

end ConLecheX86.F2.Prove.Store.MkApp
