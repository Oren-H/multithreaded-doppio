import ConLecheX86.F2.Prove.Nat.BigCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Big

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.F2.Prove.Nat.Node
open ConLecheX86.Prove.Nat.Node (maxNat opIdx opValue LimbCells BoolCells)
open ConLecheX86.Pilot (AddResult natAddC)
open ConLecheX86.Prove.Nat.Big (Fr FrameOK arena_split peel ite_cases refused_of_size ordCode_lt3 ordCode_one ordCode_le1 frame_of_entry opIdx_lt opIdx_inj ult2_false ult2_true beq0_false eq0_toNat shr_big ult_false_le size_words shl_ok setw_ne6 ex3_intro lsp_split addr8 pow_ok shr_lt wpS_pure0 size_le noRO_out)
open ConLecheX86.Prove.Exit

set_option linter.unusedSectionVars false

variable [XHost]

section BitsRead

attribute [local irreducible] ConLecheX86.Prove.Store.u64At

/-- `a ^ y = a <<< (c (y - 1))` at `a = 2 ^ c`, `y ≥ 1`. -/
theorem shl_pow {a y c : Nat} (ha : a = 2 ^ c) (hy : 1 ≤ y) : Nat.shiftLeft a ((y - 1) * c) = a ^ y := by
  show a <<< ((y - 1) * c) = a ^ y
  rw [Nat.shiftLeft_eq, ha, ← Nat.pow_add, ← Nat.pow_mul]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.mul_comm c m]; omega

set_option maxHeartbeats 1600000 in
theorem r_bits {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hshl : natShlC.Meets dg (Kraken.Labels.label! "nat_shl")) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (c : Nat) (pl : Bool) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.bits c pl) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hca⟩, ⟨hroom, hr8, h12⟩, hr9, hcx, hn2p, hk1p, hkn, href, h10, hc64, top, htop, hone⟩ := id hregs
  have hws := us_le hok
  have hB := hsa.2.1
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hk1 := slice_len hik1
  have hoffs1 : (s.regs.rdi.toBitVec - s.regs.r15.toBitVec).toNat = 4 * i1 := by
    rw [hp1, h15, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega
  have hsh : s.regs.rax.toBitVec >>> 1 = top >>> (c + 1) := by rw [htop, BitVec.shiftRight_add]
  have hinc : (s.regs.r10.toBitVec + 1#64).toNat = 64 * (s.regs.rsi.toBitVec.toNat - 1) + (c + 1) := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
    omega
  have hbl : 64 * (s.regs.rsi.toBitVec.toNat - 1) + 1 ≤ (s.regs.r10.toBitVec + 1#64).toNat := by rw [hinc]; omega
  have hbu : (s.regs.r10.toBitVec + 1#64).toNat ≤ 64 * s.regs.rsi.toBitVec.toNat := by rw [hinc]; omega
  xrun hk
  ·
    have hnz : s.regs.rax.toBitVec >>> 1 ≠ 0#64 := by
      intro h
      have := (by assumption : (s.regs.rax.toBitVec >>> 1 == 0#64) = false)
      simp [h] at this
    have hc1 : c + 1 < 64 := shr_lt (hsh ▸ hnz)
    have hpos : (s.regs.rax.toBitVec >>> 1).toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq (by simpa using h))
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one] at hpos
    xcut (.bits (c + 1) pl)
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hargs, hacc, ⟨hW, hG⟩, ⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hca⟩, ⟨hroom, hr8, h12⟩, hr9,
        hcx, hn2p, hk1p, hkn, href, hinc, hc1, top, hsh, fun h => ⟨(hone h).1, hnz⟩⟩
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm
    · show (s.regs.rax.toBitVec >>> 1).toNat + 2 < s.regs.rax.toBitVec.toNat + 2
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      omega
  ·
    xcut .gen
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hargs, hacc, ⟨hW, hG⟩, ⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hca⟩, hr9,
        hcx, hn2p, hk1p, hkn, href, hbl, hbu⟩
    · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
      xsep hm
    · show 1 < s.regs.rax.toBitVec.toNat + 2
      omega
  ·
    have he1 : s.regs.rsi.toBitVec.toNat = 1 := by
      rw [(by assumption : s.regs.rsi.toBitVec = 1#64)]; rfl
    have hz1 : s.regs.rax.toBitVec >>> 1 = 0#64 := by assumption
    obtain ⟨htv, hrnz⟩ := hone he1
    have hw81 : (s.regs.rdi.toBitVec - s.regs.r15.toBitVec).toNat / 4 = i1 := by omega
    have htop1 : u64At x.img.us i1 = top := by
      apply BitVec.eq_of_toNat_eq
      rw [htv, ← hv1, he1, View.limbsAt_one]; simp
    have hrd8 : X86WP.RdOK s.regs.rdi.toBitVec 8 := by
      have h := slice_rd hB hik1 hws
      rw [← hp1, hk1, he1] at h; exact h
    simp only [CutMem, NodeCells, StoreCells2]
    xrun hk
    all_goals try simp only [hw81, htop1]
    ·
      xcut .gen
      · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hargs, hacc, ⟨hW, hG⟩, ⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hca⟩, hr9,
          hcx, hn2p, hk1p, hkn, href, hbl, hbu⟩
      · simp only [CutMem, NodeCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        xsep hm
      · show 1 < s.regs.rax.toBitVec.toNat + 2
        omega
    ·
      have hand : top &&& (top - 1#64) = 0#64 := by
        have h := (by assumption : u64At x.img.us ((s.regs.rdi.toBitVec - s.regs.r15.toBitVec).toNat / 4) &&&
          (u64At x.img.us ((s.regs.rdi.toBitVec - s.regs.r15.toBitVec).toNat / 4) - 1#64) = 0#64)
        rwa [hw81, htop1] at h
      have ha2 : x.n1 = 2 ^ c := by
        rw [← htv]; exact pow2_of_bits hc64 (htop ▸ hrnz) (hsh ▸ hz1) hand
      have h10c : s.regs.r10.toBitVec.toNat = c := by rw [h10, he1]; omega
      have hy24 : x.n2 ≤ 2 ^ 24 := by rw [he1] at hkn; omega
      have hprod : (x.n2 - 1) * c < 2 ^ 30 := by
        have h1 := Nat.mul_le_mul (show x.n2 - 1 ≤ 2 ^ 24 - 1 by omega) (show c ≤ 63 by omega)
        omega
      have hsN : ((s.regs.rcx.toBitVec - 1#64) * s.regs.r10.toBitVec).toNat = (x.n2 - 1) * c := by
        have h1 : (s.regs.rcx.toBitVec - 1#64).toNat = x.n2 - 1 := by
          rw [BitVec.toNat_sub, hcx, show (1#64).toNat = 1 from rfl]
          omega
        rw [BitVec.toNat_mul, h1, h10c, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨j1, hpj, hjk, hvj, hcj⟩ := view_low hroom ⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hca⟩
      have hwO := out_wr hroom hsa.wr hok.floor hwL hws
      have hlO := outWs_length x pl
      refine wpS_conseq (M' := CutMem dg x R ra t s (OpCells s.regs.r15.toBitVec s.regs.r14.toBitVec x pl (outWs x pl)))
        (fun _ hm => SepProp.Satisfies.mono ?_ hm) ?_
      · rw [← node_out _ _ hroom]
        simp only [NodeCells, StoreCells2, LimbCells, BoolCells, frameTop]
        xent
      simp only [CutMem, OpCells]
      xcallH (shlA_meets hshl) with (⟨t.regs.r15.toBitVec, lowUs x pl, j1, s.regs.rsi.toBitVec.toNat, 0, 0,
        (outPtr t.regs.r15.toBitVec x pl, outWs x pl, (s.regs.rcx.toBitVec - 1#64) * s.regs.r10.toBitVec), ⟨by omega, by omega⟩⟩ : A2 ShZ)
      case hd => omega
      case hmem =>
        simp only [shlAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h15]
        xnormt
        xent
      case hal => exact hal
      case hdf => exact hdf
      case hargs =>
        simp only [shlAC, arenaC, lendC, pullC, shlMk, natShlC, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        refine ⟨hpj, ofNat_slice_len hjk, by first | trivial | rfl, hr8, by rw [hlO]; exact hr9, ?_, by rw [hlO]; exact hl53, by rw [hsN]; omega⟩
        rw [slice_len hjk]; omega
      case hend => intro _ _ _ h; exact h.elim
      case hacc =>
        simp only [shlAC, arenaC, lendC, pullC, shlMk, natShlC, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        exact ⟨slice_rd (low_wr pl hB) hjk (Nat.le_trans (lowUs_le x pl) hws), hwO⟩
      case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
      case hret =>
        intro s1 _
        simp only [shlAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine wpS_open fun o' ho => ?_
        xrun hk
        rotate_left
        · xend
          exact b_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
            (by repeat (first | exact Make.any_base | refine Make.any_step ?_))
        · have hne : (s1.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
          obtain ⟨hlo, hres⟩ := ho
          simp only [shlMk, afterCall, A2.a] at hlo hres
          rcases ite_cases hres with ⟨-, hres⟩ | ⟨hcnd, hres⟩
          · exact absurd hne (by rw [hres.1]; decide)
          obtain ⟨hr, -, hv, -, hcan⟩ := hres
          rw [hvj, hsN, shl_pow ha2 hn2p] at hv
          have hcan' := hcan hcj
          xcut (.makeL pl (x.n1 ^ x.n2) o')
          · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hroom, h12, hlo.trans hlO, ?_, hv, hcan'⟩
            · rw [hop]; exact href
            · rw [hop]; rfl
            · rw [hop]; rfl
            · rw [hop]; rfl
            · rw [← hlO]; exact hr
          · simp only [CutMem, OpCells, frameTop] at hm ⊢
            rw [← h15] at hm
            xsep hm
          · show 1 < s.regs.rax.toBitVec.toNat + 2
            omega

end BitsRead

/-- The general power: the give-up on the size of the result, then `nat_pow_limbs`. -/
theorem r_gen {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hpow : PowLimbs.powC.Meets dg (Kraken.Labels.label! "nat_pow_limbs")) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) .gen := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hop, hargs, hacc, hW, hregs⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := id hW
  obtain ⟨⟨i1, hp1, ⟨hik1, ht1⟩, hv1, hca⟩, hr9, hcx, hn2p, hk1p, hkn, href, h10l, h10u⟩ := id hregs
  have hws := us_le hok
  have hB := hsa.2.1
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hk1 := slice_len hik1
  simp only [CutMem, NodeCells, StoreCells2, LimbCells]
  xrun hk
  ·
    have hle := ult_false_le (by assumption :
      (4194304#64).ult (s.regs.r10.toBitVec * s.regs.rcx.toBitVec) = false)
    rw [BitVec.toNat_mul, show (4194304#64).toNat = 4194304 from rfl, hcx] at hle
    have hm1 := Nat.mul_le_mul_right x.n2
      (show s.regs.rsi.toBitVec.toNat ≤ s.regs.r10.toBitVec.toNat by omega)
    have hm2 := Nat.mul_le_mul_right x.n2 h10u
    rw [Nat.mul_assoc] at hm2
    have hkn22 : s.regs.rsi.toBitVec.toNat * x.n2 ≤ 2 ^ 22 := by omega
    xcallH (powA_meets hpow) with (⟨t.regs.r15.toBitVec, x.img.us, i1, s.regs.rsi.toBitVec.toNat, 0, 0,
      (x.L, x.n2, x.lsp), ⟨by omega, by omega⟩⟩ : A2 PwZ)
    case hd => omega
    case hmem =>
      simp only [powAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h15]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [powAC, arenaC, lendC, pullC, powMk, PowLimbs.powC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨hp1, ofNat_slice_len hik1, ?_, trivial, hr9, ?_, hn2p, ?_, hl53, hca⟩
      · rw [← hcx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · rw [hk1]; exact hk1p
      · rw [hk1]; exact hkn22
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact Make.any_base | refine Make.any_step ?_)) hm'⟩))
    case hacc =>
      simp only [powAC, arenaC, lendC, pullC, powMk, PowLimbs.powC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      exact ⟨slice_rd hB hik1 hws, hwL⟩
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [powAC, arenaC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_open fun l' hl => ?_
      simp only [A2.a] at hl
      rw [hv1] at hl
      xrun hk
      xcut (.make (x.n1 ^ x.n2) l')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept⟩, hargs, hacc, ⟨hW, hG⟩, ⟨?_, ?_, ?_⟩, ?_, hl⟩
        · rw [hop]; exact href
        · rw [hop]; rfl
        · rw [hop]; rfl
        · rw [hop]; rfl
      · simp only [CutMem, TailCells, StoreCells2, LimbCells, BoolCells, frameTop] at hm ⊢
        rw [← h15] at hm
        rw [hl.1]
        xsep hm
  ·
    xend
    exact b_exit ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 hdf hkept hm
      (by repeat (first | exact Make.any_base | refine Make.any_step ?_))

end ConLecheX86.F2.Prove.Nat.Big
