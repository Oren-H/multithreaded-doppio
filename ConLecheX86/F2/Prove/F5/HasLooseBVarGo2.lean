import ConLecheX86.F2.Prove.F5.HasLooseBVarCuts2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.F2.Prove.F5.Read
open ConLecheX86.Prove (Store.fld)

open ConLecheX86.F2.Store.Given (wpS_rd rd_tag rd_unit rd_unit0 rd_pair rd_high16 acc_unit acc_unit0)
namespace ConLecheX86.F2.Prove.F5.HLB

variable [XHost]

set_option maxHeartbeats 2000000 in
theorem g_entry {k : Nat} (hk : XInfixAt codeG k) (n : Nat) (x : RdArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (gcuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hdx, ⟨⟨hok, hlim, hlive, hbd⟩, hn⟩, ⟨hrB, hrS, hsa⟩, hstk⟩ := hpre
  simp only [goBelow, goC, readC, RdCells, MachineData.noMem]
  rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
  xstep 2
  xstep 1
  · xend
    exact out_exh (n := n) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by lia)
    rw [← hsp, split24 (by lia)]
    obtain ⟨v, hv⟩ := view_of_decodeE hlive
    have h32 := (live_facts2 hok hv).2.2.2.2
    xrun hk
    xcut (.loop s.regs.rdx.toBitVec.toNat s.regs.rdi.toBitVec.toNat)
    · obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
      refine ⟨?_, ?_, hsi, h13, h14, h15, hdf, hkept, hok, hlim, hsp ▸ hg, hrB, hrS, hsp ▸ hsa, ?_, ?_, ?_, rfl,
        hlive, by rw [hdi]; lia, by rw [hdi, hdx]; lia, by rw [← hdi, ← hdx]; exact hbd, by rw [← hdx]; exact hn, ?_⟩
      · rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show RdOK (s.regs.rsp.toBitVec - 24#64 - 8#64) 40
        rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hr32
      · show WrOK (s.regs.rsp.toBitVec - 24#64 - 8#64) 40
        rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hw32
      · simp only [BitVec.toNat_setWidth]; lia
      · simp only [goModel]; rw [hdx, hdi]
    · obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
      rw [← hbx, ← hbp, ← h12]
      xsep hm
    · lia

set_option maxHeartbeats 2000000 in
theorem g_loop {k : Nat} (hk : XInfixAt codeG k) (n : Nat) (x : RdArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (cur c : Nat) :
    (gcuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) (.loop cur c) := by
  xenter hk
  obtain ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, hbx, hbp, hlive,
    hdc, hcb, hb33, hn, hmod⟩ := hpre
  subst hbx hbp
  obtain ⟨v, hv⟩ := view_of_decodeE hlive
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  have hj : s.regs.rbx.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (Node.e v); lia
  have hl := lbr_fld hok hv
  have hl16 := fld16_lt (hdrAt x.img.us s.regs.rbx.toBitVec.toNat)
  have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; lia
  rw [hl] at hl16
  xrun hk
  ·
    have h := congrArg BitVec.toNat ‹BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)) = 65535#32›
    rw [rng32u, hl] at h
    have hcut : lbrCut x.st s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false := by
      unfold lbrCut satLbr; rw [h]; simp
    xcut (.walk s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat)
    · exact ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, rfl, rfl, hlive,
        hdc, hcb, hb33, hn, hmod⟩, hcut⟩
    · exact hm
    · lia
  ·
    have h := ne_65535 ‹(BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)) == 65535#32) = false›
    rw [rng32u, hl] at h
    have h' := ‹s.regs.rbp.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)))) = true›
    simp only [BitVec.ult, decide_eq_true_eq, rng64u] at h'
    rw [hl] at h'
    have hcut : lbrCut x.st s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false := by
      unfold lbrCut; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; lia
    xcut (.walk s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat)
    · exact ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, rfl, rfl, hlive,
        hdc, hcb, hb33, hn, hmod⟩, hcut⟩
    · exact hm
    · lia
  ·
    have h := ne_65535 ‹(BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)) == 65535#32) = false›
    rw [rng32u, hl] at h
    have h' := ‹s.regs.rbp.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)))) = false›
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, rng64u] at h'
    rw [hl] at h'
    have hcut : lbrCut x.st s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat = true := by
      unfold lbrCut satLbr; simp only [Bool.and_eq_true, decide_eq_true_eq]; lia
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false
      (by rw [hmod, lbi_cut hcut]) rfl (by lia) ?_
    rw [h14, h15] at hm
    exact hm

set_option maxHeartbeats 4000000 in
theorem g_walk {k : Nat} (hk : XInfixAt codeG k) (n : Nat)
    (hrec : (goBelow n).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go")) (x : RdArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (cur c : Nat) :
    (gcuts (n + 1) x R ra t).Region ((goBelow (n + 1)).Outcome 0 x R ra t) (.walk cur c) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, hbx, hbp, hlive,
    hdc, hcb, hb33, hn, hmod⟩, hcut⟩ := hpre
  subst hbx hbp
  obtain ⟨v, hv⟩ := view_of_decodeE hlive
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  have hkid := kids_of_decodeE hlive hv
  have htag' : Store.fld (hdrAt x.img.us s.regs.rbx.toBitVec.toNat) 0 8 = tagOf (.e v) := htag
  have hj : s.regs.rbx.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (Node.e v); lia
  have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; lia
  have hul : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  xnorm
  have a0 := acc_unit0 (i := s.regs.rbx.toBitVec) 1 hrB (by lia) (by lia)
  refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := s.regs.rbx.toBitVec) (us := x.img.us) (by xent) hj) (fun g0 => ?_)
  xstep 2
  cases v with
  | app f a =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        5#32 := tagXu htag'
    obtain ⟨hf, ha, hdf', hda⟩ := hkid
    have hf : @LT.lt Nat instLTNat f s.regs.rbx.toBitVec.toNat := hf
    have ha : @LT.lt Nat instLTNat a s.regs.rbx.toBitVec.toNat := ha
    obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
        x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := hfl
    have hf32 := lt32 hok hdf'
    have ha32 := lt32 hok hda
    have han := unit_val hw2 ha32
    rw [split8 (r := s.regs.rsp.toBitVec) (by lia)]
    xrun hk
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, readC, RdCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, readC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok, hlim, ?_, ?_⟩, ?_⟩
      · rw [han]; exact hda
      · rw [han]; lia
      · rw [han]; lia
    case hacc =>
      simp only [goBelow, goC, readC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_⟩
      have h32' := StackArea.below (n := 32) hsa (by lia)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at h32'
      exact h32'
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goBelow, goC, readC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨ba, hba, hrax⟩ := hres
      simp only [goBelow, goC, readC, RdCells, sepConj_assoc]
      rw [han, h12] at hba
      xrun hk
      ·
        have hbf := b_of_z hrax ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcut (.loop f s.regs.rbp.toBitVec.toNat)
        · refine ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, ?_, rfl, hdf',
            hdc, by lia, hb33, hn, ?_⟩
          · exact unit_val hw1 hf32
          · rw [hmod, lbi_app hcut hv hf ha, hba, hbf, orB_false]
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia)]
          xsep hm
        · lia
      ·
        have hbt := b_of_nz hrax ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        xend
        obtain ⟨bf, hbf⟩ := Option.isSome_iff_exists.mp
          (lbi_some (st := x.st) (w := t.regs.rsi.toBitVec.toNat) f s.regs.rbp.toBitVec.toNat hdf')
        refine go_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept true ?_ ?_ (by lia) ?_
        · rw [hmod, lbi_app_or hcut hv hf ha hbf hba, hbt]; rfl
        · rw [hrax, hbt]
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia), ← h14, ← h15]
          xsep hm
  | lam ty b =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        6#32 := tagXu htag'
    have n5 := tagNe hX 5; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    obtain ⟨h1, h2, hd1, hd2⟩ := hkid
    have h1 : @LT.lt Nat instLTNat ty s.regs.rbx.toBitVec.toNat := h1
    have h2 : @LT.lt Nat instLTNat b s.regs.rbx.toBitVec.toNat := h2
    obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty ∧
        x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := hfl
    have ht32 := lt32 hok hd1
    have hb32 := lt32 hok hd2
    have hlo := unit_val hw1 ht32
    have hhi := unit_val hw2 hb32
    rw [split8 (r := s.regs.rsp.toBitVec) (by lia)]
    xrun hk
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, readC, RdCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, readC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok, hlim, ?_, ?_⟩, ?_⟩
      · rw [hlo]; exact hd1
      · rw [hlo]; lia
      · rw [hlo]; lia
    case hacc =>
      simp only [goBelow, goC, readC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_⟩
      have h32' := StackArea.below (n := 32) hsa (by lia)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at h32'
      exact h32'
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goBelow, goC, readC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨bt, hbt, hrax⟩ := hres
      simp only [goBelow, goC, readC, RdCells, sepConj_assoc]
      rw [hlo, h12] at hbt
      xrun hk
      ·
        have hbf := b_of_z hrax ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcut (.loop b (s.regs.rbp.toBitVec.toNat + 1))
        · refine ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, hhi, ?_, hd2,
            by lia, by lia, hb33, hn, ?_⟩
          · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · rw [hmod, lbi_lam hcut hv h1 h2, hbt, hbf]; rfl
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia)]
          xsep hm
        · lia
      ·
        have hbt' := b_of_nz hrax ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        xend
        refine go_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept true ?_ ?_ (by lia) ?_
        · rw [hmod, lbi_lam hcut hv h1 h2, hbt, hbt']; rfl
        · rw [hrax, hbt']
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia), ← h14, ← h15]
          xsep hm
  | forallE ty b =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        7#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    obtain ⟨h1, h2, hd1, hd2⟩ := hkid
    have h1 : @LT.lt Nat instLTNat ty s.regs.rbx.toBitVec.toNat := h1
    have h2 : @LT.lt Nat instLTNat b s.regs.rbx.toBitVec.toNat := h2
    obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty ∧
        x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := hfl
    have ht32 := lt32 hok hd1
    have hb32 := lt32 hok hd2
    have hlo := unit_val hw1 ht32
    have hhi := unit_val hw2 hb32
    rw [split8 (r := s.regs.rsp.toBitVec) (by lia)]
    xrun hk
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, readC, RdCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, readC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok, hlim, ?_, ?_⟩, ?_⟩
      · rw [hlo]; exact hd1
      · rw [hlo]; lia
      · rw [hlo]; lia
    case hacc =>
      simp only [goBelow, goC, readC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_⟩
      have h32' := StackArea.below (n := 32) hsa (by lia)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at h32'
      exact h32'
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goBelow, goC, readC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨bt, hbt, hrax⟩ := hres
      simp only [goBelow, goC, readC, RdCells, sepConj_assoc]
      rw [hlo, h12] at hbt
      xrun hk
      ·
        have hbf := b_of_z hrax ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcut (.loop b (s.regs.rbp.toBitVec.toNat + 1))
        · refine ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, hhi, ?_, hd2,
            by lia, by lia, hb33, hn, ?_⟩
          · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · rw [hmod, lbi_forallE hcut hv h1 h2, hbt, hbf]; rfl
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia)]
          xsep hm
        · lia
      ·
        have hbt' := b_of_nz hrax ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        xend
        refine go_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept true ?_ ?_ (by lia) ?_
        · rw [hmod, lbi_forallE hcut hv h1 h2, hbt, hbt']; rfl
        · rw [hrax, hbt']
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia), ← h14, ← h15]
          xsep hm
  | letE ty vv b =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        8#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n11 := tagNe hX 11
    obtain ⟨h1, h2, h3, hd1, hd2, hd3⟩ := hkid
    have h1 : @LT.lt Nat instLTNat ty s.regs.rbx.toBitVec.toNat := h1
    have h2 : @LT.lt Nat instLTNat vv s.regs.rbx.toBitVec.toNat := h2
    have h3 : @LT.lt Nat instLTNat b s.regs.rbx.toBitVec.toNat := h3
    obtain ⟨hw1, hw3⟩ : u64At x.img.us (s.regs.rbx.toBitVec.toNat + 2) = pack ty vv ∧
        u64At x.img.us (s.regs.rbx.toBitVec.toNat + 6) = pack b 0 := hfl
    have ht32 := lt32 hok hd1
    have hv32 := lt32 hok hd2
    have hb32 := lt32 hok hd3
    obtain ⟨hu2, hu3⟩ := u64At_pack hw1 ht32 hv32
    obtain ⟨hu6, -⟩ := u64At_pack hw3 hb32 (by lia)
    have hlo := unit_val hu2 ht32
    have hhi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = vv :=
      unit_val hu3 hv32
    have hlo3 := unit_val hu6 hb32
    rw [split8 (r := s.regs.rsp.toBitVec) (by lia)]
    xrun hk
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, readC, RdCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, readC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok, hlim, ?_, ?_⟩, ?_⟩
      · rw [hlo]; exact hd1
      · rw [hlo]; lia
      · rw [hlo]; lia
    case hacc =>
      simp only [goBelow, goC, readC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_⟩
      have h32' := StackArea.below (n := 32) hsa (by lia)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at h32'
      exact h32'
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goBelow, goC, readC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨bt, hbt, hrax⟩ := hres
      simp only [goBelow, goC, readC, RdCells, sepConj_assoc]
      rw [hlo, h12] at hbt
      xrun hk
      ·
        have hbf := b_of_z hrax ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcallHe hrec with x (frame := F')
        case hd => decide
        case hmem =>
          simp only [goBelow, goC, readC, RdCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero]
          xent
        case hal => exact hal
        case hdf => rfl
        case hargs =>
          simp only [goBelow, goC, readC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨⟨hok, hlim, ?_, ?_⟩, ?_⟩
          · rw [hhi]; exact hd2
          · rw [hhi]; lia
          · rw [hhi]; lia
        case hacc =>
          simp only [goBelow, goC, readC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hrB, hrS, ?_⟩
          have h32' := StackArea.below (n := 32) hsa (by lia)
          rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
            at h32'
          exact h32'
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
          exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
            hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
        case hend =>
          intro ra' a' s'' hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            any_of (by xent) hm'⟩))
        case hret =>
          intro s'' hres
          simp only [goBelow, goC, readC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hres
          obtain ⟨bv, hbv, hrax'⟩ := hres
          simp only [goBelow, goC, readC, RdCells, sepConj_assoc]
          rw [hhi, h12] at hbv
          xrun hk
          ·
            have hbvf := b_of_z hrax' ‹BitVec.setWidth 32 s''.regs.rax.toBitVec = 0#32›
            xcut (.loop b (s.regs.rbp.toBitVec.toNat + 1))
            · refine ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, hlo3, ?_, hd3,
                by lia, by lia, hb33, hn, ?_⟩
              · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
              · rw [hmod, lbi_letE hcut hv h1 h2 h3, hbt, hbf, hbv, hbvf]; rfl
            · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia)]
              xsep hm
            · lia
          ·
            have hbvt := b_of_nz hrax' ‹(BitVec.setWidth 32 s''.regs.rax.toBitVec == 0#32) = false›
            xend
            refine go_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept true ?_ ?_ (by lia) ?_
            · rw [hmod, lbi_letE hcut hv h1 h2 h3, hbt, hbf, hbv, hbvt]; rfl
            · rw [hrax', hbvt]
            · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia), ← h14, ← h15]
              xsep hm
      ·
        have hbt' := b_of_nz hrax ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        xend
        refine go_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept true ?_ ?_ (by lia) ?_
        · rw [hmod, lbi_letE hcut hv h1 h2 h3, hbt, hbt']; rfl
        · rw [hrax, hbt']
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia), ← h14, ← h15]
          xsep hm
  | proj sn i e =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        11#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8
    obtain ⟨hs, he, hde⟩ := hkid
    have hs : @LT.lt Nat instLTNat sn s.regs.rbx.toBitVec.toNat := hs
    have he : @LT.lt Nat instLTNat e s.regs.rbx.toBitVec.toNat := he
    obtain ⟨hw1, -⟩ : u64At x.img.us (s.regs.rbx.toBitVec.toNat + 2) = pack sn e ∧ _ := hfl
    have he32 := lt32 hok hde
    have hhi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = e :=
      unit_val (u64At_pack hw1 (by lia) he32).2 he32
    xrun hk
    xcut (.loop e s.regs.rbp.toBitVec.toNat)
    · refine ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, hhi, rfl, hde,
        hdc, by lia, hb33, hn, ?_⟩
      rw [hmod, lbi_proj hcut hv he]
    · xsep hm
    · lia
  | bvar j =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        1#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    have hw1' : u64At x.img.us (s.regs.rbx.toBitVec.toNat + 2) = BitVec.ofNat 64 j := hfl.1
    have hj16 := bvar_fits hok hv
    have a8 := acc_unit (i := s.regs.rbx.toBitVec) 8 8 hrB (by lia) (by lia)
    refine wpS_rd (rd_pair (B := s.regs.r15.toBitVec) (i := s.regs.rbx.toBitVec) (us := x.img.us) 8 2 (by xent) rfl (by lia)) (fun g8 => ?_)
    xrun hk
    ·
      have hlt := bvar_below hw1' hj16
        ‹(u64At x.img.us (s.regs.rbx.toBitVec.toNat + 2)).ult s.regs.rbp.toBitVec = true›
      xend
      refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false ?_ rfl (by lia) ?_
      · have e : decide (s.regs.rbp.toBitVec.toNat ≤ j) = false := by simp only [decide_eq_false_iff_not]; lia
        rw [hmod, lbi_bvar hcut hv, e, Bool.false_and]
      · rw [h14, h15] at hm; exact hm
    ·
      have hge := ‹(u64At x.img.us (s.regs.rbx.toBitVec.toNat + 2)).ult s.regs.rbp.toBitVec = false›
      xend
      refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept _ ?_ (setb_val _) (by lia) ?_
      · rw [hmod, lbi_bvar hcut hv, ← h12, bvar_ans hw1' hj16 hge]
      · rw [h14, h15] at hm; exact hm
  | fvar _ _ =>
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        2#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    xrun hk
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false
      (by rw [hmod, lbi_leaf hcut hv trivial]) rfl (by lia) ?_
    rw [h14, h15] at hm; exact hm
  | sort _ =>
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        3#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    xrun hk
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false
      (by rw [hmod, lbi_leaf hcut hv trivial]) rfl (by lia) ?_
    rw [h14, h15] at hm; exact hm
  | const _ _ =>
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        4#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    xrun hk
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false
      (by rw [hmod, lbi_leaf hcut hv trivial]) rfl (by lia) ?_
    rw [h14, h15] at hm; exact hm
  | natLit _ =>
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        9#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    xrun hk
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false
      (by rw [hmod, lbi_leaf hcut hv trivial]) rfl (by lia) ?_
    rw [h14, h15] at hm; exact hm
  | strLit _ =>
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        10#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    xrun hk
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false
      (by rw [hmod, lbi_leaf hcut hv trivial]) rfl (by lia) ?_
    rw [h14, h15] at hm; exact hm

/-! ## `has_loose_bvar_in_go` meets `goC`: strong induction on the bound of the handle -/

theorem meets_below {k : Nat} (hk : XInfixAt codeG k) :
    ∀ n, (goBelow n).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets_below hk n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (gcuts (n + 1) x R ra t).runs_label
      (fun | .entry => g_entry hk (n + 1) x R ra t | .loop cur c => g_loop hk (n + 1) x R ra t cur c
           | .walk cur c => g_walk hk n hrec x R ra t cur c) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, rfl, rfl, hargs, hacc, hstk⟩ hmem

theorem goC_meets_code {k : Nat} (hk : XInfixAt codeG k) :
    goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact meets_below hk (t.regs.rdx.toBitVec.toNat + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.F2.Prove.F5.HLB
