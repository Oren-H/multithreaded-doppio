import ConLecheX86.Hand.Prove.F7.DomMatch.GoFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_lett {k : Nat} (hk : XInfixAt codeG k) (n : Nat)
    (hrec : (goBelow n).Meets 0 (Kraken.Labels.label! "dom_match_go")) (x : GoA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts (n + 1) x R ra t).Region ((goBelow (n + 1)).Outcome 0 x R ra t) .lett := by
  xenter hk
  obtain ⟨hAt, ⟨hg, hc⟩, ty, vv, b, ty', vv', b', hv, hvt⟩ := hpre
  have hAt0 := hAt
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB, hrS, hrA, hsa,
    hstk, hmod, hp10, hp11⟩ := hAt
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  obtain ⟨htagt, hflt, h1t, h2t, h32t⟩ := live_facts2 hok hvt
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at h2 h2t
  obtain ⟨k1, k2, k3, kd1, kd2, kd3⟩ := kids_of_decodeE hde hv
  obtain ⟨-, -, -, kt1, kt2, kt3⟩ := kids_of_decodeE hdt hvt
  have k1 : @LT.lt Nat instLTNat ty s.regs.rdi.toBitVec.toNat := k1
  have k2 : @LT.lt Nat instLTNat vv s.regs.rdi.toBitVec.toNat := k2
  have k3 : @LT.lt Nat instLTNat b s.regs.rdi.toBitVec.toNat := k3
  obtain ⟨hw1, hw3⟩ : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = pack ty vv ∧
      u64At x.img.us (s.regs.rdi.toBitVec.toNat + 6) = pack b 0 := hfl
  obtain ⟨hw1t, hw3t⟩ : u64At x.img.us (s.regs.rsi.toBitVec.toNat + 2) = pack ty' vv' ∧
      u64At x.img.us (s.regs.rsi.toBitVec.toNat + 6) = pack b' 0 := hflt
  have t1 := lt32' hok kd1; have t2 := lt32' hok kd2; have t3 := lt32' hok kd3
  have u1 := lt32' hok kt1; have u2 := lt32' hok kt2; have u3 := lt32' hok kt3
  obtain ⟨hu2, hu3⟩ := u64At_pack hw1 t1 t2
  obtain ⟨hu6, -⟩ := u64At_pack hw3 t3 (by lia)
  obtain ⟨hu2t, hu3t⟩ := u64At_pack hw1t u1 u2
  obtain ⟨hu6t, -⟩ := u64At_pack hw3t u3 (by lia)
  have hty := unit_val hu2 t1; have hvv := unit_val hu3 t2; have hb := unit_val hu6 t3
  have hty' := unit_val hu2t u1; have hvv' := unit_val hu3t u2; have hb' := unit_val hu6t u3
  have hlo : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsN := s.regs.rsp.toBitVec.isLt
  have hsa32 : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackArea.below hsa (by lia)
  have hst0 : StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8#64) := StackArea.guard hsa32 (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  obtain ⟨hr24, hw24⟩ := StackArea.guard (slack := 24) hsa (by lia)
  rw [← h14, ← h15, ← hsp, memRegion_zero, split32' (T := s.regs.rsp.toBitVec) (by lia)]
  have hvv3 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = vv := hvv
  have hvv3' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 3) 0#32)).toNat = vv' := hvv'
  have hj2 : s.regs.rdi.toBitVec.toNat + 6 < x.img.us.length := by lia
  have hj2t : s.regs.rsi.toBitVec.toNat + 6 < x.img.us.length := by lia
  have e32 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hmodel := dm_let (args := x.args) (n := x.cs.length) (k := x.cs.length) hc hv hvt k1 k2 k3
  have hmret : ∀ {m : DataMem} {P : SepProp}, (P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R)) →
      m ⊨ P → m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R) := fun h hm => hm.mono h
  xrun hk
  xcallHe hrec with x (frame := F)
  case hd => decide
  case hmem =>
    simp only [goBelow, goC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, e32]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => exact hdf
  case hargs =>
    simp only [goBelow, goC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hlim, hbx, hbp, htop, by rw [hty]; exact kd1, by rw [hty']; exact kt1, hd, hcs⟩, by rw [hty]; lia⟩
  case hacc =>
    simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hrB, hrS, hrA, hsa32⟩
  case hstk => exact hst0
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    obtain ⟨hres, hr10, hr11⟩ := hres
    simp only [goBelow, goC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres
    rw [hty, hty'] at hres
    simp only [goBelow, goC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc]
    xstep 2
    ·
      have hbf := b_of_z' hres ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
      xrun hk
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨h_bx, h_bp, h12, h13, h14, h15⟩
        Kept.intro (hr10.trans hp10) (hr11.trans hp11) ?_ ?_
      · rw [hres, hbf, hmod]; simp only [goModel]; rw [hmodel, hbf]; rfl
      · simp only [GoCells]
        rw [← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by lia)]
        try simp only [e32] at hm
        xsep hm
    · have hbt := b_of_nz' hres ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
      xrun hk
      xcallHe hrec with x (frame := F')
      case hd => decide
      case hmem =>
        simp only [goBelow, goC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, e32]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      case hdf => rfl
      case hargs =>
        simp only [goBelow, goC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨hok, hlim, (congrArg (fun r => r.toBitVec) hr10).trans hbx,
          (congrArg (fun r => r.toBitVec.toNat) hr11).trans hbp, htop, by rw [hvv3]; exact kd2, by rw [hvv3']; exact kt2, hd, hcs⟩,
          by rw [hvv3]; lia⟩
      case hacc =>
        simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hrB, hrS, hrA, hsa32⟩
      case hstk => exact hst0
      case hend =>
        intro ra' a' s'' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          any_of (by xent) hm'⟩))
      case hret =>
        intro s'' hres2
        obtain ⟨hres2, hr10b, hr11b⟩ := hres2
        simp only [goBelow, goC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          at hres2
        rw [hvv3, hvv3'] at hres2
        simp only [goBelow, goC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc]
        have hmem2 : ∀ {m : DataMem} {P : SepProp}, (P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
            (GoCells x t ∗ R)) → m ⊨ P → m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R) :=
          fun h hm => hm.mono h
        xstep 5
        ·
          have hbf2 := b_of_z' hres2 ‹BitVec.setWidth 32 s''.regs.rax.toBitVec = 0#32›
          xrun hk
          xend
          refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨h_bx, h_bp, h12, h13, h14, h15⟩
            Kept.intro (hr10b.trans (hr10.trans hp10)) (hr11b.trans (hr11.trans hp11)) ?_ ?_
          · rw [hmod]; simp only [goModel]; rw [hmodel, hbt, hbf2]; rfl
          · simp only [GoCells]
            rw [← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by lia)]
            try simp only [e32] at hm
            xsep hm
        · have hbt2 := b_of_nz' hres2 ‹(BitVec.setWidth 32 s''.regs.rax.toBitVec == 0#32) = false›
          have hd1 : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
            simp only [satLbr] at hd
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          xstep 3
          ·
            have hge : ¬ (s.regs.rdx.toBitVec.toNat + 1 < satLbr) := by
              have h := ‹(s.regs.rdx.toBitVec + 1#64).ult 65535#64 = false›
              simp only [BitVec.ult, decide_eq_false_iff_not, hd1, BitVec.toNat_ofNat] at h
              simp only [satLbr]; lia
            xrun hk
            xend
            refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨h_bx, h_bp, h12, h13, h14, h15⟩
              Kept.intro (hr10b.trans (hr10.trans hp10)) (hr11b.trans (hr11.trans hp11)) ?_ ?_
            · rw [hmod]; simp only [goModel]; rw [hmodel, hbt, hbt2, decide_eq_false hge]; rfl
            · simp only [GoCells]
              rw [← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by lia)]
              try simp only [e32] at hm
              xsep hm
          ·
            have hlt : s.regs.rdx.toBitVec.toNat + 1 < satLbr := by
              have h := ‹(s.regs.rdx.toBitVec + 1#64).ult 65535#64 = true›
              simp only [BitVec.ult, decide_eq_true_eq, hd1, BitVec.toNat_ofNat] at h
              simp only [satLbr]; lia
            xrun hk
            xcut .top
            · refine ⟨At.tailL hAt0 (hr10b.trans hr10) (hr11b.trans hr11) rfl rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf.symm)
                (by rw [hb]; exact kd3) (by rw [hb']; exact kt3) (by rw [hd1]; exact hlt) (by rw [hb]; lia) ?_, hg⟩
              simp only [goModel]
              rw [hmodel, hbt, hbt2, decide_eq_true hlt, hb, hb', hd1]
              simp only [Bool.true_and]
            · simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
              rw [memRegion_zero, ← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by lia)]
              try simp only [e32] at hm
              xsep hm
            · rw [hb]; lia

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
