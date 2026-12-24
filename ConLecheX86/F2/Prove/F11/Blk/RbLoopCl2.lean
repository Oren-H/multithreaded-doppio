import ConLecheX86.F2.Prove.F11.Blk.RbLoopCp2
import ConLecheX86.F2.Prove.F11.Blk.RbLoopsLib2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC)
open ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.F2.Prove.F11.Blk.RbCut
open_if_ns ConLecheX86.Prove.F11.Blk.RbCut ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

theorem sw64_ofNat32 {n : Nat} (h : n < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-- A give-up's memory, the caller's frame found anywhere in it. -/
theorem any_R {m : DataMem} {P Q R : SepProp} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

section Region
variable [XHost] (T : TierI) (nd : Nat)

set_option maxHeartbeats 8000000 in
theorem r_cl {k : Nat} (hk : XInfixAt RbCode.code k) (a : IArgs T RbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (ns : List Nat) (w : W T)
    (hle : F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")) :
    (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.cl j ns w) := by
  xenter hk
  have h12 := hpre.r12
  have hbp := hpre.rbp
  have hjle := hpre.le
  have hrbx := hpre.rbx
  have hL0 := hpre.hdr.lps
  have hhl : w.hdr.length = 9 := hpre.hdr.len
  have hargs := hpre.ent.1
  have hacc := hpre.ent.2
  simp only [readBlockIC, ibC, rbSig, RbA.regs] at hargs hacc
  obtain ⟨h14a, -, ⟨⟨h14S, -, -, hnPd, hblk, htop, hbbw, -⟩, -⟩, -, -, -, hneed, -⟩ := hargs
  obtain ⟨-, ⟨-, -, -, hRw⟩, ⟨hBr, hSr⟩, hsa⟩ := hacc
  have hTn := t.regs.rsp.toBitVec.isLt
  have hspT : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 := by rw [hpre.sp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ⟨hr72, hw72⟩ := StackArea.guard (slack := 72) hsa (by lia)
  rw [← hspT, show 72 + 8 = 80 from rfl] at hr72 hw72
  have h14s : s.regs.r14.toBitVec = a.a.S := by rw [hpre.r14]; exact h14S
  rw [← h14s] at hSr
  have hfit := hpre.fit
  have hroom := hpre.room
  have hhA : RdOK s.regs.rbx.toBitVec 72 := by
    rw [hrbx]; apply RdOK.within_wr hRw; simp only [hA, BitVec.sub_self, BitVec.toNat_zero]
    have := hroom.le2; lia
  have hL0r := RbLoops.lps_rd a.a.b hL0 htop hBr
  have hnCl : a.a.nC < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hcl : a.a.nC - j < 2 ^ 32 := by lia
  have hph : 0 < ph := by decide
  have e0 : (a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) =
      (a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((w.hdr.getD 4 0#64) ↦₃₂ᵣ* RbLoops.lpsList (lps0 a)) :=
    SepProp.Entails.antisymm (RbLoops.lps_take a.a.b hL0 htop) (RbLoops.lps_give a.a.b hL0 htop)
  simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    have := hpre.al
    rw [hspT]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have ⟨hr80, hw80⟩ := StackArea.guard (slack := 80) hsa (by lia)
  have hlo8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hspT]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨l0, -, hl0⟩ := hL0
  have hb0 := RbLoops.lpsAt_lt hl0
  by_cases hjn : j < a.a.nC
  · obtain ⟨cv, nP, nF, T', hg, hma, hp4⟩ := rbc_ctorX a.a hblk hjn
    have hlt : (a.a.b.bw.take (a.a.o + 1 + 4 * a.a.nT + 4 * j)).length = a.a.o + 1 + 4 * a.a.nT + 4 * j := by
      rw [List.length_take]; lia
    have hdl : 3 < (List.drop (a.a.o + 1 + 4 * a.a.nT + 4 * j) a.a.b.bw).length := by
      rw [List.length_drop]; lia
    have hr12 : RdOK s.regs.r12.toBitVec (8 * (List.drop (a.a.o + 1 + 4 * a.a.nT + 4 * j) a.a.b.bw).length) := by
      rw [h12, ctorA_eq, List.length_drop]; exact hBr.sub _ _ (by lia)
    simp only [MemberAt, CVAt] at hma
    obtain ⟨-, ⟨-, hlj, -⟩, -, -, -⟩ := hma
    have hbj := RbLoops.lpsAt_lt hlj
    have hLj : a.a.b.LpsL (a.a.b.bb + BitVec.setWidth 64 (BitVec.setWidth 32
        ((List.drop (a.a.o + 1 + 4 * a.a.nT + 4 * j) a.a.b.bw).getD 1 0#64 >>> 32)) * 8#64) cv.lps := by
      refine ⟨_, ?_, hlj⟩
      congr 1
      apply BitVec.eq_of_toNat_eq
      have := (a.a.b.bw.getD (a.a.o + 1 + 4 * a.a.nT + 4 * j + 1) 0#64).isLt
      simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofNat, getD_drop64]
      lia
    have hLjr := RbLoops.lps_rd a.a.b hLj htop hBr
    have ej : (a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) =
        (a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.b.bb + BitVec.setWidth 64 (BitVec.setWidth 32
          ((List.drop (a.a.o + 1 + 4 * a.a.nT + 4 * j) a.a.b.bw).getD 1 0#64 >>> 32)) * 8#64) ↦₃₂ᵣ*
          RbLoops.lpsList cv.lps) :=
      SepProp.Entails.antisymm (RbLoops.lps_take a.a.b hLj htop) (RbLoops.lps_give a.a.b hLj htop)
    rw [e0, ej, RbLoops.lpsList_eq, RbLoops.lpsList_eq,
      wordsRO_split a.a.b.bb a.a.b.bw (a.a.o + 1 + 4 * a.a.nT + 4 * j), hlt, ← ctorA_eq, ← h12, ← h14s, ← hrbx]
    xrun hk
    all_goals first
      | (exfalso; have := (cnt_zero_iff hbp hcl).mp ‹_›; lia)
      | skip
    xcallHe hle with ((⟨w.hdr.getD 4 0#64 + 4#64, a.a.b.bb + BitVec.setWidth 64 (BitVec.setWidth 32
          ((List.drop (a.a.o + 1 + 4 * a.a.nT + 4 * j) a.a.b.bw).getD 1 0#64 >>> 32)) * 8#64 + 4#64,
          RbLoops.lpsCells (lps0 a), RbLoops.lpsCells cv.lps⟩ : F9.LpsEq.Args)) (frame := F)
    case hd => decide
    case hmem =>
      simp only [F9.LpsEq.lpsEqC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, memRegion_split_below (n := 8) hlo8]
      xent
    case hal => exact hal0
    case hdf => exact hpre.df
    case hargs =>
      simp only [F9.LpsEq.lpsEqC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [RbLoops.lpsCells_length, RbLoops.lpsCells_length]
      exact ⟨trivial, sw64_ofNat32 hb0.1, trivial, sw64_ofNat32 hbj.1, by lia, by lia⟩
    case hacc =>
      simp only [F9.LpsEq.lpsEqC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [RbLoops.lpsCells_length, RbLoops.lpsCells_length]
      exact ⟨hL0r.sub 4 _ (by lia), hLjr.sub 4 _ (by lia)⟩
    case hstk =>
      simp only [Reg64s.get64, StackAt]
      refine ⟨hr80.within ?_, hw80.within ?_⟩ <;> rw [hspT] <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hend =>
      intro _ _ _ h _; exact h.elim
    case hret =>
      intro s' hres
      simp only [F9.LpsEq.lpsEqC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres
      obtain ⟨hres1, -⟩ := hres
      xrun hk
      ·
        xend
        exact ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject hpre.r14 hpre.r15 rfl hpre.kept (any_R (by xent) hm)
      ·
        rename_i hz
        have hne : s'.regs.rax.toBitVec ≠ 0#64 := by
          intro h0; rw [h0] at hz; exact absurd hz (by decide)
        have heqc : RbLoops.lpsCells (lps0 a) = RbLoops.lpsCells cv.lps := by
          by_cases hc : RbLoops.lpsCells (lps0 a) = RbLoops.lpsCells cv.lps
          · exact hc
          · simp only [hc, ↓reduceIte] at hres1; exact absurd hres1 hne
        have heq : lps0 a = cv.lps := RbLoops.lpsCells_inj hb0.2 hbj.2 heqc
        xcut (.cl (j + 1) ns w)
        · have hclp := hpre.cl
          unfold ClUpTo at hclp
          have hcl' : j < (ctors a).length := by rw [rbc_ctors_len hblk]; exact hjn
          refine { hpre with le := by lia, df := rfl, rbp := ?_, r12 := ?_, cl := ?_ }
          · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec - 1#32) = _
            rw [cnt_dec hbp hcl (by lia)]
            congr 1; all_goals lia
          · show s.regs.r12.toBitVec + 32#64 = _
            rw [h12, ctorA_succ]
          · unfold ClUpTo
            rw [take_succ_getD _ hcl', List.all_append, hclp, hg]
            simp [CValH.levelParams, heq]
        · simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells]
          rw [e0, ej, RbLoops.lpsList_eq, RbLoops.lpsList_eq,
            wordsRO_split a.a.b.bb a.a.b.bw (a.a.o + 1 + 4 * a.a.nT + 4 * j), hlt, ← ctorA_eq, ← h12, ← h14s,
            ← hrbx, memRegion_split_below (n := 8) hlo8]
          simp only [F9.LpsEq.lpsEqC] at hm
          xsep hm
        · lia
  · have hjq : j = a.a.nC := by lia
    xrun hk
    all_goals first
      | (exfalso; exact (cnt_ne_of hbp hcl ‹_›) (by lia))
      | skip
    xcut (.clEnd ns w)
    · subst hjq
      exact { hpre with }
    · exact hm
    · lia
end Region

end ConLecheX86.F2.Prove.F11.Blk.RbCut
