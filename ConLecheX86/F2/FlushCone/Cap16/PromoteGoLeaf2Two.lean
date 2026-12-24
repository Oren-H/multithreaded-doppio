import ConLecheX86.F2.FlushCone.Cap16.PromoteGoLeaf2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.GoLeaf2

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable
open ConLecheX86.F2.Prove.Cap16.GoLeafArms
open ConLecheX86.Prove.Cap16.GoLeafArms (area_split drop_to wpS_open3 node_isSome)
open ConLecheX86.Prove.Cap16.GoLeaf2 (shape_fvar shape_const shape_nstr fvar_idx_lt32 kid_fvar kids_const kids_nstr sub8_8' sub16_8'' pts_region area_at)
open ConLecheX86.F2.Prove.Cap16.GoLeaf (arm_fvar arm_const arm_nstr opt2_some some_of_isSome)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_const {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 4) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 4 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain ⟨nm, us, rfl⟩ := shape_const htag
  obtain ⟨⟨hok, hvok, hwf, hsb32, hlr, hsok, hsag, hlimsb, hdi32, hsb, htop, -, hfit, hpads, hma0⟩, hlt⟩ := id hargs
  obtain ⟨hsa, hva, harea, hsca⟩ := id hacc
  have hwfS2 : x.src.WF2 := hsok.1
  have hwfS : x.src.WF := hwfS2.toWF
  have hll : x.img.us.length = x.img.limit := len_limit hok
  have hcs : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hlen : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have htc := hwfS.top_le
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbx]; exact hdi32
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hs8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hsp.symm
  have h16 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hs16N : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by
    rw [h16]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) := by
    rw [h16]
    exact (harea.below (n := 16) (by lia)).guard (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have harea16 : StackArea x.lo (s.regs.rsp.toBitVec - 8) := by rw [h16]; exact harea.below (by lia)
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by
    have := hfit1; simp only [hcs] at this; lia
  have harea24 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) :=
    area_at (d := 24) harea (by lia)
      (by rw [sub8_8']; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have harea32 : StackArea x.lo (s.regs.rsp.toBitVec - 16#64 - 8#64) :=
    area_at (d := 32) harea (by lia)
      (by rw [sub16_8'']; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hstkA8 : StackAt 0 (s.regs.rsp.toBitVec - 8) :=
    StackArea.guard (slack := 0) harea16
      (by first
            | (simp only [hs16N]; lia)
            | (simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia))
  have hstkA16 : StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64) :=
    StackArea.guard (slack := 0) harea24
      (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hea8 : s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hea16 : s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 16#64 := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hwrS8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have h := hstkA8.2; rw [hea8] at h; exact h
  have hwrS16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := by
    have h := hstkA16.2; rw [hea16] at h; exact h
  have hrdS8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have h := hstkA8.1; rw [hea8] at h; exact h
  have hrdS16 : RdOK (s.regs.rsp.toBitVec - 16#64) 8 := by
    have h := hstkA16.1; rw [hea16] at h; exact h
  have hfw : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack nm us :=
    Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)
  have hfw' : u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 2) = pack nm us := by
    rw [hbx]; exact hfw
  have hnl : nm < t.regs.rdi.toBitVec.toNat := hwfS.kids_lt hnd nm (by simp [Node.kids])
  have hul : us < t.regs.rdi.toBitVec.toNat := hwfS.kids_lt hnd us (by simp [Node.kids])
  have hn32 : nm < 2 ^ 32 := Nat.lt_trans hnl hdi32
  have hu32 : us < 2 ^ 32 := Nat.lt_trans hul hdi32
  have hntop : nm < x.src.top := Nat.lt_trans hnl htop
  have hutop : us < x.src.top := Nat.lt_trans hul htop
  have hnn : nm < n := Nat.lt_of_lt_of_le hnl (Nat.lt_succ_iff.mp hlt)
  have hun : us < n := Nat.lt_of_lt_of_le hul (Nat.lt_succ_iff.mp hlt)
  have hsp8 : t.regs.rdi.toBitVec.toNat + 8 ≤ x.src.top := (span_of_node2 hsok.1 hnd).2
  have hw3 : s.regs.rbx.toBitVec.toNat + 3 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hok hsa hsca
  obtain ⟨⟨vn, hvn⟩, ⟨vu, hvu⟩⟩ := kids_const hwfS hnd
  have hncN : (x.src.node? nm).isSome = true :=
    node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeN (by rw [hvn]; rfl))
  have hncU : (x.src.node? us).isSome = true :=
    node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeLs (by rw [hvu]; rfl))
  have hrd8 : (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat = nm := rd8 hbx32 hn32 hfw'
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest, GoEntry.StoreRest]
  rw [hs8, area_split h8, ← h14, ← h15]
  xrun hk
  xcallHe hkid with x (frame := F1)
  case hd => decide
  case hmem =>
    rw [← arena_join hll]
    simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨hok, hvok, hwf, hsb32, hlr, hsok, hsag, hlimsb, ?_, fun _ => ?_, ?_, hpads, hma0⟩, ?_⟩
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < 2 ^ 32
      rw [hrd8]; exact hn32
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < x.src.top ∧
        (x.src.node? (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat).isSome = true
      rw [hrd8]; exact ⟨hntop, hncN⟩
    · show ConLecheX86.Prove.F5c.StackFit x.lo x.lim (s.regs.rsp.toBitVec - 8) needKid
      exact ⟨hfit1, by simp only [needKid]; lia⟩
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < n
      rw [hrd8]; exact hnn
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ V.acc s.regs.r14.toBitVec x.vi ∧
      StackArea x.lo (s.regs.rsp.toBitVec - 8) ∧ ScratchAcc s.regs.r15.toBitVec x.img.limit x.sus
    rw [h15, h14]
    exact ⟨hsa, hva, harea16, hsca⟩
  case hstk => exact hstk0
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      drop_to (by xent) hm'⟩))
  case hret =>
    intro s1 _
    simp only [kidBelow, kidC]
    refine Moved.wpS_open4 (fun st1 img1 vi1 sus1 hφ => ?_)
    obtain ⟨hpw, hok1, hvok1, hva1, hgr1, hlr1, hsok1, hsag1, hdecl1, hnw1, hcz1, hpz1, hma1, hke1⟩ := hφ
    change PromotedW x.src x.st st1 x.sb
      (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat s1.regs.rax.toBitVec.toNat at hpw
    rw [hrd8] at hpw
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hok hok1 hpw
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hwfS2 hke1 hrd8 (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    have hk1 : Promoted x.src x.st st1 x.sb nm s1.regs.rax.toBitVec.toNat :=
      GoLeaf.PromotedW.lift hpw (fun hlo => low_kid hwf hwfS hsag hlo hncN)
    have hlim1 : img1.limit ≤ x.sb := by rw [limit_ext hok hok1 hk1.ext]; exact hlimsb
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_grow (by rw [h15, h14]; exact hsa) hgr1
    have hwf1 : st1.WF2 := hk1.wf
    have hlen1 : (img1.us ++ sus1).length = x.src.cap := Moved.joined_len hsok1 hma1
    have hsca1 : ScratchAcc s.regs.r15.toBitVec img1.limit sus1 := by
      unfold ScratchAcc; rw [limit_ext hok hok1 hk1.ext, h15, hsl1]; exact hsca
    have hB1 : RdOK s.regs.r15.toBitVec (4 * (img1.us ++ sus1).length) :=
      joinAcc hok1 hsa1 hsca1
    have hw3' : s.regs.rbx.toBitVec.toNat + 3 < (img1.us ++ sus1).length := by
      rw [hlen1, ← hlen]; exact hw3
    have hfw1 : u64At (img1.us ++ sus1) (s.regs.rbx.toBitVec.toNat + 2) = pack nm us := by
      rw [hbx]; exact Moved.fields_of_src hsok1 hnd (hwh.kid (Nat.le_trans hlimsb hsb) hke1') (hgr1.len.trans hll) (Nat.le_trans hlimsb hsb)
    have hrd12 : (rdHi8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat = us :=
      rd12 hbx32 hn32 hu32 hfw1
    have hlenw1 : img1.us.length = x.img.us.length := hgr1.len
    have hll1 : img1.us.length = x.img.limit := hlenw1.trans hll
    rw [cells_join ({ x with sus := sus1 } : GoArgs V) _ _ img1 vi1 _ hll1]
    simp only [StoreRest, GoEntry.StoreRest, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcallHe hkid with ({ x with st := st1, img := img1, vi := vi1, sus := sus1 } : GoArgs V) (frame := F2)
    case hd => decide
    case hmem =>
      rw [← arena_join hll1]
      simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      rw [show (s.regs.rsp.toBitVec - 16#64 - x.lo).toNat
            = (s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat from by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia,
        area_split (lo := x.lo) (r := s.regs.rsp.toBitVec - 16#64)
          (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)]
      rw [limit_ext hok hok1 hk1.ext]
      xent
    case hal =>
      xnormt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    case hdf => xnormt; first | exact hdf | rfl
    case hargs =>
      refine ⟨⟨hok1, hvok1, hwf1, hsb32, hlr1, hsok1, hsag1, hlim1, ?_, fun _ => ?_, ?_, hpz1, by rw [hL1]; exact hma1⟩, ?_⟩
      · show (rdHi8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat < 2 ^ 32
        rw [hrd12]; exact hu32
      · show (rdHi8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat < x.src.top ∧
          (x.src.node? (rdHi8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat).isSome = true
        rw [hrd12]; exact ⟨hutop, hncU⟩
      · show ConLecheX86.Prove.F5c.StackFit x.lo x.lim (s.regs.rsp.toBitVec - 16#64 - 8#64) needKid
        exact ⟨hfit1, by simp only [needKid, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia⟩
      · show (rdHi8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat < n
        rw [hrd12]; exact hun
    case hacc =>
      show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 ∧ V.acc s.regs.r14.toBitVec vi1 ∧
        StackArea x.lo (s.regs.rsp.toBitVec - 16#64 - 8#64) ∧
        ScratchAcc s.regs.r15.toBitVec img1.limit sus1
      exact ⟨hsa1, hva1, harea32, hsca1⟩
    case hstk =>
      exact harea32.guard (slack := 0)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        drop_to (by xent) hm'⟩))
    case hret =>
      intro s2 _
      simp only [kidBelow, kidC]
      refine Moved.wpS_open4 (fun st2 img2 vi2 sus2 hφ2 => ?_)
      obtain ⟨hpw2, hok2, hvok2, hva2, hgr2, hlr2, hsok2, hsag2, hdecl2, hnw2, hcz2, hpz2, hma2, hke2⟩ := hφ2
      change PromotedW x.src st1 st2 x.sb
        (rdHi8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat s2.regs.rax.toBitVec.toNat at hpw2
      rw [hrd12] at hpw2
      have hL2 : img2.limit = x.img.limit := (Moved.kid_limit hok1 hok2 hpw2).trans hL1
      have hma2 : Moved.Marks x.src st2 img1.limit x.sb x.old sus2 := hma2
      rw [hL1] at hma2
      change Moved.KeepFrom img1.limit _ sus1 sus2 at hke2
      rw [hL1] at hke2
      have hke2' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus2 := hke1'.trans (Moved.keep_kid hwfS2 hke2 hrd12 (by assumption) (by rw [hnd]; rfl) (by assumption))
      have hsl2 : sus2.length = x.sus.length := hma2.len.trans hma0.len.symm
      change V.acc s.regs.r14.toBitVec vi2 at hva2
      have hk2 : Promoted x.src st1 st2 x.sb us s2.regs.rax.toBitVec.toNat :=
        GoLeaf.PromotedW.lift hpw2 (fun hlo => low_kid hwf1 hwfS hsag1 hlo hncU)
      have hlim2 : img2.limit ≤ x.sb := by rw [limit_ext hok1 hok2 hk2.ext]; exact hlim1
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 := StoreAcc2.of_grow hsa1 hgr2
      have hvn2 : st2.decodeN s1.regs.rax.toBitVec.toNat = some vn :=
        GoLeaf.pdecodeN_ext hk1 hk2.ext hvn
      have hvu2 : st2.decodeLs s2.regs.rax.toBitVec.toNat = some vu := hk2.agree.2.2.1.trans hvu
      have hdcN2 : (st2.decodeN s1.regs.rax.toBitVec.toNat).isSome = true := by rw [hvn2]; rfl
      have hdcU2 : (st2.decodeLs s2.regs.rax.toBitVec.toNat).isSome = true := by rw [hvu2]; rfl
      simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      xcallHe hmk.const with (⟨st2, img2, vi2⟩ : MkArgs2 V) (frame := F3)
      case hd => decide
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkConstVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        refine pts_region (v := s1.regs.rax.toBitVec) ?_
        xent
      case hal =>
        xnormt
        (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat])
        lia
      case hdf => xnormt; first | exact hdf | rfl
      case hargs => exact ⟨hok2, hvok2, hmk.decl _ _ _ hvok2, hdcN2, hdcU2⟩
      case hacc => exact ⟨hsa2, hva2, trivial⟩
      case hstk => exact hstk0
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s' :=
          ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
        exact Runs.done (Or.inl (Or.inr ⟨hg, drop_to (by xent) hm'⟩))
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.Store.mkConstVC, mkVC2]
        refine wpS_open3 (fun st3 img3 vi3 hφ3 => ?_)
        obtain ⟨hmk3, hok3, hvok3, hva3, hgr3, hfw3, hpk3⟩ := hφ3
        change st2.mkConst2 s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
          some (s3.regs.rax.toBitVec.toNat, st3) at hmk3
        change V.acc s.regs.r14.toBitVec vi3 at hva3
        rw [h14] at hva3
        have hP : Promoted x.src x.st st3 x.sb t.regs.rdi.toBitVec.toNat s3.regs.rax.toBitVec.toNat :=
          arm_const hwfS hnd hsb hk1 hk2 hmk3
        have hlr3 : LitResOK st3 x.lr := litRes_intern (v := .e (.const _ _)) hmk3 hlr2
        have hrax : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          SepProp.sepConj_emp]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xrun hk
        xcut GoCut.out
        · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
          all_goals first
            | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
        · have hm2 := Satisfies.mono (pts_region (a := s.regs.rsp.toBitVec - 16#64)
            (v := s1.regs.rax.toBitVec) (by xent)) hm
          rw [show (s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat
                - ((s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat) - 8 = 0 from by
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia,
            memRegion_zero, SepProp.emp_sepConj] at hm2
          refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (goDone_intro ⟨hP, hok3, hvok3, hva3, grow_trans' (grow_trans' hgr1 hgr2) hgr3, hlr3,
              (done4 (v' := .e (.const _ _)) hmk3 hok2.wf hok2 hgr3
                (fun _ => hfw3 2 (by simp)) hsok2 hsag2
                hlim2 (hdecl2.trans hdecl1)
                (nwZero_two hnw1 hnw2 hk2.ext hwf1.toWF hok1 hgr2)
                (cz_trans hwf1.toWF hok1 hgr2 hk2.wf.toWF hk2.keeps hcz1 hcz2)
                (fun _ => hfw3 3 (by simp)) hpz2 hpk3 hma2 hke2')⟩)))) ?_
          simp only [GoArgs.cells, StoreCells2]
          rw [hs8, area_split h8, ← h14, ← h15,
            area_split (lo := x.lo) (r := s.regs.rsp.toBitVec - 8#64)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub8_8',
            area_split (lo := x.lo) (r := s.regs.rsp.toBitVec - 16#64)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub16_8'',
            ← limit_ext hok hok1 hk1.ext]
          first
            | xsep hm2
            | (refine Satisfies.mono ?_ hm2
               exact _root_.X86WP.Heap.Entails.of_eq (by ac_rfl))
        all_goals first | decide | lia | (simp only [GoCut.meas]; lia)
      all_goals try (xnormt; first | exact hrdS8 | exact hrdS16 | exact hwrS8 | exact hwrS16)
    all_goals try (xnormt; first | exact hwrS8 | exact hwrS16 | exact hrdS8 | exact hrdS16)

set_option maxHeartbeats 4000000 in
theorem r_nstr {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 25) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 25 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain ⟨p, xs, rfl⟩ := shape_nstr htag
  obtain ⟨⟨hok, hvok, hwf, hsb32, hlr, hsok, hsag, hlimsb, hdi32, hsb, htop, -, hfit, hpads, hma0⟩, hlt⟩ := id hargs
  obtain ⟨hsa, hva, harea, hsca⟩ := id hacc
  have hwfS2 : x.src.WF2 := hsok.1
  have hwfS : x.src.WF := hwfS2.toWF
  have hll : x.img.us.length = x.img.limit := len_limit hok
  have hcs : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hlen : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have htc := hwfS.top_le
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbx]; exact hdi32
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hs8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hsp.symm
  have h16 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hs16N : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by
    rw [h16]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) := by
    rw [h16]
    exact (harea.below (n := 16) (by lia)).guard (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have harea16 : StackArea x.lo (s.regs.rsp.toBitVec - 8) := by rw [h16]; exact harea.below (by lia)
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by
    have := hfit1; simp only [hcs] at this; lia
  have harea24 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) :=
    area_at (d := 24) harea (by lia)
      (by rw [sub8_8']; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have harea32 : StackArea x.lo (s.regs.rsp.toBitVec - 16#64 - 8#64) :=
    area_at (d := 32) harea (by lia)
      (by rw [sub16_8'']; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hstkA8 : StackAt 0 (s.regs.rsp.toBitVec - 8) :=
    StackArea.guard (slack := 0) harea16
      (by first
            | (simp only [hs16N]; lia)
            | (simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia))
  have hstkA16 : StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64) :=
    StackArea.guard (slack := 0) harea24
      (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hea8 : s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hea16 : s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 16#64 := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hwrS8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have h := hstkA8.2; rw [hea8] at h; exact h
  have hwrS16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := by
    have h := hstkA16.2; rw [hea16] at h; exact h
  have hrdS8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have h := hstkA8.1; rw [hea8] at h; exact h
  have hrdS16 : RdOK (s.regs.rsp.toBitVec - 16#64) 8 := by
    have h := hstkA16.1; rw [hea16] at h; exact h
  have hfw : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack p xs :=
    Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)
  have hfw' : u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 2) = pack p xs := by
    rw [hbx]; exact hfw
  have hpl : p < t.regs.rdi.toBitVec.toNat := hwfS.kids_lt hnd p (by simp [Node.kids])
  have hxl : xs < t.regs.rdi.toBitVec.toNat := hwfS.kids_lt hnd xs (by simp [Node.kids])
  have hp32 : p < 2 ^ 32 := Nat.lt_trans hpl hdi32
  have hx32 : xs < 2 ^ 32 := Nat.lt_trans hxl hdi32
  have hptop : p < x.src.top := Nat.lt_trans hpl htop
  have hxtop : xs < x.src.top := Nat.lt_trans hxl htop
  have hpn : p < n := Nat.lt_of_lt_of_le hpl (Nat.lt_succ_iff.mp hlt)
  have hxn : xs < n := Nat.lt_of_lt_of_le hxl (Nat.lt_succ_iff.mp hlt)
  have hsp6 : t.regs.rdi.toBitVec.toNat + 6 ≤ x.src.top := (span_of_node2 hsok.1 hnd).2
  have hw3 : s.regs.rbx.toBitVec.toNat + 3 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hok hsa hsca
  obtain ⟨⟨vp, hvp⟩, ⟨vx, hvx⟩⟩ := kids_nstr hwfS hnd
  have hncP : (x.src.node? p).isSome = true :=
    node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeN (by rw [hvp]; rfl))
  have hncX : (x.src.node? xs).isSome = true :=
    node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeS (by rw [hvx]; rfl))
  have hrd8 : (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat = p := rd8 hbx32 hp32 hfw'
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest, GoEntry.StoreRest]
  rw [hs8, area_split h8, ← h14, ← h15]
  xrun hk
  xcallHe hkid with x (frame := F1)
  case hd => decide
  case hmem =>
    rw [← arena_join hll]
    simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨hok, hvok, hwf, hsb32, hlr, hsok, hsag, hlimsb, ?_, fun _ => ?_, ?_, hpads, hma0⟩, ?_⟩
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < 2 ^ 32
      rw [hrd8]; exact hp32
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < x.src.top ∧
        (x.src.node? (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat).isSome = true
      rw [hrd8]; exact ⟨hptop, hncP⟩
    · show ConLecheX86.Prove.F5c.StackFit x.lo x.lim (s.regs.rsp.toBitVec - 8) needKid
      exact ⟨hfit1, by simp only [needKid]; lia⟩
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < n
      rw [hrd8]; exact hpn
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ V.acc s.regs.r14.toBitVec x.vi ∧
      StackArea x.lo (s.regs.rsp.toBitVec - 8) ∧ ScratchAcc s.regs.r15.toBitVec x.img.limit x.sus
    rw [h15, h14]
    exact ⟨hsa, hva, harea16, hsca⟩
  case hstk => exact hstk0
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      drop_to (by xent) hm'⟩))
  case hret =>
    intro s1 _
    simp only [kidBelow, kidC]
    refine Moved.wpS_open4 (fun st1 img1 vi1 sus1 hφ => ?_)
    obtain ⟨hpw, hok1, hvok1, hva1, hgr1, hlr1, hsok1, hsag1, hdecl1, hnw1, hcz1, hpz1, hma1, hke1⟩ := hφ
    change PromotedW x.src x.st st1 x.sb
      (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat s1.regs.rax.toBitVec.toNat at hpw
    rw [hrd8] at hpw
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hok hok1 hpw
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hwfS2 hke1 hrd8 (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    have hk1 : Promoted x.src x.st st1 x.sb p s1.regs.rax.toBitVec.toNat :=
      GoLeaf.PromotedW.lift hpw (fun hlo => low_kid hwf hwfS hsag hlo hncP)
    have hlim1 : img1.limit ≤ x.sb := by rw [limit_ext hok hok1 hk1.ext]; exact hlimsb
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_grow (by rw [h15, h14]; exact hsa) hgr1
    have hwf1 : st1.WF2 := hk1.wf
    have hlen1 : (img1.us ++ sus1).length = x.src.cap := Moved.joined_len hsok1 hma1
    have hsca1 : ScratchAcc s.regs.r15.toBitVec img1.limit sus1 := by
      unfold ScratchAcc; rw [limit_ext hok hok1 hk1.ext, h15, hsl1]; exact hsca
    have hB1 : RdOK s.regs.r15.toBitVec (4 * (img1.us ++ sus1).length) :=
      joinAcc hok1 hsa1 hsca1
    have hw3' : s.regs.rbx.toBitVec.toNat + 3 < (img1.us ++ sus1).length := by
      rw [hlen1, ← hlen]; exact hw3
    have hfw1 : u64At (img1.us ++ sus1) (s.regs.rbx.toBitVec.toNat + 2) = pack p xs := by
      rw [hbx]; exact Moved.fields_of_src hsok1 hnd (hwh.kid (Nat.le_trans hlimsb hsb) hke1') (hgr1.len.trans hll) (Nat.le_trans hlimsb hsb)
    have hrd12 : (rdHi8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat = xs :=
      rd12 hbx32 hp32 hx32 hfw1
    have hlenw1 : img1.us.length = x.img.us.length := hgr1.len
    have hll1 : img1.us.length = x.img.limit := hlenw1.trans hll
    rw [cells_join ({ x with sus := sus1 } : GoArgs V) _ _ img1 vi1 _ hll1]
    simp only [StoreRest, GoEntry.StoreRest, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcallHe hkid with ({ x with st := st1, img := img1, vi := vi1, sus := sus1 } : GoArgs V) (frame := F2)
    case hd => decide
    case hmem =>
      rw [← arena_join hll1]
      simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      rw [show (s.regs.rsp.toBitVec - 16#64 - x.lo).toNat
            = (s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat from by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia,
        area_split (lo := x.lo) (r := s.regs.rsp.toBitVec - 16#64)
          (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)]
      rw [limit_ext hok hok1 hk1.ext]
      xent
    case hal =>
      xnormt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    case hdf => xnormt; first | exact hdf | rfl
    case hargs =>
      refine ⟨⟨hok1, hvok1, hwf1, hsb32, hlr1, hsok1, hsag1, hlim1, ?_, fun _ => ?_, ?_, hpz1, by rw [hL1]; exact hma1⟩, ?_⟩
      · show (rdHi8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat < 2 ^ 32
        rw [hrd12]; exact hx32
      · show (rdHi8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat < x.src.top ∧
          (x.src.node? (rdHi8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat).isSome = true
        rw [hrd12]; exact ⟨hxtop, hncX⟩
      · show ConLecheX86.Prove.F5c.StackFit x.lo x.lim (s.regs.rsp.toBitVec - 16#64 - 8#64) needKid
        exact ⟨hfit1, by simp only [needKid, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia⟩
      · show (rdHi8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat < n
        rw [hrd12]; exact hxn
    case hacc =>
      show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 ∧ V.acc s.regs.r14.toBitVec vi1 ∧
        StackArea x.lo (s.regs.rsp.toBitVec - 16#64 - 8#64) ∧
        ScratchAcc s.regs.r15.toBitVec img1.limit sus1
      exact ⟨hsa1, hva1, harea32, hsca1⟩
    case hstk =>
      exact harea32.guard (slack := 0)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        drop_to (by xent) hm'⟩))
    case hret =>
      intro s2 _
      simp only [kidBelow, kidC]
      refine Moved.wpS_open4 (fun st2 img2 vi2 sus2 hφ2 => ?_)
      obtain ⟨hpw2, hok2, hvok2, hva2, hgr2, hlr2, hsok2, hsag2, hdecl2, hnw2, hcz2, hpz2, hma2, hke2⟩ := hφ2
      change PromotedW x.src st1 st2 x.sb
        (rdHi8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat s2.regs.rax.toBitVec.toNat at hpw2
      rw [hrd12] at hpw2
      have hL2 : img2.limit = x.img.limit := (Moved.kid_limit hok1 hok2 hpw2).trans hL1
      have hma2 : Moved.Marks x.src st2 img1.limit x.sb x.old sus2 := hma2
      rw [hL1] at hma2
      change Moved.KeepFrom img1.limit _ sus1 sus2 at hke2
      rw [hL1] at hke2
      have hke2' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus2 := hke1'.trans (Moved.keep_kid hwfS2 hke2 hrd12 (by assumption) (by rw [hnd]; rfl) (by assumption))
      have hsl2 : sus2.length = x.sus.length := hma2.len.trans hma0.len.symm
      change V.acc s.regs.r14.toBitVec vi2 at hva2
      have hk2 : Promoted x.src st1 st2 x.sb xs s2.regs.rax.toBitVec.toNat :=
        GoLeaf.PromotedW.lift hpw2 (fun hlo => low_kid hwf1 hwfS hsag1 hlo hncX)
      have hlim2 : img2.limit ≤ x.sb := by rw [limit_ext hok1 hok2 hk2.ext]; exact hlim1
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 := StoreAcc2.of_grow hsa1 hgr2
      have hvp2 : st2.decodeN s1.regs.rax.toBitVec.toNat = some vp :=
        GoLeaf.pdecodeN_ext hk1 hk2.ext hvp
      have hvx2 : st2.decodeS s2.regs.rax.toBitVec.toNat = some vx := hk2.agree.2.2.2.2.1.trans hvx
      have hdcP2 : (st2.decodeN s1.regs.rax.toBitVec.toNat).isSome = true := by rw [hvp2]; rfl
      have hdcX2 : (st2.decodeS s2.regs.rax.toBitVec.toNat).isSome = true := by rw [hvx2]; rfl
      simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      xcallHe hmk.nstr with (⟨st2, img2, vi2⟩ : MkArgs2 V) (frame := F3)
      case hd => decide
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkNStrVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        refine pts_region (v := s1.regs.rax.toBitVec) ?_
        xent
      case hal =>
        xnormt
        (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat])
        lia
      case hdf => xnormt; first | exact hdf | rfl
      case hargs => exact ⟨hok2, hvok2, hdcP2, hdcX2⟩
      case hacc => exact ⟨hsa2, hva2, trivial⟩
      case hstk => exact hstk0
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s' :=
          ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
        exact Runs.done (Or.inl (Or.inr ⟨hg, drop_to (by xent) hm'⟩))
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.Store.mkNStrVC, mkVC2]
        refine wpS_open3 (fun st3 img3 vi3 hφ3 => ?_)
        obtain ⟨hmk3, hok3, hvok3, hva3, hgr3, hfw3, hpk3⟩ := hφ3
        change st2.mkNStr2 s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
          some (s3.regs.rax.toBitVec.toNat, st3) at hmk3
        change V.acc s.regs.r14.toBitVec vi3 at hva3
        rw [h14] at hva3
        have hP : Promoted x.src x.st st3 x.sb t.regs.rdi.toBitVec.toNat s3.regs.rax.toBitVec.toNat :=
          arm_nstr hwfS hnd hsb hk1 hk2 hmk3
        have hlr3 : LitResOK st3 x.lr := litRes_intern (v := .n (.str _ _)) hmk3 hlr2
        have hrax : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          SepProp.sepConj_emp]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xrun hk
        xcut GoCut.out
        · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
          all_goals first
            | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
        · have hm2 := Satisfies.mono (pts_region (a := s.regs.rsp.toBitVec - 16#64)
            (v := s1.regs.rax.toBitVec) (by xent)) hm
          rw [show (s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat
                - ((s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat) - 8 = 0 from by
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia,
            memRegion_zero, SepProp.emp_sepConj] at hm2
          refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (goDone_intro ⟨hP, hok3, hvok3, hva3, grow_trans' (grow_trans' hgr1 hgr2) hgr3, hlr3,
              (done4 (v' := .n (.str _ _)) hmk3 hok2.wf hok2 hgr3
                (fun _ => hfw3 2 (by simp)) hsok2
                hsag2 hlim2 (hdecl2.trans hdecl1)
                (nwZero_two hnw1 hnw2 hk2.ext hwf1.toWF hok1 hgr2)
                (cz_trans hwf1.toWF hok1 hgr2 hk2.wf.toWF hk2.keeps hcz1 hcz2)
                (fun ⟨_, _, hv⟩ => by cases hv) hpz2 hpk3 hma2 hke2')⟩)))) ?_
          simp only [GoArgs.cells, StoreCells2]
          rw [hs8, area_split h8, ← h14, ← h15,
            area_split (lo := x.lo) (r := s.regs.rsp.toBitVec - 8#64)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub8_8',
            area_split (lo := x.lo) (r := s.regs.rsp.toBitVec - 16#64)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub16_8'',
            ← limit_ext hok hok1 hk1.ext]
          first
            | xsep hm2
            | (refine Satisfies.mono ?_ hm2
               exact _root_.X86WP.Heap.Entails.of_eq (by ac_rfl))
        all_goals first | decide | lia | (simp only [GoCut.meas]; lia)
      all_goals try (xnormt; first | exact hrdS8 | exact hrdS16 | exact hwrS8 | exact hwrS16)
    all_goals try (xnormt; first | exact hwrS8 | exact hwrS16 | exact hrdS8 | exact hrdS16)

end ConLecheX86.F2.Prove.Cap16.GoLeaf2
