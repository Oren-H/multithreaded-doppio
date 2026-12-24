import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafArms
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoMakers
import ConLecheX86.FlushCone.Cap16.PromoteGoLeaf2
import ConLecheX86.F2.Gen.OpenIf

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

/-- Unit `b + 3` of the joined list (the high half of word 1 of the node at `b`), zero-extended, as
`movl 12(%r15,%rbx,4)` reads it. -/
abbrev rdHi8 (us : List (BitVec 32)) (b : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (us.getD (b.toNat + 3) 0#32)

omit [XHost] in
/-- The read of the high half, in terms of the packed field word (`u64At us (b + 2) = pack u v`). -/
theorem rd12 {us : List (BitVec 32)} {b : BitVec 64} {u v : Nat} (_hb : b.toNat < 2 ^ 32)
    (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) (hw : u64At us (b.toNat + 2) = pack u v) :
    (rdHi8 us b).toNat = v := by
  have h2 := (u64At_pack hw hu hv).2
  have e : (us.getD (b.toNat + 3) 0#32) = us.getD (b.toNat + 2 + 1) 0 := rfl
  show (BitVec.setWidth 64 (us.getD (b.toNat + 3) 0#32)).toNat = v
  rw [e, h2, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem nwZero_two {st0 st1 st2 : Store} {img1 img2 : StoreImg2}
    (c1 : NwZero st0 st1 img1) (c2 : NwZero st1 st2 img2) (x12 : ConLecheX86.Model.Store.Ext st1 st2)
    (hwf1 : st1.WF) (hok1 : StoreImgOK2 st1 img1) (hgr : Grow2 img1 img2) :
    NwZero st0 st2 img2 :=
  nwZero_trans hwf1 hok1 hgr x12 c1 c2

set_option maxHeartbeats 4000000 in
theorem r_fvar {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 2) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 2 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain ⟨idx, ty, rfl⟩ := shape_fvar htag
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
  have hfw : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack idx ty :=
    Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)
  have hfw' : u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 2) = pack idx ty := by
    rw [hbx]; exact hfw
  have hidx32 : idx < 2 ^ 32 := fvar_idx_lt32 hwfS hnd
  have hcl : ty < t.regs.rdi.toBitVec.toNat := hwfS.kids_lt hnd ty (by simp [Node.kids])
  have hc32 : ty < 2 ^ 32 := Nat.lt_trans hcl hdi32
  have hctop : ty < x.src.top := Nat.lt_trans hcl htop
  have hcn : ty < n := Nat.lt_of_lt_of_le hcl (Nat.lt_succ_iff.mp hlt)
  have hsp6 : t.regs.rdi.toBitVec.toNat + 6 ≤ x.src.top := (span_of_node2 hsok.1 hnd).2
  have hw3 : s.regs.rbx.toBitVec.toNat + 3 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hok hsa hsca
  have hdc := kid_fvar hwfS hnd
  have hnc : (x.src.node? ty).isSome = true :=
    node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeE hdc)
  have hrd12 : (rdHi8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat = ty :=
    rd12 hbx32 hidx32 hc32 hfw'
  have hrd8 : (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat = idx := rd8 hbx32 hidx32 hfw'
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
    · show (rdHi8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < 2 ^ 32
      rw [hrd12]; exact hc32
    · show (rdHi8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < x.src.top ∧
        (x.src.node? (rdHi8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat).isSome = true
      rw [hrd12]; exact ⟨hctop, hnc⟩
    · show ConLecheX86.Prove.F5c.StackFit x.lo x.lim (s.regs.rsp.toBitVec - 8) needKid
      exact ⟨hfit1, by simp only [needKid]; lia⟩
    · show (rdHi8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < n
      rw [hrd12]; exact hcn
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
      (rdHi8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat s1.regs.rax.toBitVec.toNat at hpw
    rw [hrd12] at hpw
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hok hok1 hpw
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hwfS2 hke1 hrd12 (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    have hk1 : Promoted x.src x.st st1 x.sb ty s1.regs.rax.toBitVec.toNat :=
      GoLeaf.PromotedW.lift hpw (fun hlo => low_kid hwf hwfS hsag hlo hnc)
    have hlim1 : img1.limit ≤ x.sb := by rw [limit_ext hok hok1 hk1.ext]; exact hlimsb
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_grow (by rw [h15, h14]; exact hsa) hgr1
    have hlen1 : (img1.us ++ sus1).length = x.src.cap := Moved.joined_len hsok1 hma1
    have hsca1 : ScratchAcc s.regs.r15.toBitVec img1.limit sus1 := by
      unfold ScratchAcc; rw [limit_ext hok hok1 hk1.ext, h15, hsl1]; exact hsca
    have hB1 : RdOK s.regs.r15.toBitVec (4 * (img1.us ++ sus1).length) :=
      joinAcc hok1 hsa1 hsca1
    have hw3' : s.regs.rbx.toBitVec.toNat + 3 < (img1.us ++ sus1).length := by
      rw [hlen1, ← hlen]; exact hw3
    have hdc1 : (st1.decodeE s1.regs.rax.toBitVec.toNat).isSome = true := by
      rw [hk1.agree.1]; exact hdc
    have hfw1 : u64At (img1.us ++ sus1) (s.regs.rbx.toBitVec.toNat + 2) = pack idx ty := by
      rw [hbx]; exact Moved.fields_of_src hsok1 hnd (hwh.kid (Nat.le_trans hlimsb hsb) hke1') (hgr1.len.trans hll) (Nat.le_trans hlimsb hsb)
    have hrd8' : (rdLo8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat = idx := rd8 hbx32 hidx32 hfw1
    have hlenw1 : img1.us.length = x.img.us.length := hgr1.len
    have hll1 : img1.us.length = x.img.limit := hlenw1.trans hll
    rw [cells_join ({ x with sus := sus1 } : GoArgs V) _ _ img1 vi1 _ hll1]
    simp only [StoreRest, GoEntry.StoreRest, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcallHe hmk.fvar with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => decide
    case hmem =>
      rw [← arena_join hll1]
      simp only [ConLecheX86.F2.Prove.Store.mkFVarVC, mkVC2, StoreCells2, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => rfl
    case hargs => exact ⟨hok1, hvok1, hdc1⟩
    case hacc => exact ⟨hsa1, hva1, trivial⟩
    case hstk => exact hstk0
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
      have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s' :=
        ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
          ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
      exact Runs.done (Or.inl (Or.inr ⟨hg, drop_to (by xent) hm'⟩))
    case hret =>
      intro s2 _
      simp only [ConLecheX86.F2.Prove.Store.mkFVarVC, mkVC2]
      refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
      obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, hfw2, hpk2⟩ := hφ
      change st1.mkFVar2 (rdLo8 (img1.us ++ sus1) s.regs.rbx.toBitVec).toNat
        s1.regs.rax.toBitVec.toNat = some (s2.regs.rax.toBitVec.toNat, st2) at hmk2
      rw [hrd8'] at hmk2
      change V.acc s.regs.r14.toBitVec vi2 at hva2
      rw [h14] at hva2
      have hP : Promoted x.src x.st st2 x.sb t.regs.rdi.toBitVec.toNat s2.regs.rax.toBitVec.toNat :=
        arm_fvar hwfS hnd hsb hsag1.2 hk1 hmk2
      have hmk2 := (ConLecheX86.Link.mkFVar2_ok hmk2).2
      have hlr2 : LitResOK st2 x.lr := litRes_intern (v := .e (.fvar _ _)) hmk2 hlr1
      have hrax : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
      simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      xcut GoCut.out
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
        all_goals first
          | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
      · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (goDone_intro ⟨hP, hok2, hvok2, hva2, grow_trans' hgr1 hgr2, hlr2,
            (done4 (v' := .e (.fvar _ _)) hmk2 hok1.wf hok1 hgr2
              (fun _ => hfw2 2 (List.mem_singleton.mpr rfl)) hsok1 hsag1
              hlim1 hdecl1 hnw1 hcz1
              (fun ⟨_, _, hv⟩ => by cases hv) hpz1 hpk2 hma1 hke1')⟩)))) ?_
        simp only [GoArgs.cells, StoreCells2]
        rw [hs8, area_split h8, ← h14, ← h15]
        xsep hm
      all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

end ConLecheX86.F2.Prove.Cap16.GoLeaf2
