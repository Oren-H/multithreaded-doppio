import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoMakers
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.LitView2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoLeafArms
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable
open_if_ns ConLecheX86.F2.Prove.Cap16

variable [XHost]

omit [XHost] in
/-- **A kid below the scratch base**: it is left alone, and the makers' store has it as the read store does. The low case of `PromotedW.lift`. -/
theorem low_kid {src st : Store} {sb c : Handle} (hwf : st.WF2) (hwfS : src.WF)
    (hsag : SrcAgree src st sb) (hlo : c < sb) (hnc : (src.node? c).isSome = true) :
    Promoted src st st sb c c := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hnc
  exact Promoted.of_low hwf hlo (GoLeaf.lt_top_of_node hwf.toWF (SrcBelow.node?_below hsag hlo hv))
    (SrcBelow.agree_low hwfS hsag hlo hnc)

omit [XHost] in
/-- Word 1 of a bvar node is `i` itself, `pack i 0`. -/
theorem ofNat_pack0 (i : Nat) : BitVec.ofNat 64 i = pack i 0 := by
  simp only [pack, Nat.zero_mul, Nat.add_zero]

omit [XHost] in
/-- The low 32 bits of a 64-bit word over units are its first unit. -/
theorem lo32_u64At (us : List (BitVec 32)) (j : Nat) : BitVec.setWidth 32 (u64At us j) = us.getD j 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, u64At_low]

omit [XHost] in
/-- The low 32 bits of the header word (`hdrAt`, the header unit zero-extended) are the header unit. -/
theorem lo32_hdrAt (us : List (BitVec 32)) (j : Nat) : BitVec.setWidth 32 (hdrAt us j) = us.getD j 0 := by
  apply BitVec.eq_of_toNat_eq
  have := (us.getD j 0).isLt
  simp only [hdrAt, BitVec.toNat_setWidth]
  lia

omit [XHost] in
/-- `testl $2048, %eax` on the header read as `movq (%r15,%rbx,4), %rax` (units `j`, `j + 1`) and not zero:
bit 11 (`F_BIGNAT`) of the header unit is set. -/
theorem bigbit_ofU {us : List (BitVec 32)} {j : Nat}
    (h : (BitVec.setWidth 32 (u64At us j) &&& 2048#32 == 0#32) = false) : (us.getD j 0).toNat &&& 2048 ≠ 0 := by
  rw [lo32_u64At] at h
  intro h0
  have e : us.getD j 0 &&& 2048#32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    simpa using h0
  rw [e] at h
  exact absurd h (by decide)

set_option maxHeartbeats 4000000 in
theorem r_bvar {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 1) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 1 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain ⟨i, rfl⟩ := shape_bvar htag
  obtain ⟨⟨hok, hvok, hwf, hsb32, hlr, hsok, hsag, hlimsb, hdi32, hsb, htop, -, hfit, hpads, hma0⟩, -⟩ := id hargs
  obtain ⟨hsa, hva, harea, hsca⟩ := id hacc
  have hwfS2 : x.src.WF2 := hsok.1
  have hwfS : x.src.WF := hwfS2.toWF
  have hll : x.img.us.length = x.img.limit := len_limit hok
  have hcs : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hfw : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i :=
    (Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)).1
  have hfi : i < 2 ^ 16 := by
    have := fits_of_node hwfS hnd
    simpa [Node.fits] using this
  have hsp3 : t.regs.rdi.toBitVec.toNat + 6 ≤ x.src.top := by
    have := (span_of_node2 hwfS2 hnd).2
    simpa [Node.units, Node.small, Node.words] using this
  have hlen : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have htc := hwfS.top_le
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbx]; exact hdi32
  have hw1 : s.regs.rbx.toBitVec.toNat + 2 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
  have hfw' : u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 2) = pack i 0 := by
    rw [hbx, ← ofNat_pack0]; exact hfw
  have hrd8 : (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat = i := rd8 hbx32 (by lia) hfw'
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hok hsa hsca
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hs8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hsp.symm
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest, GoEntry.StoreRest]
  rw [hs8, area_split h8, ← h14, ← h15]
  xrun hk
  xcallHe hmk.bvar with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => decide
  case hmem =>
    rw [← arena_join hll]
    simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, StoreCells2, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs => exact ⟨hok, hvok, trivial⟩
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ V.acc s.regs.r14.toBitVec x.vi ∧ True
    rw [h15, h14]
    exact ⟨hsa, hva, trivial⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact (harea.below (n := 16) (by lia)).guard (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
    have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s' :=
      ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
        ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
    exact Runs.done (Or.inl (Or.inr ⟨hg, drop_to (by xent) hm'⟩))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
    refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hmk1, hok1, hvok1, hva1, hgr1, hfw1, hpk1⟩ := hφ
    change x.st.mkBVar2 (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat =
        some (s'.regs.rax.toBitVec.toNat, st1) at hmk1
    rw [hrd8] at hmk1
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    rw [h14] at hva1
    have hP : Promoted x.src x.st st1 x.sb t.regs.rdi.toBitVec.toNat s'.regs.rax.toBitVec.toNat :=
      GoLeaf.arm_bvar hwf hwfS hnd hsb hmk1
    have hlr1 : LitResOK st1 x.lr := litRes_intern (v := .e (.bvar i)) hmk1 hlr
    have hrax : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
    simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcut GoCut.out
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
      all_goals first
        | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
    · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (goDone_intro ⟨hP, hok1, hvok1, hva1, hgr1, hlr1, (done4 (v' := .e (.bvar i)) hmk1 hwf.toWF hok hgr1 (fun _ => hfw1 2 (List.mem_singleton.mpr rfl)) hsok hsag hlimsb rfl (nwZero_refl x.st x.img) (cacheZero_refl x.st x.img.us) (fun ⟨_, _, hv⟩ => by cases hv) hpads hpk1 hma0 (Moved.KeepFrom.refl _ _ _))⟩)))) ?_
      simp only [GoArgs.cells, StoreCells2]
      rw [hs8, area_split h8, ← h14, ← h15]
      xsep hm
    all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_lzero {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 16) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 16 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain rfl := shape_lzero htag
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
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest, GoEntry.StoreRest]
  rw [hs8, area_split h8, ← h14, ← h15]
  xrun hk
  xcallHe hmk.lzero with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F2)
  case hd => decide
  case hmem =>
    rw [← arena_join hll]
    simp only [mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs => exact ⟨hok, hvok, trivial⟩
  case hacc => show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ V.acc s.regs.r14.toBitVec x.vi ∧ True; rw [h15, h14]; exact ⟨hsa, hva, trivial⟩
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
    simp only [mkVC2]
    refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
    obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, hfw2, hpk2⟩ := hφ
    change x.st.mkLZero2 = some (s2.regs.rax.toBitVec.toNat, st2) at hmk2
    change V.acc s.regs.r14.toBitVec vi2 at hva2
    rw [h14] at hva2
    have hP : Promoted x.src x.st st2 x.sb t.regs.rdi.toBitVec.toNat s2.regs.rax.toBitVec.toNat :=
      GoLeaf.arm_lzero hwf hwfS hnd hsb hmk2
    have hlr2 : LitResOK st2 x.lr := litRes_intern (v := .l .zero) hmk2 hlr
    have hrax : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
    simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcut GoCut.out
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
      all_goals first
        | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
    · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (goDone_intro ⟨hP, hok2, hvok2, hva2, hgr2, hlr2, (done4 (v' := .l .zero) hmk2 hwf.toWF hok hgr2 (fun _ => hfw2 2 (List.mem_singleton.mpr rfl)) hsok hsag hlimsb rfl (nwZero_refl x.st x.img) (cacheZero_refl x.st x.img.us) (fun ⟨_, _, hv⟩ => by cases hv) hpads hpk2 hma0 (Moved.KeepFrom.refl _ _ _))⟩)))) ?_
      simp only [GoArgs.cells, StoreCells2]
      rw [hs8, area_split h8, ← h14, ← h15]
      xsep hm
    all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_nanon {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 24) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 24 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain rfl := shape_nanon htag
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
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest, GoEntry.StoreRest]
  rw [hs8, area_split h8, ← h14, ← h15]
  xrun hk
  xcallHe hmk.nanon with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F2)
  case hd => decide
  case hmem =>
    rw [← arena_join hll]
    simp only [mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs => exact ⟨hok, hvok, trivial⟩
  case hacc => show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ V.acc s.regs.r14.toBitVec x.vi ∧ True; rw [h15, h14]; exact ⟨hsa, hva, trivial⟩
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
    simp only [mkVC2]
    refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
    obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, hfw2, hpk2⟩ := hφ
    change x.st.mkNAnon2 = some (s2.regs.rax.toBitVec.toNat, st2) at hmk2
    change V.acc s.regs.r14.toBitVec vi2 at hva2
    rw [h14] at hva2
    have hP : Promoted x.src x.st st2 x.sb t.regs.rdi.toBitVec.toNat s2.regs.rax.toBitVec.toNat :=
      GoLeaf.arm_nanon hwf hwfS hnd hsb hmk2
    have hlr2 : LitResOK st2 x.lr := litRes_intern (v := .n .anonymous) hmk2 hlr
    have hrax : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
    simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcut GoCut.out
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
      all_goals first
        | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
    · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (goDone_intro ⟨hP, hok2, hvok2, hva2, hgr2, hlr2, (done4 (v' := .n .anonymous) hmk2 hwf.toWF hok hgr2 (fun _ => hfw2 2 (List.mem_singleton.mpr rfl)) hsok hsag hlimsb rfl (nwZero_refl x.st x.img) (cacheZero_refl x.st x.img.us) (fun ⟨_, _, hv⟩ => by cases hv) hpads hpk2 hma0 (Moved.KeepFrom.refl _ _ _))⟩)))) ?_
      simp only [GoArgs.cells, StoreCells2]
      rw [hs8, area_split h8, ← h14, ← h15]
      xsep hm
    all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_sort {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 3) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 3 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain ⟨c, rfl⟩ := shape_sort htag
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
  have hfw : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack c 0 := Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)
  have hfw' : u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 2) = pack c 0 := by rw [hbx]; exact hfw
  have hcl : c < t.regs.rdi.toBitVec.toNat := hwfS.kids_lt hnd c (by simp [Node.kids])
  have hc32 : c < 2 ^ 32 := Nat.lt_trans hcl hdi32
  have hctop : c < x.src.top := Nat.lt_trans hcl htop
  have hcn : c < n := Nat.lt_of_lt_of_le hcl (Nat.lt_succ_iff.mp hlt)
  have hsp3 : t.regs.rdi.toBitVec.toNat + 6 ≤ x.src.top := by
    have := (span_of_node2 hwfS2 hnd).2
    simpa [Node.units, Node.small, Node.words] using this
  have hw1 : s.regs.rbx.toBitVec.toNat + 2 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hok hsa hsca
  have hdc := kid_sort hwfS hnd
  have hnc : (x.src.node? c).isSome = true := node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeL hdc)
  have hrd8 : (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat = c := rd8 hbx32 hc32 hfw'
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
      rw [hrd8]; exact hc32
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < x.src.top ∧
        (x.src.node? (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat).isSome = true
      rw [hrd8]; exact ⟨hctop, hnc⟩
    · show ConLecheX86.Prove.F5c.StackFit x.lo x.lim (s.regs.rsp.toBitVec - 8) needKid
      exact ⟨hfit1, by simp only [needKid]; lia⟩
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < n
      rw [hrd8]; exact hcn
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
    change PromotedW x.src x.st st1 x.sb (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat s1.regs.rax.toBitVec.toNat at hpw
    rw [hrd8] at hpw
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hok hok1 hpw
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hwfS2 hke1 hrd8 (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    have hk1 : Promoted x.src x.st st1 x.sb c s1.regs.rax.toBitVec.toNat :=
      GoLeaf.PromotedW.lift hpw (fun hlo => low_kid hwf hwfS hsag hlo hnc)
    have hlim1 : img1.limit ≤ x.sb := by rw [limit_ext hok hok1 hk1.ext]; exact hlimsb
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_grow (by rw [h15, h14]; exact hsa) hgr1
    have hdc1 : (st1.decodeL s1.regs.rax.toBitVec.toNat).isSome = true := by
      rw [hk1.agree.2.1]; exact hdc
    simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcallHe hmk.sort with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkSortVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
      simp only [ConLecheX86.F2.Prove.Store.mkSortVC, mkVC2]
      refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
      obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, hfw2, hpk2⟩ := hφ
      change st1.mkSort2 s1.regs.rax.toBitVec.toNat = some (s2.regs.rax.toBitVec.toNat, st2) at hmk2
      change V.acc s.regs.r14.toBitVec vi2 at hva2
      rw [h14] at hva2
      have hP : Promoted x.src x.st st2 x.sb t.regs.rdi.toBitVec.toNat s2.regs.rax.toBitVec.toNat :=
        GoLeaf.arm_sort hwfS hnd hsb hk1 hmk2
      have hlr2 : LitResOK st2 x.lr := litRes_intern (v := .e (.sort _)) hmk2 hlr1
      have hrax : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
      simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      xcut GoCut.out
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
        all_goals first
          | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
      · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (goDone_intro ⟨hP, hok2, hvok2, hva2, grow_trans' hgr1 hgr2, hlr2, (done4 (v' := .e (.sort _)) hmk2 hok1.wf hok1 hgr2 (fun _ => hfw2 2 (List.mem_singleton.mpr rfl)) hsok1 hsag1 hlim1 hdecl1 hnw1 hcz1 (fun ⟨_, _, hv⟩ => by cases hv) hpz1 hpk2 hma1 hke1')⟩)))) ?_
        simp only [GoArgs.cells, StoreCells2]
        rw [hs8, area_split h8, ← h14, ← h15]
        xsep hm
      all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_lsucc {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 17) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 17 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain ⟨c, rfl⟩ := shape_lsucc htag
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
  have hfw : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack c 0 := Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)
  have hfw' : u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 2) = pack c 0 := by rw [hbx]; exact hfw
  have hcl : c < t.regs.rdi.toBitVec.toNat := hwfS.kids_lt hnd c (by simp [Node.kids])
  have hc32 : c < 2 ^ 32 := Nat.lt_trans hcl hdi32
  have hctop : c < x.src.top := Nat.lt_trans hcl htop
  have hcn : c < n := Nat.lt_of_lt_of_le hcl (Nat.lt_succ_iff.mp hlt)
  have hsp3 : t.regs.rdi.toBitVec.toNat + 6 ≤ x.src.top := by
    have := (span_of_node2 hwfS2 hnd).2
    simpa [Node.units, Node.small, Node.words] using this
  have hw1 : s.regs.rbx.toBitVec.toNat + 2 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hok hsa hsca
  have hdc := kid_lsucc hwfS hnd
  have hnc : (x.src.node? c).isSome = true := node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeL hdc)
  have hrd8 : (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat = c := rd8 hbx32 hc32 hfw'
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
      rw [hrd8]; exact hc32
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < x.src.top ∧
        (x.src.node? (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat).isSome = true
      rw [hrd8]; exact ⟨hctop, hnc⟩
    · show ConLecheX86.Prove.F5c.StackFit x.lo x.lim (s.regs.rsp.toBitVec - 8) needKid
      exact ⟨hfit1, by simp only [needKid]; lia⟩
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < n
      rw [hrd8]; exact hcn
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
    change PromotedW x.src x.st st1 x.sb (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat s1.regs.rax.toBitVec.toNat at hpw
    rw [hrd8] at hpw
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hok hok1 hpw
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hwfS2 hke1 hrd8 (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    have hk1 : Promoted x.src x.st st1 x.sb c s1.regs.rax.toBitVec.toNat :=
      GoLeaf.PromotedW.lift hpw (fun hlo => low_kid hwf hwfS hsag hlo hnc)
    have hlim1 : img1.limit ≤ x.sb := by rw [limit_ext hok hok1 hk1.ext]; exact hlimsb
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_grow (by rw [h15, h14]; exact hsa) hgr1
    have hdc1 : (st1.decodeL s1.regs.rax.toBitVec.toNat).isSome = true := by
      rw [hk1.agree.2.1]; exact hdc
    simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcallHe hmk.lsucc with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLSuccVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
      simp only [ConLecheX86.F2.Prove.Store.mkLSuccVC, mkVC2]
      refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
      obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, hfw2, hpk2⟩ := hφ
      change st1.mkLSucc2 s1.regs.rax.toBitVec.toNat = some (s2.regs.rax.toBitVec.toNat, st2) at hmk2
      change V.acc s.regs.r14.toBitVec vi2 at hva2
      rw [h14] at hva2
      have hP : Promoted x.src x.st st2 x.sb t.regs.rdi.toBitVec.toNat s2.regs.rax.toBitVec.toNat :=
        GoLeaf.arm_lsucc hwfS hnd hsb hk1 hmk2
      have hlr2 : LitResOK st2 x.lr := litRes_intern (v := .l (.succ _)) hmk2 hlr1
      have hrax : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
      simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      xcut GoCut.out
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
        all_goals first
          | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
      · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (goDone_intro ⟨hP, hok2, hvok2, hva2, grow_trans' hgr1 hgr2, hlr2, (done4 (v' := .l (.succ _)) hmk2 hok1.wf hok1 hgr2 (fun _ => hfw2 2 (List.mem_singleton.mpr rfl)) hsok1 hsag1 hlim1 hdecl1 hnw1 hcz1 (fun ⟨_, _, hv⟩ => by cases hv) hpz1 hpk2 hma1 hke1')⟩)))) ?_
        simp only [GoArgs.cells, StoreCells2]
        rw [hs8, area_split h8, ← h14, ← h15]
        xsep hm
      all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_lparam {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 20) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 20 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain ⟨c, rfl⟩ := shape_lparam htag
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
  have hfw : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack c 0 := Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)
  have hfw' : u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 2) = pack c 0 := by rw [hbx]; exact hfw
  have hcl : c < t.regs.rdi.toBitVec.toNat := hwfS.kids_lt hnd c (by simp [Node.kids])
  have hc32 : c < 2 ^ 32 := Nat.lt_trans hcl hdi32
  have hctop : c < x.src.top := Nat.lt_trans hcl htop
  have hcn : c < n := Nat.lt_of_lt_of_le hcl (Nat.lt_succ_iff.mp hlt)
  have hsp3 : t.regs.rdi.toBitVec.toNat + 6 ≤ x.src.top := by
    have := (span_of_node2 hwfS2 hnd).2
    simpa [Node.units, Node.small, Node.words] using this
  have hw1 : s.regs.rbx.toBitVec.toNat + 2 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hok hsa hsca
  have hdc := kid_lparam hwfS hnd
  have hnc : (x.src.node? c).isSome = true := node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeN hdc)
  have hrd8 : (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat = c := rd8 hbx32 hc32 hfw'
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
      rw [hrd8]; exact hc32
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < x.src.top ∧
        (x.src.node? (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat).isSome = true
      rw [hrd8]; exact ⟨hctop, hnc⟩
    · show ConLecheX86.Prove.F5c.StackFit x.lo x.lim (s.regs.rsp.toBitVec - 8) needKid
      exact ⟨hfit1, by simp only [needKid]; lia⟩
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < n
      rw [hrd8]; exact hcn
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
    change PromotedW x.src x.st st1 x.sb (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat s1.regs.rax.toBitVec.toNat at hpw
    rw [hrd8] at hpw
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hok hok1 hpw
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hwfS2 hke1 hrd8 (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    have hk1 : Promoted x.src x.st st1 x.sb c s1.regs.rax.toBitVec.toNat :=
      GoLeaf.PromotedW.lift hpw (fun hlo => low_kid hwf hwfS hsag hlo hnc)
    have hlim1 : img1.limit ≤ x.sb := by rw [limit_ext hok hok1 hk1.ext]; exact hlimsb
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_grow (by rw [h15, h14]; exact hsa) hgr1
    have hdc1 : (st1.decodeN s1.regs.rax.toBitVec.toNat).isSome = true := by
      rw [hk1.agree.2.2.2.1]; exact hdc
    simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcallHe hmk.lparam with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLParamVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
      simp only [ConLecheX86.F2.Prove.Store.mkLParamVC, mkVC2]
      refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
      obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, hfw2, hpk2⟩ := hφ
      change st1.mkLParam2 s1.regs.rax.toBitVec.toNat = some (s2.regs.rax.toBitVec.toNat, st2) at hmk2
      change V.acc s.regs.r14.toBitVec vi2 at hva2
      rw [h14] at hva2
      have hP : Promoted x.src x.st st2 x.sb t.regs.rdi.toBitVec.toNat s2.regs.rax.toBitVec.toNat :=
        GoLeaf.arm_lparam hwfS hnd hsb hk1 hmk2
      have hlr2 : LitResOK st2 x.lr := litRes_intern (v := .l (.param _)) hmk2 hlr1
      have hrax : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
      simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      xcut GoCut.out
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
        all_goals first
          | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
      · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (goDone_intro ⟨hP, hok2, hvok2, hva2, grow_trans' hgr1 hgr2, hlr2, (done4 (v' := .l (.param _)) hmk2 hok1.wf hok1 hgr2 (fun _ => hfw2 2 (List.mem_singleton.mpr rfl)) hsok1 hsag1 hlim1 hdecl1 hnw1 hcz1 (fun ⟨_, _, hv⟩ => by cases hv) hpz1 hpk2 hma1 hke1')⟩)))) ?_
        simp only [GoArgs.cells, StoreCells2]
        rw [hs8, area_split h8, ← h14, ← h15]
        xsep hm
      all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_strlit {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {c : Nat}
    (hnd : x.src.node? t.regs.rdi.toBitVec.toNat = some (.e (.strLit c))) (hm : c < byteMark) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 10) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have hwh : Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat (.e (.strLit c)) := by
    obtain ⟨nd, hn, -, hw⟩ : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 10 ∧
        Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
    rwa [← Option.some.inj (hnd.symm.trans hn)] at hw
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
  have hkw : litKid (c) = c := ite_eq_left hm
  obtain ⟨hcl, -, hw33⟩ := ConLecheX86.F2.Store.lit_bounds hwfS2 (ConLecheX86.Link.viewE_of_node hnd)
  rw [hkw] at hcl
  have hfw : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack (c) 0 := Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)
  have hkind : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = 0#32 := by
    rw [hbx, show t.regs.rdi.toBitVec.toNat + 3 = t.regs.rdi.toBitVec.toNat + 2 + 1 from rfl,
      ConLecheX86.F2.Store.lit_hi hfw hw33, ite_eq_left hm]
  have hc32 : c < 2 ^ 32 := Nat.lt_trans hcl hdi32
  have hctop : c < x.src.top := Nat.lt_trans hcl htop
  have hcn : c < n := Nat.lt_of_lt_of_le hcl (Nat.lt_succ_iff.mp hlt)
  have hsp3 : t.regs.rdi.toBitVec.toNat + 6 ≤ x.src.top := by
    have := (span_of_node2 hwfS2 hnd).2
    simpa [Node.units, Node.small, Node.words] using this
  have hw1 : s.regs.rbx.toBitVec.toNat + 2 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
  have hw3 : s.regs.rbx.toBitVec.toNat + 3 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hok hsa hsca
  have hdc := kid_strlit hwfS hnd hm
  have hnc : (x.src.node? c).isSome = true := node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeS hdc)
  have hrd8 : (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat = c := by
    show (BitVec.setWidth 64 ((x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = c
    rw [hbx, ConLecheX86.F2.Store.lit_lo hfw, hkw]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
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
      rw [hrd8]; exact hc32
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < x.src.top ∧
        (x.src.node? (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat).isSome = true
      rw [hrd8]; exact ⟨hctop, hnc⟩
    · show ConLecheX86.Prove.F5c.StackFit x.lo x.lim (s.regs.rsp.toBitVec - 8) needKid
      exact ⟨hfit1, by simp only [needKid]; lia⟩
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < n
      rw [hrd8]; exact hcn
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
    change PromotedW x.src x.st st1 x.sb (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat s1.regs.rax.toBitVec.toNat at hpw
    rw [hrd8] at hpw
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hok hok1 hpw
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hwfS2 hke1 hrd8 (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    have hk1 : Promoted x.src x.st st1 x.sb c s1.regs.rax.toBitVec.toNat :=
      GoLeaf.PromotedW.lift hpw (fun hlo => low_kid hwf hwfS hsag hlo hnc)
    have hlim1 : img1.limit ≤ x.sb := by rw [limit_ext hok hok1 hk1.ext]; exact hlimsb
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_grow (by rw [h15, h14]; exact hsa) hgr1
    have hdc1 : (st1.decodeS s1.regs.rax.toBitVec.toNat).isSome = true := by
      rw [hk1.agree.2.2.2.2.1]; exact hdc
    simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcallHe (hmk.strLit x.lr) with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkStrLitVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => rfl
    case hargs => exact ⟨hok1, hvok1, hlr1, hdc1⟩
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
      simp only [ConLecheX86.F2.Prove.Store.mkStrLitVC, mkVC2]
      refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
      obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, hfw2, hpk2⟩ := hφ
      change st1.mkStrLit2 s1.regs.rax.toBitVec.toNat = some (s2.regs.rax.toBitVec.toNat, st2) at hmk2
      change V.acc s.regs.r14.toBitVec vi2 at hva2
      rw [h14] at hva2
      have hP : Promoted x.src x.st st2 x.sb t.regs.rdi.toBitVec.toNat s2.regs.rax.toBitVec.toNat :=
        GoLeaf.arm_strLit hwfS hnd hm hsb hk1 hmk2
      have hlr2 : LitResOK st2 x.lr := litRes_intern (v := .e (.strLit _)) hmk2 hlr1
      have hrax : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
      simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      xcut GoCut.out
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
        all_goals first
          | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
      · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (goDone_intro ⟨hP, hok2, hvok2, hva2, grow_trans' hgr1 hgr2, hlr2, (done4 (v' := .e (.strLit _)) hmk2 hok1.wf hok1 hgr2 (fun _ => hfw2 2 (List.mem_singleton.mpr rfl)) hsok1 hsag1 hlim1 hdecl1 hnw1 hcz1 (fun ⟨_, _, hv⟩ => by cases hv) hpz1 hpk2 hma1 hke1')⟩)))) ?_
        simp only [GoArgs.cells, StoreCells2]
        rw [hs8, area_split h8, ← h14, ← h15]
        xsep hm
      all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_nnum {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 26) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 26 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain ⟨c, k, rfl⟩ := shape_nnum htag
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
  have hfw : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack c 0 := (Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)).1
  have hfw3 : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 6) = BitVec.ofNat 64 k :=
    (Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)).2
  have hk64 : k < 2 ^ 64 := by
    have := fits_of_node hwfS hnd
    simpa [Node.fits] using this
  have hfw' : u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 2) = pack c 0 := by rw [hbx]; exact hfw
  have hcl : c < t.regs.rdi.toBitVec.toNat := hwfS.kids_lt hnd c (by simp [Node.kids])
  have hc32 : c < 2 ^ 32 := Nat.lt_trans hcl hdi32
  have hctop : c < x.src.top := Nat.lt_trans hcl htop
  have hcn : c < n := Nat.lt_of_lt_of_le hcl (Nat.lt_succ_iff.mp hlt)
  have hsp3 : t.regs.rdi.toBitVec.toNat + 8 ≤ x.src.top := by
    have := (span_of_node2 hwfS2 hnd).2
    simpa [Node.units, Node.small, Node.words] using this
  have hw1 : s.regs.rbx.toBitVec.toNat + 2 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hok hsa hsca
  have hdc := kid_nnum hwfS hnd
  have hnc : (x.src.node? c).isSome = true := node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeN hdc)
  have hrd8 : (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat = c := rd8 hbx32 hc32 hfw'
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
      rw [hrd8]; exact hc32
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < x.src.top ∧
        (x.src.node? (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat).isSome = true
      rw [hrd8]; exact ⟨hctop, hnc⟩
    · show ConLecheX86.Prove.F5c.StackFit x.lo x.lim (s.regs.rsp.toBitVec - 8) needKid
      exact ⟨hfit1, by simp only [needKid]; lia⟩
    · show (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat < n
      rw [hrd8]; exact hcn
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
    change PromotedW x.src x.st st1 x.sb (rdLo8 (x.img.us ++ x.sus) s.regs.rbx.toBitVec).toNat s1.regs.rax.toBitVec.toNat at hpw
    rw [hrd8] at hpw
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hok hok1 hpw
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hwfS2 hke1 hrd8 (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    have hk1 : Promoted x.src x.st st1 x.sb c s1.regs.rax.toBitVec.toNat :=
      GoLeaf.PromotedW.lift hpw (fun hlo => low_kid hwf hwfS hsag hlo hnc)
    have hlim1 : img1.limit ≤ x.sb := by rw [limit_ext hok hok1 hk1.ext]; exact hlimsb
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_grow (by rw [h15, h14]; exact hsa) hgr1
    have hdc1 : (st1.decodeN s1.regs.rax.toBitVec.toNat).isSome = true := by
      rw [hk1.agree.2.2.2.1]; exact hdc
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hll1 : img1.us.length = x.img.limit := hlen1.trans hll
    have hjl : (img1.us ++ sus1).length = (x.img.us ++ x.sus).length := by
      rw [List.length_append, List.length_append, hlen1, hsl1]
    have hB1 : RdOK s.regs.r15.toBitVec (4 * (img1.us ++ sus1).length) := by rw [hjl]; exact hB
    have hw3 : s.regs.rbx.toBitVec.toNat + 7 < (img1.us ++ sus1).length := by rw [hjl, hlen, hbx]; lia
    have hge : x.img.us.length ≤ s.regs.rbx.toBitVec.toNat + 6 := by rw [hll, hbx]; lia
    have hw3' : u64At (img1.us ++ sus1) (s.regs.rbx.toBitVec.toNat + 6) = BitVec.ofNat 64 k := by
      rw [Moved.u64_keep hll hlen1 hke1' (Nat.le_trans hlimsb hsb) (by rw [hbx]; exact Nat.le_add_right _ _), hbx]; exact hfw3
    rw [cells_join ({ x with sus := sus1 } : GoArgs V) _ _ img1 vi1 _ hll1]
    simp only [StoreRest, GoEntry.StoreRest, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcallHe hmk.nnum with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => decide
    case hmem =>
      rw [← arena_join hll1]
      simp only [ConLecheX86.F2.Prove.Store.mkNNumVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
      simp only [ConLecheX86.F2.Prove.Store.mkNNumVC, mkVC2]
      refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
      obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, hfw2, hpk2⟩ := hφ
      change st1.mkNNum2 s1.regs.rax.toBitVec.toNat
        (u64At (img1.us ++ sus1) (s.regs.rbx.toBitVec.toNat + 6)).toNat =
          some (s2.regs.rax.toBitVec.toNat, st2) at hmk2
      rw [hw3', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at hmk2
      change V.acc s.regs.r14.toBitVec vi2 at hva2
      rw [h14] at hva2
      have hP : Promoted x.src x.st st2 x.sb t.regs.rdi.toBitVec.toNat s2.regs.rax.toBitVec.toNat :=
        GoLeaf.arm_nnum hwfS hnd hsb hk1 hmk2
      have hlr2 : LitResOK st2 x.lr := litRes_intern (v := .n (.num _ k)) hmk2 hlr1
      have hrax : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
      simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      xcut GoCut.out
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
        all_goals first
          | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
      · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (goDone_intro ⟨hP, hok2, hvok2, hva2, grow_trans' hgr1 hgr2, hlr2, (done4 (v' := .n (.num _ k)) hmk2 hok1.wf hok1 hgr2 (fun _ => hfw2 2 (List.mem_singleton.mpr rfl)) hsok1 hsag1 hlim1 hdecl1 hnw1 hcz1 (fun ⟨_, _, hv⟩ => by cases hv) hpz1 hpk2 hma1 hke1')⟩)))) ?_
        simp only [GoArgs.cells, StoreCells2]
        rw [hs8, area_split h8, ← h14, ← h15]
        xsep hm
      all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_natlit {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 9) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 9 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain ⟨v, rfl⟩ := shape_natlit htag
  obtain ⟨⟨hok, hvok, hwf, hsb32, hlr, hsok, hsag, hlimsb, hdi32, hsb, htop, -, hfit, hpads, hma0⟩, -⟩ := id hargs
  obtain ⟨hsa, hva, harea, hsca⟩ := id hacc
  have hwfS2 : x.src.WF2 := hsok.1
  have hwfS : x.src.WF := hwfS2.toWF
  have hll : x.img.us.length = x.img.limit := len_limit hok
  have hcs : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hfw : v < 2 ^ 64 → u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 v :=
    Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)
  have hpay : PayloadOK2 x.src (x.img.us ++ x.old) := hsok.2.2
  have hnb : (ConLecheX86.Prove.Store.fld (hdrAt (x.img.us ++ x.sus) t.regs.rdi.toBitVec.toNat) 11 1 = 1) = (2 ^ 64 ≤ v) := by
    rw [Moved.hdr_of_src hwh hll (Nat.le_trans hlimsb hsb)]; exact hpay.natBit2 _ _ hnd
  have hlen : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have htc := hwfS.top_le
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbx]; exact hdi32
  have hsp0 : t.regs.rdi.toBitVec.toNat + 2 ≤ x.src.top := by
    have h1 : t.regs.rdi.toBitVec.toNat + (Node.e (.natLit v)).units ≤ x.src.top := (span_of_node2 hwfS2 hnd).2
    have h2 : 2 ≤ (Node.e (.natLit v)).units := by
      have := Node.words_pos (Node.e (.natLit v))
      simp only [Node.units, Node.small, Bool.false_eq_true, ite_false]
      lia
    lia
  have hw0 : s.regs.rbx.toBitVec.toNat + 1 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hok hsa hsca
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hs8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hsp.symm
  have hhd : u64At (x.img.us ++ x.sus) s.regs.rbx.toBitVec.toNat =
      u64At (x.img.us ++ x.sus) t.regs.rdi.toBitVec.toNat := by
    rw [hbx]
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest, GoEntry.StoreRest]
  rw [hs8, area_split h8, ← h14, ← h15]
  xrun hk
  ·
    have hbr : (BitVec.setWidth 32 (u64At (x.img.us ++ x.sus) s.regs.rbx.toBitVec.toNat) &&& 2048#32 == 0#32) = false := by assumption
    have hbig : ((x.img.us ++ x.sus).getD t.regs.rdi.toBitVec.toNat 0).toNat &&& 2048 ≠ 0 := by
      rw [hhd] at hbr; exact bigbit_ofU hbr
    xcut (GoCut.arm 12)
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
      all_goals first
        | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
        | exact ⟨_, hnd, rfl, hwh, hbig⟩
    · simp only [BodyMem]
      rw [cells_join x _ _ _ _ _ hll]
      simp only [StoreRest, GoEntry.StoreRest]
      rw [hs8, area_split h8, ← h14, ← h15]
      xsep hm
    all_goals first | decide | lia | (simp only [GoCut.meas]; lia)
  ·
    have hbr : BitVec.setWidth 32 (u64At (x.img.us ++ x.sus) s.regs.rbx.toBitVec.toNat) &&& 2048#32 = 0#32 := by assumption
    have hv64 : v < 2 ^ 64 := small_of hnb (by rw [lo32_hdrAt, ← lo32_u64At, ← hhd]; exact hbr)
    have hfw1 := hfw hv64
    have hsp3 : t.regs.rdi.toBitVec.toNat + 6 ≤ x.src.top := by
      have := (span_of_node2 hwfS2 hnd).2
      simp only [Node.units, Node.small, Node.words, hv64, ite_true] at this
      simpa using this
    have hw1 : s.regs.rbx.toBitVec.toNat + 3 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
    have hfw' : u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 2) = BitVec.ofNat 64 v := by
      rw [hbx]; exact hfw1
    have h16 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) := by
      rw [h16]
      exact (harea.below (n := 16) (by lia)).guard (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    xrun hk
    xcallHe (hmk.natLit x.lr) with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
    case hd => decide
    case hmem =>
      rw [← arena_join hll]
      simp only [ConLecheX86.F2.Prove.Store.mkNatLitVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs => exact ⟨hok, hvok, hlr⟩
    case hacc =>
      show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ V.acc s.regs.r14.toBitVec x.vi ∧ True
      rw [h15, h14]
      exact ⟨hsa, hva, trivial⟩
    case hstk => exact hstk0
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
      have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s' :=
        ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
          ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
      exact Runs.done (Or.inl (Or.inr ⟨hg, drop_to (by xent) hm'⟩))
    case hret =>
      intro s' _
      simp only [ConLecheX86.F2.Prove.Store.mkNatLitVC, mkVC2]
      refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
      obtain ⟨hmk1, hok1, hvok1, hva1, hgr1, hfw1, hpk1⟩ := hφ
      change x.st.mkNatLitC2 (u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 2)).toNat =
          some (s'.regs.rax.toBitVec.toNat, st1) at hmk1
      rw [hfw', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64, mkNatLitC2_small hv64] at hmk1
      change V.acc s.regs.r14.toBitVec vi1 at hva1
      rw [h14] at hva1
      have hP : Promoted x.src x.st st1 x.sb t.regs.rdi.toBitVec.toNat s'.regs.rax.toBitVec.toNat :=
        GoLeaf.arm_natLit hwf hwfS hnd hsb hmk1
      have hlr1 : LitResOK st1 x.lr := litRes_intern (v := .e (.natLit v)) hmk1 hlr
      have hrax : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
      simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      xcut GoCut.out
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
        all_goals first
          | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
      · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (goDone_intro ⟨hP, hok1, hvok1, hva1, hgr1, hlr1, (done4 (v' := .e (.natLit v)) hmk1 hwf.toWF hok hgr1 (fun _ => hfw1 2 (List.mem_singleton.mpr rfl)) hsok hsag hlimsb rfl (nwZero_refl x.st x.img) (cacheZero_refl x.st x.img.us) (fun ⟨_, _, hv⟩ => by cases hv) hpads hpk1 hma0 (Moved.KeepFrom.refl _ _ _))⟩)))) ?_
        simp only [GoArgs.cells, StoreCells2]
        rw [hs8, area_split h8, ← h14, ← h15]
        xsep hm
      all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

end ConLecheX86.F2.Prove.Cap16.GoLeafArms
