import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafArms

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

set_option maxHeartbeats 4000000 in
theorem r_bytelit {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {c : Nat}
    (hnd : x.src.node? t.regs.rdi.toBitVec.toNat = some (.e (.strLit (c + byteMark)))) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 10) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have hwh : Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat (.e (.strLit (c + byteMark))) := by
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
  have hkw : litKid (c + byteMark) = c := (ite_eq_right (Nat.not_lt.2 (Nat.le_add_left ..))).trans (Nat.add_sub_cancel ..)
  obtain ⟨hcl, -, hw33⟩ := ConLecheX86.F2.Store.lit_bounds hwfS2 (ConLecheX86.Link.viewE_of_node hnd)
  rw [hkw] at hcl
  have hfw : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack (c + byteMark) 0 := Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)
  have hkind : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = 1#32 := by
    rw [hbx, show t.regs.rdi.toBitVec.toNat + 3 = t.regs.rdi.toBitVec.toNat + 2 + 1 from rfl,
      ConLecheX86.F2.Store.lit_hi hfw hw33, ite_eq_right (Nat.not_lt.2 (Nat.le_add_left ..))]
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
  have hdc := kid_bytelit hwfS hnd
  have hnc : (x.src.node? c).isSome = true := node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeB hdc)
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
  ·
    rename_i hz
    exact absurd (hkind.symm.trans hz) (by decide)
  clear hkind hfw hkw hw33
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
    have hdc1 : (st1.decodeB s1.regs.rax.toBitVec.toNat).isSome = true := by
      rw [hk1.agree.2.2.2.2.2]; exact hdc
    simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xcallHe (hmk.byteLit x.lr) with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkByteLitVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
      simp only [ConLecheX86.F2.Prove.Store.mkByteLitVC, mkVC2]
      refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
      obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, hfw2, hpk2⟩ := hφ
      change st1.mkByteLit2 s1.regs.rax.toBitVec.toNat = some (s2.regs.rax.toBitVec.toNat, st2) at hmk2
      change V.acc s.regs.r14.toBitVec vi2 at hva2
      rw [h14] at hva2
      have hP : Promoted x.src x.st st2 x.sb t.regs.rdi.toBitVec.toNat s2.regs.rax.toBitVec.toNat :=
        GoLeaf.arm_byteLit hwfS hnd hsb hk1 hmk2
      have hlr2 : LitResOK st2 x.lr := litRes_intern (v := .e (.strLit _)) hmk2 hlr1
      have hrax : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
      clear hnd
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

/-- **The literal arm** (tag 10): a string literal or a byte array literal, by the mark in the node's word 1. -/
theorem r_lit {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 10) := by
  intro s hpre m hm
  have harm : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 10 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := hpre.2.2
  obtain ⟨nd, hnd, htag, hwh⟩ := harm
  obtain ⟨w, rfl⟩ := shape_strlit htag
  by_cases hw : w < byteMark
  · exact r_strlit hk V n nw L hmk hkid x R ra t hnd hw s hpre m hm
  · obtain ⟨c, rfl⟩ : ∃ c, w = c + byteMark := ⟨w - byteMark, (Nat.sub_add_cancel (Nat.le_of_not_lt hw)).symm⟩
    exact r_bytelit hk V n nw L hmk hkid x R ra t hnd s hpre m hm

end ConLecheX86.F2.Prove.Cap16.GoLeafArms
