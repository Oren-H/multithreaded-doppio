import ConLecheX86.F2.Prove.F11.DabsGo152Cuts

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.TargetAbs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

namespace Go152

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs (code)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

variable {names : List Handle} {lvls : Handle} {holes : List Handle}

variable [XHost]

theorem r_proj {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (ih : MeetsW (goCn V dm n) AbsFull 0 (Kraken.Labels.label! "ib_target_abs_go"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm (n + 1) x R ra t).Region (AbsOut V dm x R ra t) .armProj := by
  xenter hk
  obtain ⟨⟨hsp, hbx, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, hn1⟩, sn, i, y, hv⟩ := hpre
  obtain ⟨hctx, hok, hvok, hn32, hve, hmsn, hpk32, hlv32, hhv60, hhl, hmem, hpl, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA⟩ := id hacc
  have hwf := hok.wf
  have hwf2 := hok.wf2
  have har := hok.arena
  rw [← h14, ← h15] at hsa
  rw [← h14] at hva hW
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hlo : x.lo.toNat + 48 + dm ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : (t.regs.rsp.toBitVec - 48#64).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsp8' : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hdmlt : dm < 2 ^ 64 := by lia
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  obtain ⟨hs1, hs2⟩ := viewE_span hwf2 har hv
  have hs2' : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by
    rw [g1_units_proj] at hs2; exact hs2
  have htop : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.top := by
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have h2 := (hwf2.span _ ent he).2
    rw [hn, g1_units_proj] at h2
    rw [hok.top]
    exact h2
  obtain ⟨hfv, hiv⟩ := (viewE_fields har hv : FieldsOK2 x.img.us _ (.e (.proj sn i y)))
  have hdp := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hdp
  have hsnd : (x.st.decodeN sn).isSome := ((opt2_isSome_iff _ _ _).1 hdp).1
  have hyd : (x.st.decodeE y).isSome := ((opt2_isSome_iff _ _ _).1 hdp).2
  obtain ⟨hys, hy3⟩ := echildP hwf hv
  have hy3' : (y : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hy3
  have hsnlt : (sn : Nat) < t.regs.rdi.toBitVec.toNat := kid_lt' hwf hv (by simp [Node.kids])
  simp only [Handle] at hy3' hsnlt
  have hfit : i < 2 ^ 64 := by
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have hf := hwf.fits _ ent he
    rw [hn] at hf
    simpa only [Node.fits, decide_eq_true_eq] using hf
  have hyN : (BitVec.ofNat 64 y).toNat = y := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hsnN : (BitVec.ofNat 64 sn).toNat = sn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hiN : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
  have hsn32 : @LT.lt Nat instLTNat sn (2 ^ 32) := by lia
  have hy32 : @LT.lt Nat instLTNat y (2 ^ 32) := by lia
  obtain ⟨hu2, hu3⟩ := g1_u64At_pack hfv hsn32 hy32
  have hu2' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 sn := by
    rw [hbxN]; exact hu2
  have hu3' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0 = BitVec.ofNat 32 y := by
    rw [hbxN]; exact hu3
  have hiv' : u64At x.img.us (s.regs.rbx.toBitVec.toNat + 6) = BitVec.ofNat 64 i := by
    rw [hbxN]; exact hiv
  have hbx4 : s.regs.rbx.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [hbxN]; exact hs2'
  have hbxtop : s.regs.rbx.toBitVec.toNat + 8 ≤ x.img.top := by rw [hbxN]; exact htop
  have hAW : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hAR : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  simp only [MissMem, StoreCells2, KWalkCells]
  rw [← h14, ← h15]
  xrunH hk
  rw [g1_unit64 hu3' hy32]
  refine wpS_callGo (x := x) (F := ?F) (by xtgt) ih ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
  case hmem =>
    simp only [goCn, goC, StoreCells2, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => xn hdf
  case hargs =>
    simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [h13]; exact hctx, hok, hvok, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl, hmem, hpl, hslack⟩, ?_⟩
    · rw [hyN]; lia
    · rw [hyN]; exact hyd
    · rw [hyN]; lia
  case hacc =>
    simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8']
    exact ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA.below (by lia)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp8']
    exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hway =>
    intro m' ra' st' h
    exact Runs.done (Or.inl (Or.inr (abs_left_up (st1 := x.st) (img1 := x.img) (vi1 := x.vi) (ws1 := x.nst) (by lia) (by rw [callEntry_rsp]; exact hsp8')
      (by simp only [callEntry, Reg64s.set64]; exact h14) (by simp only [callEntry, Reg64s.set64]; exact h15) (by simp only [callEntry, Reg64s.set64]; exact hyN)
      (fun stp hl => hl.proj1 hv) (Grow2.refl _) rfl rfl (by xent) h)))
  case hret =>
    intro s' hres
    refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
    obtain ⟨hrun1, hok1, hvok1, hva1, hgr1, hmem1, hold1, hmark1⟩ := hφ
    simp only [StoreCells2, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    have hres' : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      have h := hres; simp only [goCn, goC] at h; xnorm_at h; exact h
    have hrun1' : taw x.names x.lvls x.holes y x.st = some (s'.regs.rax.toBitVec.toNat, st1) := by
      rw [← hyN]; exact hrun1
    have hgt := taw_grows x.names x.lvls x.holes y x.st _ st1 hwf hhl hyd hrun1'
    have hu21 : img1.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 sn := by
      rw [← hu2']; exact hgr1.old _ (by lia)
    have hiv1 : u64At img1.us (s.regs.rbx.toBitVec.toNat + 6) = BitVec.ofNat 64 i := by
      rw [← hiv']; exact g1_u64At_old hgr1 (by lia)
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hbx41 : s.regs.rbx.toBitVec.toNat + 8 ≤ img1.us.length := by rw [hlen1]; exact hbx4
    have hsnd1 : (st1.decodeN sn).isSome := by
      obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hsnd
      rw [Link.decodeN_ext hgt.2.1 hnm]; rfl
    have hAW1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by
      rw [hlen1]; exact hsa.2.1
    have hAR1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := hAW1
    rw [area_dm x.lo (t.regs.rsp.toBitVec - 48#64) dm (by rw [h48]; lia)]
    xrunH hk
    rw [g1_unit64 hu21 hsn32, hiv1]
    xcallHe hproj with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8']
      first | xent | xentU
    case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xnormt; try rfl
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨StoreAcc2.of_geom hsa hlen1 hgr1.tabs hgr1.keep, hva1, trivial⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp8']
      exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hok1, hvok1, hdecl _ _ _ hvok1, ?_, ?_⟩
      · rw [hsnN]; exact hsnd1
      · xnormt
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia),
          Nat.mod_eq_of_lt (by lia)]
        exact hgt.2.2
    case hend =>
      intro ra' a' s'' hends hm'
      have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' := by
        refine ⟨Or.inr (Or.inr hends.1), ?_, ?_, hends.2.2.2.2.1, ?_⟩
        · rw [hends.2.2.1]; xn h14
        · rw [hends.2.2.2.1]; xn h15
        · exact ConLecheX86.Prove.Exit.kept_trans
            ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
            hends.2.2.2.2.2
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 _
      refine wpS_open3 (fun st2 img2 vi2 hψ => ?_)
      obtain ⟨hmk, hok2, hvok2, hva2, hgr2, -⟩ := hψ
      simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8']
      xrunH hk
      have hmk' : st1.mkProj2 sn i s'.regs.rax.toBitVec.toNat = some (s2.regs.rax.toBitVec.toNat, st2) := by
        have h := hmk
        xnorm_at h
        rw [hsnN, hiN, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia),
          Nat.mod_eq_of_lt (by lia)] at h
        exact h
      obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hsnd1
      obtain ⟨ee, hee⟩ := Option.isSome_iff_exists.1 hgt.2.2
      obtain ⟨hwf2, hX2, hdec2⟩ := ConLecheX86.Link.mkProj2_spec hgt.1 hnm hee hmk'
      have hrun2 : taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st =
          some (s2.regs.rax.toBitVec.toNat, st2) :=
        taw_proj hv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hy3') hrun1' hmk'
      have hres2 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 :=
        handle_lt32 hwf2 (by rw [hdec2]; rfl)
      xcutm (Cut.out st2 img2 vi2 ws1)
      · rw [cuts_pre_out]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hlim, ?_, ?_, hok2, hvok2, ?_,
          grow_trans hgr1 hgr2, ?_⟩
        · xnormt; rw [hsp]
        · xn h13
        · xn h14
        · xn h15
        · xnormt; try rfl
        · refine ⟨?_, ?_, ?_, ?_⟩
          · xn hkept.1
          · xn hkept.2.1
          · xn hkept.2.2.1
          · xn hkept.2.2.2
        · xn hrun2
        · xnormt; lia
        · rw [← h14]; exact hva2
        · exact AfterW.ext ⟨hmem1, hold1, hmark1⟩ hgt.1 (HolesLive.ext hhl hgt.2.1) hX2 hwf2
      · rw [cuts_mem_out]
        simp only [MissMem, StoreCells2, KWalkCells]
        rw [← h14, ← h15, area_dm x.lo (t.regs.rsp.toBitVec - 48#64) dm (by rw [h48]; lia)]
        xsep hm
      · show 0 < 1
        decide
/-- Two 32-bit halves in one register (`shlq $32, %rax; orq %rax, %r12`), as `pack`. -/
private theorem or_pack {A B : BitVec 64} (ha : A.toNat < 2 ^ 32) (hb : B.toNat < 2 ^ 32) :
    B <<< 32 ||| A = pack A.toNat B.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hv' : B.toNat * 2 ^ 32 < 2 ^ 64 := by
    have : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    have := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos 32)
    lia
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, pack, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hv', Nat.mod_eq_of_lt (by lia : A.toNat + B.toNat * 2 ^ 32 < 2 ^ 64),
    Nat.mul_comm B.toNat (2 ^ 32), ← Nat.two_pow_add_eq_or_of_lt ha]
  lia

/-- The high half of a packed register (`movq %r12, %rsi; shrq $32, %rsi`). -/
private theorem pack_shr32 {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) :
    (pack p q) >>> 32 = BitVec.ofNat 64 q := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, pack_toNat hp hq, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by lia : q < 2 ^ 64)]
  lia

/-- The two halves as the text leaves them in `r12` (`movl %eax, %r12d`, `shlq $32`, `orq`). -/
private theorem r12_pack {u v : BitVec 64} (hu : u.toNat < 2 ^ 32) (hv : v.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 u) ||| v <<< 32 = pack u.toNat v.toNat := by
  have e : BitVec.setWidth 64 (BitVec.setWidth 32 u) = u := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    lia
  rw [e]
  first
    | (rw [BitVec.or_comm]; exact or_pack hu hv)
    | (apply BitVec.eq_of_toNat_eq
       rw [BitVec.toNat_or, Nat.lor_comm, ← BitVec.toNat_or]
       exact congrArg BitVec.toNat (or_pack hu hv))

/-- **The let arm** (`ib_target_abs_go__let`): the three children are walked in order (the first two results
packed into `r12`), then `st_mk_let` builds the node. -/
theorem r_let {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (ih : MeetsW (goCn V dm n) AbsFull 0 (Kraken.Labels.label! "ib_target_abs_go"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm (n + 1) x R ra t).Region (AbsOut V dm x R ra t) .armLet := by
  xenter hk
  obtain ⟨⟨hsp, hbx, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, hn1⟩, ty, vv, bb, hv⟩ := hpre
  obtain ⟨hctx, hok, hvok, hn32, hve, hmsn, hpk32, hlv32, hhv60, hhl, hmem, hpl, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA⟩ := id hacc
  have hwf := hok.wf
  have hwf2 := hok.wf2
  have har := hok.arena
  rw [← h14, ← h15] at hsa
  rw [← h14] at hva hW
  have hAW : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hAR : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hlo : x.lo.toNat + 48 + dm ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : (t.regs.rsp.toBitVec - 48#64).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsp8' : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  obtain ⟨hs1, hs2⟩ := viewE_span hwf2 har hv
  have hs2' : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by
    rw [g1_units_let] at hs2; exact hs2
  have htop : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.top := by
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have h2 := (hwf2.span _ ent he).2
    rw [hn, g1_units_let] at h2
    rw [hok.top]
    exact h2
  obtain ⟨hfv, hbv⟩ := (viewE_fields har hv : FieldsOK2 x.img.us _ (.e (.letE ty vv bb)))
  have hd3 := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd3
  obtain ⟨htd, hvd, hbd⟩ := (opt3_isSome_iff _ _ _ _).1 hd3
  obtain ⟨hts, hvs, hbs, ht3, hv3, hb3⟩ := echild3 hwf hv
  have ht3' : (ty : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := ht3
  have hv3' : (vv : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hv3
  have hb3' : (bb : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hb3
  simp only [Handle] at ht3' hv3' hb3'
  have htN : (BitVec.ofNat 64 ty).toNat = ty := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hvN : (BitVec.ofNat 64 vv).toNat = vv := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hbN : (BitVec.ofNat 64 bb).toNat = bb := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have ht32 : @LT.lt Nat instLTNat ty (2 ^ 32) := by lia
  have hv32 : @LT.lt Nat instLTNat vv (2 ^ 32) := by lia
  have hb32 : @LT.lt Nat instLTNat bb (2 ^ 32) := by lia
  obtain ⟨hu2, hu3⟩ := g1_u64At_pack hfv ht32 hv32
  obtain ⟨hu6, -⟩ := g1_u64At_pack hbv hb32 (by decide)
  have hu2' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 ty := by
    rw [hbxN]; exact hu2
  have hu3' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0 = BitVec.ofNat 32 vv := by
    rw [hbxN]; exact hu3
  have hu6' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0 = BitVec.ofNat 32 bb := by
    rw [hbxN]; exact hu6
  have hbx4 : s.regs.rbx.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [hbxN]; exact hs2'
  have hbxtop : s.regs.rbx.toBitVec.toNat + 8 ≤ x.img.top := by rw [hbxN]; exact htop
  simp only [MissMem, StoreCells2, KWalkCells]
  rw [← h14, ← h15]
  xrunH hk
  rw [g1_unit64 hu2' ht32]
  refine wpS_callGo (x := x) (F := ?F) (by xtgt) ih ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
  case hmem =>
    simp only [goCn, goC, StoreCells2, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => xn hdf
  case hargs =>
    simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [h13]; exact hctx, hok, hvok, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl, hmem, hpl, hslack⟩, ?_⟩
    · rw [htN]; lia
    · rw [htN]; exact htd
    · rw [htN]; lia
  case hacc =>
    simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8']
    exact ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA.below (by lia)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp8']
    exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hway =>
    intro m' ra' st' h
    exact Runs.done (Or.inl (Or.inr (abs_left_up (st1 := x.st) (img1 := x.img) (vi1 := x.vi) (ws1 := x.nst) (by lia) (by rw [callEntry_rsp]; exact hsp8')
      (by simp only [callEntry, Reg64s.set64]; exact h14) (by simp only [callEntry, Reg64s.set64]; exact h15) (by simp only [callEntry, Reg64s.set64]; exact htN)
      (fun stp hl => hl.let1 hv) (Grow2.refl _) rfl rfl (by xent) h)))
  case hret =>
    intro s' hres
    refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
    obtain ⟨hrun1, hok1, hvok1, hva1, hgr1, hmem1, hold1, hmark1⟩ := hφ
    simp only [StoreCells2, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    have hres1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      have h := hres; simp only [goCn, goC] at h; xnorm_at h; exact h
    have hrun1' : taw x.names x.lvls x.holes ty x.st = some (s'.regs.rax.toBitVec.toNat, st1) := by
      rw [← htN]; exact hrun1
    have hgt1 := taw_grows x.names x.lvls x.holes ty x.st _ st1 hwf hhl htd hrun1'
    have hu31 : img1.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0 = BitVec.ofNat 32 vv := by
      rw [← hu3']; exact hgr1.old _ (by lia)
    have hu61 : img1.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0 = BitVec.ofNat 32 bb := by
      rw [← hu6']; exact hgr1.old _ (by lia)
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hbx41 : s.regs.rbx.toBitVec.toNat + 8 ≤ img1.us.length := by rw [hlen1]; exact hbx4
    have hAW1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hsa.2.1
    have hAR1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := hAW1
    have hvd1 : (st1.decodeE vv).isSome := isSome_ext hgt1.2.1 hvd
    have hbd1 : (st1.decodeE bb).isSome := isSome_ext hgt1.2.1 hbd
    have hhl1 : HolesLive x.holes st1 := HolesLive.ext hhl hgt1.2.1
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs hgr1.keep
    xrunH hk
    rw [g1_unit64 hu31 hv32]
    refine wpS_callGo (x := ({ x with st := st1, img := img1, vi := vi1, nst := ws1 } : GoArgs V)) (F := ?F2) (by xtgt) ih ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
    case hmem =>
      simp only [goCn, goC, StoreCells2, KWalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨by rw [h13]; exact hctx, hok1, hvok1, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl1, hmem1, hpl, hslack⟩, ?_⟩
      · rw [hvN]; lia
      · rw [hvN]; exact hvd1
      · rw [hvN]; lia
    case hacc =>
      simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8']
      exact ⟨hsa1, hva1, hW, hrctx, hrms, hrhl, hSA.below (by lia)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp8']
      exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hway =>
      intro m' ra' st' h
      exact Runs.done (Or.inl (Or.inr (abs_left_up (st1 := st1) (img1 := img1) (vi1 := vi1) (ws1 := ws1) (by lia) (by rw [callEntry_rsp]; exact hsp8')
        (by simp only [callEntry, Reg64s.set64]; exact h14) (by simp only [callEntry, Reg64s.set64]; exact h15) (by simp only [callEntry, Reg64s.set64]; exact hvN)
        (fun stp hl => hl.let2 hwf hhl hv hrun1') hgr1 hold1 hmark1 (by xent) h)))
    case hret =>
      intro s2 hres2
      refine wpS_open4 (fun st2 img2 vi2 ws2 hφ2 => ?_)
      obtain ⟨hrun2, hok2, hvok2, hva2, hgr2, hmem2, hold2, hmark2⟩ := hφ2
      simp only [StoreCells2, KWalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      have hres2' : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := by
        have h := hres2; simp only [goCn, goC] at h; xnorm_at h; exact h
      have hrun2' : taw x.names x.lvls x.holes vv st1 = some (s2.regs.rax.toBitVec.toNat, st2) := by
        rw [← hvN]; exact hrun2
      have hgt2 := taw_grows x.names x.lvls x.holes vv st1 _ st2 hgt1.1 hhl1 hvd1 hrun2'
      have htop1 : x.img.top ≤ img1.top := hgr1.top
      have hgr2' : Grow2 img1 img2 := hgr2
      have hu62 : img2.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0 = BitVec.ofNat 32 bb := by
        rw [← hu61]; exact hgr2'.old (s.regs.rbx.toBitVec.toNat + 6) (by lia)
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hbx42 : s.regs.rbx.toBitVec.toNat + 8 ≤ img2.us.length := by rw [hlen2]; exact hbx41
      have hAW2 : RdOK s.regs.r15.toBitVec (4 * img2.us.length) := by rw [hlen2]; exact hAW1
      have hAR2 : RdOK s.regs.r15.toBitVec (4 * img2.us.length) := hAW2
      have hbd2 : (st2.decodeE bb).isSome := isSome_ext hgt2.2.1 hbd1
      have hhl2 : HolesLive x.holes st2 := HolesLive.ext hhl1 hgt2.2.1
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs hgr2.keep
      xrunH hk
      rw [g1_unit64 hu62 hb32]
      refine wpS_callGo (x := ({ x with st := st2, img := img2, vi := vi2, nst := ws2 } : GoArgs V)) (F := ?F3) (by xtgt) ih ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case hmem =>
        simp only [goCn, goC, StoreCells2, KWalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64]
        rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => xnormt; try rfl
      case hargs =>
        simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨by rw [h13]; exact hctx, hok2, hvok2, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl2, hmem2, hpl, hslack⟩, ?_⟩
        · rw [hbN]; lia
        · rw [hbN]; exact hbd2
        · rw [hbN]; lia
      case hacc =>
        simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp8']
        exact ⟨hsa2, hva2, hW, hrctx, hrms, hrhl, hSA.below (by lia)⟩
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp8']
        exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
      case hend =>
        intro ra' a' s'' hends hm'
        have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
          ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hway =>
        intro m' ra' st' h
        exact Runs.done (Or.inl (Or.inr (abs_left_up (st1 := st2) (img1 := img2) (vi1 := vi2) (ws1 := ws2) (by lia) (by rw [callEntry_rsp]; exact hsp8')
          (by simp only [callEntry, Reg64s.set64]; exact h14) (by simp only [callEntry, Reg64s.set64]; exact h15) (by simp only [callEntry, Reg64s.set64]; exact hbN)
          (fun stp hl => hl.let3 hwf hhl hv hrun1' hgt1.1 hrun2') (grow_trans hgr1 hgr2) (hold2.trans hold1) (hmark2.trans hmark1) (by xent) h)))
      case hret =>
        intro s3 hres3
        refine wpS_open4 (fun st3 img3 vi3 ws3 hφ3 => ?_)
        obtain ⟨hrun3, hok3, hvok3, hva3, hgr3, hmem3, hold3, hmark3⟩ := hφ3
        simp only [StoreCells2, KWalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64]
        rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
        have hres3' : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := by
          have h := hres3; simp only [goCn, goC] at h; xnorm_at h; exact h
        have hrun3' : taw x.names x.lvls x.holes bb st2 = some (s3.regs.rax.toBitVec.toNat, st3) := by
          rw [← hbN]; exact hrun3
        have hgt3 := taw_grows x.names x.lvls x.holes bb st2 _ st3 hgt2.1 hhl2 hbd2 hrun3'
        have hlen3 : img3.us.length = img2.us.length := hgr3.len
        have hsa3 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img3 :=
          StoreAcc2.of_geom hsa2 hlen3 hgr3.tabs hgr3.keep
        have htd3 : (st3.decodeE s'.regs.rax.toBitVec.toNat).isSome :=
          isSome_ext hgt3.2.1 (isSome_ext hgt2.2.1 hgt1.2.2)
        have hvd3 : (st3.decodeE s2.regs.rax.toBitVec.toNat).isSome := isSome_ext hgt3.2.1 hgt2.2.2
        have hgr3' : Grow2 img2 img3 := hgr3
        have hu64 : (BitVec.ofNat 64 s'.regs.rax.toBitVec.toNat).toNat = s'.regs.rax.toBitVec.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
        have hv64 : (BitVec.ofNat 64 s2.regs.rax.toBitVec.toNat).toNat = s2.regs.rax.toBitVec.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
        have hw64 : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat =
            s3.regs.rax.toBitVec.toNat := by
          simp only [BitVec.toNat_setWidth]; lia
        rw [area_dm x.lo (t.regs.rsp.toBitVec - 48#64) dm (by rw [h48]; lia)]
        xrunH hk
        rw [r12_pack hres1 hres2', pack_lo32' (by lia) (by lia),
          pack_shr32 (by lia) (by lia)]
        xcallHe hlet with (⟨st3, img3, vi3⟩ : MkArgs2 V) (frame := F4)
        case hd => lia
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          rw [hsp8']
          first | xent | xentU
        case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => xnormt; try rfl
        case hacc =>
          simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hsa3, hva3, trivial⟩
        case hstk =>
          simp only [Reg64s.get64]
          rw [hsp8']
          exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
        case hargs =>
          simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hok3, hvok3, ?_, ?_, ?_⟩
          · xnormt; rw [hu64]; exact htd3
          · xnormt; rw [hv64]; exact hvd3
          · xnormt; rw [hw64]; exact hgt3.2.2
        case hend =>
          intro ra' a' s'' hends hm'
          have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' := by
            refine ⟨Or.inr (Or.inr hends.1), ?_, ?_, hends.2.2.2.2.1, ?_⟩
            · rw [hends.2.2.1]; xn h14
            · rw [hends.2.2.2.1]; xn h15
            · exact ConLecheX86.Prove.Exit.kept_trans
                ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
                hends.2.2.2.2.2
          refine Runs.done (Or.inl (go_end hg ?_))
          repeat (replace hm' := any_absorb hm')
          exact hm'
        case hret =>
          intro s4 _
          refine wpS_open3 (fun st4 img4 vi4 hψ => ?_)
          obtain ⟨hmk, hok4, hvok4, hva4, hgr4, -⟩ := hψ
          simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [hsp8']
          xrunH hk
          have hmk' : st3.mkLetE2 s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat
              s3.regs.rax.toBitVec.toNat = some (s4.regs.rax.toBitVec.toNat, st4) := by
            have h := hmk
            xnorm_at h
            rw [hu64, hv64, hw64] at h
            exact h
          obtain ⟨et, het⟩ := Option.isSome_iff_exists.1 htd3
          obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.1 hvd3
          obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.1 hgt3.2.2
          obtain ⟨hwf4, hX4, hdec4⟩ := ConLecheX86.Link.mkLetE2_spec hgt3.1 het hev heb hmk'
          have hrun4 : taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st =
              some (s4.regs.rax.toBitVec.toNat, st4) :=
            taw_let hv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ht3')
              (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hv3')
              (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hb3')
              hrun1' hrun2' hrun3' hmk'
          have hres4 : s4.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hwf4 (by rw [hdec4]; rfl)
          xcutm (Cut.out st4 img4 vi4 ws3)
          · rw [cuts_pre_out]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hlim, ?_, ?_, hok4, hvok4, ?_,
              grow_trans (grow_trans (grow_trans hgr1 hgr2') hgr3') hgr4, ?_⟩
            · xnormt; rw [hsp]
            · xn h13
            · xn h14
            · xn h15
            · xnormt; try rfl
            · refine ⟨?_, ?_, ?_, ?_⟩
              · xn hkept.1
              · xn hkept.2.1
              · xn hkept.2.2.1
              · xn hkept.2.2.2
            · xn hrun4
            · xnormt; lia
            · rw [← h14]; exact hva4
            · exact AfterW.ext ⟨hmem3, hold3.trans (hold2.trans hold1), hmark3.trans (hmark2.trans hmark1)⟩
                hgt3.1 (HolesLive.ext hhl2 hgt3.2.1) hX4 hwf4
          · rw [cuts_mem_out]
            simp only [MissMem, StoreCells2, KWalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells]
            rw [← h14, ← h15, area_dm x.lo (t.regs.rsp.toBitVec - 48#64) dm (by rw [h48]; lia)]
            xsep hm
          · show 0 < 1
            decide

end Go152

end ConLecheX86.F2.Prove.F11.TargetAbs
