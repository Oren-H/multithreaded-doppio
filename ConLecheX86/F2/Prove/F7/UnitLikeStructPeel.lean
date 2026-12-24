import ConLecheX86.Hand.Lx.UlsCode
import ConLecheX86.F2.Prove.F7.UnitLikeStructA
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt ListAt BitIs kindOf ckOf
  TableAt tableAt u32At)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC envFindTableC)

namespace ConLecheX86.F2.Prove.F7.UnitLikeStruct
open_if_ns ConLecheX86.Prove

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
theorem r_peel {k : Nat} (hk : XInfixAt UnitLikeStruct.codeX k) (n f nd : Nat) (hnd : nd ≤ 65536)
    (hirr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (c cur : Nat) (σ1 : RState) (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat) (ty : Handle) (args : List Handle)
    (sl : BitVec 64) :
    (cuts W K n f x R ra t).Region ((unitLikeStructC W K n f).Outcome 0 x R ra t)
      (.peel c cur σ1 x1 φ1 ty args sl) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlim, harea, hlo, hφn, hφt⟩, hbx, hbp, h12, hax, hcx,
    hpk, hpeel, hnum, hargs, hlargs, hcur, hlw, hk32, hrep, hgeo, hext, hφ1, hext_pk, hacc⟩ := hpre
  have hb := t_of_s hsp
  have ht48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat (by omega)
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hc32 : cur < 2 ^ 32 := hcur.lt32 hrep.1.wf
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hcur
  obtain ⟨htag1, hfl1, hw1, hw2, hw32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv
  have haxr : s.regs.rax.toBitVec.toNat + 2 < x1.img.us.length := by rw [hax]; omega
  have hB1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
    rw [← hB]; exact hacc.1.2.1
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo; omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [← hS]; exact hacc.1.1
  rw [← hsp]
  simp only [FrameSP, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  simp only [hS, hB]
  xrun hk
  ·
    rename_i hc0 h7
    simp only [hax] at h7
    have hte := ConLecheX86.F2.Prove.F7.FormerSortLoop.tag_of hrep.1.arena hv (by decide) h7
    obtain ⟨dom, body, rfl⟩ : ∃ a b, v = .forallE a b := by
      cases v <;> simp [tagOf] at hte <;> exact ⟨_, _, rfl⟩
    have hpk' : x1.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 body := hfl1.2
    obtain ⟨hdw, hbw, -, hlb⟩ := FormerSortLoop.forall_kids2 hrep.1.wf hv
    have hd32 : dom < 2 ^ 32 := Nat.lt_trans hdw hw32
    have hb32 : body < 2 ^ 32 := Nat.lt_trans hbw hw32
    have hbd : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = body := by
      rw [hax]; exact unit_val hpk' hb32
    obtain ⟨c', rfl⟩ := pos_of_ne hcx hc0
    xcut (.peel c' body σ1 x1 φ1 ty args sl)
    · refine ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlim, harea, hlo, hφn, hφt⟩, hbx, hbp, h12,
        (by first | exact hbd | exact FormerSortLoop.zext32 hbd hb32), ?_, hpk, hpeel.trans (peel_step hv), hnum, hargs, hlargs, hlb, hlw,
        hk32, hrep, hgeo, hext, hφ1, hext_pk, hacc⟩
      have := s.regs.rcx.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · rw [← hsp]
      simp only [FrameSP, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      simp only [hS, hB]
      xsep hm
    · show 2 ^ 66 + c' < 2 ^ 66 + (c' + 1)
      omega
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept
      (FormerSortLoop.end_any hm (by xent))
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept
      (FormerSortLoop.end_any hm (by xent))
  ·
    rename_i hc0 _ hg1 hg2
    have hc : c = 0 := by rw [← hcx, hc0]; rfl
    subst hc
    have hbody : Red.peelPisS σ1.store args.length ty = some cur := hpeel.trans rfl
    rw [need_eq h12 hk32] at hg2 ⊢
    have hN16 := bufOf_mod args.length
    have hN4 := bufOf_ge args.length
    have hN35 := bufOf_lt args.length hk32
    have hNv : (BitVec.ofNat 64 (bufOf args.length)).toNat = bufOf args.length := by
      rw [BitVec.toNat_ofNat]; omega
    have hg1' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg1; exact hg1
    have hg2' : bufOf args.length ≤ s.regs.rsp.toBitVec.toNat - x.lim.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg2
      rw [hNv, BitVec.toNat_sub] at hg2
      have := x.lim.isLt
      omega
    have hrsN : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length)).toNat =
        s.regs.rsp.toBitVec.toNat - bufOf args.length := by
      rw [BitVec.toNat_sub, hNv]; omega
    have hloN : x.lo.toNat + bufOf args.length ≤ s.regs.rsp.toBitVec.toNat := by
      unfold cStackSlack at hlo; omega
    rw [area_buf (k := args.length) hN4 hloN]
    refine wpS_region32' (k := args.length) (by omega) (by xent) ?_
    intro old hold
    have hi32 : x.a.i < 2 ^ 32 := hlw.lt32 hrep.1.wf
    have hsn16 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
    have hwr : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length)) (4 * args.length) :=
      WrOK.within harea.2.2 (by rw [BitVec.toNat_sub, hrsN]; have := x.lo.isLt; omega)
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length) - 8#64) := by
      have := harea.below (n := 48 + bufOf args.length) (by unfold cStackSlack at hlo; omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + bufOf args.length) =
        s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length) - 8#64 by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_sub, hrsN, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega] at this
    refine wpS_callSpineFill (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?F2) (by xtgt) hsf x x1 σ1 φ1 emp x.a.i
      (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length)) args.length old ?hmem ?h14 ?h15 ?hrdi ?hrsi
      ?hrdx ?he ?hk ?hold ?hbuf ?hwr ?hrep ?hacc ?harea ?hlo8 ?hal ?hdf ?hret
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      simp only [hS, hB]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hrdi => exact FormerSortLoop.zext32 hbx hi32
    case hrsi => rfl
    case hrdx => exact h12
    case he => exact hlw
    case hk => exact hnum
    case hold => exact hold
    case hbuf => omega
    case hwr => exact hwr
    case hrep => exact hrep
    case hacc => exact hacc
    case harea => exact harea'
    case hlo8 =>
      show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length)).toNat
      rw [hrsN]; unfold cStackSlack at hlo; omega
    case hal =>
      show (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length)).toNat % 16 = 0
      rw [hrsN]; omega
    case hdf => exact hdf
    case hret =>
      intro s2 args' happ
      rw [hargs] at happ
      cases happ
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      simp only [hS, hB]
      xrun hk
      have hr4 : s.regs.r12.toBitVec * 4#64 = BitVec.ofNat 64 (4 * args.length) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h12]; omega
      have h32 : ∀ a ∈ args, a < 2 ^ 32 := fun a ha => (hlargs a ha).lt32 hrep.1.wf
      xcallK2 hirr with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x1 σ1 φ1
        (⟨cur, s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length) + BitVec.ofNat 64 (4 * args.length),
          args.map (BitVec.ofNat 32), 0⟩ : RangeA)) (frame := F3)
      case hmem =>
        simp only [KAt, RangeA.xcells, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2,
          List.length_map, BitVec.add_sub_cancel]
        simp only [hS, hB]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs =>
        refine ⟨FormerSortLoop.zext32 hax hc32, ?_, ?_, rfl, ?_, ConLecheX86.Link.decodeE_isSome_of_view hrep.1.wf hv,
          ?_⟩
        · show s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length) + s.regs.r12.toBitVec * 4#64 = _
          rw [hr4]
        · show s.regs.r12.toBitVec.toNat = (List.map (BitVec.ofNat 32) args).length
          rw [List.length_map]; exact h12
        · show 4 * (List.map (BitVec.ofNat 32) args).length ≤
            (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length) + BitVec.ofNat 64 (4 * args.length)).toNat
          rw [List.length_map, BitVec.toNat_add, hrsN, BitVec.toNat_ofNat]; omega
        · intro v' hv'
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv'
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 a ha)]
          obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp (hlargs a ha)
          exact ConLecheX86.Link.decodeE_isSome_of_view hrep.1.wf hw'
      case hrep => exact hrep
      case hn => exact Nat.le_trans hφ1 hφt
      case htop => exact Nat.le_trans hφ1 hφt
      case hlo => exact hlo
      case hneed =>
        show x.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length)).toNat
        rw [hrsN]; unfold cStackSlack at hlo; omega
      case hacc => exact hacc
      case hxacc =>
        show RdOK _ _
        simp only [List.length_map, BitVec.add_sub_cancel]
        exact RdOK.of_wr hwr
      case harea => exact harea'
      case hal =>
        show (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length)).toNat % 16 = 0
        rw [hrsN]; omega
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (FormerSortLoop.end_any hm' (by xent))))
      case hret =>
        intro s3 tele σ2 x2 φ2 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        have hm3' : Red.instRevF2 cur args.toArray 0 σ1 = .ok (tele, σ2) := by
          rw [instRev_eq_range h32]; exact hm3
        have hmod := struct_some (fe := x.fe) (eg := x.e) (k := K x.fe n x.e) (ul := ulM W K n f x) (d := x.a.d)
          (hpk.2 cur tele σ2 hbody hm3')
        have htl : s3.regs.rax.toBitVec.toNat = tele := hres3.1
        have htl32 : tele < 2 ^ 32 := hres3.2.lt32 hrep3.1.wf
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        simp only [hS, hB]
        xstep 3
        rw [need_eq h12 hk32, show BitVec.ofNat 64 (bufOf args.length) +
          (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length)) = s.regs.rsp.toBitVec by
          rw [BitVec.add_comm, BitVec.sub_add_cancel]]
        xrun hk
        xcut (.fields sl.toNat x.a.d tele σ2 x2 φ2)
        · refine ⟨⟨hsp, rfl, hkept, h14, h15, hS14, hB15, hal, hlim, harea, hlo, hφn, hφt⟩,
            FormerSortLoop.zext32 htl htl32, hbp, rfl, (RunsTo.here (structM W K n f x) x.σ).go hmod (hext.trans hext3), hrep3, hgeo.trans hgeo3,
            .of_ext (hext.trans hext3), Nat.le_trans hφ3 hφ1, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext3 hext_pk hext3_pk), hres3.2, hacc.of_geom hgeo3⟩
        · rw [← hsp]
          have hZ : RangeA.xcells ⟨cur, s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length) +
              BitVec.ofNat 64 (4 * args.length), args.map (BitVec.ofNat 32), 0⟩ ⊢
              memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length)) (4 * args.length) := by
            have hw := ConLecheX86.Prove.F1.ListBuf.words32_region (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufOf args.length))
              (args.map (BitVec.ofNat 32)) (by rw [List.length_map]; omega)
            rw [List.length_map] at hw
            simpa only [RangeA.xcells, List.length_map, BitVec.add_sub_cancel] using hw
          have hm1 := SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hZ))) hm
          have hm2 := SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_right (sepConj_mono_right (pointsTo64_memRegion s.regs.rsp.toBitVec sl)))))))))))
            hm1
          rw [area_buf (k := args.length) hN4 hloN]
          simp only [FrameS, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
          simp only [hS, hB]
          xsep hm2
        · show 2 * sl.toNat < 2 ^ 66 + 0
          have := sl.isLt
          omega
  ·
    rename_i hc0 h7 _
    simp only [hax] at h7
    have hne := ConLecheX86.F2.Prove.F7.FormerSortLoop.tag_ne hrep.1.arena hv h7
    obtain ⟨c', rfl⟩ := pos_of_ne hcx hc0
    have hnone : Red.peelPisS σ1.store args.length ty = none :=
      hpeel.trans (peel_none hv (fun a b he => hne (by rw [he]; rfl)))
    xend
    refine ret_out W K (pointsTo64_memRegion s.regs.rsp.toBitVec sl) false σ1 x1 φ1 hb hlim hlo ?_ hdf
      ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨struct_none (hpk.1 hnone), rfl, hrep, hgeo, hext, hφ1, hext_pk⟩ hm ?_
    · rfl
    · simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      simp only [hS, hB]
      xent

end Cuts

end ConLecheX86.F2.Prove.F7.UnitLikeStruct
