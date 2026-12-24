import ConLecheX86.F2.Prove.Kept.RuleBodyAtBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell CRecAt CRecOK ListAt u32At RuleAt KindAt)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC FindArgs)
open ConLecheX86.Prove.F5c (StackCells StackFit WalkCells)

namespace ConLecheX86.F2.Prove.Kept.RBA.Proof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.RBA

open ConLecheX86.Prove.Kept (DImg DOK DCells ruleRead ruleHash keyW RArgs ruleGetC)
open ConLecheX86.F2.Prove.Kept (PArgs rulePutC)
open ConLecheX86.F2.Prove.Kept.RBA.Facts
open_if_ns ConLecheX86.F2.Prove.Kept.RBA

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RBACode.code k) (cal : RbaCallees V)
    (x : RbaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((rbaC V).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨hP, hdi, hsi, hdx, hfit⟩, ⟨hacc, hvacc, hEacc, hwacc, hracc, harea, hspw⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hrep, ⟨vc, hc⟩, ⟨vcj, hcj⟩, hus, hf64, hdec, hwl, hwb, hsl, hdok, hspl⟩ := id hP
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  have hc32 := node_lt hok hc
  have hcj32 := node_lt hok hcj
  obtain ⟨usl, husn⟩ := ls_node hus
  have hus32 := node_lt hok husn
  have hfit32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by have := hfit.2; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 64) hfit.2
  rw [pre_eq, rbaMem_eq, ConLecheX86.Prove.F5c.ILPTop.stack4 hfit32]
  xrun hk
  xcallRe cal.get with (⟨x.rt, x.c, x.cj, x.us⟩ : RArgs)
  case room => exact 8
  case hroom => lia
  case hD => decide
  case hmem =>
    rw [get_pre]
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact ⟨hdi, hsi, hdx, hc32, hcj32, hus32, hdok, hspl⟩
  case hacc =>
    exact ⟨RdOK.of_wr hwS, RdOK.of_wr hracc, hspw⟩
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    have hrr : s'.regs.rax.toBitVec.toNat = ruleRead x.rt x.c x.cj x.us := hres
    have hrr32 := ruleRead_lt x.rt x.c x.cj x.us
    rw [get_post]
    xrun hk
    ·
      have hz : ruleRead x.rt x.c x.cj x.us = 0 := by
        rw [← hrr]; exact sw32_zero (by lia) (by assumption)
      xcallRe cal.find with (⟨x.st, x.env, x.img, x.e, x.c, 0, x.f⟩ : FindArgs)
      case room => exact 8
      case hroom => lia
      case hD => decide
      case hmem =>
        rw [find_pre]
        simp only [callEntry, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        simp only [callEntry, Reg64s.get64, Reg64s.set64]
        exact ⟨⟨hok, hrep, ⟨vc, hc⟩, zext_toNat hdi hc32⟩, hf64⟩
      case hacc => exact ⟨hacc, hEacc⟩
      case hstk =>
        simp only [Reg64s.get64]
        refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hend =>
        intro ra' a' s'' hends hm'
        obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
        refine Runs.done (Or.inl (rba_exh hg h14' h15' hdf' hk' ?_))
        (have h1 := ConLecheX86.Prove.F5c.ILPGo.any_frame hm'; repeat (first | with_reducible exact h1 | replace h1 := ConLecheX86.Prove.F5c.ILPGo.any_absorb h1))
      case hret =>
        intro s'' hres2
        simp only [envFindC]
        refine ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun f' =>
          ConLecheX86.Prove.F5c.ILPTop.wpS_pure1 fun hf' => ?_
        obtain ⟨hfind, -⟩ := hres2
        dsimp only [afterCall, MachineData.noMem] at hfind
        xrun hk
        ·
          xend
          exact rba_exh GiveUp.exhausted rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (by (have h1 := ConLecheX86.Prove.F5c.ILPGo.any_frame hm; repeat (first | with_reducible exact h1 | replace h1 := ConLecheX86.Prove.F5c.ILPGo.any_absorb h1)))
        · cases hfv : x.env.findV x.st x.c with
          | none =>
            rw [hfv] at hfind
            exfalso
            have h0 := hfind.1
            have h1 : (s''.regs.rax.toBitVec == 0#64) = false := by assumption
            rw [h0] at h1; simp at h1
          | some c =>
            rw [hfv] at hfind
            obtain ⟨ovl, o, hax, hdx', hcrec⟩ := crec_split hfind
            obtain ⟨hcl, hcb0, hcbL⟩ := cgeom hrep ovl
            have hco := hcrec.1
            have hax' : s''.regs.rax.toBitVec.toNat = (cB x.e ovl).toNat + 8 * o := by
              rw [hax]; exact crec_addr hcbL (by lia)
            have hLacc := cacc hEacc ovl
            rw [env_eq _ x.e ovl]
            xrun hk
            all_goals first
              | (xend; exact rba_exh GiveUp.exhausted rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (by (have h1 := ConLecheX86.Prove.F5c.ILPGo.any_frame hm; repeat (first | with_reducible exact h1 | replace h1 := ConLecheX86.Prove.F5c.ILPGo.any_absorb h1))))
              | skip
            rename_i hk6 _ hcx0
            have i0 : (s''.regs.rax.toBitVec - cB x.e ovl).toNat / 8 = o := by
              rw [off_eq0 hax' (by lia)]; lia
            have i32 : (s''.regs.rax.toBitVec + 32#64 - cB x.e ovl).toNat / 8 = o + 4 := by
              rw [off_eq (c := 32) hax' (by lia)]; lia
            have i36 : (s''.regs.rax.toBitVec + 36#64 - cB x.e ovl).toNat / 8 = o + 4 := by
              rw [off_eq (c := 36) hax' (by lia)]; lia
            have i36m : (s''.regs.rax.toBitVec + 36#64 - cB x.e ovl).toNat % 8 = 4 := by
              rw [off_eq (c := 36) hax' (by lia)]; lia
            rw [i0] at hk6
            rw [i32] at hcx0
            rw [i32, i36, i36m]
            have hk6' : fld ((cW x.e ovl).getD o 0) 0 8 = 6 := sw8_k (by decide) hk6
            obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := crec_kind6 hcrec hk6'
            obtain ⟨-, -, -, -, hK⟩ := id hcrec
            obtain ⟨-, -, -, -, hlen, hrules⟩ := hK
            have hlen' : fld ((cW x.e ovl).getD (o + 4) 0#64) 0 32 = rules.length := hlen
            have hpos : 0 < rules.length := by
              have := ConLecheX86.Prove.Env.TblWord.sw32_ne hcx0; lia
            have hr0 : fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * 0 + 2 ≤ cL x.e ovl := (hrules 0 hpos).1
            xcut (.scan f' ovl o 0)
            · refine ⟨⟨rfl, zext_toNat hdi hc32, zext_toNat hsi hcj32, zext_toNat hdx hus32, rfl, rfl, rfl, rfl,
                ⟨rfl, rfl, rfl, rfl⟩, hF, hf', hz, hax', hdx'⟩, cv, mI, rP, isK, rules, ⟨hfv, hcrec⟩, hpos, ?_, ?_, ?_⟩
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((cW x.e ovl).getD (o + 4) 0#64))).toNat = _
                rw [ConLecheX86.Prove.Env.TblWord.sw_low, hlen']; rfl
              · exact rules_addr hdx' hcbL (by lia)
              · intro r hr; simp at hr
            · rw [ConLecheX86.Prove.F5c.ILPTop.pushed3_eq, mcells_eq]
              xsep hm
    ·
      have hnz : ruleRead x.rt x.c x.cj x.us ≠ 0 := by
        rw [← hrr]; exact sw32_nz (by lia) (by assumption)
      xend
      refine rba_ret2 x.st x.img x.vi x.ws x.gen x.f x.rt x.xw s.regs.r12.toBitVec s.regs.rbp.toBitVec
        s.regs.rbx.toBitVec hfit32 rfl ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_
      · rfl
      · refine ⟨Nat.le_refl _, hwl, hsl, ?_⟩
        rw [if_pos hnz]
        exact ⟨hrr, rfl, rfl, rfl, rfl, rfl⟩
      · xsep hm

end ConLecheX86.F2.Prove.Kept.RBA.Proof
