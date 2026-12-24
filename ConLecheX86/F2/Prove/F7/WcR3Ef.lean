import ConLecheX86.F2.Prove.F7.WcR3Base
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.F2.Store.GivenRecs

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open ConLecheX86.Prove.F7.WhnfCore.R3Aux
open ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

set_option maxHeartbeats 4000000 in
theorem app_ef {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 < n0) (l : Loc) (s : MachineData)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hφm : φ ≤ mf) (a0 b0 : Handle)
    (hvc : σ.store.viewE? cur = some (.app a0 b0)) (kk hh : Nat) (hnk : Red.numArgsS σ.store cur 0 = some kk)
    (hfn : Red.appFnS σ.store cur = some hh)
    (cn us : Handle)
    (hhv : σ.store.viewE? hh = some (.const cn us)) :
    AppEf W K L f y R ra t σ x φ P cur n0 l s kk hh cn := by
  intro s2 φ' ci hφ' hfind hfa hbx2 hsp2 hbp2 h122 h132 h142 h152 hdf2
  have hcom0 := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hsppk,
    hP120, -, hφn, hφ1, hpk0, hmod, hrep, hgeo, hext, hacc, hpl, hch⟩ := hcom0
  have hok := hrep.1
  have hcur : ConLecheX86.F2.Prove.F7.KeyE σ.store cur := ConLecheX86.F2.Prove.F7.KeyE.of_view hvc (fun _ _ => nofun)
  obtain ⟨hc0, hc3, hlen, hci, hc32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hcur.live
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14, hS14]
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15, hB15]
  have hbx' : s.regs.rbx.toBitVec = BitVec.ofNat 64 cur := bv_of_toNat hbx
  have hlo120 : y.lo.toNat + cStackSlack ≤ (pk t P).toNat + 120 := by omega
  have hsl8 : y.lo.toNat + 8 ≤ (pk t P).toNat := by unfold cStackSlack at hlo120; omega
  have hpkt : (pk t P).toNat = t.regs.rsp.toBitVec.toNat - 120 - 16 * P.length := by
    unfold pk fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea8 : StackArea y.lo (pk t P - 8#64) := by
    have := harea.below (n := 128 + 16 * P.length) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (128 + 16 * P.length) = pk t P - 8#64 by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega] at this
  have hfw : WrOK (fb t) 88 := by
    refine harea.2.2.within ?_
    have := t.regs.rsp.toBitVec.isLt; have := y.lo.isLt
    unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨htag, hfld, hh1, hh2, hh32⟩ := live_facts3 hok hhv
  have hkk := numArgs_le cur 0 kk hnk
  have hBw : RdOK y.B (4 * x.img.us.length) := hacc.1.2.1
  have hcurN : (BitVec.ofNat 64 cur).toNat = cur := by simp only [BitVec.toNat_ofNat]; omega
  have hkkN : (BitVec.ofNat 64 kk).toNat = kk := by simp only [BitVec.toNat_ofNat]; omega
  have hhhN : (BitVec.ofNat 64 hh).toNat = hh := by simp only [BitVec.toNat_ofNat]; omega
  have hfld' : u64At x.img.us (hh + 2) = pack cn us := hfld
  have hu8 : (Node.e (NodeE.const cn us)).units = 8 := by simp [Node.units, Node.small, Node.words]
  obtain ⟨vn, hvn⟩ := const_name' hok.wf hhv
  obtain ⟨Ls, hL⟩ := const_us hok.wf hhv
  obtain ⟨hLw, hus2, hus32⟩ := ls_word hok hL
  obtain ⟨hcn2, hcn32⟩ := node_lt hok hvn
  simp only [Handle] at hus32 hus2 hcn32 hcn2 hLw hfld'
  obtain ⟨hcnu, husu0⟩ := u64At_pack hfld' hcn32 hus32
  have husu : x.img.us.getD (hh + 3) 0 = BitVec.ofNat 32 us := husu0
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  refine wpS_subst
    { s2 with
        regs := { s2.regs with
          rbx := UInt64.ofBitVec (BitVec.ofNat 64 cur), rsp := UInt64.ofBitVec (pk t P), rbp := UInt64.ofBitVec (fb t),
          r12 := s.regs.r12, r13 := s.regs.r13, r14 := UInt64.ofBitVec y.S, r15 := UInt64.ofBitVec y.B }
        df := false }
    (by rw [← hbx2, ← hsp2, ← hbp2, ← h122, ← h132, ← h142, ← h152, ← hdf2]) ?_
  obtain ⟨base, ws, lim, o, ob, Rest, hrax, hob, hrdx, hcrec, hlim, hbw, hrd, hsplit⟩ :=
    crec_split3 y.S hrep.2.2.1.1 hacc.2.2.1 hfa
  refine wpS_set_rax_rdx (a := base + ob * 8#64) (d := base) hrax hrdx ?_
  simp only [KAt, KCells, StoreCells2, Fr, LocCells]
  rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl, hsplit]
  have hol : o + 6 ≤ lim := hcrec.1
  have hob8 : (ob * 8#64).toNat / 8 = o := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hbh3 : (BitVec.ofNat 64 hh).toNat + 3 < x.img.us.length := by rw [hhhN]; omega
  xstep 4
  · xrun hk
    rename_i hk6
    rw [hob8] at hk6
    xcut (.finish σ x φ' P cur)
    · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ hφ'
        (hmod.trans (app_done hvc hfn hhv rfl (stuck_norec hhv ?_))) hrep (KGeom.refl _)
        (Store.Ext.refl _) (fun _ _ _ => rfl) hpl, zx32 hcurN hc32, hcur⟩
      all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm | skip
      intro cv mI rP isK rules h; rw [hfind] at h; cases h
      exact r3_kind_ne hcrec hk6 cv mI rP isK rules rfl
    · refine ⟨{ l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh }, ?_⟩
      simp only [KAt, Fr, LocCells, KCells, StoreCells2] at hm ⊢
      rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl, hsplit]
      xsep hm
    · simp only [fuelOf, rank]
      exact app_k_meas (by omega) (by first | exact Nat.le_refl _ | exact Nat.pow_le_pow_right (by decide) (by decide)) hn0
  rename_i hk6
  rw [hob8] at hk6
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := y.B) (us := x.img.us) (by xent) hBw (fun hU => ?_)
  obtain ⟨rd1, ra1⟩ := hU.unit (BitVec.ofNat 64 hh) 12 3 rfl hbh3
  xstep 1
  clear rd1 ra1
  refine ConLecheX86.F2.Store.Given.wpS_recHi (base) (ob) (ws) 12 1 (by xent) hrd hbw rfl (by omega) rfl (fun rd2 ra2 => ?_)
  xstep 1
  clear rd2 ra2
  obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := kind_rec hcrec (r3_kind_eq hk6)
  obtain ⟨-, hcn, ⟨hpl1, hpl2, -⟩, -, ⟨-, -, hmI, hrP, -⟩⟩ := hcrec
  have hrsi : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) =
      BitVec.ofNat 64 (fld (ws.getD (o + 1) 0#64) 32 32) := by rw [r3_hi32, hob]
  have hrcx : BitVec.setWidth 64 (x.img.us.getD ((BitVec.ofNat 64 hh).toNat + 3) 0#32) =
      BitVec.ofNat 64 us := by
    apply BitVec.eq_of_toNat_eq
    rw [hhhN, unit_val husu hus32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wpS_set_rcx hrcx ?_
  refine wpS_set_rsi hrsi ?_
  have hpw : fld (ws.getD (o + 1) 0#64) 32 32 < ws.length := by
    have h' : fld (ws.getD (o + 1) 0#64) 32 32 + listWords cv.lps.length ≤ lim := hpl1
    simp only [listWords] at h'; omega
  have hus64 : (BitVec.ofNat 64 us).toNat = us := by simp only [BitVec.toNat_ofNat]; omega
  have hp64 : (BitVec.ofNat 64 (fld (ws.getD (o + 1) 0#64) 32 32)).toNat = fld (ws.getD (o + 1) 0#64) 32 32 := by
    simp only [BitVec.toNat_ofNat]; omega
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hS4 : WrOK y.S 4096 := hacc.1.1
  have hLl := ls_len_lt hok hL
  have hlps' : fld (ws.getD (fld (ws.getD (o + 1) 0#64) 32 32) 0#64) 0 32 = cv.lps.length := hpl2
  have hlpsl : cv.lps.length < 2 ^ 32 := by
    rw [← hlps']; simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]; omega
  have hlps : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (fld (ws.getD (o + 1) 0#64) 32 32) 0#64)) =
      BitVec.ofNat 64 cv.lps.length := by rw [r3_lo32', hlps']
  have hmI' : fld (ws.getD (o + 3) 0#64) 0 32 = mI := hmI
  have hmI32 : mI < 2 ^ 32 := by rw [← hmI']; simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]; omega
  have hmI1 : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64)) + 1#64 = BitVec.ofNat 64 (mI + 1) := by
    rw [r3_lo32', hmI']; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hbus : (BitVec.ofNat 64 us).toNat + 8 / 4 + 1 < x.img.us.length := by rw [hus64]; omega
  have hix_p : (BitVec.ofNat 64 (fld (ws.getD (o + 1) 0#64) 32 32) * 8#64).toNat / 8 =
      fld (ws.getD (o + 1) 0#64) 32 32 := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hix24 : (ob * 8#64 + 24#64).toNat / 8 = o + 3 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hLv : u64At x.img.us ((BitVec.ofNat 64 us).toNat + 8 / 4) = BitVec.ofNat 64 Ls.length := by
    rw [hus64]; exact hLw
  have hLv2 : x.img.us.getD ((BitVec.ofNat 64 us).toNat + 2 + 1) 0#32 ++
      x.img.us.getD ((BitVec.ofNat 64 us).toNat + 2) 0#32 = BitVec.ofNat 64 Ls.length := hLv
  have hlsl : σ.store.lsLen? us = some Ls.length := by simp only [Store.lsLen?, hL, Option.map_some]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := y.B) (us := x.img.us) (by xent) hBw (fun hU' => ?_)
  obtain ⟨rd3, ra3⟩ := hU'.pair (BitVec.ofNat 64 us) 8 2 rfl hbus
  refine ConLecheX86.F2.Store.Given.wpS_rec0 .W32 (base) (BitVec.ofNat 64 (fld (ws.getD (o + 1) 0#64) 32 32)) (ws) (v := BitVec.setWidth 32 (ws.getD (((BitVec.ofNat 64 (fld (ws.getD (o + 1) 0#64) 32 32)) * 8#64).toNat / 8) 0#64)) (by xent) hrd hbw (by rw [hp64]; exact hpw) (by rw [hix_p, hp64]) (fun rd4 ra4 => ?_)
  have F := fun (_ : Unit) => And.intro hbx <| And.intro hφm <| And.intro hS14 <| And.intro hB15 <| And.intro hlo <|
    And.intro hlimt <| And.intro hφtop <| And.intro hal <| And.intro hP120 <| And.intro hφn <| And.intro hφ1 <|
    And.intro hc0 <| And.intro hc3 <| And.intro hlen <| And.intro hci <| And.intro hc32 <| And.intro h14' <|
    And.intro h15' <| And.intro hbx' <| And.intro hlo120 <| And.intro hsl8 <| And.intro hpkt <| And.intro hh1 <|
    And.intro hh2 <| And.intro hh32 <| And.intro hkk <| And.intro hcurN <| And.intro hkkN <| And.intro hhhN <|
    And.intro hfld' <| And.intro hu8 <| And.intro hLw <| And.intro hus2 <| And.intro hus32 <| And.intro hcnu <|
    And.intro husu <| And.intro hrax <| And.intro hob <| And.intro hrdx <| And.intro hol <| And.intro hob8 <|
    And.intro hbh3 <| And.intro hk6 <| And.intro hpl2 <| And.intro hmI <| And.intro hrP <| And.intro hrsi <|
    And.intro hrcx <| And.intro hus64 <| And.intro hLl <| And.intro hlps' <| And.intro hlpsl <| And.intro hlps <|
    And.intro hmI' <| And.intro hmI32 <| And.intro hmI1 <| And.intro hix_p <| And.intro hix24 <| And.intro hLv <|
    And.intro hLv2 <| And.intro hpw <| And.intro hp64 <| And.intro hbus <| And.intro hn0 hd
  have G := And.intro hpw <| And.intro hp64 <| And.intro hbus <| And.intro hus32 hus64
  clear hbx hφm hS14 hB15 hlo hlimt hφtop hal hP120 hφn hφ1 hc0 hc3 hlen hci hc32 h14' h15' hbx' hlo120 hsl8 hpkt
    hh1 hh2 hh32 hkk hcurN hkkN hhhN hfld' hu8 hLw hus2 hus32 hcnu husu hrax hob hrdx hol hob8 hbh3 hk6 hpl2 hmI hrP
    hrsi hrcx hus64 hLl hlps' hlpsl hlps hmI' hmI32 hmI1 hix_p hix24 hLv hLv2 hpw hp64 hbus hn0 hd
  xstep 2
  clear G
  obtain ⟨hbx, hφm, hS14, hB15, hlo, hlimt, hφtop, hal, hP120, hφn, hφ1, hc0, hc3, hlen, hci, hc32, h14', h15',
    hbx', hlo120, hsl8, hpkt, hh1, hh2, hh32, hkk, hcurN, hkkN, hhhN, hfld', hu8, hLw, hus2, hus32, hcnu, husu,
    hrax, hob, hrdx, hol, hob8, hbh3, hk6, hpl2, hmI, hrP, hrsi, hrcx, hus64, hLl, hlps', hlpsl, hlps, hmI', hmI32,
    hmI1, hix_p, hix24, hLv, hLv2, hpw, hp64, hbus, hn0, hd⟩ := F ()
  clear rd3 ra3 rd4 ra4
  have hLv3 : u64At x.img.us ((BitVec.ofNat 64 us).toNat + 2) = BitVec.ofNat 64 Ls.length := hLv
  rw [hLv3, hix_p, hlps]
  xrunH hk stops ["whnf_core__wm2f0l"]
  ·
    xend
    exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted
      (UInt64.toBitVec_inj.mp hS14.symm) (UInt64.toBitVec_inj.mp hB15.symm) rfl hkept (r3_end_any hm (by xent))
  · xend
    exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted
      (UInt64.toBitVec_inj.mp hS14.symm) (UInt64.toBitVec_inj.mp hB15.symm) rfl hkept (r3_end_any hm (by xent))
  ·
    rename_i hlv
    have hne' := r3_ofNat_ne (by omega) (by omega) hlv
    xcut (.finish σ x φ' P cur)
    · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ hφ'
        (hmod.trans (app_done hvc hfn hhv rfl (stuck_nofit hhv hfind hlsl hnk ?_))) hrep (KGeom.refl _)
        (Store.Ext.refl _) (fun _ _ _ => rfl) hpl, zx32 hcurN hc32, hcur⟩
      all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm | skip
      exact fun h => hne' h.1
    · refine ⟨{ l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh }, ?_⟩
      simp only [KAt, Fr, LocCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell] at hm ⊢
      rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl, hsplit]
      xsep hm
    · simp only [fuelOf, rank]
      exact app_k_meas (by omega) (by first | exact Nat.le_refl _ | exact Nat.pow_le_pow_right (by decide) (by decide)) hn0
  ·
    rename_i hlv hult
    rw [hix24, hmI1] at hult
    have hlt := r3_ult_true (by omega) (by omega) hult
    xcut (.finish σ x φ' P cur)
    · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ hφ'
        (hmod.trans (app_done hvc hfn hhv rfl (stuck_nofit hhv hfind hlsl hnk ?_))) hrep (KGeom.refl _)
        (Store.Ext.refl _) (fun _ _ _ => rfl) hpl, zx32 hcurN hc32, hcur⟩
      all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm | skip
      exact fun h => by omega
    · refine ⟨{ l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh }, ?_⟩
      simp only [KAt, Fr, LocCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell] at hm ⊢
      rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl, hsplit]
      xsep hm
    · simp only [fuelOf, rank]
      exact app_k_meas (by omega) (by first | exact Nat.le_refl _ | exact Nat.pow_le_pow_right (by decide) (by decide)) hn0
  rename_i hlv hult _ hlim0 hroom
  have hLeq := r3_ofNat_inj (by omega) (by omega) hlv
  rw [hix24, hmI1] at hult
  have hle := r3_ult_false (by omega) (by omega) hult
  have hm16 : (18446744073709551600#64 : BitVec 64) = BitVec.ofInt 64 (-16) := by decide
  have hbsz : BitVec.ofNat 64 kk * 4#64 + 15#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (bufSz kk) := by
    rw [hm16]; exact bufSz_bv (by omega) hkkN
  rw [hbsz] at hroom
  rw [hbsz, hix24, hmI1]
  have hpkl := (pk t P).isLt
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlim0
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at hroom
  have hB4 := bufSz_ge kk
  have hBlt := bufSz_lt kk
  have hBm := bufSz_mod kk
  have hBroom : y.lo.toNat + cStackSlack + bufSz kk ≤ (pk t P).toNat := by omega
  have hbufN : (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat = (pk t P).toNat - bufSz kk := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [r3_alloc_split (lo := y.lo) (r := pk t P) (B := bufSz kk) (k := kk) (by omega) hB4]
  have hwrB : WrOK (pk t P - BitVec.ofNat 64 (bufSz kk)) (4 * kk) := by
    refine harea.2.2.within ?_
    have := t.regs.rsp.toBitVec.isLt; have := y.lo.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hareaB : StackArea y.lo (pk t P - BitVec.ofNat 64 (bufSz kk) - 8#64) := by
    have := harea.below (n := 128 + 16 * P.length + bufSz kk) (by unfold cStackSlack at hBroom; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (128 + 16 * P.length + bufSz kk) =
        pk t P - BitVec.ofNat 64 (bufSz kk) - 8#64 by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega] at this
  have hloB : y.lo.toNat + cStackSlack ≤ (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat := by omega
  have halB : (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat % 16 = 0 := by omega
  have hk1 : 1 ≤ kk := ConLecheX86.Prove.F7.WhnfCore.R4.numArgs_pos hvc hnk
  obtain ⟨k4, hb4⟩ := ConLecheX86.Hand.Prove.F7.WcFill.c4f_at hk
  refine ConLecheX86.Hand.Prove.F7.WcFill.fill_exit_rsp (KView.withEnv W) hb4 rfl y x σ φ' emp
    (Fr L.r ra t y.a.d y.a.f
        { w16 := BitVec.ofNat 64 kk, w24 := BitVec.ofNat 64 (bufSz kk), w32 := BitVec.ofNat 64 hh,
          w40 := base + ob * 8#64, w48 := base, w56 := BitVec.ofNat 64 (mI + 1), w64 := BitVec.ofNat 64 us,
          w72 := l.w72 } P ∗
      memRegion (pk t P - BitVec.ofNat 64 (bufSz kk) + BitVec.ofNat 64 (4 * kk)) (bufSz kk - 4 * kk) ∗ R)
    cur (pk t P - BitVec.ofNat 64 (bufSz kk)) kk ?hmem3 rfl (zx32 hcurN hc32) rfl hkkN hk1 hnk (by omega)
    hwrB hrep hacc ?hret3
  case hmem3 =>
    simp only [KAt, KCells, StoreCells2, Fr, LocCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl, hsplit]
    xent
  case hret3 =>
    intro s3 args hargs _
    simp only [ConLecheX86.Hand.Prove.F5.InlineLoops.fillOut]
    obtain ⟨hlen0, hlive0⟩ := appArgs_facts hok.wf cur [] args 0 kk hargs hnk
    have hlen : args.length = kk := by simpa using hlen0
    have hlive : ∀ a ∈ args, LiveE σ.store a := hlive0 (by simp)
    have h32 : ∀ a ∈ args, a < 2 ^ 32 := fun a ha =>
      (ConLecheX86.F2.Prove.F7.Whnf.live_facts hok (hlive a ha)).2.2.2.2
    have hcsl : (args.map (BitVec.ofNat 32)).length = kk := by rw [List.length_map, hlen]
    have hname : cv.name = cn := findV_name hrep.2.2.1.1 hfind
    have hxi : CRecAt x.env (.recInfo cv mI rP isK rules) (base + ob * 8#64) base := by
      rw [← hrax, ← hrdx]; exact hfa
    simp only [KAt, Fr, LocCells]
    xstep 6
    xcallKX2 (H.ir f hbelow) with
      (⟨y.S, y.B, y.fe, x, σ, φ', y.e, y.lo, y.lim,
        { R := base + ob * 8#64, base := base, us := us, cv := cv, mI := mI, rP := rP, isK := isK, rules := rules,
          buf := pk t P - BitVec.ofNat 64 (bufSz kk), cs := args.map (BitVec.ofNat 32), d := y.a.d }⟩ :
        KArgs (KView.withEnv W) IR) (frame := FI)
    case FI =>
      exact Fr L.r ra t y.a.d y.a.f
        { w16 := BitVec.ofNat 64 kk, w24 := BitVec.ofNat 64 (bufSz kk), w32 := BitVec.ofNat 64 hh,
          w40 := base + ob * 8#64, w48 := base, w56 := BitVec.ofNat 64 (mI + 1), w64 := BitVec.ofNat 64 us,
          w72 := l.w72 } P ∗
        memRegion (pk t P - BitVec.ofNat 64 (bufSz kk) + BitVec.ofNat 64 (4 * kk)) (bufSz kk - 4 * kk) ∗ R
    case hmem =>
      simp only [KAt, Fr, LocCells, IR.xcells]
      xent
    case h14 => rfl
    case h15 => rfl
    case hregs =>
      refine ⟨rfl, rfl, hus64, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (BitVec.ofNat 64 kk).toNat = (List.map (BitVec.ofNat 32) args).length
        rw [hcsl]; exact hkkN
      · show (BitVec.ofNat 64 y.a.d).toNat = y.a.d
        simp only [BitVec.toNat_ofNat]; omega
      · show σ.store.lsLen? us = some cv.lps.length
        rw [hlsl, hLeq]
      · show mI + 1 ≤ (List.map (BitVec.ofNat 32) args).length
        rw [hcsl]; exact hle
      · show (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat + 4 * (List.map (BitVec.ofNat 32) args).length < 2 ^ 64
        rw [hcsl]; omega
      · exact r3_cs_live hlive h32
      · show (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat % 4 = 0
        omega
      · show (List.map (BitVec.ofNat 32) args).length < 2 ^ 32
        rw [hcsl]; omega
      · exact hrep.2.2.1.types.find hfind
      · exact hrep.2.2.1.2 cn _ hfind
      · exact (hrep.2.2.1.lives.find hfind).1
      · exact (hrep.2.2.1.lives.find hfind).2.2
    case hxi => exact hxi
    case hrep => exact hrep
    case hn => show φ' ≤ f; omega
    case htop => show φ' ≤ fuelTop; omega
    case hlo => exact hlo
    case hneed =>
      show y.lo.toNat + N.ni + 8 ≤ (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat
      have := H.hni; unfold cStackSlack at this hloB; omega
    case hacc => exact hacc
    case hxacc =>
      show RdOK (pk t P - BitVec.ofNat 64 (bufSz kk)) (4 * (List.map (BitVec.ofNat 32) args).length)
      rw [hcsl]; exact RdOK.of_wr hwrB
    case harea => exact hareaB
    case hal => exact halB
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' (UInt64.toBitVec_inj.mp hS14.symm)
        (UInt64.toBitVec_inj.mp hB15.symm) hkept (r3_end_any hm' (by xent))))
    case hret =>
      intro s4 v σ2 x2 φ2 hrun hres hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [afterCall]
      have hi : iotaRecHF2 y.fe y.e (K y.fe f y.e) y.a.d cn us cv mI rP isK rules args.toArray σ =
          .ok (v, σ2) := by
        have hc := r3_cs_args h32
        simp only [IR.args, hc] at hrun
        rw [hname] at hrun; exact hrun
      have hφ2' : φ2 ≤ φ' := hφ2
      have hext2' : σ.store.Ext σ2.store := hext2
      have hext2'_pk := hext2_pk
      have hgeo2' : KGeom (KView.withEnv W) x x2 := hgeo2
      have hlsl' : σ.store.lsLen? us = some cv.lps.length := by rw [hlsl, hLeq]
      cases v with
      | none =>
        refine wpS_ent3 (r3_kat_free (KView.withEnv W) _ x2 φ2 (r := pk t P) (B := bufSz kk) (k := kk)
          (args.map (BitVec.ofNat 32)) hcsl (by show y.lo.toNat + bufSz kk ≤ (pk t P).toNat; omega) hB4 _ R) ?_
        simp only [Fr, LocCells]
        have h0 : s4.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hres
        refine wpS_set_rax h0 ?_
        xrunH hk
        xcut (.finish σ2 x2 φ2 P cur)
        · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
            (hmod.trans (app_done hvc hfn hhv rfl (stuck_iota_none hhv hfind hlsl' hnk hle hargs hi))) hrep2
            hgeo2' hext2' hext2'_pk (fun p hp => (hpl p hp).ext hext2'), zx32 hcurN hc32, hcur.ext hext2'⟩
          all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm | skip
          show BitVec.ofNat 64 (bufSz kk) + (pk t P - BitVec.ofNat 64 (bufSz kk)) = pk t P
          rw [BitVec.add_comm, BitVec.sub_add_cancel]
        · refine ⟨
            { w16 := BitVec.ofNat 64 kk, w24 := BitVec.ofNat 64 (bufSz kk), w32 := BitVec.ofNat 64 hh,
              w40 := base + ob * 8#64, w48 := base, w56 := BitVec.ofNat 64 (mI + 1), w64 := BitVec.ofNat 64 us,
              w72 := l.w72 }, ?_⟩
          simp only [Fr, LocCells]
          xsep hm
        · simp only [fuelOf, rank]
          exact app_k_meas (by omega) (by first | exact Nat.le_refl _ | exact Nat.pow_le_pow_right (by decide) (by decide)) hn0
      | some e2 =>
        obtain ⟨hr1, hr2⟩ := hres
        obtain ⟨he0, -, -, -, he32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hrep2.1 hr2
        have he64 : s4.regs.rax.toBitVec = BitVec.ofNat 64 e2 := bv_of_toNat hr1
        refine wpS_set_rax he64 ?_
        have he2N : (BitVec.ofNat 64 e2).toNat = e2 := by simp only [BitVec.toNat_ofNat]; omega
        simp only [KAt, Fr, LocCells]
        xrunH hk
        rotate_left
        · rename_i hz
          exfalso
          have hz' := congrArg BitVec.toNat hz
          simp only [BitVec.toNat_ofNat] at hz'
          omega
        wcallK2 H.mkn with
          (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim,
            { f := e2, base := pk t P - BitVec.ofNat 64 (bufSz kk), cs := args.map (BitVec.ofNat 32),
              i := mI + 1, j := kk }⟩ : KArgs (KView.withEnv W) MA) (frame := FM)
        case FM =>
          exact Fr L.r ra t y.a.d y.a.f
            { w16 := BitVec.ofNat 64 kk, w24 := BitVec.ofNat 64 (bufSz kk), w32 := BitVec.ofNat 64 hh,
              w40 := base + ob * 8#64, w48 := base, w56 := BitVec.ofNat 64 (mI + 1), w64 := BitVec.ofNat 64 us,
              w72 := l.w72 } P ∗
            memRegion (pk t P - BitVec.ofNat 64 (bufSz kk) + BitVec.ofNat 64 (4 * kk)) (bufSz kk - 4 * kk) ∗ R
        case hmem =>
          simp only [KAt, Fr, LocCells, MA.xcells, IR.xcells]
          xent
        case h14 => rfl
        case h15 => rfl
        case hregs =>
          refine ⟨zx32 he2N he32, rfl, ?_, ?_, ?_, ?_, ?_, hr2, ?_⟩
          · show (BitVec.ofNat 64 (mI + 1)).toNat = mI + 1
            simp only [BitVec.toNat_ofNat]; omega
          · show (BitVec.ofNat 64 kk).toNat = kk
            exact hkkN
          · show mI + 1 ≤ kk
            omega
          · show kk ≤ (List.map (BitVec.ofNat 32) args).length
            omega
          · show (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat + 4 * (List.map (BitVec.ofNat 32) args).length < 2 ^ 64
            rw [hcsl]; omega
          · exact r3_cs_live (fun a ha => (hlive a ha).ext hext2') h32
        case hrep => exact hrep2
        case hn => show φ2 ≤ fuelTop; omega
        case htop => show φ2 ≤ fuelTop; omega
        case hlo => exact hlo
        case hneed =>
          show y.lo.toNat + N.nm + 8 ≤ (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat
          have := H.hnm; unfold cStackSlack at this hloB; omega
        case hacc => exact hacc.of_geom hgeo2'
        case hxacc =>
          show RdOK (pk t P - BitVec.ofNat 64 (bufSz kk)) (4 * (List.map (BitVec.ofNat 32) args).length)
          rw [hcsl]; exact RdOK.of_wr hwrB
        case harea => exact hareaB
        case hal => exact halB
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' (UInt64.toBitVec_inj.mp hS14.symm)
            (UInt64.toBitVec_inj.mp hB15.symm) hkept (r3_end_any hm' (by xent))))
        case hret =>
          intro s5 r σ3 x3 φ3 hrun3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [afterCall]
          obtain ⟨hr3, hl3⟩ := hres3
          obtain ⟨-, -, -, -, hr32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hrep3.1 hl3
          have hm2 : Red.mkAppRangeF2 e2 args.toArray (mI + 1) args.toArray.size σ2 = .ok (r, σ3) := by
            have hc := r3_cs_args h32
            have hsz : args.toArray.size = kk := by
              rw [List.size_toArray]; rw [List.length_map] at hcsl; exact hcsl
            simp only [MA.args, hc] at hrun3
            rw [hsz]; exact hrun3
          have hφ3' : φ3 ≤ φ2 := hφ3
          have hext3' : σ2.store.Ext σ3.store := hext3
          have hext3'_pk := hext3_pk
          have hgeo3' : KGeom (KView.withEnv W) x2 x3 := hgeo3
          have hrN : (BitVec.ofNat 64 r).toNat = r := by simp only [BitVec.toNat_ofNat]; omega
          refine wpS_set_rax (bv_of_toNat hr3) ?_
          refine wpS_ent3 (r3_kat_free (KView.withEnv W) _ x3 φ3 (r := pk t P) (B := bufSz kk) (k := kk)
            (args.map (BitVec.ofNat 32)) hcsl (by show y.lo.toNat + bufSz kk ≤ (pk t P).toNat; omega) hB4 _ R) ?_
          simp only [Fr, LocCells]
          xrunH hk
          xcut (.loop σ3 x3 φ3 mf P r)
          · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
              (hmod.trans (app_cont hvc hfn hhv rfl
                (stuck_iota_some hhv hfind hlsl' hnk hle hargs hi hm2))) hrep3
              (hgeo2'.trans hgeo3') (hext2'.trans hext3')
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2' hext3' hext2'_pk hext3'_pk)
              (fun p hp => ((hpl p hp).ext hext2').ext hext3'), zx32 hrN hr32, hl3, by omega⟩
            all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm | skip
            show BitVec.ofNat 64 (bufSz kk) + (pk t P - BitVec.ofNat 64 (bufSz kk)) = pk t P
            rw [BitVec.add_comm, BitVec.sub_add_cancel]
          · refine ⟨
              { w16 := BitVec.ofNat 64 kk, w24 := BitVec.ofNat 64 (bufSz kk), w32 := BitVec.ofNat 64 hh,
                w40 := base + ob * 8#64, w48 := base, w56 := BitVec.ofNat 64 (mI + 1),
                w64 := BitVec.ofNat 64 us, w72 := l.w72 }, ?_⟩
            simp only [Fr, LocCells]
            xsep hm
          · simp only [fuelOf, rank]
            exact app_k_meas (by omega) (Nat.zero_le _) hn0

end ConLecheX86.F2.Prove.F7.WhnfCore
