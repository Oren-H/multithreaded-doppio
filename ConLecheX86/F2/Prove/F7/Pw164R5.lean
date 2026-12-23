import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164Facts
import ConLecheX86.F2.Prove.F7.KZero
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Pw164R5

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F7.PropPw

namespace ConLecheX86.F2.Prove.F7.Pw164

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Pw164 ConLecheX86.Prove.F7.Pw164.R5L
open_if_ns ConLecheX86.F2.Prove.F7

/-! ## Glue between the model's continuations -/

/-- `PK`: the residual, then the inner substitution, then the arm's continuation. -/
theorem pk_eq {σ : RState} (md : Mode) (inn : Option (List Handle × Handle)) (o : Option Handle) :
    PK md inn o σ = ((residualLH o >>= ikM inn) >>= HK md) σ := by
  simp only [PK, bind_assoc]

/-- The peel's run, from the bvar arm's `bdK` (the inner substitution is `none` there). -/
theorem bd_to_peel {σ : RState} {fe : EnvV} (n : Nat) (D : Handle) (md : Mode) :
    (bdK fe n (some D) >>= HK md) σ = (peelPisWH fe n D >>= PK md none) σ := by
  rw [bind_congr (bdK_some n D)]
  show (((peelPisWH fe n D >>= residualLH) >>= ikM none) >>= HK md) σ
    = (peelPisWH fe n D >>= fun o => residualLH o >>= fun o' => ikM none o' >>= HK md) σ
  rw [bind_assoc, bind_assoc]

variable [XHost] (W : KView)

set_option maxHeartbeats 4000000

/-- **`prop_pw__bd`**: the walk down the ∀ chain of `root` (the bvar arm of `headTypePWLH`): not a ∀ is 0,
`rcx = 0` takes the domain and goes to the peel, else one ∀ down and round again. -/
theorem r_bd {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (kk n : Nat) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.bd ee kk n md φc) := by
  xenter hk
  obtain ⟨hhot, hsi, hcx, h10, hn32, hlive, hout, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  have he32 : ee < 2 ^ 32 := hlive.lt32 hrep.1.wf
  have hspan : ee + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  simp only [handle_eq] at he32 hspan hsi
  have hslt : s.regs.rsi.toBitVec.toNat < x.x.img.us.length := by omega
  have hslt1 : s.regs.rsi.toBitVec.toNat + 1 < x.x.img.us.length := by omega
  have hslt2 : s.regs.rsi.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    have hb : (BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) == 7#8) = false := by assumption
    rw [hsi] at hb
    have hnp := not_pi_of_tagb hrep.1 hv hb
    xcut (.r0 φc)
    · refine ⟨?_, OutOK.key hout⟩
      refine ⟨hhot, hinv.trans ?_⟩
      rw [bind_assoc_run, bind_run (bd_other hv hnp)]
      show (bdK x.fe n none >>= HK md) x.σ = .ok (none, x.σ)
      rw [bind_run (bdK_none n)]
      exact HK_none md
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, Handle]; omega
  ·
    have hb : BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) = 7#8 := by assumption
    have hc1 : s.regs.rcx.toBitVec.ult 1#64 = false := by assumption
    rw [hsi] at hb
    obtain ⟨ty, bb, rfl⟩ := pi_of_tagb hrep.1 hv hb
    obtain ⟨-, hfl, -, -, -⟩ := live_facts2 hrep.1 hv
    have hpk : x.x.img.us.getD (ee + 1) 0 = BitVec.ofNat 32 ty ∧ x.x.img.us.getD (ee + 2) 0 = BitVec.ofNat 32 bb :=
      hfl
    obtain ⟨hty, hbb, hlty, hlbb⟩ := forall_kids2 hrep.1.wf hv
    have hty32 : ty < 2 ^ 32 := Nat.lt_trans hty he32
    have hbb32 : bb < 2 ^ 32 := Nat.lt_trans hbb he32
    obtain ⟨kk', rfl⟩ : ∃ j, kk = j + 1 := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hc1
      have h1 : (1#64).toNat = 1 := rfl
      exact ⟨kk - 1, by omega⟩
    xcut (.bd bb kk' n md φc)
    · refine ⟨hhot, ldU hsi hpk.2 hbb32, ?_, h10, hn32, hlbb, hout,
        hinv.trans (bind_congr (bind_congr (bd_succ hv)))⟩
      show (s.regs.rcx.toBitVec - 1#64).toNat = kk'
      have h2 := ConLecheX86.Prove.F5.Spine.sub1_toNat hcx (by omega)
      omega
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, Handle]; omega
  ·
    have hb : BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) = 7#8 := by assumption
    have hc1 : s.regs.rcx.toBitVec.ult 1#64 = true := by assumption
    rw [hsi] at hb
    obtain ⟨ty, bb, rfl⟩ := pi_of_tagb hrep.1 hv hb
    obtain ⟨-, hfl, -, -, -⟩ := live_facts2 hrep.1 hv
    have hpk : x.x.img.us.getD (ee + 1) 0 = BitVec.ofNat 32 ty ∧ x.x.img.us.getD (ee + 2) 0 = BitVec.ofNat 32 bb :=
      hfl
    obtain ⟨hty, hbb, hlty, hlbb⟩ := forall_kids2 hrep.1.wf hv
    have hty32 : ty < 2 ^ 32 := Nat.lt_trans hty he32
    have hbb32 : bb < 2 ^ 32 := Nat.lt_trans hbb he32
    obtain rfl : kk = 0 := by
      simp only [BitVec.ult, decide_eq_true_eq] at hc1
      have h1 : (1#64).toNat = 1 := rfl
      omega
    xcut (.peel ty n none md φc)
    · refine ⟨hhot, ldU hsi hpk.1 hty32, h10, hn32, hlty, hout, rfl, hinv.trans ?_⟩
      rw [bind_assoc_run, bind_run (bd_zero hv)]
      exact bd_to_peel n ty md
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, pl, Handle]; omega

/-- **`prop_pw__peel`**: no binder left takes the shortcut, else the peel's loop. -/
theorem r_peel {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (kp : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.peel ee kp inn md φc) := by
  xenter hk
  obtain ⟨hhot, hsi, h10, hk32, hlive, hout, hin, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  xrun hk
  ·
    have hb : s.regs.r10.toBitVec = 0#64 := by assumption
    obtain rfl : kp = 0 := by rw [← h10, hb]; rfl
    xcut (.peel0 ee inn md φc)
    · exact ⟨hhot, hsi, hb, hlive, hout, hin, hinv⟩
    · exact hm
    · simp only [ph, pl]; omega
  ·
    have hb : (s.regs.r10.toBitVec == 0#64) = false := by assumption
    have hk0 : kp ≠ 0 := by
      intro h0
      rw [h0] at h10
      have he : s.regs.r10.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h10]; rfl)
      rw [he] at hb
      simp at hb
    xcut (.peelK ee kp inn md φc)
    · exact ⟨⟨hhot, hsi, h10, hk32, hlive, hout, hin, hinv⟩, hk0⟩
    · exact hm
    · simp only [ph, pl]; omega

/-- **`prop_pw__peel_k`**: one ∀ peeled per round; a term that is not a ∀ goes to the unwrap. -/
theorem r_peelK {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (kp : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.peelK ee kp inn md φc) := by
  xenter hk
  obtain ⟨⟨hhot, hsi, h10, hk32, hlive, hout, hin, hinv⟩, hk0⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  have he32 : ee < 2 ^ 32 := hlive.lt32 hrep.1.wf
  have hspan : ee + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  simp only [handle_eq] at he32 hspan hsi
  have hslt : s.regs.rsi.toBitVec.toNat < x.x.img.us.length := by omega
  have hslt1 : s.regs.rsi.toBitVec.toNat + 1 < x.x.img.us.length := by omega
  have hslt2 : s.regs.rsi.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  obtain ⟨kp', rfl⟩ : ∃ j, kp = j + 1 := ⟨kp - 1, by omega⟩
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    have hb : (BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) == 7#8) = false := by assumption
    rw [hsi] at hb
    have hnp := not_pi_of_tagb hrep.1 hv hb
    xcut (.uw0 ee (kp' + 1) inn md φc)
    · exact ⟨hhot, hsi, h10, hk32, hlive, hout, hin,
        hinv.trans (bind_congr (peel_other hv hnp))⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, pl]; omega
  ·
    have hb : BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) = 7#8 := by assumption
    have h1 : (s.regs.r10.toBitVec == 1#64) = false := by assumption
    rw [hsi] at hb
    obtain ⟨ty, bb, rfl⟩ := pi_of_tagb hrep.1 hv hb
    obtain ⟨-, hfl, -, -, -⟩ := live_facts2 hrep.1 hv
    have hpk : x.x.img.us.getD (ee + 1) 0 = BitVec.ofNat 32 ty ∧ x.x.img.us.getD (ee + 2) 0 = BitVec.ofNat 32 bb :=
      hfl
    obtain ⟨hty, hbb, hlty, hlbb⟩ := forall_kids2 hrep.1.wf hv
    have hty32 : ty < 2 ^ 32 := Nat.lt_trans hty he32
    have hbb32 : bb < 2 ^ 32 := Nat.lt_trans hbb he32
    have hne : kp' ≠ 0 := by
      intro h0
      subst h0
      have he : s.regs.r10.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [h10]; rfl)
      rw [he] at h1
      simp at h1
    xcut (.peelK bb kp' inn md φc)
    · refine ⟨⟨hhot, ldU hsi hpk.2 hbb32, ?_, by omega, hlbb, hout, hin,
        hinv.trans (bind_congr (peel_pi hv))⟩, hne⟩
      show (s.regs.r10.toBitVec - 1#64).toNat = kp'
      have h2 := ConLecheX86.Prove.F5.Spine.sub1_toNat h10 (by omega)
      omega
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, pl]; omega
  ·
    have hb : BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) = 7#8 := by assumption
    have h1 : s.regs.r10.toBitVec = 1#64 := by assumption
    rw [hsi] at hb
    obtain ⟨ty, bb, rfl⟩ := pi_of_tagb hrep.1 hv hb
    obtain ⟨-, hfl, -, -, -⟩ := live_facts2 hrep.1 hv
    have hpk : x.x.img.us.getD (ee + 1) 0 = BitVec.ofNat 32 ty ∧ x.x.img.us.getD (ee + 2) 0 = BitVec.ofNat 32 bb :=
      hfl
    obtain ⟨hty, hbb, hlty, hlbb⟩ := forall_kids2 hrep.1.wf hv
    have hty32 : ty < 2 ^ 32 := Nat.lt_trans hty he32
    have hbb32 : bb < 2 ^ 32 := Nat.lt_trans hbb he32
    obtain rfl : kp' = 0 := by
      rw [h1] at h10
      have h2 : (1#64).toNat = 1 := rfl
      omega
    xcut (.peel0 bb inn md φc)
    · refine ⟨hhot, ldU hsi hpk.2 hbb32, ?_, hlbb, hout, hin,
        hinv.trans (bind_congr (peel_pi hv))⟩
      show s.regs.r10.toBitVec - 1#64 = 0#64
      simp [h1]
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, pl]; omega

/-- **`prop_pw__peel0`**: a sort goes to the residual without the unwrap (`unwrapIdDefsH 4 (sort u)` is
`sort u`), anything else to the unwrap. -/
theorem r_peel0 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.peel0 ee inn md φc) := by
  xenter hk
  obtain ⟨hhot, hsi, h10, hlive, hout, hin, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  have he32 : ee < 2 ^ 32 := hlive.lt32 hrep.1.wf
  have hspan : ee + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  simp only [handle_eq] at he32 hspan hsi
  have hslt : s.regs.rsi.toBitVec.toNat < x.x.img.us.length := by omega
  have hslt1 : s.regs.rsi.toBitVec.toNat + 1 < x.x.img.us.length := by omega
  have hslt2 : s.regs.rsi.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have h10' : s.regs.r10.toBitVec.toNat = 0 := by rw [h10]; rfl
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    have hb : BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) = 3#8 := by assumption
    rw [hsi] at hb
    obtain ⟨u, rfl⟩ := sort_of_tagb hrep.1 hv hb
    have hna : ∀ f a, (NodeE.sort u) ≠ .app f a := by rintro f a ⟨⟩
    have hnc : ∀ c us, (NodeE.sort u) ≠ .const c us := by rintro c us ⟨⟩
    have hafn : Red.appFnS x.σ.store ee = some ee :=
      ConLecheX86.Prove.F5.Spine.appFnS_other hv hna
    xcut (.resSort ee u inn md φc)
    · refine ⟨hhot, hsi, hv, hout, hin, hinv.trans ?_⟩
      show ((unwrapIdDefsH x.fe 4 ee >>= aUW x.fe 0) >>= PK md inn) x.σ = _
      rw [bind_assoc_run, bind_run (uw4_nconst hafn hv hnc)]
      show (aUW x.fe 0 ee >>= PK md inn) x.σ = _
      rw [bind_run (aUW_zero ee)]
      show PK md inn (some ee) x.σ = _
      rw [pk_eq, bind_assoc_run, bind_run (res_sort_run hv)]
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, pl]; omega
  ·
    have hb : (BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) == 3#8) = false := by assumption
    xcut (.uw0 ee 0 inn md φc)
    · exact ⟨hhot, hsi, h10', by omega, hlive, hout, hin, hinv⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, pl]; omega

/-- **`prop_pw__uw0`**: the unwrap's fuel, fresh (4) at every peel site. -/
theorem r_uw0 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (kp : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.uw0 ee kp inn md φc) := by
  xenter hk
  obtain ⟨hhot, hsi, h10, hk32, hlive, hout, hin, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  xrun hk
  xcut (.uw ee 4 kp inn md φc)
  · exact ⟨hhot, hsi, h10, hk32, rfl, by omega, by omega, hlive, hout, hin, hinv⟩
  · exact hm
  · simp only [ph, pl]; omega

/-- **`prop_pw__uw_done`**: the unwrapped term. `r10 = 0` goes to the residual, a ∀ peels one more
binder, anything else is 0. -/
theorem r_uwDone {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (kp : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.uwDone ee kp inn md φc) := by
  xenter hk
  obtain ⟨hhot, hsi, h10, hk32, hlive, hout, hin, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  have he32 : ee < 2 ^ 32 := hlive.lt32 hrep.1.wf
  have hspan : ee + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  simp only [handle_eq] at he32 hspan hsi
  have hslt : s.regs.rsi.toBitVec.toNat < x.x.img.us.length := by omega
  have hslt1 : s.regs.rsi.toBitVec.toNat + 1 < x.x.img.us.length := by omega
  have hslt2 : s.regs.rsi.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    have hb : s.regs.r10.toBitVec = 0#64 := by assumption
    obtain rfl : kp = 0 := by rw [← h10, hb]; rfl
    xcut (.res ee inn md φc)
    · refine ⟨hhot, hsi, hlive, hout, hin, hinv.trans ?_⟩
      rw [bind_run (aUW_zero ee)]
      exact pk_eq md inn (some ee)
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, pl]; omega
  ·
    have h0 : (s.regs.r10.toBitVec == 0#64) = false := by assumption
    have hb : (BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) == 7#8) = false := by assumption
    rw [hsi] at hb
    have hnp := not_pi_of_tagb hrep.1 hv hb
    have hk0 : kp ≠ 0 := by
      intro he
      rw [he] at h10
      have he0 : s.regs.r10.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h10]; rfl)
      rw [he0] at h0
      simp at h0
    obtain ⟨kp', rfl⟩ : ∃ j, kp = j + 1 := ⟨kp - 1, by omega⟩
    xcut (.r0 φc)
    · refine ⟨?_, OutOK.key hout⟩
      refine ⟨hhot, hinv.trans ?_⟩
      rw [bind_run (aUW_other hv hnp)]
      exact PK_none md inn
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, pl]; omega
  ·
    have h0 : (s.regs.r10.toBitVec == 0#64) = false := by assumption
    have hb : BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) = 7#8 := by assumption
    have h1 : (s.regs.r10.toBitVec == 1#64) = false := by assumption
    rw [hsi] at hb
    obtain ⟨ty, bb, rfl⟩ := pi_of_tagb hrep.1 hv hb
    obtain ⟨-, hfl, -, -, -⟩ := live_facts2 hrep.1 hv
    have hpk : x.x.img.us.getD (ee + 1) 0 = BitVec.ofNat 32 ty ∧ x.x.img.us.getD (ee + 2) 0 = BitVec.ofNat 32 bb :=
      hfl
    obtain ⟨hty, hbb, hlty, hlbb⟩ := forall_kids2 hrep.1.wf hv
    have hty32 : ty < 2 ^ 32 := Nat.lt_trans hty he32
    have hbb32 : bb < 2 ^ 32 := Nat.lt_trans hbb he32
    have hk0 : kp ≠ 0 := by
      intro he
      rw [he] at h10
      have he0 : s.regs.r10.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h10]; rfl)
      rw [he0] at h0
      simp at h0
    obtain ⟨kp', rfl⟩ : ∃ j, kp = j + 1 := ⟨kp - 1, by omega⟩
    have hne : kp' ≠ 0 := by
      intro he
      subst he
      have he1 : s.regs.r10.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [h10]; rfl)
      rw [he1] at h1
      simp at h1
    xcut (.peelK bb kp' inn md φc)
    · refine ⟨⟨hhot, ldU hsi hpk.2 hbb32, ?_, by omega, hlbb, hout, hin,
        hinv.trans (bind_congr (aUW_pi hv))⟩, hne⟩
      show (s.regs.r10.toBitVec - 1#64).toNat = kp'
      have h2 := ConLecheX86.Prove.F5.Spine.sub1_toNat h10 (by omega)
      omega
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, pl]; omega
  ·
    have h0 : (s.regs.r10.toBitVec == 0#64) = false := by assumption
    have hb : BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) = 7#8 := by assumption
    have h1 : s.regs.r10.toBitVec = 1#64 := by assumption
    rw [hsi] at hb
    obtain ⟨ty, bb, rfl⟩ := pi_of_tagb hrep.1 hv hb
    obtain ⟨-, hfl, -, -, -⟩ := live_facts2 hrep.1 hv
    have hpk : x.x.img.us.getD (ee + 1) 0 = BitVec.ofNat 32 ty ∧ x.x.img.us.getD (ee + 2) 0 = BitVec.ofNat 32 bb :=
      hfl
    obtain ⟨hty, hbb, hlty, hlbb⟩ := forall_kids2 hrep.1.wf hv
    have hty32 : ty < 2 ^ 32 := Nat.lt_trans hty he32
    have hbb32 : bb < 2 ^ 32 := Nat.lt_trans hbb he32
    obtain rfl : kp = 1 := by
      rw [h1] at h10
      have h2 : (1#64).toNat = 1 := rfl
      omega
    xcut (.peel0 bb inn md φc)
    · refine ⟨hhot, ldU hsi hpk.2 hbb32, ?_, hlbb, hout, hin,
        hinv.trans (bind_congr (aUW_pi hv))⟩
      show s.regs.r10.toBitVec - 1#64 = 0#64
      simp [h1]
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, pl]; omega

/-- **`prop_pw__res`**: the tag of the unwrapped term. A sort falls into `prop_pw__res_sort`; anything
else makes `residualLH` answer `none`, which `ikM` and `HK` carry through to the answer `none`. -/
theorem r_res {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.res ee inn md φc) := by
  xenter hk
  obtain ⟨hhot, hsi, hlive, hout, hin, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  have he32 : ee < 2 ^ 32 := hlive.lt32 hrep.1.wf
  have hspan : ee + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  simp only [handle_eq] at he32 hspan hsi
  have hslt : s.regs.rsi.toBitVec.toNat < x.x.img.us.length := by omega
  have hassoc : Goal (KView.withEnv W) x
      = (residualLH (some ee) >>= fun o => ikM inn o >>= HK md) x.σ :=
    hinv.trans (bind_assoc_run _ _ _)
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    have hb : (BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) == 3#8) = false := by assumption
    rw [hsi] at hb
    have hns := not_sort_of_tagb hrep.1 hv hb
    xcut (.r0 φc)
    · refine ⟨?_, OutOK.key hout⟩
      refine ⟨hhot, ?_⟩
      rw [hassoc, bind_run (res_other hv hns), bind_run (ikM_none inn)]
      exact HK_none md
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega
  ·
    have hb : BitVec.setWidth 8 (x.x.img.us.getD
        s.regs.rsi.toBitVec.toNat 0#32) = 3#8 := by assumption
    rw [hsi] at hb
    obtain ⟨u, rfl⟩ := sort_of_tagb hrep.1 hv hb
    xcut (.resSort ee u inn md φc)
    · refine ⟨hhot, hsi, hv, hout, hin, ?_⟩
      rw [hassoc]
      exact bind_run (res_sort_run hv)
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega

namespace R5L

set_option linter.unusedSectionVars false

/-- `pwOfDatumH` on a level datum, written out. -/
theorem pwOfDatum_lvl (u : Handle) (subs : List (List Handle × List Handle)) :
    pwOfDatumHF2 (.lvl u subs) =
      (decLH u >>= fun lv =>
        if PropWhen.isClass2 (Level.zeronessOf lv) then
          (substAllLHF2 subs u >>= fun u' => decLH u' >>= fun l' => pure (Level.zeronessOf l'))
        else pure (Level.zeronessOf lv)) := rfl

/-- `tailP` on a datum: the class step and the proj filter. -/
theorem tailP_some (dt : PWDatum) (proj : Bool) :
    tailP (some (dt, proj)) =
      (pwOfDatumHF2 dt >>= fun pw =>
        pure (if proj then (if pw.isNever then some pw else none) else some pw)) := rfl

theorem HK_eq (md : Mode) (r : Option PWDatum) : HK md r = hkM md r >>= tailP := rfl

theorem hkM_plain_some (dt : PWDatum) : hkM .plain (some dt) = pure (some (dt, false)) := rfl
theorem hkM_proj_some (dt : PWDatum) : hkM .proj (some dt) = pure (some (dt, true)) := rfl

theorem hkM_outer_some (lps : List Handle) (us : Handle) (dt : PWDatum) :
    hkM (.outer lps us) (some dt) =
      (Red.lsView us >>= fun l => pure (some (dt.addSub (lps, l), false))) := rfl

theorem ikM_some_some (lps : List Handle) (us u : Handle) :
    ikM (some (lps, us)) (some u) = (Red.lsView us >>= fun l => pure (some (.lvl u [(lps, l)]))) := rfl

/-- **The class step on a datum that is not of class 2**: the datum's own `PropWhen`, the state as it was. -/
theorem pwOfDatum_plain {σ : RState} {u : Handle} {l : Level}
    {subs : List (List Handle × List Handle)} (hd : σ.store.decodeL u = some l)
    (h2 : PropWhen.isClass2 (Level.zeronessOf l) = false) :
    pwOfDatumHF2 (.lvl u subs) σ = .ok (Level.zeronessOf l, σ) := by
  rw [pwOfDatum_lvl, bind_run (decLH_run hd), h2]
  rfl

/-- The inner substitution's level list reads (the `r9` side of `InOK`, as `OutOK.lsView` for `r8`). -/
theorem inn_lsView {fe : EnvV} {σ : RState} {inn : Option (List Handle × Handle)} {r9 : BitVec 64}
    (h : InOK fe σ inn r9) : ∀ lps us, inn = some (lps, us) → (σ.store.viewLs? us).isSome := by
  cases inn with
  | none => intro _ _ he; exact absurd he (by simp)
  | some p =>
    obtain ⟨lps, us⟩ := p
    intro lps' us' he
    cases he
    obtain ⟨_, _, _, _, _, _, _, _, _, _, vs, hv, -⟩ := h
    exact Option.isSome_iff_exists.mpr ⟨vs, hv⟩

/-- The inner substitution of `prop_pw`'s datum, read from the store. -/
def innOf (σ : RState) (inn : Option (List Handle × Handle)) : List (List Handle × List Handle) :=
  match inn with
  | none => []
  | some (lps, us) => [(lps, (σ.store.viewLs? us).getD [])]

/-- The outer substitution of `prop_pw`'s datum, read from the store. -/
def outOf (σ : RState) (md : Mode) : List (List Handle × List Handle) :=
  match md with
  | .outer lps us => [(lps, (σ.store.viewLs? us).getD [])]
  | _ => []

/-- **The substitution list of the datum at `prop_pw__c2`**: the inner one first, then the outer one, in the
order the text runs `prop_pw_lsub` in. -/
def subsOf (σ : RState) (inn : Option (List Handle × Handle)) (md : Mode) :
    List (List Handle × List Handle) := innOf σ inn ++ outOf σ md

theorem subsOf_plain (σ : RState) (inn : Option (List Handle × Handle)) :
    subsOf σ inn .plain = innOf σ inn := by
  cases inn with
  | none => rfl
  | some p => obtain ⟨lps, us⟩ := p; rfl

theorem subsOf_proj (σ : RState) (inn : Option (List Handle × Handle)) :
    subsOf σ inn .proj = innOf σ inn := by
  cases inn with
  | none => rfl
  | some p => obtain ⟨lps, us⟩ := p; rfl

theorem subsOf_outer (σ : RState) (inn : Option (List Handle × Handle)) (lps : List Handle)
    (us : Handle) :
    subsOf σ inn (.outer lps us) = innOf σ inn ++ [(lps, (σ.store.viewLs? us).getD [])] := rfl

theorem cls_step {σ : RState} {u : Handle} {inn : Option (List Handle × Handle)} {md : Mode} :
    (∀ lps us, inn = some (lps, us) → (σ.store.viewLs? us).isSome) →
    (∀ lps us, md = .outer lps us → (σ.store.viewLs? us).isSome) →
    (ikM inn (some u) >>= HK md) σ =
      (pwOfDatumHF2 (.lvl u (subsOf σ inn md)) >>= fun pw =>
        pure (match md with | .proj => (if pw.isNever then some pw else none) | _ => some pw)) σ := by
  intro hin hmd
  have hik : ikM inn (some u) σ = .ok (some (.lvl u (innOf σ inn)), σ) := by
    cases inn with
    | none => rfl
    | some p =>
      obtain ⟨lps, us⟩ := p
      obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (hin lps us rfl)
      have hls' : (σ.store.viewLs? us).getD [] = ls := by rw [hls]; rfl
      rw [ikM_some_some, bind_run (lsView_run hls)]
      simp only [innOf, hls']
      rfl
  rw [bind_run hik]
  cases md with
  | plain =>
    rw [HK_eq, bind_run (σ' := σ) (by rw [hkM_plain_some]; rfl), tailP_some, subsOf_plain]
    first | rfl | simp
  | proj =>
    rw [HK_eq, bind_run (σ' := σ) (by rw [hkM_proj_some]; rfl), tailP_some, subsOf_proj]
    first | rfl | simp
  | outer lps us =>
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (hmd lps us rfl)
    have hls' : (σ.store.viewLs? us).getD [] = ls := by rw [hls]; rfl
    have hh : hkM (.outer lps us) (some (PWDatum.lvl u (innOf σ inn))) σ
        = .ok (some (PWDatum.lvl u (innOf σ inn ++ [(lps, (σ.store.viewLs? us).getD [])]), false), σ) := by
      rw [hkM_outer_some, bind_run (lsView_run hls), hls']
      rfl
    rw [HK_eq, bind_run hh, tailP_some, subsOf_outer]
    first | rfl | simp

/-- **A level node of the store**: its first three units lie in the arena and its header unit's low
byte is the tag of its level's constructor. -/
theorem lvl_node {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {u : Handle} {l : Level}
    (hd : st.decodeL u = some l) :
    u + 3 ≤ img.us.length ∧ (BitVec.setWidth 8 (img.us.getD u 0#32)).toNat = ltag l := by
  have hvv : ∃ nv : NodeL, st.viewL? u = some nv ∧ tagOf (.l nv) = ltag l := by
    cases l with
    | zero => exact ⟨.zero, ConLecheX86.Link.decodeL_inv hd, rfl⟩
    | succ a => obtain ⟨a', hv, -, -⟩ := ConLecheX86.Link.decodeL_inv hd; exact ⟨_, hv, rfl⟩
    | max a b => obtain ⟨a', b', hv, -, -, -, -⟩ := ConLecheX86.Link.decodeL_inv hd; exact ⟨_, hv, rfl⟩
    | imax a b => obtain ⟨a', b', hv, -, -, -, -⟩ := ConLecheX86.Link.decodeL_inv hd; exact ⟨_, hv, rfl⟩
    | param n => obtain ⟨n', hv, -, -⟩ := ConLecheX86.Link.decodeL_inv hd; exact ⟨_, hv, rfl⟩
  obtain ⟨nv, hv, ht⟩ := hvv
  obtain ⟨hlen, htag, -⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hok.wf2 hok.arena hv
  refine ⟨Nat.le_trans (Nat.add_le_add_left (by decide : (3 : Nat) ≤ 6) u) hlen, ?_⟩
  rw [← ht, ← htag, ← sw32_toNat, tag32u]

/-- `movzbl` of a tag byte against a literal, taken. -/
theorem tag32_of {w : BitVec 32} {c : BitVec 32} (h : BitVec.setWidth 32 (BitVec.setWidth 8 w) = c) :
    (BitVec.setWidth 8 w).toNat = c.toNat := by
  rw [← h, sw32_toNat]

end R5L

/-- **`prop_pw__res_sort`**: the residual is `sort u`, and the region reads the class of `zeronessOf u` —
from the level node's tag where the tag settles it (`succ` is `never`, `zero` is `ifAllZero []`, `param` is
of class 2), and by a call to `lvl_zeroness` otherwise. -/
theorem r_resSort {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee u : Handle) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat)
    (hnd : 256 ≤ nd)
    (hz : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.resSort ee u inn md φc) := by
  xenter hk
  obtain ⟨hhot, hsi, hv, hout, hin, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  obtain ⟨hdl, hu32, -⟩ := viewE_sort hrep.1 hv
  obtain ⟨-, hflS, -, -, -⟩ := live_facts2 hrep.1 hv
  have hu2 : x.x.img.us.getD (ee + 2) 0 = BitVec.ofNat 32 u := (u64At_pack hflS hu32 (by decide)).1
  obtain ⟨l, hdec⟩ := Option.isSome_iff_exists.mp hdl
  obtain ⟨hulen, hutag⟩ := R5L.lvl_node hrep.1 hdec
  have hlive : LiveE x.σ.store ee := by
    show (x.σ.store.viewE? ee).isSome = true
    simp [hv]
  have he32 : ee < 2 ^ 32 := hlive.lt32 hrep.1.wf
  have hspan : ee + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  have hsprsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hareas : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsprsp]; exact harea
  have halt : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsprsp]; exact hal
  have h32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsprsp]; omega
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 :=
    rsp_sub8_toNat _ (by omega)
  have hr16 : (s.regs.rsp.toBitVec - 8#64 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    rw [rsp_sub8_toNat _ (by rw [hr8]; omega), hr8]
    omega
  have h8a : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have h24a : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have h24f : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 :=
    FormerSortLoop.sub24_toNat (by omega)
  have halc : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by rw [h24f]; omega
  have hlo8c : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by rw [h24f]; omega
  have hareac : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) :=
    (hareas.below (n := 24) h24a).below (n := 8) hlo8c
  have hdiu : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat = u :=
    ldU hsi hu2 hu32
  have hrdiu : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat % 2 ^ 32 = u := by
    rw [hdiu]
    simp only [handle_eq] at hu32 ⊢
    omega
  have hdlt : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat
      < x.x.img.us.length := by
    rw [hdiu]
    simp only [handle_eq] at hulen ⊢
    omega
  simp only [handle_eq] at he32 hspan hsi
  have hslt2 : s.regs.rsi.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    rename_i htg
    rw [hdiu] at htg
    have ht : R5L.ltag l = 17 := by rw [← hutag]; exact R5L.tag32_of htg
    have hz0 : Level.zeronessOf l = .never := R5L.zeroness_of_tag17 ht
    have hnev : Goal (KView.withEnv W) x = .ok (some .never, x.σ) := by
      rw [hinv, R5L.cls_step (R5L.inn_lsView hin) (OutOK.lsView hout),
        bind_run (R5L.pwOfDatum_plain hdec (by rw [hz0]; exact R5L.isClass2_never)), hz0]
      cases md with
      | plain => rfl
      | proj => first | rfl | (simp only [R5L.isNever_never, ite_true]; rfl)
      | outer lps us => rfl
    xcut (.r1 φc)
    · refine ⟨?_, OutOK.key hout⟩
      exact ⟨⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩, hnev⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · first | (simp only [ph]; omega) | (simp only [cuts, ph]; omega)
  ·
    rename_i h17 htg
    rw [hdiu] at htg
    have ht : R5L.ltag l = 16 := by rw [← hutag]; exact R5L.tag32_of htg
    have hz0 : Level.zeronessOf l = .ifAllZero [] := R5L.zeroness_of_tag16 ht
    xcut (.c1 (.ifAllZero []) md φc)
    · refine ⟨⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩,
        R5L.isClass2_nil, R5L.isNever_nil, R5L.isProp_nil, hout, ?_⟩
      rw [hinv, R5L.cls_step (R5L.inn_lsView hin) (OutOK.lsView hout),
        bind_run (R5L.pwOfDatum_plain hdec (by rw [hz0]; exact R5L.isClass2_nil)), hz0]
      cases md with
      | plain => rfl
      | proj => first | rfl | (simp only [R5L.isNever_nil, ite_false]; rfl)
      | outer lps us => rfl
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · first | (simp only [ph]; omega) | (simp only [cuts, ph]; omega)
  ·
    rename_i h17 h16 htg
    rw [hdiu] at htg
    have ht : R5L.ltag l = 20 := by rw [← hutag]; exact R5L.tag32_of htg
    have hc2 : PropWhen.isClass2 (Level.zeronessOf l) = true := R5L.class2_of_tag20 ht
    xcut (.c2 u (R5L.subsOf x.σ inn md) md inn φc)
    · refine ⟨⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩,
        hdiu, hu32, hdl, hout, hin, ?_, ?_,
        by first | rfl | simp [R5L.subsOf, R5L.innOf, R5L.outOf, subsOf]⟩
      · rw [hinv]
        exact R5L.cls_step (R5L.inn_lsView hin) (OutOK.lsView hout)
      · intro l' hl'
        rw [hdec] at hl'
        obtain rfl := Option.some.inj hl'
        exact hc2
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · first | (simp only [ph]; omega) | (simp only [cuts, ph]; omega)
  ·
    obtain ⟨hsr, hsw⟩ := hareas.guard (slack := 24) h24a
    rw [← hsp, R5L.peel24 h24a]
    xrun hk
    xnormt
    refine ConLecheX86.F2.Prove.F7.wpS_callZeroness (KView.withEnv W) (F := ?F) (by xtgt) hz x x.x x.σ φc emp u l
      ?hmemz ?h14z ?h15z ?hrdiz
      hdec hrep.1 hlim hacc ?hareaz ?hlo8z ?halz ?hdfz ?hretz ?hendz
    case hmemz =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      simp only [hS', hB']
      xent
    case h14z => exact hS'.symm
    case h15z => exact hB'.symm
    case hrdiz => exact hrdiu
    case hareaz => exact hareac
    case hlo8z => exact hlo8c
    case halz => exact halc
    case hdfz => first | rfl | exact hdf
    case hendz =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (pw_end W hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (end_any hm' (by xent))))
    case hretz =>
    intro s1 hans
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    simp only [hS', hB']
    simp only [afterCall] at hans
    xrun hk
    ·
      rename_i hcond
      rw [hans, R5L.zlow] at hcond
      rcases R5L.zclass_cases l with ⟨hc, hz0⟩ | ⟨hc, hz0⟩ | ⟨hc, hz0⟩
      · have hnev : Goal (KView.withEnv W) x = .ok (some .never, x.σ) := by
          rw [hinv, R5L.cls_step (R5L.inn_lsView hin) (OutOK.lsView hout),
            bind_run (R5L.pwOfDatum_plain hdec (by rw [hz0]; exact R5L.isClass2_never)), hz0]
          cases md with
          | plain => rfl
          | proj => first | rfl | (simp only [R5L.isNever_never, ite_true]; rfl)
          | outer lps us => rfl
        xcut (.r1 φc)
        · refine ⟨?_, OutOK.key hout⟩
          exact ⟨⟨hsp, by first | rfl | exact hdf, by first | exact hkept | assumption,
            by first | exact hsaved | assumption, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc,
            hφc⟩, hnev⟩
        · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
          simp only [hS', hB']
          rw [← hsp, R5L.peel24 h24a]
          xsep hm
        · first | (simp only [ph]; omega) | (simp only [cuts, ph]; omega)
      · rw [hc] at hcond; exact absurd hcond (by decide)
      · rw [hc] at hcond; exact absurd hcond (by decide)
    ·
      rename_i hc0 hc1
      rw [hans, R5L.zlow] at hc0 hc1
      rcases R5L.zclass_cases l with ⟨hc, hz0⟩ | ⟨hc, hz0⟩ | ⟨hc, hc2⟩
      · rw [hc] at hc0; exact absurd hc0 (by decide)
      · rw [hc] at hc1; exact absurd hc1 (by decide)
      · xcut (.c2 u (R5L.subsOf x.σ inn md) md inn φc)
        · refine ⟨⟨hsp, by first | rfl | exact hdf, by first | exact hkept | assumption,
            by first | exact hsaved | assumption, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc,
            hφc⟩, hdiu, hu32, hdl, hout, hin, ?_, ?_,
            by first | rfl | simp [R5L.subsOf, R5L.innOf, R5L.outOf, subsOf]⟩
          · rw [hinv]
            exact R5L.cls_step (R5L.inn_lsView hin) (OutOK.lsView hout)
          · intro l' hl'
            rw [hdec] at hl'
            obtain rfl := Option.some.inj hl'
            exact hc2
        · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
          simp only [hS', hB']
          rw [← hsp, R5L.peel24 h24a]
          xsep hm
        · first | (simp only [ph]; omega) | (simp only [cuts, ph]; omega)
    ·
      rename_i hc0 hc1
      rw [hans, R5L.zlow] at hc0 hc1
      rcases R5L.zclass_cases l with ⟨hc, hz0⟩ | ⟨hc, hz0⟩ | ⟨hc, hz0⟩
      · rw [hc] at hc0; exact absurd hc0 (by decide)
      · xcut (.c1 (.ifAllZero []) md φc)
        · refine ⟨⟨hsp, by first | rfl | exact hdf, by first | exact hkept | assumption,
            by first | exact hsaved | assumption, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc,
            hφc⟩, R5L.isClass2_nil, R5L.isNever_nil, R5L.isProp_nil, hout, ?_⟩
          rw [hinv, R5L.cls_step (R5L.inn_lsView hin) (OutOK.lsView hout),
            bind_run (R5L.pwOfDatum_plain hdec (by rw [hz0]; exact R5L.isClass2_nil)), hz0]
          cases md with
          | plain => rfl
          | proj => first | rfl | (simp only [R5L.isNever_nil, ite_false]; rfl)
          | outer lps us => rfl
        · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
          simp only [hS', hB']
          rw [← hsp, R5L.peel24 h24a]
          xsep hm
        · first | (simp only [ph]; omega) | (simp only [cuts, ph]; omega)
      · rw [hc] at hc1; exact absurd hc1 (by decide)

end ConLecheX86.F2.Prove.F7.Pw164
