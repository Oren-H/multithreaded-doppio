import ConLecheX86.F2.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.Head.ArmBase
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

set_option maxHeartbeats 3200000 in
/-- The peel loop's first tests: a λ with binders left goes to `peel_l`, else the end. -/
theorem r_peel {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32)) (tb i : Nat)
    (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.peel σ x φ m P cur ws tb i) := by
  revert m; intro mf
  xenterE hk
  obtain ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, rfl, hyφ, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx, hcur, hφm, hdi, hsi, hcx, h13, hi1, hiw,
    htb, hws, hsh⟩ := hpre
  clear hmem
  refine wpS_exists (fun l => ?_)
  refine wpS_pure_and (fun h16 => ?_)
  refine wpS_pure_and (fun h24 => ?_)
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hwf := hrep.1.wf
  have htb32 : tb < 2 ^ 32 := htb.lt32 hwf
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? tb).isSome = true from htb)
  obtain ⟨htag, hfl, htb2, htbe, -⟩ := live_facts2 hrep.1 htv
  have hup := Node.units_pos (Node.e tv)
  have hB1 : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact hacc.1.2.1
  have hdil : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  have hd2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by have := live_units3 hrep.1 htv; lia
  simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  have hcx64 : ws.length < 2 ^ 64 := by rw [← hcx]; exact s.regs.rcx.toBitVec.isLt
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  xrun hk
  ·
    rename_i hrc
    have hiq : i = ws.length := by
      have := congrArg BitVec.toNat hrc; rw [hsi, hcx] at this; exact this
    xcut (.pend σ x φ mf P cur ws tb i)
    · exact ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp,
        hsppk, hP120, rfl, hyφ, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx,
        hcur, hφm, hdi, hsi, hcx, h13, hi1, hiw, htb, hws, hsh, Or.inl hiq⟩
    · refine ⟨l, h16, h24, ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · simp only [fuelOf, rank]; lia
  ·
    rename_i hne h6n
    rw [hdi] at h6n
    have hnl := notlam_of_tag (tag8u_ne htag (by decide) h6n)
    have hiw' : i ≠ ws.length := by
      intro he
      have : s.regs.rsi.toBitVec = s.regs.rcx.toBitVec := BitVec.eq_of_toNat_eq (by rw [hsi, hcx, he])
      rw [this] at hne; simp at hne
    have hlt : i < ws.length := by lia
    xcut (.pend σ x φ mf P cur ws tb i)
    · exact ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp,
        hsppk, hP120, rfl, hyφ, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx,
        hcur, hφm, hdi, hsi, hcx, h13, hi1, hiw, htb, hws, hsh, Or.inr ⟨hlt, tv, htv, hnl⟩⟩
    · refine ⟨l, h16, h24, ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · simp only [fuelOf, rank]; lia
  ·
    rename_i hne h6
    rw [hdi] at h6
    have hte := tag8u_eq htag (by decide) h6
    obtain ⟨ty, body, rfl⟩ := lam_of_tag hte
    have hiw' : i ≠ ws.length := by
      intro he
      have : s.regs.rsi.toBitVec = s.regs.rcx.toBitVec := BitVec.eq_of_toNat_eq (by rw [hsi, hcx, he])
      rw [this] at hne; simp at hne
    have hlt : i < ws.length := by lia
    xcut (.peel_l σ x φ mf P cur ws tb i)
    · exact ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp,
        hsppk, hP120, rfl, hyφ, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx,
        hcur, hφm, hdi, hsi, hcx, h13, hi1, hlt, htb, hws, hsh, ty, body, htv⟩
    · refine ⟨l, h16, h24, ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · simp only [fuelOf, rank]; lia

set_option maxHeartbeats 3200000 in
/-- The peel loop's head: one binder (the body, `i + 1`), then the tests again: a λ with binders left goes back to
`peel_l`, else the end. -/
theorem r_peel_l {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32)) (tb i : Nat)
    (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.peel_l σ x φ m P cur ws tb i) := by
  revert m; intro mf
  xenterE hk
  obtain ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, rfl, hyφ, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx, hcur, hφm, hdi, hsi, hcx, h13, hi1,
    hlt, htb, hws, hsh, ty, body, htv⟩ := hpre
  clear hmem
  refine wpS_exists (fun l => ?_)
  refine wpS_pure_and (fun h16 => ?_)
  refine wpS_pure_and (fun h24 => ?_)
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hwf := hrep.1.wf
  have htb32 : tb < 2 ^ 32 := htb.lt32 hwf
  obtain ⟨htag, hfl, htb2, htbe, -⟩ := live_facts2 hrep.1 htv
  have hup := Node.units_pos (Node.e (.lam ty body))
  have hB1 : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact hacc.1.2.1
  have hdil : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  have hd2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by have := live_units3 hrep.1 htv; lia
  simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  have hcx64 : ws.length < 2 ^ 64 := by rw [← hcx]; exact s.regs.rcx.toBitVec.isLt
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  obtain ⟨hlty, hlb⟩ := lam_kids_live hwf htv
  have hdi1 := lam_body_unit hrep.1 htv hdi
  obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? body).isSome = true from hlb)
  obtain ⟨htagb, -, -, -, -⟩ := live_facts2 hrep.1 hbv
  have hbu3 := live_units3 hrep.1 hbv
  have hdil1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < x.img.us.length := by
    rw [hdi1]; lia
  have hmod1 := hmod.trans (peelRest_step hlt htv)
  xrun hk
  ·
    rename_i hrc
    have hiq : i + 1 = ws.length := by
      have := congrArg BitVec.toNat hrc
      rw [BitVec.toNat_add, hsi, hcx] at this; simp only [BitVec.toNat_ofNat] at this; lia
    xcut (.pend σ x φ mf P cur ws body (i + 1))
    · refine ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp,
        hsppk, hP120, rfl, hyφ, hφy, hpk0, hmod1, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx,
        hcur, hφm, hdi1, ?_, hcx, h13, trivial, by lia, hlb, hws, hsh, Or.inl hiq⟩
      rw [BitVec.toNat_add, hsi]; simp only [BitVec.toNat_ofNat]; lia
    · refine ⟨l, h16, h24, ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · simp only [fuelOf, rank]; lia
  ·
    rename_i hne h6
    rw [hdi1] at h6
    have hte := tag8u_eq htagb (by decide) h6
    obtain ⟨ty2, body2, rfl⟩ := lam_of_tag hte
    have hiw' : i + 1 ≠ ws.length := by
      intro he
      have : s.regs.rsi.toBitVec + 1#64 = s.regs.rcx.toBitVec := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, hsi, hcx, ← he]; simp only [BitVec.toNat_ofNat]; lia)
      rw [this] at hne; simp at hne
    have hlt1 : i + 1 < ws.length := by lia
    xcut (.peel_l σ x φ mf P cur ws body (i + 1))
    · refine ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp,
        hsppk, hP120, rfl, hyφ, hφy, hpk0, hmod1, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx,
        hcur, hφm, hdi1, ?_, hcx, h13, trivial, hlt1, hlb, hws, hsh, ty2, body2, hbv⟩
      rw [BitVec.toNat_add, hsi]; simp only [BitVec.toNat_ofNat]; lia
    · refine ⟨l, h16, h24, ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · simp only [fuelOf, rank]; lia
  ·
    rename_i hne h6n
    rw [hdi1] at h6n
    have hnl := notlam_of_tag (tag8u_ne htagb (by decide) h6n)
    have hiw' : i + 1 ≠ ws.length := by
      intro he
      have : s.regs.rsi.toBitVec + 1#64 = s.regs.rcx.toBitVec := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, hsi, hcx, ← he]; simp only [BitVec.toNat_ofNat]; lia)
      rw [this] at hne; simp at hne
    have hlt1 : i + 1 < ws.length := by lia
    xcut (.pend σ x φ mf P cur ws body (i + 1))
    · refine ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp,
        hsppk, hP120, rfl, hyφ, hφy, hpk0, hmod1, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx,
        hcur, hφm, hdi1, ?_, hcx, h13, trivial, by lia, hlb, hws, hsh, Or.inr ⟨hlt1, bv, hbv, hnl⟩⟩
      rw [BitVec.toNat_add, hsi]; simp only [BitVec.toNat_ofNat]; lia
    · refine ⟨l, h16, h24, ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · simp only [fuelOf, rank]; lia

set_option maxHeartbeats 3200000 in
theorem r_pend {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32)) (tb i : Nat)
    (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.pend σ x φ m P cur ws tb i) := by
  revert m; intro mf
  xenterE hk
  obtain ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, rfl, hyφ, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx, hcur, hφm, hdi, hsi, hcx, h13, hi1, hiw,
    htb, hws, hsh, hend⟩ := hpre
  clear hmem
  refine wpS_exists (fun l => ?_)
  refine wpS_pure_and (fun h16 => ?_)
  refine wpS_pure_and (fun h24 => ?_)
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hwf := hrep.1.wf
  have htb32 : tb < 2 ^ 32 := htb.lt32 hwf
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? tb).isSome = true from htb)
  obtain ⟨htag, hfl, htb2, htbe, -⟩ := live_facts2 hrep.1 htv
  have hup := Node.units_pos (Node.e tv)
  have hB1 : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact hacc.1.2.1
  have hdil : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  have hd2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by have := live_units3 hrep.1 htv; lia
  simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  have hcx64 : ws.length < 2 ^ 64 := by rw [← hcx]; exact s.regs.rcx.toBitVec.isLt
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hbsz : bufSz ws.length < 2 ^ 64 := h24 ▸ l.w24.isLt
  have hnw := buf_nowrap hbsz hsppk
  have h4 := bufSz_ge ws.length
  have hpkN := pk_toNat t P hP120
  have hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 i := BitVec.eq_of_toNat_eq (by rw [hsi, BitVec.toNat_ofNat]; lia)
  have htopr : s.regs.r13.toBitVec + s.regs.rsi.toBitVec * 4#64 =
      pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i) := by rw [h13, mul4_eq hsi]
  have hti : (ws.take i).length = i := by rw [List.length_take]; lia
  have hxc : RangeA.xcells ⟨tb, pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩ =
      ConLecheX86.Prove.Store.pointsToWords32 (pk t P - BitVec.ofNat 64 (bufSz ws.length)) (ws.take i) := by
    simp only [RangeA.xcells, hti, BitVec.add_sub_cancel]
  have hsplit := p32_take_drop (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws i
  have hbuflo : y.lo.toNat + N.nrr + 128 ≤ (pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat + 120 := by
    have := H.hnrr; lia
  have hbuflo2 : y.lo.toNat + N.nm + 128 ≤ (pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat + 120 := by
    have := H.hnm; lia
  have hpklt := (pk t P).isLt
  have hm16 := bufSz_mod ws.length
  have hw24 : l.w24 = BitVec.ofNat 64 (bufSz ws.length) :=
    BitVec.eq_of_toNat_eq (by rw [h24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsz])
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? cur).isSome = true from hcur.live)
  have hbxl : s.regs.rbx.toBitVec.toNat < x.img.us.length := by have := live_units3 hrep.1 hcv; lia
  have hlbr : (BitVec.setWidth 16 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)).toNat = σ.store.lbr cur := by
    obtain ⟨g1, g2⟩ := ConLecheX86.F2.Prove.Head.nodeLbr hrep.1 hcv
    rw [hbx, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, g1, Nat.mod_eq_of_lt g2]
  have hclosed : BitVec.setWidth 16 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16) = 0#16 → ∀ v ∈ ws.take i, σ.store.lbr v.toNat = 0 := by
    intro h0 v hv
    refine hsh ?_ v (List.mem_of_mem_take hv)
    obtain ⟨g1, g2⟩ := ConLecheX86.F2.Prove.Head.nodeLbr hrep.1 hcv
    have h1 := congrArg BitVec.toNat h0
    rw [hbx, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, g1, Nat.mod_eq_of_lt g2] at h1
    exact h1
  rw [hsplit]
  let q : KArgs (KView.withEnv W) RangeA := ⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim,
    ⟨tb, pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩⟩
  let fr : SepProp := ConLecheX86.Prove.Store.pointsToWords32 (pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * (ws.take i).length)) (ws.drop i) ∗
    (memRegion (pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * ws.length)) (bufSz ws.length - 4 * ws.length) ∗
      (Fr L.r ra t y.a.d y.a.f { l with w56 := s.regs.rsi.toBitVec } P ∗ R))
  have hput : ∀ (s' : MachineData) (v1 : Handle) (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 : Nat),
      s'.regs.rsp = s.regs.rsp → s'.regs.rbp = s.regs.rbp → s'.regs.rbx = s.regs.rbx → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → s'.df = false → s'.regs.rax.toBitVec.toNat = v1 → LiveE σ1.store v1 →
      askBetaHF2 cur tb (((ws.take i).map BitVec.toNat).toArray) 0 (ws.take i).length σ = .ok (v1, σ1) →
      KRep (KView.withEnv W) y.fe x1 σ1 → KGeom (KView.withEnv W) x x1 → σ.store.Ext σ1.store → φ1 ≤ φ → KPadsKept σ.store σ1.store x.img x1.img →
      ExitS (fun a s'' => Runs a s'' ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) (fuelOf (Cut.pend σ x φ mf P cur ws tb i) * 2 ^ 66 + rank (Cut.pend σ x φ mf P cur ws tb i))))
        (Kraken.Labels.label! "whnf_core__beta_put") s'
        (SepProp.Satisfies (KAt (KView.withEnv W) q x1 φ1 (RangeA.xcells q.a) s.regs.rsp.toBitVec fr)) := by
    intro s' v1 σ1 x1 φ1 e1 e2 e3 e4 e5 e6 e7 e8 hr1 hl1 hm1' hrep1 hgeo1 hext1 hφ1' hext1_pk
    refine exit_runs (fun m0 hm0 => ?_)
    simp only [KAt] at hm0
    rw [hxc] at hm0
    have hinst := askBeta_take hiw hm1'
    have hwf1 := hrep1.1.wf
    have hv132 : v1 < 2 ^ 32 := hl1.lt32 hwf1
    xgoto hk hm0
    refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst { s' with
        regs := { s'.regs with rsp := s.regs.rsp, rbp := s.regs.rbp, rbx := s.regs.rbx, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 }
        df := false } (by rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8]) ?_
    simp only [fr, Fr, LocCells, q]
    rw [← hbp]
    rcases hend with hiq | ⟨hlt, tv', htv', hnl⟩
    ·
      xrun hk
      ·
        rename_i hne2
        exfalso
        have : s.regs.rsi.toBitVec = l.w16 := BitVec.eq_of_toNat_eq (by rw [hsi, h16, hiq])
        rw [this] at hne2; simp at hne2
      ·
        xcut (.contk σ1 x1 φ1 mf P cur v1)
        · refine ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, ?_, hbp, h12, h14, h15, rfl, hkept, ?_, ?_,
            Nat.le_refl _, hP120, rfl, hyφ, by lia,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hpk0 hext1_pk, hmod.trans (peelRest_end hiq hinst), hrep1, hgeo.trans hgeo1,
            hext.trans hext1, hacc.of_geom hgeo1, fun p hp => (hlive p hp).ext hext1, hcP⟩, hbx, hr1,
            hcur.ext hext1, hl1, by lia⟩
          · show l.w24 + s.regs.rsp.toBitVec = pk t P
            rw [hw24, hsp, BitVec.add_comm, BitVec.sub_add_cancel]
          · lia
          · lia
        · refine ⟨{ l with w56 := s.regs.rsi.toBitVec }, ?_⟩
          have hlo2 : y.lo.toNat + bufSz ws.length ≤ (pk t P).toNat := by lia
          rw [memRegion_split_below hlo2]
          have hrs : s.regs.rsp.toBitVec.toNat - y.lo.toNat = (pk t P).toNat - bufSz ws.length - y.lo.toNat := by
            rw [hsp]; lia
          rw [hrs] at hm
          have hm2 := sat_swap hm
            (X := ConLecheX86.Prove.Store.pointsToWords32 (pk t P - BitVec.ofNat 64 (bufSz ws.length)) (ws.take i) ∗
              (ConLecheX86.Prove.Store.pointsToWords32 (pk t P - BitVec.ofNat 64 (bufSz ws.length) +
                  BitVec.ofNat 64 (4 * (ws.take i).length)) (ws.drop i) ∗
                memRegion (pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * ws.length))
                  (bufSz ws.length - 4 * ws.length)))
            (Rst := Fr L.r ra t y.a.d y.a.f { l with w56 := s.regs.rsi.toBitVec } P ∗
              (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗
                memRegion y.lo ((pk t P).toNat - bufSz ws.length - y.lo.toNat)) ∗ R)
            (by
              simp only [Fr, LocCells]
              rw [← hbp]
              xent)
            (buf_pieces_region h4 (by lia))
          xsep hm2
        · simp only [fuelOf, rank]; lia
    ·
      xrun hk
      ·
        rename_i hne2
        wcallK2 H.mkn with (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim,
          ⟨v1, pk t P - BitVec.ofNat 64 (bufSz ws.length), ws, i, ws.length⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MA)
          (frame := F2)
        case hmem =>
          simp only [KAt, MA.xcells]
          rw [hsplit]
          simp only [hsp]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs =>
          refine ⟨?_, ?_, ?_, ?_, Nat.le_of_lt hlt, Nat.le_refl _,
            show (pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat + 4 * ws.length < 2 ^ 64 by lia, hl1,
            fun v hv => (hws v hv).ext hext1⟩
          all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
          · exact zx32 hr1 hv132
          · exact h13
          · exact hsi
          · exact h16
        case hrep => exact hrep1
        case hn => show φ1 ≤ fuelTop; lia
        case htop => show φ1 ≤ fuelTop; lia
        case hlo => exact hlo
        case hneed => show y.lo.toNat + N.nm + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; lia
        case hacc => exact hacc.of_geom hgeo1
        case hxacc =>
          show RdOK (pk t P - BitVec.ofNat 64 (bufSz ws.length)) (4 * ws.length)
          exact stack_rd harea (by lia) (by lia)
        case harea =>
          show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
          rw [hsp]
          refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by lia)] <;> lia
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hsp16
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
        case hret =>
          intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          have hm2' : Red.mkAppRangeF2 v1 (hs ws) i ws.length σ1 = .ok (v2, σ2) := hm2
          obtain ⟨hr2, hl2⟩ := hres2
          have hφ2' : φ2 ≤ φ1 := hφ2
          simp only [KAt, MA.xcells]
          xrun hk
          xcut (.contk σ2 x2 φ2 mf P cur v2)
          · refine ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, ?_, hbp, h12, h14, h15, rfl, hkept, ?_, ?_,
              Nat.le_refl _, hP120, rfl, hyφ, by lia,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext.trans hext1) hext2 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hpk0 hext1_pk) hext2_pk,
              hmod.trans (peelRest_stop hlt htv' hnl hinst hm2'), hrep2,
              (hgeo.trans hgeo1).trans hgeo2, (hext.trans hext1).trans hext2, (hacc.of_geom hgeo1).of_geom hgeo2,
              fun p hp => ((hlive p hp).ext hext1).ext hext2, hcP⟩, hbx, hr2,
              (hcur.ext hext1).ext hext2, hl2, by lia⟩
            · show l.w24 + s.regs.rsp.toBitVec = pk t P
              rw [hw24, hsp, BitVec.add_comm, BitVec.sub_add_cancel]
            · lia
            · lia
          · refine ⟨{ l with w56 := s.regs.rsi.toBitVec }, ?_⟩
            have hlo2 : y.lo.toNat + bufSz ws.length ≤ (pk t P).toNat := by lia
            rw [memRegion_split_below hlo2]
            have hrs : s.regs.rsp.toBitVec.toNat - y.lo.toNat = (pk t P).toNat - bufSz ws.length - y.lo.toNat := by
              rw [hsp]; lia
            rw [hrs] at hm
            have hm3 := sat_swap hm
              (X := ConLecheX86.Prove.Store.pointsToWords32 (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws ∗
                memRegion (pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * ws.length))
                  (bufSz ws.length - 4 * ws.length))
              (Rst := Fr L.r ra t y.a.d y.a.f { l with w56 := s.regs.rsi.toBitVec } P ∗
                (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x2 ∗ KnotWords y.S y.lim φ2 y.e ∗
                  memRegion y.lo ((pk t P).toNat - bufSz ws.length - y.lo.toNat)) ∗ R)
              (by
                simp only [Fr, LocCells]
                rw [← hbp]
                xent)
              (buf_region' h4 (by lia))
            xsep hm3
          · simp only [fuelOf, rank]; lia
      ·
        rename_i heq2
        exfalso
        have h2 : s.regs.rsi.toBitVec.toNat = l.w16.toNat := congrArg BitVec.toNat heq2
        lia
  have hφt : φ ≤ fuelTop := by lia
  have hrc : RangeA.regs σ q.a (callEntry { s with regs := { s.regs with rcx := UInt64.ofBitVec 0#64, rdx := s.regs.rsi, rsi := UInt64.ofBitVec (s.regs.r13.toBitVec + s.regs.rsi.toBitVec * 4#64) } } 0).noMem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, decode_of_live hwf htb,
      fun v hv => decode_of_live hwf (hws v (List.mem_of_mem_take hv))⟩
    all_goals try simp only [callEntry, Reg64s.get64, Reg64s.set64]
    · exact hdi
    · exact htopr
    · rw [hti]; exact hsi
    · rfl
    · rw [hti, toNat_add_of_lt (by lia)]; lia
  have hxa : RangeA.xacc q.a := by
    show RdOK (pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i) -
      BitVec.ofNat 64 (4 * (ws.take i).length)) (4 * (ws.take i).length)
    rw [hti, BitVec.add_sub_cancel]
    exact stack_rd harea (by lia) (by lia)
  have hstk : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp]
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by lia)] <;> lia
  xrun hk stops ["whnf_core__beta_put"]
  ·
    rename_i h0
    have hl0 : σ.store.lbr cur = 0 := by rw [← hlbr, h0]; rfl
    wcallK2 H.irc with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim,
      ⟨tb, pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
    case F1 => exact fr
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hxc]
      simp only [fr, Fr, LocCells, hS, hB, hsp]
      rw [← hbp]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact ⟨hrc, hclosed h0, Or.inl rfl⟩
    case hrep => exact hrep
    case hn => exact hφt
    case htop => exact hφt
    case hlo => exact hlo
    case hneed => show y.lo.toNat + N.nrr + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; lia
    case hacc => exact hacc
    case hxacc => exact hxa
    case harea => exact hstk
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hsp16
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      xrun hk stops ["whnf_core__beta_put"]
      exact hput _ v1 σ1 x1 φ1 rfl rfl rfl rfl rfl rfl rfl rfl hres1.1 hres1.2 (askBeta_shut hl0 hm1) hrep1 hgeo1 hext1 hφ1 hext1_pk
  ·
    rename_i h0
    have hl1 : σ.store.lbr cur ≠ 0 := fun h => by
      have hw0 : BitVec.setWidth 16 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16) = 0#16 := BitVec.eq_of_toNat_eq (by rw [hlbr, h]; rfl)
      rw [hw0] at h0; exact absurd h0 (by decide)
    wcallK2 H.irr with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim,
      ⟨tb, pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
    case F1 => exact fr
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hxc]
      simp only [fr, Fr, LocCells, hS, hB, hsp]
      rw [← hbp]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact hrc
    case hrep => exact hrep
    case hn => exact hφt
    case htop => exact hφt
    case hlo => exact hlo
    case hneed => show y.lo.toNat + N.nrr + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; lia
    case hacc => exact hacc
    case hxacc => exact hxa
    case harea => exact hstk
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hsp16
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      xrun hk stops ["whnf_core__beta_put"]
      exact hput _ v1 σ1 x1 φ1 rfl rfl rfl rfl rfl rfl rfl rfl hres1.1 hres1.2 (askBeta_open hl1 hm1) hrep1 hgeo1 hext1 hφ1 hext1_pk

end ConLecheX86.F2.Prove.F7.WhnfCore
