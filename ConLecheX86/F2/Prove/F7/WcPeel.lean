import ConLecheX86.F2.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.F7.WcallK2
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
    htb, hws⟩ := hpre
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
  have hB1 : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact RdOK.of_wr hacc.1.2.1
  have hdil : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hd2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by have := live_units3 hrep.1 htv; omega
  simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  have hcx64 : ws.length < 2 ^ 64 := by rw [← hcx]; exact s.regs.rcx.toBitVec.isLt
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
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
        hcur, hφm, hdi, hsi, hcx, h13, hi1, hiw, htb, hws, Or.inl hiq⟩
    · refine ⟨l, h16, h24, ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · simp only [fuelOf, rank]; omega
  ·
    rename_i hne h6n
    rw [hdi] at h6n
    have hnl := notlam_of_tag (tag8u_ne htag (by decide) h6n)
    have hiw' : i ≠ ws.length := by
      intro he
      have : s.regs.rsi.toBitVec = s.regs.rcx.toBitVec := BitVec.eq_of_toNat_eq (by rw [hsi, hcx, he])
      rw [this] at hne; simp at hne
    have hlt : i < ws.length := by omega
    xcut (.pend σ x φ mf P cur ws tb i)
    · exact ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp,
        hsppk, hP120, rfl, hyφ, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx,
        hcur, hφm, hdi, hsi, hcx, h13, hi1, hiw, htb, hws, Or.inr ⟨hlt, tv, htv, hnl⟩⟩
    · refine ⟨l, h16, h24, ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · simp only [fuelOf, rank]; omega
  ·
    rename_i hne h6
    rw [hdi] at h6
    have hte := tag8u_eq htag (by decide) h6
    obtain ⟨ty, body, rfl⟩ := lam_of_tag hte
    have hiw' : i ≠ ws.length := by
      intro he
      have : s.regs.rsi.toBitVec = s.regs.rcx.toBitVec := BitVec.eq_of_toNat_eq (by rw [hsi, hcx, he])
      rw [this] at hne; simp at hne
    have hlt : i < ws.length := by omega
    xcut (.peel_l σ x φ mf P cur ws tb i)
    · exact ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp,
        hsppk, hP120, rfl, hyφ, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx,
        hcur, hφm, hdi, hsi, hcx, h13, hi1, hlt, htb, hws, ty, body, htv⟩
    · refine ⟨l, h16, h24, ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · simp only [fuelOf, rank]; omega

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
    hlt, htb, hws, ty, body, htv⟩ := hpre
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
  have hB1 : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact RdOK.of_wr hacc.1.2.1
  have hdil : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hd2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by have := live_units3 hrep.1 htv; omega
  simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  have hcx64 : ws.length < 2 ^ 64 := by rw [← hcx]; exact s.regs.rcx.toBitVec.isLt
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  obtain ⟨hlty, hlb⟩ := lam_kids_live hwf htv
  have hdi1 := lam_body_unit hrep.1 htv hdi
  obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? body).isSome = true from hlb)
  obtain ⟨htagb, -, -, -, -⟩ := live_facts2 hrep.1 hbv
  have hbu3 := live_units3 hrep.1 hbv
  have hdil1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < x.img.us.length := by
    rw [hdi1]; omega
  have hmod1 := hmod.trans (peelRest_step hlt htv)
  xrun hk
  ·
    rename_i hrc
    have hiq : i + 1 = ws.length := by
      have := congrArg BitVec.toNat hrc
      rw [BitVec.toNat_add, hsi, hcx] at this; simp only [BitVec.toNat_ofNat] at this; omega
    xcut (.pend σ x φ mf P cur ws body (i + 1))
    · refine ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp,
        hsppk, hP120, rfl, hyφ, hφy, hpk0, hmod1, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx,
        hcur, hφm, hdi1, ?_, hcx, h13, trivial, by omega, hlb, hws, Or.inl hiq⟩
      rw [BitVec.toNat_add, hsi]; simp only [BitVec.toNat_ofNat]; omega
    · refine ⟨l, h16, h24, ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · simp only [fuelOf, rank]; omega
  ·
    rename_i hne h6
    rw [hdi1] at h6
    have hte := tag8u_eq htagb (by decide) h6
    obtain ⟨ty2, body2, rfl⟩ := lam_of_tag hte
    have hiw' : i + 1 ≠ ws.length := by
      intro he
      have : s.regs.rsi.toBitVec + 1#64 = s.regs.rcx.toBitVec := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, hsi, hcx, ← he]; simp only [BitVec.toNat_ofNat]; omega)
      rw [this] at hne; simp at hne
    have hlt1 : i + 1 < ws.length := by omega
    xcut (.peel_l σ x φ mf P cur ws body (i + 1))
    · refine ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp,
        hsppk, hP120, rfl, hyφ, hφy, hpk0, hmod1, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx,
        hcur, hφm, hdi1, ?_, hcx, h13, trivial, hlt1, hlb, hws, ty2, body2, hbv⟩
      rw [BitVec.toNat_add, hsi]; simp only [BitVec.toNat_ofNat]; omega
    · refine ⟨l, h16, h24, ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · simp only [fuelOf, rank]; omega
  ·
    rename_i hne h6n
    rw [hdi1] at h6n
    have hnl := notlam_of_tag (tag8u_ne htagb (by decide) h6n)
    have hiw' : i + 1 ≠ ws.length := by
      intro he
      have : s.regs.rsi.toBitVec + 1#64 = s.regs.rcx.toBitVec := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, hsi, hcx, ← he]; simp only [BitVec.toNat_ofNat]; omega)
      rw [this] at hne; simp at hne
    have hlt1 : i + 1 < ws.length := by omega
    xcut (.pend σ x φ mf P cur ws body (i + 1))
    · refine ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp,
        hsppk, hP120, rfl, hyφ, hφy, hpk0, hmod1, hrep, hgeo, hext, hacc, hlive, hcP⟩, hbx,
        hcur, hφm, hdi1, ?_, hcx, h13, trivial, by omega, hlb, hws, Or.inr ⟨hlt1, bv, hbv, hnl⟩⟩
      rw [BitVec.toNat_add, hsi]; simp only [BitVec.toNat_ofNat]; omega
    · refine ⟨l, h16, h24, ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · simp only [fuelOf, rank]; omega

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
    htb, hws, hend⟩ := hpre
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
  have hB1 : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact RdOK.of_wr hacc.1.2.1
  have hdil : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hd2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by have := live_units3 hrep.1 htv; omega
  simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  have hcx64 : ws.length < 2 ^ 64 := by rw [← hcx]; exact s.regs.rcx.toBitVec.isLt
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  xrun hk
  rcases hend with hiq | ⟨hlt, tv', htv', hnl⟩
  ·
    have hbsz : bufSz ws.length < 2 ^ 64 := h24 ▸ l.w24.isLt
    have hnw := buf_nowrap hbsz hsppk
    have h4 := bufSz_ge ws.length
    have hpkN := pk_toNat t P hP120
    have hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 i := BitVec.eq_of_toNat_eq (by rw [hsi, BitVec.toNat_ofNat]; omega)
    have htopr : s.regs.r13.toBitVec + s.regs.rsi.toBitVec * 4#64 =
        pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i) := by rw [h13, mul4_eq hsi]
    have hti : (ws.take i).length = i := by rw [List.length_take]; omega
    have hxc : RangeA.xcells ⟨tb, pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩ =
        ConLecheX86.Prove.Store.pointsToWords32 (pk t P - BitVec.ofNat 64 (bufSz ws.length)) (ws.take i) := by
      simp only [RangeA.xcells, hti, BitVec.add_sub_cancel]
    have hsplit := p32_take_drop (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws i
    have hbuflo : y.lo.toNat + N.nrr + 128 ≤ (pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat + 120 := by
      have := H.hnrr; omega
    rw [hsplit]
    wcallK2 H.irr with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim,
      ⟨tb, pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hxc]
      simp only [hS, hB, hsp]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      refine ⟨?_, ?_, ?_, ?_, ?_, decode_of_live hwf htb,
        fun v hv => decode_of_live hwf (hws v (List.mem_of_mem_take hv))⟩
      all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
      · exact hdi
      · exact htopr
      · rw [hti]; exact hsi
      · rfl
      · rw [hti, toNat_add_of_lt (by omega)]; omega
    case hrep => exact hrep
    case hn => show φ ≤ fuelTop; omega
    case htop => show φ ≤ fuelTop; omega
    case hlo => exact hlo
    case hneed => show y.lo.toNat + N.nrr + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; omega
    case hacc => exact hacc
    case hxacc =>
      show RdOK (pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i) -
        BitVec.ofNat 64 (4 * (ws.take i).length)) (4 * (ws.take i).length)
      rw [hti, BitVec.add_sub_cancel]
      exact stack_rd harea (by omega) (by omega)
    case harea =>
      show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
      rw [hsp]
      refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hsp16
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hm1' : Red.instRevRangeF2 tb (((ws.take i).map BitVec.toNat).toArray) 0 (ws.take i).length 0 σ =
        .ok (v1, σ1) := hm1
      have hinst := inst_take hiw hm1'
      obtain ⟨hr1, hl1⟩ := hres1
      simp only [KAt]
      rw [hxc]
      xrun hk
      ·
        rename_i hne2
        exfalso
        have : s.regs.rsi.toBitVec = l.w16 := BitVec.eq_of_toNat_eq (by rw [hsi, h16, hiq])
        rw [this] at hne2; simp at hne2
      ·
        have hw24 : l.w24 = BitVec.ofNat 64 (bufSz ws.length) :=
          BitVec.eq_of_toNat_eq (by rw [h24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsz])
        have hm16 := bufSz_mod ws.length
        have hφ1' : φ1 ≤ φ := hφ1
        have hpklt := (pk t P).isLt
        xcut (.contk σ1 x1 φ1 mf P cur v1)
        · refine ⟨f, ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, ?_, hbp, h12, h14, h15, rfl, hkept, ?_, ?_,
            Nat.le_refl _, hP120, rfl, hyφ, by omega,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hpk0 hext1_pk, hmod.trans (peelRest_end hiq hinst), hrep1, hgeo.trans hgeo1,
            hext.trans hext1, hacc.of_geom hgeo1, fun p hp => (hlive p hp).ext hext1, hcP⟩, hbx, hr1,
            hcur.ext hext1, hl1, by omega⟩
          · show l.w24 + s.regs.rsp.toBitVec = pk t P
            rw [hw24, hsp, BitVec.add_comm, BitVec.sub_add_cancel]
          · omega
          · omega
        · refine ⟨{ l with w56 := s.regs.rsi.toBitVec }, ?_⟩
          have hlo2 : y.lo.toNat + bufSz ws.length ≤ (pk t P).toNat := by omega
          rw [memRegion_split_below hlo2]
          have hrs : s.regs.rsp.toBitVec.toNat - y.lo.toNat = (pk t P).toNat - bufSz ws.length - y.lo.toNat := by
            rw [hsp]; omega
          rw [hrs] at hm
          have hm2 := sat_swap hm
            (X := ConLecheX86.Prove.Store.pointsToWords32 (pk t P - BitVec.ofNat 64 (bufSz ws.length)) (ws.take i) ∗
              (ConLecheX86.Prove.Store.pointsToWords32 (pk t P - BitVec.ofNat 64 (bufSz ws.length) +
                  BitVec.ofNat 64 (4 * (ws.take i).length)) (ws.drop i) ∗
                memRegion (pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * ws.length))
                  (bufSz ws.length - 4 * ws.length)))
            (Rst := Fr ra t y.a.d y.a.f { l with w56 := s.regs.rsi.toBitVec } P ∗
              (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗
                memRegion y.lo ((pk t P).toNat - bufSz ws.length - y.lo.toNat)) ∗ R)
            (by
              simp only [Fr, LocCells]
              rw [← hbp]
              xent)
            (buf_pieces_region h4 (by omega))
          xsep hm2
        · simp only [fuelOf, rank]; omega
  ·
    have hbsz : bufSz ws.length < 2 ^ 64 := h24 ▸ l.w24.isLt
    have hnw := buf_nowrap hbsz hsppk
    have h4 := bufSz_ge ws.length
    have hpkN := pk_toNat t P hP120
    have htopr : s.regs.r13.toBitVec + s.regs.rsi.toBitVec * 4#64 =
        pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i) := by rw [h13, mul4_eq hsi]
    have hti : (ws.take i).length = i := by rw [List.length_take]; omega
    have hxc : RangeA.xcells ⟨tb, pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩ =
        ConLecheX86.Prove.Store.pointsToWords32 (pk t P - BitVec.ofNat 64 (bufSz ws.length)) (ws.take i) := by
      simp only [RangeA.xcells, hti, BitVec.add_sub_cancel]
    have hsplit := p32_take_drop (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws i
    have hbuflo : y.lo.toNat + N.nrr + 128 ≤ (pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat + 120 := by
      have := H.hnrr; omega
    have hbuflo2 : y.lo.toNat + N.nm + 128 ≤ (pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat + 120 := by
      have := H.hnm; omega
    have hpklt := (pk t P).isLt
    have hm16 := bufSz_mod ws.length
    have hw24 : l.w24 = BitVec.ofNat 64 (bufSz ws.length) :=
      BitVec.eq_of_toNat_eq (by rw [h24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsz])
    rw [hsplit]
    wcallK2 H.irr with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim,
      ⟨tb, pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hxc]
      simp only [hS, hB, hsp]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      refine ⟨?_, ?_, ?_, ?_, ?_, decode_of_live hwf htb,
        fun v hv => decode_of_live hwf (hws v (List.mem_of_mem_take hv))⟩
      all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
      · exact hdi
      · exact htopr
      · rw [hti]; exact hsi
      · rfl
      · rw [hti, toNat_add_of_lt (by omega)]; omega
    case hrep => exact hrep
    case hn => show φ ≤ fuelTop; omega
    case htop => show φ ≤ fuelTop; omega
    case hlo => exact hlo
    case hneed => show y.lo.toNat + N.nrr + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; omega
    case hacc => exact hacc
    case hxacc =>
      show RdOK (pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * i) -
        BitVec.ofNat 64 (4 * (ws.take i).length)) (4 * (ws.take i).length)
      rw [hti, BitVec.add_sub_cancel]
      exact stack_rd harea (by omega) (by omega)
    case harea =>
      show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
      rw [hsp]
      refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hsp16
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hm1' : Red.instRevRangeF2 tb (((ws.take i).map BitVec.toNat).toArray) 0 (ws.take i).length 0 σ =
        .ok (v1, σ1) := hm1
      have hinst := inst_take hiw hm1'
      obtain ⟨hr1, hl1⟩ := hres1
      have hφ1' : φ1 ≤ φ := hφ1
      have hwf1 := hrep1.1.wf
      have hv132 : v1 < 2 ^ 32 := hl1.lt32 hwf1
      simp only [KAt]
      rw [hxc]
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
            show (pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat + 4 * ws.length < 2 ^ 64 by omega, hl1,
            fun v hv => (hws v hv).ext hext1⟩
          all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
          · exact zx32 hr1 hv132
          · exact h13
          · exact hsi
          · exact h16
        case hrep => exact hrep1
        case hn => show φ1 ≤ fuelTop; omega
        case htop => show φ1 ≤ fuelTop; omega
        case hlo => exact hlo
        case hneed => show y.lo.toNat + N.nm + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; omega
        case hacc => exact hacc.of_geom hgeo1
        case hxacc =>
          show RdOK (pk t P - BitVec.ofNat 64 (bufSz ws.length)) (4 * ws.length)
          exact stack_rd harea (by omega) (by omega)
        case harea =>
          show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
          rw [hsp]
          refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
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
              Nat.le_refl _, hP120, rfl, hyφ, by omega,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext.trans hext1) hext2 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hpk0 hext1_pk) hext2_pk,
              hmod.trans (peelRest_stop hlt htv' hnl hinst hm2'), hrep2,
              (hgeo.trans hgeo1).trans hgeo2, (hext.trans hext1).trans hext2, (hacc.of_geom hgeo1).of_geom hgeo2,
              fun p hp => ((hlive p hp).ext hext1).ext hext2, hcP⟩, hbx, hr2,
              (hcur.ext hext1).ext hext2, hl2, by omega⟩
            · show l.w24 + s.regs.rsp.toBitVec = pk t P
              rw [hw24, hsp, BitVec.add_comm, BitVec.sub_add_cancel]
            · omega
            · omega
          · refine ⟨{ l with w56 := s.regs.rsi.toBitVec }, ?_⟩
            have hlo2 : y.lo.toNat + bufSz ws.length ≤ (pk t P).toNat := by omega
            rw [memRegion_split_below hlo2]
            have hrs : s.regs.rsp.toBitVec.toNat - y.lo.toNat = (pk t P).toNat - bufSz ws.length - y.lo.toNat := by
              rw [hsp]; omega
            rw [hrs] at hm
            have hm3 := sat_swap hm
              (X := ConLecheX86.Prove.Store.pointsToWords32 (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws ∗
                memRegion (pk t P - BitVec.ofNat 64 (bufSz ws.length) + BitVec.ofNat 64 (4 * ws.length))
                  (bufSz ws.length - 4 * ws.length))
              (Rst := Fr ra t y.a.d y.a.f { l with w56 := s.regs.rsi.toBitVec } P ∗
                (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x2 ∗ KnotWords y.S y.lim φ2 y.e ∗
                  memRegion y.lo ((pk t P).toNat - bufSz ws.length - y.lo.toNat)) ∗ R)
              (by
                simp only [Fr, LocCells]
                rw [← hbp]
                xent)
              (buf_region' h4 (by omega))
            xsep hm3
          · simp only [fuelOf, rank]; omega
      ·
        rename_i heq2
        exfalso
        have h2 : s.regs.rsi.toBitVec.toNat = l.w16.toNat := congrArg BitVec.toNat heq2
        omega

end ConLecheX86.F2.Prove.F7.WhnfCore
