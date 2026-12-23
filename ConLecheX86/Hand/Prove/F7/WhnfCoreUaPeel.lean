import ConLecheX86.F2.Prove.F7.WhnfCore
import ConLecheX86.F2.Prove.F7.UnfoldWhnfM2
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Hand.Model.ProjLazy

/-- The peel loop's block with the block behind it, where its tests fall through to. -/
def ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.plCode : Program :=
  ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_peel_l ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_peel_end

open ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode in
/-- `plCode` inside `whnf_core_ua`'s blocks. -/
theorem ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.plCode_at {k : Nat} [XHost] (hk : XInfixAt codeUA k) :
    ∃ k', XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.plCode k' := by
  simp only [codeUA, uaPre, uaPeel, List.append_assoc] at hk
  have h := hk.append_right.append_right.append_right.append_right.append_right.append_right.append_right
  rw [← List.append_assoc] at h
  exact ⟨_, h.append_left⟩

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open_if_ns ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.WhnfCore.R1Aux

/-- **`mk_app_n`'s model is `mkAppNF2` of the range**. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.mkAppRangeF2_eq (args : Array Handle) :
    ∀ (m i j : Nat) (f : Handle), j - i = m → j ≤ args.size →
      Red.mkAppRangeF2 f args i j = Red.mkAppNF2 f ((args.toList.drop i).take (j - i)) := by
  intro m
  induction m with
  | zero =>
    intro i j f hm hj
    rw [Red.mkAppRangeF2, dite_eq_right (by omega), hm, List.take_zero]
    rfl
  | succ m ih =>
    intro i j f hm hj
    have hi : i < args.size := by omega
    rw [Red.mkAppRangeF2, dite_eq_left ⟨by omega, hi⟩]
    have e : (args.toList.drop i).take (j - i) = args[i] :: (args.toList.drop (i + 1)).take (j - (i + 1)) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]
      rw [show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons]
      simp
    rw [e]
    show _ = (do Red.mkAppNF2 (← Red.mkAppF2 f args[i]) _)
    congr 1
    funext f'
    exact ih (i + 1) j f' (by omega) hj

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : ConLecheX86.F2.Prove.F7.WhnfCore.WcL)

set_option maxHeartbeats 16000000 in
/-- **The region of `.pl`**: one binder of `tb` (its body, `i + 1`), then the tests: a λ with arguments left goes back to
`.pl`, else `.pe`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.r_pl {k0 : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.plCode k0) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg (KView.withEnv W)) (φ v : Nat) (ws : List (BitVec 32)) (tb i : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.pl σ x φ v ws tb i) := by
  xenter hk
  obtain ⟨⟨φ2, vty, vb, hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hStp, hφ2, hHK, hacc, hbl, hdi, hsi, h13, h12, hi1, hiw, htb, hlw, happ, hvv, hpeel⟩, hlt, ty, body, htv⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS14, hB15, -, -, hφn, hφtop, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩ := hE
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; omega
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hfb := R1Aux.fb_toNat ht120
  have hpkN : (pk t []).toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [pk_nil]; exact hfb
  have h4 := bufSz_ge ws.length
  have hm16 := bufSz_mod ws.length
  have hpk := (pk t []).isLt
  have hbz : bufSz ws.length < 2 ^ 64 := by omega
  have e1 := BitVec.toNat_sub (pk t []) (BitVec.ofNat 64 (bufSz ws.length))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbz] at e1
  have hbbN : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat = (pk t []).toNat - bufSz ws.length := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb]; omega
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hrep := hStp.1
  have hwf := hrep.1.wf
  have htb32 : tb < 2 ^ 32 := htb.lt32 hwf
  have hB1 : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact RdOK.of_wr hacc.1.2.1
  have hd2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by have := live_units3 hrep.1 htv; omega
  have h12l : ws.length < 2 ^ 64 := by rw [← h12]; exact s.regs.r12.toBitVec.isLt
  obtain ⟨-, hlb⟩ := lam_kids_live hwf htv
  have hdi1 := lam_body_unit hrep.1 htv hdi
  obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? body).isSome = true from hlb)
  obtain ⟨htagb, -, -, -, -⟩ := live_facts2 hrep.1 hbv
  have hbu3 := live_units3 hrep.1 hbv
  have hdil1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < x.img.us.length := by
    rw [hdi1]; omega
  have hpeel1 := hpeel.trans (ConLecheX86.F2.Prove.F7.UnfoldWhnf.uwp_step (args := ws.map BitVec.toNat)
    (by rw [List.length_map]; exact hlt) htv)
  have hsi1 : (s.regs.rsi.toBitVec + 1#64).toNat = i + 1 := by
    rw [BitVec.toNat_add, hsi]; simp only [BitVec.toNat_ofNat]; omega
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
  refine wpS_sepExists (fun l => ?_)
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.wpS_pureL (fun ⟨h16, h24, h32⟩ => ?_)
  simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  xrun hk
  ·
    rename_i hrc
    have hiq : i + 1 = ws.length := by
      have := congrArg BitVec.toNat hrc
      rw [hsi1, h12] at this; exact this
    xcut (.pe σ x φ v ws body (i + 1))
    · exact ⟨⟨φ2, vty, vb, hEnt, ⟨hsp, hbp, h14, h15, hdf, Kept.intro⟩, hStp, hφ2, hHK, hacc, hbl, hdi1, hsi1, h13, h12,
        by omega, by omega, hlb, hlw, happ, hvv, hpeel1⟩, Or.inl hiq⟩
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
      refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · first | omega | (simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts]; omega)
  ·
    rename_i hne h6
    rw [hdi1] at h6
    obtain ⟨ty2, body2, rfl⟩ := lam_of_tag (tag8u_eq htagb (by decide) h6)
    have hiw' : i + 1 ≠ ws.length := by
      intro he
      have : s.regs.rsi.toBitVec + 1#64 = s.regs.r12.toBitVec := BitVec.eq_of_toNat_eq (by rw [hsi1, h12, he])
      rw [this] at hne; simp at hne
    xcut (.pl σ x φ v ws body (i + 1))
    · exact ⟨⟨φ2, vty, vb, hEnt, ⟨hsp, hbp, h14, h15, hdf, Kept.intro⟩, hStp, hφ2, hHK, hacc, hbl, hdi1, hsi1, h13, h12,
        by omega, by omega, hlb, hlw, happ, hvv, hpeel1⟩, by omega, ty2, body2, hbv⟩
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
      refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · first | omega | (simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts]; omega)
  ·
    rename_i hne h6n
    rw [hdi1] at h6n
    have hnl := notlam_of_tag (tag8u_ne htagb (by decide) h6n)
    have hiw' : i + 1 ≠ ws.length := by
      intro he
      have : s.regs.rsi.toBitVec + 1#64 = s.regs.r12.toBitVec := BitVec.eq_of_toNat_eq (by rw [hsi1, h12, he])
      rw [this] at hne; simp at hne
    xcut (.pe σ x φ v ws body (i + 1))
    · exact ⟨⟨φ2, vty, vb, hEnt, ⟨hsp, hbp, h14, h15, hdf, Kept.intro⟩, hStp, hφ2, hHK, hacc, hbl, hdi1, hsi1, h13, h12,
        by omega, by omega, hlb, hlw, happ, hvv, hpeel1⟩, Or.inr ⟨by omega, bv, hbv, hnl⟩⟩
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
      refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · first | omega | (simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts]; omega)

set_option maxHeartbeats 16000000 in
/-- **The region of `.pe`**: `inst_rev_range_m` of the body reached and the arguments peeled, with `mk_app_n` for the
arguments left when the body is not a λ, into `.pd`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.r_pe {k0 : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPeel k0)
    {N : ConLecheX86.Prove.F7.WhnfCore.Needs} (H : Hyp W K L N) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg (KView.withEnv W)) (φ v : Nat) (ws : List (BitVec 32)) (tb i : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.pe σ x φ v ws tb i) := by
  xenter hk
  obtain ⟨⟨φ2, vty, vb, hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hStp, hφ2, hHK, hacc, hbl, hdi, hsi, h13, h12, hi1, hiw, htb, hlw, happ, hvv, hpeel⟩, hend⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS14, hB15, -, -, hφn, hφtop, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩ := hE
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; omega
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hfb := R1Aux.fb_toNat ht120
  have hpkN : (pk t []).toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [pk_nil]; exact hfb
  have h4 := bufSz_ge ws.length
  have hm16 := bufSz_mod ws.length
  have hpk := (pk t []).isLt
  have hbz : bufSz ws.length < 2 ^ 64 := by omega
  have e1 := BitVec.toNat_sub (pk t []) (BitVec.ofNat 64 (bufSz ws.length))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbz] at e1
  have hbbN : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat = (pk t []).toNat - bufSz ws.length := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb]; omega
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hsl : cStackSlack = 1048576 := rfl
  have hrep := hStp.1
  have hStp0 := hStp
  obtain ⟨-, hgeo, hext, hpads, hφ2y⟩ := hStp0
  have hwf := hrep.1.wf
  have h12l : ws.length < 2 ^ 64 := by rw [← h12]; exact s.regs.r12.toBitVec.isLt
  have hne0 : ws.map BitVec.toNat ≠ [] := by
    intro h; have := congrArg List.length h; rw [List.length_map] at this; simp only [List.length_nil] at this; omega
  have htopr : s.regs.r13.toBitVec + s.regs.rsi.toBitVec * 4#64 =
      ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length + BitVec.ofNat 64 (4 * i) := by rw [h13, mul4_eq hsi]
  have hti : (ws.take i).length = i := by rw [List.length_take]; omega
  have hxc : RangeA.xcells ⟨tb, ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩ =
      ConLecheX86.Prove.Store.pointsToWords32 (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) (ws.take i) := by
    simp only [RangeA.xcells, hti, BitVec.add_sub_cancel]
  have hsplit := p32_take_drop (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) ws i
  have hnrr := H.hnrr
  have hnm := H.hnm
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
  refine wpS_sepExists (fun l => ?_)
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.wpS_pureL (fun ⟨h16, h24, h32⟩ => ?_)
  simp only [Fr, LocCells, Buf]
  rw [← hbp, hsplit]
  xrun hk
  wcallK2 H.irr with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim,
    ⟨tb, ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩⟩ :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
  case hmem =>
    simp only [KAt, hxc]
    rw [hsp]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    refine ⟨?_, ?_, ?_, ?_, ?_, decode_of_live hwf htb,
      fun v hv => decode_of_live hwf (hlw v (List.mem_of_mem_take hv))⟩
    all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
    · exact hdi
    · exact htopr
    · rw [hti]; exact hsi
    · rfl
    · rw [hti, toNat_add_of_lt (by omega)]; omega
  case hrep => exact hrep
  case hn => show φ ≤ fuelTop; omega
  case htop => show φ ≤ fuelTop; omega
  case hlo => exact hslk
  case hneed => show y.lo.toNat + N.nrr + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; omega
  case hacc => exact hacc
  case hxacc =>
    show RdOK (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length + BitVec.ofNat 64 (4 * i) -
      BitVec.ofNat 64 (4 * (ws.take i).length)) (4 * (ws.take i).length)
    rw [hti, BitVec.add_sub_cancel]
    exact stack_rd harea (by omega) (by omega)
  case harea =>
    show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
    rw [hsp]
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h14 h15 Kept.intro, end_any hm' (by xent)⟩))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hm1' : Red.instRevRangeF2 tb (((ws.take i).map BitVec.toNat).toArray) 0 (ws.take i).length 0 σ =
      .ok (v1, σ1) := hm1
    have hinst : Red.instRevRangeF2 tb (ws.map BitVec.toNat).toArray 0 i 0 σ = .ok (v1, σ1) := inst_take hiw hm1'
    obtain ⟨hr1, hl1⟩ := hres1
    have hφ1' : φ1 ≤ φ := hφ1
    have hwf1 := hrep1.1.wf
    have hv132 : v1 < 2 ^ 32 := hl1.lt32 hwf1
    have hStp1 : ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Stp y σ1 x1 φ2 := ⟨hrep1, hgeo.trans hgeo1, hext.trans hext1,
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hpads hext1_pk, hφ2y⟩
    simp only [KAt]
    rw [hxc]
    xrun hk
    ·
      rename_i hrc
      have hiq : i = ws.length := by
        have := congrArg BitVec.toNat hrc; rw [hsi, h12] at this; exact this
      have hmade : ConLecheX86.Model.M3c.unfoldFusedHF2 y.fe y.a.i y.σ = .ok (some v1, σ1) :=
        hHK _ _ _ happ (ConLecheX86.F2.Prove.F7.UnfoldWhnf.fusedTermHF2_lam hne0 hvv
          (hpeel.trans (ConLecheX86.F2.Prove.F7.UnfoldWhnf.uwp_end (by rw [List.length_map]; exact hiq) hinst)))
      xcut (.pd σ1 x1 φ1 v1 ws)
      · exact ⟨φ2, hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | exact hdf, Kept.intro⟩, ⟨hmade, hStp1⟩, by omega,
          hacc.of_geom hgeo1, hr1, hl1, hbl⟩
      · refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨h24, ?_⟩⟩
        simp only [Fr, LocCells, Buf]
        rw [← hbp, hsplit]
        rw [hsp] at hm
        xsep hm
    ·
      rename_i hne2
      have hiq' : i ≠ ws.length := by
        intro he
        have : s.regs.rsi.toBitVec = s.regs.r12.toBitVec := BitVec.eq_of_toNat_eq (by rw [hsi, h12, he])
        rw [this] at hne2; simp at hne2
      obtain ⟨hlt, tv, htv, hnl⟩ : i < ws.length ∧ ∃ tv, σ.store.viewE? tb = some tv ∧ ∀ ty b, tv ≠ .lam ty b := by
        rcases hend with h | h
        · exact absurd h hiq'
        · exact h
      wcallK2 H.mkn with (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim,
        ⟨v1, ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length, ws, i, ws.length⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MA)
        (frame := F2)
      case hmem =>
        simp only [KAt, MA.xcells]
        rw [hsplit]
        rw [hsp]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs =>
        refine ⟨?_, ?_, ?_, ?_, Nat.le_of_lt hlt, Nat.le_refl _,
          show (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat + 4 * ws.length < 2 ^ 64 by omega, hl1,
          fun v hv => (hlw v hv).ext hext1⟩
        all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
        · exact zx32 hr1 hv132
        · exact h13
        · exact hsi
        · exact h12
      case hrep => exact hrep1
      case hn => show φ1 ≤ fuelTop; omega
      case htop => show φ1 ≤ fuelTop; omega
      case hlo => exact hslk
      case hneed => show y.lo.toNat + N.nm + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; omega
      case hacc => exact hacc.of_geom hgeo1
      case hxacc =>
        show RdOK (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) (4 * ws.length)
        exact stack_rd harea (by omega) (by omega)
      case harea =>
        show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
        rw [hsp]
        refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h14 h15 Kept.intro, end_any hm' (by xent)⟩))
      case hret =>
        intro s2 v2 σ2 x2 φ3 hm2 hres2 hrep2 hgeo2 hext2 hφ3 hext2_pk
        have hm2' : Red.mkAppRangeF2 v1 (ws.map BitVec.toNat).toArray i (ws.map BitVec.toNat).length σ1 =
          .ok (v2, σ2) := by rw [List.length_map]; exact hm2
        obtain ⟨hr2, hl2⟩ := hres2
        have hφ3' : φ3 ≤ φ1 := hφ3
        have hmade : ConLecheX86.Model.M3c.unfoldFusedHF2 y.fe y.a.i y.σ = .ok (some v2, σ2) :=
          hHK _ _ _ happ (ConLecheX86.F2.Prove.F7.UnfoldWhnf.fusedTermHF2_lam hne0 hvv
            (hpeel.trans (ConLecheX86.F2.Prove.F7.UnfoldWhnf.uwp_stop (by rw [List.length_map]; exact hlt) htv hnl
              hinst hm2')))
        have hStp2 : ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Stp y σ2 x2 φ2 := ⟨hrep2, (hgeo.trans hgeo1).trans hgeo2, (hext.trans hext1).trans hext2,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext.trans hext1) hext2 hStp1.2.2.2.1 hext2_pk, hφ2y⟩
        simp only [KAt, MA.xcells]
        xrun hk
        xcut (.pd σ2 x2 φ3 v2 ws)
        · exact ⟨φ2, hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | exact hdf, Kept.intro⟩, ⟨hmade, hStp2⟩, by omega,
            (hacc.of_geom hgeo1).of_geom hgeo2, hr2, hl2, hbl⟩
        · refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨h24, ?_⟩⟩
          simp only [Fr, LocCells, Buf]
          rw [← hbp]
          rw [hsp] at hm
          xsep hm

set_option maxHeartbeats 16000000 in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.r_pd {k0 : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPeel k0) {kc : Nat} (hkc : XInfixAt code kc)
    {N : ConLecheX86.Prove.F7.WhnfCore.Needs} (H : Hyp W K L N) (nua n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg (KView.withEnv W)) (φ a : Nat) (ws : List (BitVec 32)) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.pd σ x φ a ws) := by
  xenter hk
  obtain ⟨φ2, hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hMade, hφ2, hacc, hax, hla, hbl⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS14, hB15, -, -, hφn, hφtop, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩ := hE
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; omega
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hfb := R1Aux.fb_toNat ht120
  have hpkN : (pk t []).toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [pk_nil]; exact hfb
  have h4 := bufSz_ge ws.length
  have hm16 := bufSz_mod ws.length
  have hpk := (pk t []).isLt
  have hbz : bufSz ws.length < 2 ^ 64 := by omega
  have e1 := BitVec.toNat_sub (pk t []) (BitVec.ofNat 64 (bufSz ws.length))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbz] at e1
  have hbbN : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat = (pk t []).toNat - bufSz ws.length := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb]; omega
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hsl : cStackSlack = 1048576 := rfl
  have hM := hMade
  obtain ⟨-, hrep, hgeo, hext, hpads, hφ2y⟩ := hM
  have hwf := hrep.1.wf
  have ha32 : a < 2 ^ 32 := hla.lt32 hwf
  refine wpS_sepExists (fun l => ?_)
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.wpS_pureL (fun h24 => ?_)
  have hrsp' : l.w24 + s.regs.rsp.toBitVec = pk t [] := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h24, hsp, hbbN]
    omega
  simp only [Fr, LocCells]
  rw [← hbp]
  xrun hk
  intro m1 hm1
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  have hd : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv y σ x (φ2 - 1) a).a.d < 2 ^ 64 := by
    obtain ⟨-, ⟨-, -, ⟨-, hdx, -⟩, -⟩, -⟩ := hEnt
    show y.a.d < 2 ^ 64
    rw [← hdx]; exact BitVec.isLt _
  refine Runs.mono (ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.cut_runs W K L hkc H (f + 1) hbelow
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv y σ x (φ2 - 1) a) R ra t hd (.loop σ x φ 4611686018427387904 [] a) _
    ⟨⟨f, ⟨hS14, hB15, hal, harea, hslk, hlimt, by show φ2 - 1 ≤ fuelTop; omega, hrsp', hbp, by first | rfl | simp,
        h14, h15, by first | rfl | exact hdf, Kept.intro, ?_, ?_, Nat.le_refl _, by show 16 * 0 + 120 ≤ _; omega, rfl,
        by show φ2 - 1 ≤ f + 1; omega, by show φ + 1 ≤ φ2 - 1; omega, fun _ _ _ => rfl, ?_, hrep,
        ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hacc, by simp, fun _ => rfl⟩,
      zx32 hax ha32, hla, by unfold fuelTop at hφtop; omega⟩, l, ?_⟩)
    (fun st hst => Or.inl (ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.ua_out W K nua (f + 1) hMade (by omega) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hst))
  · omega
  · show y.lim.toNat ≤ (pk t []).toNat + 120; omega
  · show (K y.fe (f + 1) y.e).whnfCore false y.a.d a σ = _
    rw [H.hKC, fuel_succ]
    rfl
  · have hbuf : Buf (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) ws (bufSz ws.length) ⊢
        memRegion (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) (bufSz ws.length) :=
      buf_region h4 (by omega)
    have hm2 := sat_swap hm1 (by xent) hbuf
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv]
    rw [memRegion_split_below (n := bufSz ws.length) (by omega), ← hbbN]
    simp only [Fr, LocCells, ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb] at hm2 ⊢
    rw [← hbp]
    xsep hm2

set_option maxHeartbeats 16000000 in
/-- **The region of `.nl`**: `mk_app_n` of the head's value and the whole buffer (the fused term of a value that is not a
λ), the buffer given back, the fall-through to `.tail`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.r_nl {k0 : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaExits k0)
    {N : ConLecheX86.Prove.F7.WhnfCore.Needs} (H : Hyp W K L N) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg (KView.withEnv W)) (φ v : Nat) (ws : List (BitVec 32)) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.nl σ x φ v ws) := by
  xenter hk
  obtain ⟨hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hStp, hHK, hacc, hdi, h13, h12, hw1, hlw, happ, ⟨tv, htv, hnl⟩,
    hbl⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS14, hB15, -, -, hφn, hφtop, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩ := hE
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; omega
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hfb := R1Aux.fb_toNat ht120
  have hpkN : (pk t []).toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [pk_nil]; exact hfb
  have h4 := bufSz_ge ws.length
  have hm16 := bufSz_mod ws.length
  have hpk := (pk t []).isLt
  have hbz : bufSz ws.length < 2 ^ 64 := by omega
  have e1 := BitVec.toNat_sub (pk t []) (BitVec.ofNat 64 (bufSz ws.length))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbz] at e1
  have hbbN : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat = (pk t []).toNat - bufSz ws.length := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb]; omega
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hsl : cStackSlack = 1048576 := rfl
  have hrep := hStp.1
  have hStp0 := hStp
  obtain ⟨-, hgeo, hext, hpads, hφy⟩ := hStp0
  have hwf := hrep.1.wf
  have hlv : LiveE σ.store v := by simp only [LiveE, htv, Option.isSome_some]
  have hne0 : ws.map BitVec.toNat ≠ [] := by
    intro h; have := congrArg List.length h; rw [List.length_map] at this; simp only [List.length_nil] at this; omega
  have hnm := H.hnm
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
  refine wpS_sepExists (fun l => ?_)
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.wpS_pureL (fun ⟨h16, h24, h32⟩ => ?_)
  have hrsp' : l.w24 + s.regs.rsp.toBitVec = pk t [] := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h24, hsp, hbbN]
    omega
  simp only [Fr, LocCells, Buf]
  rw [← hbp]
  xrun hk
  wcallK2 H.mkn with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim,
    ⟨v, ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length, ws, 0, ws.length⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MA)
    (frame := F2)
  case hmem =>
    simp only [KAt, MA.xcells]
    rw [hsp]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    refine ⟨?_, ?_, ?_, ?_, Nat.zero_le _, Nat.le_refl _,
      show (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat + 4 * ws.length < 2 ^ 64 by omega, hlv, hlw⟩
    all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
    · exact hdi
    · exact h13
    · rfl
    · exact h12
  case hrep => exact hrep
  case hn => show φ ≤ fuelTop; omega
  case htop => show φ ≤ fuelTop; omega
  case hlo => exact hslk
  case hneed => show y.lo.toNat + N.nm + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; omega
  case hacc => exact hacc
  case hxacc =>
    show RdOK (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) (4 * ws.length)
    exact stack_rd harea (by omega) (by omega)
  case harea =>
    show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
    rw [hsp]
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h14 h15 Kept.intro, end_any hm' (by xent)⟩))
  case hret =>
    intro s2 v2 σ2 x2 φ3 hm2 hres2 hrep2 hgeo2 hext2 hφ3 hext2_pk
    have hm2' : Red.mkAppRangeF2 v (ws.map BitVec.toNat).toArray 0 (ws.map BitVec.toNat).length σ = .ok (v2, σ2) := by
      rw [List.length_map]; exact hm2
    rw [ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.mkAppRangeF2_eq _ _ 0 _ v rfl (by simp)] at hm2'
    simp only [List.drop_zero, Nat.sub_zero, List.take_length] at hm2'
    obtain ⟨hr2, hl2⟩ := hres2
    have hφ3' : φ3 ≤ φ := hφ3
    have hv232 : v2 < 2 ^ 32 := hl2.lt32 hrep2.1.wf
    have hmade : ConLecheX86.Model.M3c.unfoldFusedHF2 y.fe y.a.i y.σ = .ok (some v2, σ2) :=
      hHK _ _ _ happ ((ConLecheX86.F2.Prove.F7.UnfoldWhnf.fusedTermHF2_nonlam hne0 htv hnl).trans hm2')
    have hStp2 : ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Stp y σ2 x2 φ3 := ⟨hrep2, hgeo.trans hgeo2, hext.trans hext2,
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hpads hext2_pk, by omega⟩
    simp only [KAt, MA.xcells]
    xrun hk
    xcut (.tail σ2 x2 φ3 v2)
    · exact ⟨hEnt, ⟨hrsp', hbp, h14, h15, by first | rfl | exact hdf, Kept.intro⟩, ⟨hmade, hStp2⟩,
        hacc.of_geom hgeo2, zx32 hr2 hv232, hl2⟩
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
      refine sat_sepExists.2 ⟨l, ?_⟩
      have hbuf : Buf (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) ws (bufSz ws.length) ⊢
          memRegion (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) (bufSz ws.length) :=
        buf_region h4 (by omega)
      simp only [Buf] at hbuf
      rw [hsp] at hm
      have hm3 := sat_swap hm (by xent) hbuf
      rw [memRegion_split_below (n := bufSz ws.length) (by omega), ← hbbN]
      simp only [Fr, LocCells, ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb] at hm3 ⊢
      rw [← hbp]
      xsep hm3

end ConLecheX86.F2.Prove.F7.WhnfCore
