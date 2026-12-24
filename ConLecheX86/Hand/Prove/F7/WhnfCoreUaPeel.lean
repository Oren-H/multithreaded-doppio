import ConLecheX86.F2.Prove.F7.WhnfCore
import ConLecheX86.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.Head.ArmBase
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
    rw [Red.mkAppRangeF2, dite_eq_right (by lia), hm, List.take_zero]
    rfl
  | succ m ih =>
    intro i j f hm hj
    have hi : i < args.size := by lia
    rw [Red.mkAppRangeF2, dite_eq_left ⟨by lia, hi⟩]
    have e : (args.toList.drop i).take (j - i) = args[i] :: (args.toList.drop (i + 1)).take (j - (i + 1)) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]
      rw [show j - i = (j - (i + 1)) + 1 by lia, List.take_succ_cons]
      simp
    rw [e]
    show _ = (do Red.mkAppNF2 (← Red.mkAppF2 f args[i]) _)
    congr 1
    funext f'
    exact ih (i + 1) j f' (by lia) hj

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
  obtain ⟨⟨φ2, vty, vb, hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hStp, hφ2, hHK, hacc, hbl, hdi, hsi, h13, h12, hi1, hiw, htb, hlw, happ, hvv, hpeel, hbx⟩, hlt, ty, body, htv⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS14, hB15, -, -, hφn, hφtop, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩ := hE
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; lia
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hfb := R1Aux.fb_toNat ht120
  have hpkN : (pk t []).toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [pk_nil]; exact hfb
  have h4 := bufSz_ge ws.length
  have hm16 := bufSz_mod ws.length
  have hpk := (pk t []).isLt
  have hbz : bufSz ws.length < 2 ^ 64 := by lia
  have e1 := BitVec.toNat_sub (pk t []) (BitVec.ofNat 64 (bufSz ws.length))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbz] at e1
  have hbbN : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat = (pk t []).toNat - bufSz ws.length := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb]; lia
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hrep := hStp.1
  have hwf := hrep.1.wf
  have htb32 : tb < 2 ^ 32 := htb.lt32 hwf
  have hB1 : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact hacc.1.2.1
  have hd2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by have := live_units3 hrep.1 htv; lia
  have h12l : ws.length < 2 ^ 64 := by rw [← h12]; exact s.regs.r12.toBitVec.isLt
  obtain ⟨-, hlb⟩ := lam_kids_live hwf htv
  have hdi1 := lam_body_unit hrep.1 htv hdi
  obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? body).isSome = true from hlb)
  obtain ⟨htagb, -, -, -, -⟩ := live_facts2 hrep.1 hbv
  have hbu3 := live_units3 hrep.1 hbv
  have hdil1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < x.img.us.length := by
    rw [hdi1]; lia
  have hpeel1 := hpeel.trans (ConLecheX86.F2.Prove.F7.UnfoldWhnf.uwp_step (args := ws.map BitVec.toNat)
    (by rw [List.length_map]; exact hlt) htv)
  have hsi1 : (s.regs.rsi.toBitVec + 1#64).toNat = i + 1 := by
    rw [BitVec.toNat_add, hsi]; simp only [BitVec.toNat_ofNat]; lia
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
  refine wpS_sepExists (fun l => ?_)
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.wpS_pureL (fun ⟨h16, h24, h32⟩ => ?_)
  simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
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
        by lia, by lia, hlb, hlw, happ, hvv, hpeel1, hbx⟩, Or.inl hiq⟩
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
      refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
      simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · first | lia | (simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts]; lia)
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
        by lia, by lia, hlb, hlw, happ, hvv, hpeel1, hbx⟩, by lia, ty2, body2, hbv⟩
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
      refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
      simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · first | lia | (simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts]; lia)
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
        by lia, by lia, hlb, hlw, happ, hvv, hpeel1, hbx⟩, Or.inr ⟨by lia, bv, hbv, hnl⟩⟩
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
      refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
      simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · first | lia | (simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts]; lia)

set_option maxHeartbeats 16000000 in
/-- **The region of `.pe`**: the substitution of the arguments peeled into the body reached (`inst_rev_range_c` when the
application's stored range is 0: its arguments are closed; else `inst_rev_range_m`), with `mk_app_n` for the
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
  obtain ⟨⟨φ2, vty, vb, hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hStp, hφ2, hHK, hacc, hbl, hdi, hsi, h13, h12, hi1, hiw, htb, hlw, happ, hvv, hpeel, hbx⟩, hend⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS14, hB15, -, -, hφn, hφtop, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩ := hE
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; lia
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hfb := R1Aux.fb_toNat ht120
  have hpkN : (pk t []).toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [pk_nil]; exact hfb
  have h4 := bufSz_ge ws.length
  have hm16 := bufSz_mod ws.length
  have hpk := (pk t []).isLt
  have hbz : bufSz ws.length < 2 ^ 64 := by lia
  have e1 := BitVec.toNat_sub (pk t []) (BitVec.ofNat 64 (bufSz ws.length))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbz] at e1
  have hbbN : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat = (pk t []).toNat - bufSz ws.length := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb]; lia
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hsl : cStackSlack = 331776 := rfl
  have hrep := hStp.1
  have hStp0 := hStp
  obtain ⟨-, hgeo, hext, hpads, hφ2y⟩ := hStp0
  have hwf := hrep.1.wf
  have h12l : ws.length < 2 ^ 64 := by rw [← h12]; exact s.regs.r12.toBitVec.isLt
  have hne0 : ws.map BitVec.toNat ≠ [] := by
    intro h; have := congrArg List.length h; rw [List.length_map] at this; simp only [List.length_nil] at this; lia
  have htopr : s.regs.r13.toBitVec + s.regs.rsi.toBitVec * 4#64 =
      ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length + BitVec.ofNat 64 (4 * i) := by rw [h13, mul4_eq hsi]
  have hti : (ws.take i).length = i := by rw [List.length_take]; lia
  have hxc : RangeA.xcells ⟨tb, ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩ =
      ConLecheX86.Prove.Store.pointsToWords32 (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) (ws.take i) := by
    simp only [RangeA.xcells, hti, BitVec.add_sub_cancel]
  have hsplit := p32_take_drop (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) ws i
  have hnrr := H.hnrr
  have hnm := H.hnm
  have hlea : LiveE σ.store y.a.i := by
    cases hv : σ.store.viewE? y.a.i with
    | none => rw [Red.appArgsAccS, hv] at happ; cases happ
    | some v => show (σ.store.viewE? y.a.i).isSome = true; rw [hv]; rfl
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? y.a.i).isSome = true from hlea)
  have hbxl : s.regs.rbx.toBitVec.toNat < x.img.us.length := by have := live_units3 hrep.1 hcv; lia
  have hlbr : (BitVec.setWidth 16 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)).toNat = σ.store.lbr y.a.i := by
    obtain ⟨g1, g2⟩ := ConLecheX86.F2.Prove.Head.nodeLbr hrep.1 hcv
    rw [hbx, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, g1, Nat.mod_eq_of_lt g2]
  have hclosed : BitVec.setWidth 16 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16) = 0#16 → ∀ v ∈ ws.take i, σ.store.lbr v.toNat = 0 := by
    intro h0 v hv
    refine ConLecheX86.F2.Prove.F7.WhnfCore.args_shut hwf y.a.i [] _ happ ?_ (fun _ h => absurd h List.not_mem_nil) _
      (List.mem_map_of_mem (List.mem_of_mem_take hv))
    obtain ⟨g1, g2⟩ := ConLecheX86.F2.Prove.Head.nodeLbr hrep.1 hcv
    have h1 := congrArg BitVec.toNat h0
    rw [hbx, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, g1, Nat.mod_eq_of_lt g2] at h1
    exact h1
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
  refine wpS_sepExists (fun l => ?_)
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.wpS_pureL (fun ⟨h16, h24, h32⟩ => ?_)
  let q : KArgs (KView.withEnv W) RangeA := ⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim,
    ⟨tb, ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩⟩
  let fr : SepProp := ConLecheX86.Prove.Store.pointsToWords32 (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length + BitVec.ofNat 64 (4 * (ws.take i).length)) (ws.drop i) ∗
    (memRegion (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length + BitVec.ofNat 64 (4 * ws.length)) (bufSz ws.length - 4 * ws.length) ∗
      (ConLecheX86.Prove.F7.WhnfCore.Fr ra t y.a.d false l [] ∗ R))
  have hput : ∀ (s' : MachineData) (v1 : Handle) (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 : Nat),
      s'.regs.rsp = s.regs.rsp → s'.regs.rbp = s.regs.rbp → s'.regs.rbx = s.regs.rsi → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false →
      s'.regs.rax.toBitVec.toNat = v1 → LiveE σ1.store v1 →
      askBetaHF2 y.a.i tb (((ws.take i).map BitVec.toNat).toArray) 0 (ws.take i).length σ = .ok (v1, σ1) →
      KRep (KView.withEnv W) y.fe x1 σ1 → KGeom (KView.withEnv W) x x1 → σ.store.Ext σ1.store → φ1 ≤ φ →
      KPadsKept σ.store σ1.store x.img x1.img →
      ExitS (fun a s'' => Runs a s'' ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Tgt
          ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t) (2 ^ 160)))
        (Kraken.Labels.label! "whnf_core_ua__beta_put") s'
        (SepProp.Satisfies (KAt (KView.withEnv W) q x1 φ1 (RangeA.xcells q.a) s.regs.rsp.toBitVec fr)) := by
    intro s' v1 σ1 x1 φ1 e1 e2 e3 e4 e5 e6 e7 e8 hr1 hl1 hm1' hrep1 hgeo1 hext1 hφ1' hext1_pk
    refine exit_runs (fun m0 hm0 => ?_)
    simp only [KAt] at hm0
    rw [hxc] at hm0
    have hinst : askBetaHF2 y.a.i tb (ws.map BitVec.toNat).toArray 0 i σ = .ok (v1, σ1) := askBeta_take hiw hm1'
    have hwf1 := hrep1.1.wf
    have hv132 : v1 < 2 ^ 32 := hl1.lt32 hwf1
    have hStp1 : ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Stp y σ1 x1 φ2 := ⟨hrep1, hgeo.trans hgeo1, hext.trans hext1,
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hpads hext1_pk, hφ2y⟩
    xgoto hk hm0
    refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst { s' with
        regs := { s'.regs with rsp := s.regs.rsp, rbp := s.regs.rbp, rbx := s.regs.rsi, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 }
        df := false } (by rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8]) ?_
    simp only [fr, ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, q]
    rw [← hbp]
    xrun hk
    ·
      rename_i hrc
      have hiq : i = ws.length := by
        have := congrArg BitVec.toNat hrc; rw [hsi, h12] at this; exact this
      have hmade : ConLecheX86.Model.M3c.unfoldFusedHF2 y.fe y.a.i y.σ = .ok (some v1, σ1) :=
        hHK _ _ _ happ (ConLecheX86.F2.Prove.F7.UnfoldWhnf.fusedTermHF2_lam hne0 hvv
          (hpeel.trans (ConLecheX86.F2.Prove.F7.UnfoldWhnf.uwp_end (by rw [List.length_map]; exact hiq) hinst)))
      xcut (.pd σ1 x1 φ1 v1 ws)
      · exact ⟨φ2, hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | exact hdf, Kept.intro⟩, ⟨hmade, hStp1⟩, by lia,
          hacc.of_geom hgeo1, hr1, hl1, hbl⟩
      · refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨h24, ?_⟩⟩
        simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf]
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
          show (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat + 4 * ws.length < 2 ^ 64 by lia, hl1,
          fun v hv => (hlw v hv).ext hext1⟩
        all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
        · exact zx32 hr1 hv132
        · exact h13
        · exact hsi
        · exact h12
      case hrep => exact hrep1
      case hn => show φ1 ≤ fuelTop; lia
      case htop => show φ1 ≤ fuelTop; lia
      case hlo => exact hslk
      case hneed => show y.lo.toNat + N.nm + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; lia
      case hacc => exact hacc.of_geom hgeo1
      case hxacc =>
        show RdOK (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) (4 * ws.length)
        exact stack_rd harea (by lia) (by lia)
      case harea =>
        show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
        rw [hsp]
        refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by lia)] <;> lia
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; lia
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
        · exact ⟨φ2, hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | exact hdf, Kept.intro⟩, ⟨hmade, hStp2⟩, by lia,
            (hacc.of_geom hgeo1).of_geom hgeo2, hr2, hl2, hbl⟩
        · refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨h24, ?_⟩⟩
          simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf]
          rw [← hbp]
          rw [hsp] at hm
          xsep hm
  have hφt : φ ≤ fuelTop := by lia
  have hrc : ∀ (b : UInt64), RangeA.regs σ q.a (callEntry { s with regs := { s.regs with rbx := b, rcx := UInt64.ofBitVec 0#64, rdx := s.regs.rsi, rsi := UInt64.ofBitVec (s.regs.r13.toBitVec + s.regs.rsi.toBitVec * 4#64) } } 0).noMem := by
    intro b
    refine ⟨?_, ?_, ?_, ?_, ?_, decode_of_live hwf htb,
      fun v hv => decode_of_live hwf (hlw v (List.mem_of_mem_take hv))⟩
    all_goals try simp only [callEntry, Reg64s.get64, Reg64s.set64]
    · exact hdi
    · exact htopr
    · rw [hti]; exact hsi
    · rfl
    · rw [hti, toNat_add_of_lt (by lia)]; lia
  have hxa : RangeA.xacc q.a := by
    show RdOK (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length + BitVec.ofNat 64 (4 * i) -
      BitVec.ofNat 64 (4 * (ws.take i).length)) (4 * (ws.take i).length)
    rw [hti, BitVec.add_sub_cancel]
    exact stack_rd harea (by lia) (by lia)
  have hstk : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp]
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by lia)] <;> lia
  have hB1 : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact hacc.1.2.1
  simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp, hsplit]
  simp only [hS, hB]
  xrun hk stops ["whnf_core_ua__beta_put"]
  ·
    rename_i h0
    have hl0 : σ.store.lbr y.a.i = 0 := by rw [← hlbr, h0]; rfl
    wcallK2 H.irc with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim,
      ⟨tb, ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
    case F1 => exact fr
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hxc]
      simp only [fr, ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, hS, hB]
      rw [← hbp, hsp]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact ⟨hrc _, hclosed h0, Or.inl rfl⟩
    case hrep => exact hrep
    case hn => exact hφt
    case htop => exact hφt
    case hlo => exact hslk
    case hneed => show y.lo.toNat + N.nrr + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; lia
    case hacc => exact hacc
    case hxacc => exact hxa
    case harea => exact hstk
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; lia
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h14 h15 Kept.intro, end_any hm' (by xent)⟩))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      xrun hk stops ["whnf_core_ua__beta_put"]
      exact hput _ v1 σ1 x1 φ1 rfl rfl rfl rfl rfl rfl rfl rfl hres1.1 hres1.2 (askBeta_shut hl0 hm1) hrep1 hgeo1 hext1 hφ1 hext1_pk
  ·
    rename_i h0
    have hl1 : σ.store.lbr y.a.i ≠ 0 := fun h => by
      have hw0 : BitVec.setWidth 16 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16) = 0#16 := BitVec.eq_of_toNat_eq (by rw [hlbr, h]; rfl)
      rw [hw0] at h0; exact absurd h0 (by decide)
    wcallK2 H.irr with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim,
      ⟨tb, ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length + BitVec.ofNat 64 (4 * i), ws.take i, 0⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
    case F1 => exact fr
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hxc]
      simp only [fr, ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, hS, hB]
      rw [← hbp, hsp]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact hrc _
    case hrep => exact hrep
    case hn => exact hφt
    case htop => exact hφt
    case hlo => exact hslk
    case hneed => show y.lo.toNat + N.nrr + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; lia
    case hacc => exact hacc
    case hxacc => exact hxa
    case harea => exact hstk
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; lia
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h14 h15 Kept.intro, end_any hm' (by xent)⟩))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      xrun hk stops ["whnf_core_ua__beta_put"]
      exact hput _ v1 σ1 x1 φ1 rfl rfl rfl rfl rfl rfl rfl rfl hres1.1 hres1.2 (askBeta_open hl1 hm1) hrep1 hgeo1 hext1 hφ1 hext1_pk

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
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; lia
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hfb := R1Aux.fb_toNat ht120
  have hpkN : (pk t []).toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [pk_nil]; exact hfb
  have h4 := bufSz_ge ws.length
  have hm16 := bufSz_mod ws.length
  have hpk := (pk t []).isLt
  have hbz : bufSz ws.length < 2 ^ 64 := by lia
  have e1 := BitVec.toNat_sub (pk t []) (BitVec.ofNat 64 (bufSz ws.length))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbz] at e1
  have hbbN : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat = (pk t []).toNat - bufSz ws.length := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb]; lia
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hsl : cStackSlack = 331776 := rfl
  have hM := hMade
  obtain ⟨-, hrep, hgeo, hext, hpads, hφ2y⟩ := hM
  have hwf := hrep.1.wf
  have ha32 : a < 2 ^ 32 := hla.lt32 hwf
  refine wpS_sepExists (fun l => ?_)
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.wpS_pureL (fun h24 => ?_)
  have hrsp' : l.w24 + s.regs.rsp.toBitVec = pk t [] := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h24, hsp, hbbN]
    lia
  simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells]
  rw [← hbp]
  xrun hk
  intro m1 hm1
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
  have hd : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv y σ x (φ2 - 2) a).a.d < 2 ^ 64 := by
    obtain ⟨-, ⟨-, -, ⟨-, hdx, -⟩, -⟩, -⟩ := hEnt
    show y.a.d < 2 ^ 64
    rw [← hdx]; exact BitVec.isLt _
  refine Runs.mono (ConLecheX86.F2.Prove.F7.WhnfCore.cut_runs W K L hkc H (f + 1) hbelow
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv y σ x (φ2 - 2) a) R ra t hd 4 (.loop σ x φ 4611686018427387904 [] a) _
    ⟨⟨f, ⟨hS14, hB15, hal, harea, hslk, hlimt, by show φ2 - 2 ≤ fuelTop; lia, hrsp', hbp, by first | rfl | simp,
        h14, h15, by first | rfl | exact hdf, Kept.intro, ?_, ?_, Nat.le_refl _, by show 16 * 0 + 120 ≤ _; lia, rfl,
        by show φ2 - 2 ≤ f + 1; lia, by show φ + 1 ≤ φ2 - 2; lia, fun _ _ _ => rfl, ?_, hrep,
        ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hacc, by simp, fun _ => rfl⟩,
      zx32 hax ha32, hla, by unfold fuelTop at hφtop; lia⟩, l, ?_⟩)
    (fun st hst => Or.inl (ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.ua_out W K nua (f + 1) hMade (by lia) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hst))
  · lia
  · show y.lim.toNat ≤ (pk t []).toNat + 120; lia
  · show (K y.fe (f + 1) y.e).whnfCore false y.a.d a σ = _
    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.1 hla
    rw [H.hKC, start_eq hva, loop_full _ _ 4, fuel_succ]
    rfl
  · have hbuf : Buf (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) ws (bufSz ws.length) ⊢
        memRegion (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) (bufSz ws.length) :=
      buf_region h4 (by lia)
    have hm2 := sat_swap hm1 (by xent) hbuf
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv]
    rw [memRegion_split_below (n := bufSz ws.length) (by lia), ← hbbN]
    simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, ConLecheX86.F2.Prove.F7.WhnfCore.Fr, CntC, Bool.false_eq_true, ↓reduceIte, LocCells,
      ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb] at hm2 ⊢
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
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; lia
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hfb := R1Aux.fb_toNat ht120
  have hpkN : (pk t []).toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [pk_nil]; exact hfb
  have h4 := bufSz_ge ws.length
  have hm16 := bufSz_mod ws.length
  have hpk := (pk t []).isLt
  have hbz : bufSz ws.length < 2 ^ 64 := by lia
  have e1 := BitVec.toNat_sub (pk t []) (BitVec.ofNat 64 (bufSz ws.length))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbz] at e1
  have hbbN : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat = (pk t []).toNat - bufSz ws.length := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb]; lia
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hsl : cStackSlack = 331776 := rfl
  have hrep := hStp.1
  have hStp0 := hStp
  obtain ⟨-, hgeo, hext, hpads, hφy⟩ := hStp0
  have hwf := hrep.1.wf
  have hlv : LiveE σ.store v := by simp only [LiveE, htv, Option.isSome_some]
  have hne0 : ws.map BitVec.toNat ≠ [] := by
    intro h; have := congrArg List.length h; rw [List.length_map] at this; simp only [List.length_nil] at this; lia
  have hnm := H.hnm
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
  refine wpS_sepExists (fun l => ?_)
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.wpS_pureL (fun ⟨h16, h24, h32⟩ => ?_)
  have hrsp' : l.w24 + s.regs.rsp.toBitVec = pk t [] := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h24, hsp, hbbN]
    lia
  simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, Buf]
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
      show (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat + 4 * ws.length < 2 ^ 64 by lia, hlv, hlw⟩
    all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
    · exact hdi
    · exact h13
    · rfl
    · exact h12
  case hrep => exact hrep
  case hn => show φ ≤ fuelTop; lia
  case htop => show φ ≤ fuelTop; lia
  case hlo => exact hslk
  case hneed => show y.lo.toNat + N.nm + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; lia
  case hacc => exact hacc
  case hxacc =>
    show RdOK (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) (4 * ws.length)
    exact stack_rd harea (by lia) (by lia)
  case harea =>
    show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
    rw [hsp]
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by lia)] <;> lia
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; lia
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
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hpads hext2_pk, by lia⟩
    simp only [KAt, MA.xcells]
    xrun hk
    xcut (.tail σ2 x2 φ3 v2)
    · exact ⟨hEnt, ⟨hrsp', hbp, h14, h15, by first | rfl | exact hdf, Kept.intro⟩, ⟨hmade, hStp2⟩,
        hacc.of_geom hgeo2, zx32 hr2 hv232, hl2⟩
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
      refine sat_sepExists.2 ⟨l, ?_⟩
      have hbuf : Buf (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) ws (bufSz ws.length) ⊢
          memRegion (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) (bufSz ws.length) :=
        buf_region h4 (by lia)
      simp only [Buf] at hbuf
      rw [hsp] at hm
      have hm3 := sat_swap hm (by xent) hbuf
      rw [memRegion_split_below (n := bufSz ws.length) (by lia), ← hbbN]
      simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb] at hm3 ⊢
      rw [← hbp]
      xsep hm3

end ConLecheX86.F2.Prove.F7.WhnfCore
