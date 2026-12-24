import ConLecheX86.F2.Prove.F7.WcR4Base
import ConLecheX86.F2.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.WcR5Aux
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.Hand.Prove.F7.WcFill
import ConLecheX86.Hand.Prove.F7.WcNsHit
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-- Where `c11f` sits in `code`, with `c12` (`whnf_core__peel0`) and `c13` (`whnf_core__peel`) after it: the
fill loop of `whnf_core__ns_call` falls through into `peel0`, and `peel0` into the cut `peel`. -/
theorem c11f_at3 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) :
    ∃ k', XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk "whnf_core__wm2f3l" ++
        ConLecheX86.Hand.Prove.F7.WcFill.rest11f) k' ∧
      XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.c12 (k' + ConLecheX86.F2.Prove.F7.WhnfCore.c11f.length) ∧
      XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.c13 (k' + ConLecheX86.F2.Prove.F7.WhnfCore.c11f.length +
        ConLecheX86.F2.Prove.F7.WhnfCore.c12.length) := by
  unfold ConLecheX86.F2.Prove.F7.WhnfCore.code at hk
  iterate 39 replace hk := X86WP.infix_append_left hk
  have h13 := X86WP.Loop.infix_right_at hk rfl
  have hk' := X86WP.infix_append_left hk
  have h12 := X86WP.Loop.infix_right_at hk' rfl
  have h11 := X86WP.Loop.infix_right_at (X86WP.infix_append_left hk') rfl
  rw [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc] at h13
  rw [List.length_append, ← Nat.add_assoc] at h12
  rw [ConLecheX86.Hand.Prove.F7.WcFill.c11f_eq] at h11
  exact ⟨_, h11, h12, h13⟩

set_option maxHeartbeats 16000000 in
/-- From `whnf_core__ns_cr`, the point after `whnf_core` on the head `h` (entered from the call at
`whnf_core__ns_cc` and from the in-place memo hit at `whnf_core__ns_call`; no buffer yet): the answer `v1` in
`rax`, the model at the non-λ rest over `v1` (`nlRest`). The head itself back: `whnf_core__same_h`, the answer
`cur`; else the room test, buffer A (`whnf_core__buf_nc`), the fill loop on `rcx` (`whnf_core__wm2f3l`: `cur`'s
arguments, the list the model read), then the answer's tag: the β peel (a λ came back) or the non-λ spine. -/
theorem ns_cr {k0 : Nat} (hk : XInfixAt code k0) (f : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 mf : Nat) (P : List Handle)
    (cur h k v1 : Nat) (n0 : Nat) (hn0 : φ1 * 2 ^ 66 + 2 ^ 65 ≤ n0)
    (s1 : MachineData) (l : Loc) (args : List Handle) (hargs1 : Red.appArgsAccS σ1.store cur [] = some args)
    (hcom : Com W K (f + 1) f y t σ1 x1 φ1 P (pk t P)
      (nlRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf P cur v1 (hs (args.map (BitVec.ofNat 32)))) s1)
    (hbx : s1.regs.rbx.toBitVec.toNat = cur) (hcur : ConLecheX86.F2.Prove.F7.KeyE σ1.store cur) (hφm : φ1 ≤ mf)
    (hr1' : s1.regs.rax.toBitVec.toNat = v1) (hl1 : LiveE σ1.store v1) (hlh : LiveE σ1.store h)
    (hkk1 : Red.numArgsS σ1.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h) (hh : Red.appFnS σ1.store cur = some h)
    (hv : NodeE) (hhv : σ1.store.viewE? h = some hv) (hstuck : Red.isStuckHeadN hv = false)
    (hnlh : ∀ ty b, hv ≠ .lam ty b) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_cr") s1
      (SepProp.Satisfies (Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x1 ∗
        KnotWords y.S y.lim φ1 y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, -, hyφ, hφy, -, hmod, hrep1, hgeo, hext, hacc1, hlive, hcP⟩ := hcom
  xgoto hk hm0
  have hS : y.S = s1.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s1.regs.r15.toBitVec := by rw [h15, hB15]
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hpkN := pk_toNat t P hP120
  have hsl : cStackSlack = 331776 := rfl
  have hSw : WrOK s1.regs.r14.toBitVec 4096 := hS ▸ hacc1.1.1
  have hwf1 := hrep1.1.wf
  have hc32 : cur < 2 ^ 32 := hcur.live.lt32 hwf1
  have hh32 : h < 2 ^ 32 := hlh.lt32 hwf1
  have hpk16 : (pk t P).toNat % 16 = 0 := hsp16
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  have hv32 : v1 < 2 ^ 32 := hl1.lt32 hwf1
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (show (σ1.store.viewE? v1).isSome = true from hl1)
  obtain ⟨htag, -, -, -, -⟩ := live_facts2 hrep1.1 htv
  have hv13 := live_units3 hrep1.1 htv
  have hdi1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1 := zx32 hr1' hv32
  have hdil1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat < x1.img.us.length := by
    omega
  have hd21 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat + 2 < x1.img.us.length := by
    omega
  have hB1 : RdOK s1.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [← hB]; exact hacc1.1.2.1
  have hk32 : k < 2 ^ 32 := by have := numArgsS_le cur 0 k hkk1; omega
  have hwl : (args.map (BitVec.ofNat 32)).length = k := by
    have := appArgs_len cur [] args 0 k hargs1 hkk1
    simp only [List.length_map, List.length_nil] at this ⊢; omega
  have hal32 : ∀ a ∈ args, a < 2 ^ 32 := fun a ha =>
    (appArgs_live hwf1 cur [] args hargs1 (by simp) a ha).lt32 hwf1
  have hwsl1 : ∀ v ∈ args.map (BitVec.ofNat 32), LiveE σ1.store v.toNat := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hal32 a ha)]
    exact appArgs_live hwf1 cur [] args hargs1 (by simp) a ha
  have hbz : l.w16 * 4#64 + 15#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (bufSz k) := by
    have := bufSz_bv (k := k) (by omega) h16
    rwa [show BitVec.ofInt 64 (-16) = 18446744073709551600#64 by decide] at this
  xrun hk stops ["whnf_core__wm2f3l"]
  all_goals first
    | (xend
       exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
         (end_any hm (by xent)))
    | skip
  ·
    rename_i heq
    have hvh : v1 = h := eq_of_low32 hr1' (by rw [h32]) hv32 hh32 heq
    have hsame1 := same_h y.fe y.e (K y.fe f y.e) y.a.d σ1 cur h hv args hwf1 hh hargs1 hhv hstuck hnlh
    have hmod1 : nlRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf P cur v1 (hs (args.map (BitVec.ofNat 32))) σ1 =
        finH L y.fe y.e y.a.f (pushKey (!y.a.f && !(cur == cur)) cur P) cur σ1 := by
      rw [hvh, hs_ofNat hal32]
      exact nlRest_same hsame1
    xcut (.donek σ1 x1 φ1 P cur cur)
    · exact ⟨f, R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk
        (Nat.le_refl _) hmod1 hrep1 (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl), hbx, zx32 hbx hc32,
        hcur, hcur⟩
    · refine ⟨l, ?_⟩
      simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
        StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · show φ1 * 2 ^ 66 + (2 ^ 64 + 2) < n0
      omega
  rename_i hne _ hr1 hr2
  simp only [hbz] at hr2 ⊢
  have hB64 : bufSz k < 2 ^ 64 := by have := bufSz_lt k; omega
  have hroom : y.lim.toNat + bufSz k ≤ (pk t P).toNat := by
    rw [← hsp]
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at hr1 hr2
    have := s1.regs.rsp.toBitVec.isLt; have := y.lim.isLt
    rw [Nat.mod_eq_of_lt hB64] at hr2
    omega
  have h4 := bufSz_ge k
  have hm16 := bufSz_mod k
  have hbN : (pk t P - BitVec.ofNat 64 (bufSz k)).toNat = (pk t P).toNat - bufSz k :=
    toNat_sub_of_le (by omega)
  rw [hsp]
  rw [ConLecheX86.Hand.Prove.F7.WcFill.alloc_split (lo := y.lo) (r := pk t P) (B := bufSz k) (k := k) (by omega) h4]
  obtain ⟨k11, hb11, hb12, hb13⟩ := c11f_at3 hk
  refine ConLecheX86.Hand.Prove.F7.WcFill.fill_exit_rspC (KView.withEnv W) hb11
    (ConLecheX86.Hand.Prove.F7.WcFill.c11f_len k11) y x1 σ1 φ1 emp ?F2 cur (pk t P - BitVec.ofNat 64 (bufSz k)) k
    ?hmem ?h15 ?hrcx ?hrsi ?hrdx hk1 hkk1 ?hbuf ?hwr hrep1 hacc1 ?hret
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB, hsp]
    xent
  case h15 => exact hB.symm
  case hrcx => exact zx32 hbx hc32
  case hrsi => rfl
  case hrdx => exact h16
  case hbuf => omega
  case hwr => exact R4.stack_wr harea (by omega) (by omega)
  case hret =>
    intro s2 args2 hargs2 _
    have hae : args2 = args := (Option.some.inj (hargs2.symm.trans hargs1))
    rw [hae]
    simp only [ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillOut]
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB]
    have hw62 : (args.map (BitVec.ofNat 32)).length < 2 ^ 62 := by omega
    have hsp' : (pk t P - BitVec.ofNat 64 (bufSz k)) =
        pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length) := by rw [hwl]
    have hal' : (pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length)).toNat % 16 = 0 := by
      rw [hwl, hbN]; omega
    have hlim' : y.lim.toNat ≤
        (pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length)).toNat + 120 := by
      rw [hwl, hbN]; omega
    have hsppk' : (pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length)).toNat ≤
        (pk t P).toNat := by
      rw [hwl, hbN]; omega
    have h24' : (BitVec.ofNat 64 (bufSz k)).toNat = bufSz (args.map (BitVec.ofNat 32)).length := by
      rw [hwl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB64]
    have h16' : l.w16.toNat = (args.map (BitVec.ofNat 32)).length := by rw [hwl]; exact h16
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s1.regs.r15.toBitVec) (us := x1.img.us) (by xent) hB1 (fun hU => ?_)
    obtain ⟨rd2, ra2⟩ := hU.unit (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)) 8 2 rfl (by rw [hdi1]; omega)
    obtain ⟨rd1, ra1⟩ := hU.tag (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)) (by rw [hdi1]; omega)
    xrun hk
    ·
      rename_i h6n
      rw [hdi1] at h6n
      have hnl := notlam_of_tag (tag8u_ne htag (by decide) h6n)
      xcut (.nl σ1 x1 φ1 mf P cur (args.map (BitVec.ofNat 32)) v1)
      · exact ⟨f, R4.com_next W K hC hsp' rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hal' hlim' hsppk'
          (Nat.le_refl _) rfl hrep1 (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl), hbx, hcur, by omega, hdi1,
          hsp',
          by rw [hwl]; exact hk1, hl1, hwsl1, tv, htv, hnl⟩
      · refine ⟨{ l with w32 := BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec), w24 := BitVec.ofNat 64 (bufSz k) }, h16', h24', hdi1, ?_⟩
        simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
          StoreCells2, hwl]
        rw [← hbp]
        simp only [hS, hB]
        xsep hm
      · show φ1 * 2 ^ 66 + (2 ^ 64 + 4) < n0
        omega
    refine X86WP.Loop.nil_goto_at hb12 rfl ?_
    xrun hk
    rename_i h6
    rw [hdi1] at h6
    have hte := tag8u_eq htag (by decide) h6
    obtain ⟨ty, body, rfl⟩ := lam_of_tag hte
    obtain ⟨hlty, hlb⟩ := lam_kids_live hwf1 htv
    have hbody := lam_body_unit hrep1.1 htv hdi1
    refine X86WP.Loop.nil_exit (l := "whnf_core__peel") (X86WP.Loop.label_head hb13 rfl) ?_
    xcut (.peel σ1 x1 φ1 mf P cur (args.map (BitVec.ofNat 32)) body 1)
    · refine ⟨f, R4.com_next W K hC hsp' rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hal' hlim' hsppk'
        (Nat.le_refl _) (nlRest_lam htv (by rw [hs_size, hwl]; omega)) hrep1 (KGeom.refl _) (Store.Ext.refl _)
        (fun _ _ _ => rfl), hbx, hcur, by omega, hbody, ?_, h16', hsp', ?_, ?_, hlb, hwsl1, shut_args hwf1 hargs1 hal32⟩
      all_goals first | trivial | rfl | omega | (rw [hwl]; omega)
    · refine ⟨{ l with w32 := BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec), w24 := BitVec.ofNat 64 (bufSz k) }, h16', h24', ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
        StoreCells2, hwl]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · show φ1 * 2 ^ 66 + (2 ^ 64 + 5 + ((args.map (BitVec.ofNat 32)).length - 1)) < n0
      rw [hwl]; omega

set_option maxHeartbeats 16000000 in
/-- From `whnf_core__ns_cc` (no buffer; the head `h` not a λ, every case but the in-place hit): `whnf_core` on the
head, then `whnf_core__ns_cr` with its answer (`ns_cr`). -/
theorem ns_cc {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur h k : Nat)
    (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (hd : y.a.d < 2 ^ 64)
    (s0 : MachineData) (l : Loc) (args : List Handle) (hargs : Red.appArgsAccS σ.store cur [] = some args)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P)
      (R4.ncRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf P cur h (hs (args.map (BitVec.ofNat 32)))) s0)
    (hbx : s0.regs.rbx.toBitVec.toNat = cur) (hcur : ConLecheX86.F2.Prove.F7.KeyE σ.store cur) (hφm : φ ≤ mf)
    (hdi : s0.regs.rdi.toBitVec.toNat = h) (hlh : LiveE σ.store h)
    (hkk : Red.numArgsS σ.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h) (hh : Red.appFnS σ.store cur = some h)
    (hv : NodeE) (hhv : σ.store.viewE? h = some hv) (hstuck : Red.isStuckHeadN hv = false)
    (hnlh : ∀ ty b, hv ≠ .lam ty b) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_cc") s0
      (SepProp.Satisfies (Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, -, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hcom
  xgoto hk hm0
  have hS : y.S = s0.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s0.regs.r15.toBitVec := by rw [h15, hB15]
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hpkN := pk_toNat t P hP120
  have hsl : cStackSlack = 331776 := rfl
  have hSw : WrOK s0.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hwf := hrep.1.wf
  have hc32 : cur < 2 ^ 32 := hcur.live.lt32 hwf
  have hh32 : h < 2 ^ 32 := hlh.lt32 hwf
  have hpk16 : (pk t P).toNat % 16 = 0 := hsp16
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  xrun hk
  wcallK2 (hbelow f (by omega)).whnfCore with
    (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨h, y.a.f, y.a.d⟩⟩ : KArgs (KView.withEnv W) HFD) (frame := F1)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB, hsp]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    refine ⟨?_, ?_, ?_, hlh⟩
    all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
    · exact hdi
    · simp only [BitVec.toNat_ofNat]; cases y.a.f <;> rfl
    · simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd
  case hrep => exact hrep
  case hn => show φ ≤ f; omega
  case htop => show φ ≤ fuelTop; omega
  case hlo => exact hlo
  case hneed =>
    show y.lo.toNat + 0 + 8 ≤ s0.regs.rsp.toBitVec.toNat; rw [hsp]; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea =>
    show StackArea y.lo (s0.regs.rsp.toBitVec - 8#64)
    rw [hsp]
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
  case hal => show s0.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hpk16
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hm1' : (K y.fe f y.e).whnfCore y.a.f y.a.d h σ = .ok (v1, σ1) := hm1
    have hφ1' : φ1 ≤ φ := hφ1
    obtain ⟨hr1, hl1⟩ := hres1
    have hr1' : s1.regs.rax.toBitVec.toNat = v1 := hr1
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB]
    have hn1 : φ1 * 2 ^ 66 + 2 ^ 65 ≤ n0 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hφ1') _) hn0
    have hφm1 : φ1 ≤ mf := Nat.le_trans hφ1' hφm
    xrun hk stops ["whnf_core__ns_cr"]
    refine R4.exitS_conseq ?ent (ns_cr W K L hk f y R ra t σ1 x1 φ1 mf P cur h k v1 n0 hn1 _ l args
      (R5Aux.appArgsAccS_ext hext1 _ _ _ hargs)
      (R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk hφ1'
        (R4.ncRest_call hm1') hrep1 hgeo1 hext1 hext1_pk)
      hbx (hcur.ext hext1) hφm1 hr1' hl1 (hlh.ext hext1) (R5Aux.numArgsS_ext hext1 _ _ _ hkk) hk1 h16 h32
      (R5Aux.appFnS_ext hext1 _ _ hh) hv (R5Aux.viewE_ext hext1 hhv) hstuck hnlh)
    intro m1 hm1
    refine SepProp.Satisfies.mono ?_ hm1
    simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← hbp]
    simp only [hS, hB, hsp]
    xent

set_option maxHeartbeats 16000000 in
/-- From `whnf_core__ns_call` (no buffer; the head `h` not a λ): in full mode (`io = 0`) with the plain tower
(`S_EAGER = 0`), a projection head whose plain whnfCore memo unit `h + 5` is nonzero takes that unit in place: the
callee's `S_FUEL` step of 2 and its stack guard at `rsp - 8` (each a give-up as the callee's), the model's answer
by `WcNsHit.ns_hit`, then `whnf_core__ns_cr`. Every other case calls `whnf_core` at `whnf_core__ns_cc`. -/
theorem ns_call {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur h k : Nat)
    (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (hd : y.a.d < 2 ^ 64)
    (s0 : MachineData) (l : Loc) (args : List Handle) (hargs : Red.appArgsAccS σ.store cur [] = some args)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P)
      (R4.ncRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf P cur h (hs (args.map (BitVec.ofNat 32)))) s0)
    (hbx : s0.regs.rbx.toBitVec.toNat = cur) (hcur : ConLecheX86.F2.Prove.F7.KeyE σ.store cur) (hφm : φ ≤ mf)
    (hdi : s0.regs.rdi.toBitVec.toNat = h) (hlh : LiveE σ.store h)
    (hkk : Red.numArgsS σ.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h) (hh : Red.appFnS σ.store cur = some h)
    (hv : NodeE) (hhv : σ.store.viewE? h = some hv) (hstuck : Red.isStuckHeadN hv = false)
    (hnlh : ∀ ty b, hv ≠ .lam ty b) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_call") s0
      (SepProp.Satisfies (Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, -, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hcom
  xgoto hk hm0
  have hS : y.S = s0.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s0.regs.r15.toBitVec := by rw [h15, hB15]
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hpkN := pk_toNat t P hP120
  have hsl : cStackSlack = 331776 := rfl
  have hSw : WrOK s0.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hB1 : RdOK s0.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact hacc.1.2.1
  have hwf := hrep.1.wf
  have hc32 : cur < 2 ^ 32 := hcur.live.lt32 hwf
  have hh32 : h < 2 ^ 32 := hlh.lt32 hwf
  have hpk16 : (pk t P).toNat % 16 = 0 := hsp16
  obtain ⟨htag, -, -, -, -⟩ := live_facts2 hrep.1 hhv
  have hh3 := live_units3 hrep.1 hhv
  have hdil : s0.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hd2 : s0.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by omega
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s0.regs.r15.toBitVec) (us := x.img.us) (by xent) hB1 (fun hU => ?_)
  obtain ⟨rd0, ra0⟩ := hU.tag s0.regs.rdi.toBitVec hdil
  xstep 7
  all_goals clear rd0 ra0 hU
  all_goals first
    | (refine R4.exitS_conseq ?_ (ns_cc W K L hk H f hbelow y R ra t σ x φ mf P cur h k n0 hn0 hd _ l args hargs
        (R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk
          (Nat.le_refl _) rfl hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl))
        hbx hcur hφm hdi hlh hkk hk1 h16 h32 hh _ hhv hstuck hnlh)
       intro m1 hm1
       refine SepProp.Satisfies.mono ?_ hm1
       simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
         StoreCells2]
       rw [← hbp]
       simp only [hS, hB]
       xent)
    | skip
  rename_i hio htg heg
  rw [hdi] at htg
  have hte := tag8u_eq htag (by decide) htg
  obtain ⟨sn, i, pe, rfl⟩ := ConLecheX86.Hand.Prove.F7.WcNsHit.proj_of_tag11 hte
  have hf0 : y.a.f = false := R4.cheap_false hio
  have he0 : y.e = false := ConLecheX86.Hand.Prove.F7.WcNsHit.eager_false heg
  have h5 : h + 5 < x.img.us.length := ConLecheX86.Hand.Prove.F7.WcNsHit.proj_h5 H.t2 hrep hacc hhv
  have hd5 : s0.regs.rdi.toBitVec.toNat + 5 < x.img.us.length := by omega
  have hφ64 : φ < 2 ^ 64 := by unfold fuelTop at htop; omega
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s0.regs.r15.toBitVec) (us := x.img.us) (by xent) hB1 (fun hU => ?_)
  obtain ⟨rd0, ra0⟩ := hU.unit s0.regs.rdi.toBitVec 20 5 rfl hd5
  xrun hk stops ["whnf_core__ns_cc", "whnf_core__ns_cr"]
  all_goals clear rd0 ra0 hU
  all_goals first
    | (xend
       exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
         (end_any hm (by xent)))
    | (refine R4.exitS_conseq ?_ (ns_cc W K L hk H f hbelow y R ra t σ x φ mf P cur h k n0 hn0 hd _ l args hargs
        (R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk
          (Nat.le_refl _) rfl hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl))
        hbx hcur hφm hdi hlh hkk hk1 h16 h32 hh _ hhv hstuck hnlh)
       intro m1 hm1
       refine SepProp.Satisfies.mono ?_ hm1
       simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
         StoreCells2]
       rw [← hbp]
       simp only [hS, hB]
       xent)
    | skip
  rename_i hu hfb hsg
  have h0 : (x.img.us.getD (h + 5) 0#32).toNat ≠ 0 := by
    rw [hdi] at hu
    intro hz
    have hz' : x.img.us.getD (h + 5) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [hz]; rfl)
    rw [hz'] at hu
    exact absurd hu (by decide)
  have hφ2 : 2 ≤ φ := ConLecheX86.Hand.Prove.F7.WcNsHit.fuel_two hfb hφ64
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  obtain ⟨hm1, hl1⟩ := ConLecheX86.Hand.Prove.F7.WcNsHit.ns_hit H.hKC H.t2 hrep hacc (f := f') (d := y.a.d)
    hhv h0
  have hm1' : (K y.fe (f' + 1) y.e).whnfCore y.a.f y.a.d h σ = .ok ((x.img.us.getD (h + 5) 0#32).toNat, σ) := by
    rw [hf0, he0]; exact hm1
  have hn2 : (φ - 2) * 2 ^ 66 + 2 ^ 65 ≤ n0 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _) hn0
  have hφm2 : φ - 2 ≤ mf := Nat.le_trans (Nat.sub_le _ _) hφm
  rw [ConLecheX86.Hand.Prove.F7.WcNsHit.fuel_sub2 hφ2 hφ64]
  refine R4.exitS_conseq ?_ (ns_cr W K L hk (f' + 1) y R ra t σ x (φ - 2) mf P cur h k
    (x.img.us.getD (h + 5) 0#32).toNat n0 hn2 _ l args hargs
    (R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk (Nat.sub_le _ _)
      (R4.ncRest_call hm1') hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl))
    hbx hcur hφm2 ?_ hl1 hlh hkk hk1 h16 h32 hh _ hhv hstuck hnlh)
  · intro m1 hm1
    refine SepProp.Satisfies.mono ?_ hm1
    simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← hbp]
    simp only [hS, hB]
    xent
  · show (BitVec.setWidth 64 (x.img.us.getD (s0.regs.rdi.toBitVec.toNat + 5) 0#32)).toNat = _
    rw [BitVec.toNat_setWidth, hdi]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))

set_option maxHeartbeats 16000000 in
/-- From `whnf_core__ns_go` (no answer from the lookup): the head's tag first. Not a λ: `whnf_core__ns_call`
with no buffer. A λ: the room test, buffer A, the fill loop on `rcx` (`rdi = h` kept), then `S_FUEL` once (the
inlined `whnf_core`) and the β peel. -/
theorem ns_go {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur h k : Nat)
    (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (hd : y.a.d < 2 ^ 64)
    (s0 : MachineData) (l : Loc)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (nsBody L y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf P cur h) s0)
    (hbx : s0.regs.rbx.toBitVec.toNat = cur) (hφm : φ ≤ mf) (hcur : ConLecheX86.F2.Prove.F7.KeyE σ.store cur) (hlh : LiveE σ.store h)
    (hkk : Red.numArgsS σ.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h)
    (hh : Red.appFnS σ.store cur = some h) (hv : NodeE) (hhv : σ.store.viewE? h = some hv)
    (hstuck : Red.isStuckHeadN hv = false) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_go") s0
      (SepProp.Satisfies (Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, -, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hcom
  xgoto hk hm0
  have hS : y.S = s0.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s0.regs.r15.toBitVec := by rw [h15, hB15]
  have hwf := hrep.1.wf
  have hc32 : cur < 2 ^ 32 := hcur.live.lt32 hwf
  have hh32 : h < 2 ^ 32 := hlh.lt32 hwf
  have hk32 : k < 2 ^ 32 := by have := numArgsS_le cur 0 k hkk; omega
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hpkN := pk_toNat t P hP120
  have hsl : cStackSlack = 331776 := rfl
  have hSw : WrOK s0.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hB1 : RdOK s0.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact hacc.1.2.1
  have hh3 := live_units3 hrep.1 hhv
  have hdil : l.w32.toNat < x.img.us.length := by omega
  have hd2 : l.w32.toNat + 2 < x.img.us.length := by omega
  have hbz : l.w16 * 4#64 + 15#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (bufSz k) := by
    have := bufSz_bv (k := k) (by omega) h16
    rwa [show BitVec.ofInt 64 (-16) = 18446744073709551600#64 by decide] at this
  obtain ⟨htag, -, -, -, -⟩ := live_facts2 hrep.1 hhv
  have hφ64 : φ < 2 ^ 64 := by unfold fuelTop at htop; omega
  obtain ⟨args, hargs⟩ := appArgs_some cur [] 0 k hkk
  have hwl : (args.map (BitVec.ofNat 32)).length = k := by
    have := appArgs_len cur [] args 0 k hargs hkk
    simp only [List.length_map, List.length_nil] at this ⊢; omega
  have hal32 : ∀ a ∈ args, a < 2 ^ 32 := fun a ha =>
    (appArgs_live hwf cur [] args hargs (by simp) a ha).lt32 hwf
  have hwsl : ∀ v ∈ args.map (BitVec.ofNat 32), LiveE σ.store v.toNat := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hal32 a ha)]
    exact appArgs_live hwf cur [] args hargs (by simp) a ha
  have hargsA : Red.appArgsArr cur σ = .ok (hs (args.map (BitVec.ofNat 32)), σ) := by
    rw [hs_ofNat hal32]; exact appArgsArr_run hargs
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s0.regs.r15.toBitVec) (us := x.img.us) (by xent) hB1 (fun hU => ?_)
  obtain ⟨rd0, ra0⟩ := hU.tag l.w32 hdil
  xrun hk stops ["whnf_core__ns_call", "whnf_core__wm2f1l"]
  all_goals clear rd0 ra0 hU
  all_goals first
    | (xend
       exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent)))
    | skip
  ·
    rename_i h6n
    rw [h32] at h6n
    have hnlh := notlam_of_tag (tag8u_ne htag (by decide) h6n)
    refine R4.exitS_conseq ?ent (ns_call W K L hk H f hbelow y R ra t σ x φ mf P cur h k n0 hn0 hd _ l args hargs
      ?hcom hbx hcur hφm ?hdi hlh hkk hk1 h16 h32 hh hv hhv hstuck hnlh)
    case hcom =>
      exact R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk
        (Nat.le_refl _) (R4.nsBody_args hargsA) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
    case hdi => exact h32
    intro m1 hm1
    refine SepProp.Satisfies.mono ?_ hm1
    simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← hbp]
    simp only [hS, hB, hsp]
    xent
  rename_i h6 _ hr1 hr2
  rw [h32] at h6
  simp only [hbz] at hr2 ⊢
  have hB64 : bufSz k < 2 ^ 64 := by have := bufSz_lt k; omega
  have hroom : y.lim.toNat + bufSz k ≤ (pk t P).toNat := by
    rw [← hsp]
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at hr1 hr2
    have := s0.regs.rsp.toBitVec.isLt; have := y.lim.isLt
    rw [Nat.mod_eq_of_lt hB64] at hr2
    omega
  have h4 := bufSz_ge k
  have hm16 := bufSz_mod k
  have hbN : (pk t P - BitVec.ofNat 64 (bufSz k)).toNat = (pk t P).toNat - bufSz k := toNat_sub_of_le (by omega)
  rw [ConLecheX86.Hand.Prove.F7.WcFill.alloc_split (lo := y.lo) (r := pk t P) (B := bufSz k) (k := k) (by omega) h4]
  obtain ⟨k9, hb9, hb10⟩ := ConLecheX86.Hand.Prove.F7.WcFill.c9f_at hk
  refine ConLecheX86.Hand.Prove.F7.WcFill.fill_exit_rspC (KView.withEnv W) hb9
    (ConLecheX86.Hand.Prove.F7.WcFill.c9f_len k9) y x σ φ emp ?F2 cur (pk t P - BitVec.ofNat 64 (bufSz k)) k
    ?hmem ?h15 ?hrcx ?hrsi h16 hk1 hkk ?hbuf ?hwr hrep hacc ?hret
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB, hsp]
    xent
  case h15 => exact hB.symm
  case hrcx => exact zx32 hbx hc32
  case hrsi =>
    show s0.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz k) = _
    rw [hsp]
  case hbuf => omega
  case hwr => exact R4.stack_wr harea (by omega) (by omega)
  case hret =>
    intro s1 args1 hargs1 _
    have hae : args1 = args := (Option.some.inj (hargs1.symm.trans hargs))
    rw [hae]
    simp only [ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillOut]
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB]
    have hsp' : (s0.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz k)) =
        pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length) := by rw [hsp, hwl]
    have hal' : (pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length)).toNat % 16 = 0 := by
      rw [hwl, hbN]; omega
    have hlim' : y.lim.toNat ≤ (pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length)).toNat + 120 := by
      rw [hwl, hbN]; omega
    have hsppk' : (pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length)).toNat ≤ (pk t P).toNat := by
      rw [hwl, hbN]; omega
    have h24' : (BitVec.ofNat 64 (bufSz k)).toNat = bufSz (args.map (BitVec.ofNat 32)).length := by
      rw [hwl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB64]
    have h16' : l.w16.toNat = (args.map (BitVec.ofNat 32)).length := by rw [hwl]; exact h16
    refine X86WP.Loop.nil_goto_at hb10 rfl ?_
    xstep 5
    ·
      xend
      exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
        (end_any hm (by xent))
    ·
      rename_i hf
      refine exit_runs (fun m0 hm0 => ?_)
      xgoto hk hm0
      xstep 1
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s0.regs.r15.toBitVec) (us := x.img.us) (by xent) hB1 (fun hU => ?_)
      obtain ⟨rd0, ra0⟩ := hU.unit l.w32 8 2 rfl hd2
      xrun hk
      clear rd0 ra0 hU
      have hte := tag8u_eq htag (by decide) h6
      obtain ⟨ty, body, rfl⟩ := lam_of_tag hte
      obtain ⟨hlty, hlb⟩ := lam_kids_live hwf hhv
      have hbody := lam_body_unit hrep.1 hhv h32
      have hφ1 : 1 ≤ φ := Whnf.fuel_pos hf hφ64
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [Whnf.fuel_sub1 hφ1 hφ64]
      xcut (.peel σ x (φ - 1) mf P cur (args.map (BitVec.ofNat 32)) body 1)
      · refine ⟨f' + 1, R4.com_next W K hC hsp' rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hal' hlim' hsppk'
          (Nat.sub_le _ _) ((R4.nsBody_args hargsA).trans ((R4.ncRest_call (core_lam H.hKC hhv)).trans
            (nlRest_lam hhv (by rw [hs_size, hwl]; omega)))) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl),
          hbx, hcur, by omega, hbody, ?_, h16', hsp', ?_, ?_, hlb, hwsl, shut_args hwf hargs hal32⟩
        all_goals first | trivial | rfl | omega | (rw [hwl]; omega)
      · refine ⟨{ l with w24 := BitVec.ofNat 64 (bufSz k) }, h16', h24', ?_⟩
        simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
          StoreCells2, hwl]
        rw [← hbp]
        simp only [hS, hB]
        simp only [hsp] at hm
        xsep hm
      · show (φ - 1) * 2 ^ 66 + (2 ^ 64 + 5 + ((args.map (BitVec.ofNat 32)).length - 1)) < n0
        rw [hwl]; omega

end ConLecheX86.F2.Prove.F7.WhnfCore
