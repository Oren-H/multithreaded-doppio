import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.F7.WcR3K
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.Prove.F7.WcR1EAux
import ConLecheX86.Hand.Prove.F7.WcFaNp
import ConLecheX86.Hand.Prove.F7.WcFaMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Hand.Prove.F7.WcFast

open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.WhnfCore
open ConLecheX86.Prove.F7 (HFD TowerCell cStackSlack fuelTop)
open ConLecheX86.Prove.F7.WhnfCore (Needs)

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

set_option maxHeartbeats 4000000 in
theorem fa_slow {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) {N : Needs}
    (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N) (hr4 : L.r = 4) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (hd : y.a.d < 2 ^ 64)
    (hS14 : t.regs.r14.toBitVec = y.S) (hB15 : t.regs.r15.toBitVec = y.B)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (harea : StackArea y.lo t.regs.rsp.toBitVec)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (htop : y.φ ≤ fuelTop) (hn : y.φ ≤ f + 1) (hφ2 : 2 ≤ y.φ)
    (hrep : KRep (KView.withEnv W) y.fe y.x y.σ) (hacc : KAcc (KView.withEnv W) y.S y.B y.x)
    (hvi : ∃ a0 b0, y.σ.store.viewE? y.a.i = some (.app a0 b0))
    (kk hh : Nat) (hnk : Red.numArgsS y.σ.store y.a.i 0 = some kk) (hfh : Red.appFnS y.σ.store y.a.i = some hh)
    (s : MachineData)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hdi : s.regs.rdi.toBitVec.toNat = y.a.i) (hsi : s.regs.rsi.toBitVec.toNat = y.a.f.toNat)
    (h9 : s.regs.r9.toBitVec.toNat = y.a.d)
    (hdx : s.regs.rdx.toBitVec.toNat = hh) (hax : s.regs.rax.toBitVec.toNat = kk)
    (n0 : Nat) (hn0 : (y.φ - 2) * 2 ^ 66 + 2 ^ 65 < n0) :
    ExitS (fun a s' => Runs a s' ((ConLecheX86.F2.Prove.F7.WhnfCore.cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__fa_slow") s (SepProp.Satisfies (FaMem W y R ra t)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  obtain ⟨a0, b0, hvc⟩ := hvi
  have hok := hrep.1
  have hlive : ConLecheX86.Prove.F7.LiveE y.σ.store y.a.i := by
    rw [ConLecheX86.Prove.F7.LiveE, hvc]; rfl
  obtain ⟨hi0, hi3, hlen, hi, hi32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hlive
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; lia
  have hfbt : ConLecheX86.Prove.F7.WhnfCore.fb t = t.regs.rsp.toBitVec - 120#64 := rfl
  have h9v : s.regs.r9.toBitVec = BitVec.ofNat 64 y.a.d := by
    apply BitVec.eq_of_toNat_eq; rw [h9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  have hcv : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = BitVec.ofNat 64 y.a.f.toNat := by
    apply BitVec.eq_of_toNat_eq
    have : y.a.f.toNat < 2 := by cases y.a.f <;> decide
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hsi]
    lia
  have h56 : y.S + 56#64 = t.regs.r14.toBitVec + 56#64 := by rw [hS14]
  have h64 : y.S + 64#64 = t.regs.r14.toBitVec + 64#64 := by rw [hS14]
  have hSw : WrOK t.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1.1
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst
    { s with regs := { s.regs with rsp := t.regs.rsp, r14 := t.regs.r14 } }
    (by rw [← hsp, ← hsaved.2.2.2.2.1]) ?_
  simp only [FaMem]
  xstep 3
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted rfl
      hsaved.2.2.2.2.2 hdf Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
  rename_i hg
  have hlim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    simpa [BitVec.ult] using hg
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfbN : (ConLecheX86.Prove.F7.WhnfCore.fb t).toNat = t.regs.rsp.toBitVec.toNat - 120 :=
    ConLecheX86.Prove.F7.WhnfCore.R1Aux.fb_toNat (by lia)
  rw [ConLecheX86.Prove.F7.WhnfCore.EntryAux.area_split120 (r := t.regs.rsp.toBitVec) hslack]
  xrun hk stops ["whnf_core__app_k"]
  refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => ?hmem)
    (exitS_sepExists (fun l => ConLecheX86.F2.Prove.F7.WhnfCore.app_k W K L hk H f hbelow y R ra t y.σ y.x
      (y.φ - 2) 4611686018427387903 [] y.a.i hd n0 hn0 l _ ?hcom ?hbx ?hφm a0 b0 hvc kk hh hnk hfh ?hrax ?hrdx))
  case hcom =>
    refine ⟨hS14, hB15, hal, harea, hlo, hlim, htop, ?_, rfl, rfl, rfl, hsaved.2.2.2.2.2, hdf,
      ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, Nat.le_refl _, by simp only [List.length_nil]; lia, rfl, hn, by lia,
      fun _ _ _ => rfl, ?_, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hacc, by simp,
      fun _ => rfl⟩
    · show t.regs.rsp.toBitVec - 120#64 = ConLecheX86.Prove.F7.WhnfCore.pk t []
      rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt]
    · rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbN]; lia
    · rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbN]; lia
    · show (K y.fe (f + 1) y.e).whnfCore y.a.f y.a.d y.a.i y.σ = _
      rw [H.hKC, start_at hr4 hvc (.inr rfl), ConLecheX86.Prove.F7.WhnfCore.fuel_succ]
  case hbx => exact ConLecheX86.Prove.F7.Whnf.zext32 hdi hi32
  case hφm => unfold fuelTop at htop; lia
  case hrax => exact hax
  case hrdx => exact hdx
  case hmem =>
    have e104 : t.regs.rsp.toBitVec - 104#64 = (t.regs.rsp.toBitVec - 120#64) + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e112 : t.regs.rsp.toBitVec - 112#64 = (t.regs.rsp.toBitVec - 120#64) + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e40 : t.regs.rsp.toBitVec - 40#64 = (t.regs.rsp.toBitVec - 120#64) + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e104, e112, e40, ConLecheX86.Hand.Prove.F7.WcFaNp.locs64] at hm
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm
    obtain ⟨l, hl⟩ := ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.1 hm
    refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
    refine SepProp.Satisfies.mono ?_ hl
    rw [hr4]
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    refine Entails.trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (ConLecheX86.Hand.Prove.F7.WcFaNp.fr_start _ _ _ _ _))))))
    simp only [ ConLecheX86.Prove.F7.WhnfCore.Saved,
      ConLecheX86.Prove.F7.WhnfCore.PendAt, ConLecheX86.Prove.F7.WhnfCore.pk_nil, ConLecheX86.Prove.F7.KnotWords,
      ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, SepProp.emp_sepConj, SepProp.sepConj_emp]
    rw [ConLecheX86.F2.Prove.F7.Whnf.KCells_eq_at _ _ hB15, hfbt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
      ← hsaved.2.2.2.1, h56, h64, fuel_sub2 hφ2 htop', ← h9v, ← hcv]
    xent

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **From `whnf_core__fa_np`**: the head `hh` of `i` (in `rdx`), a node that is not a constant, and the count `kk`
of its arguments (in `rax`). In the cheap mode, `hh` a projection whose scrutinee's spine head is a constant whose
environment word is not 0 and whose record is neither a constructor's nor a recursor's: the fuel word counted down
by four more (a give-up below four), the stack test at `rsp - 160` (a give-up below the limit word), and
`whnf_core` returns `i`; any other case: `whnf_core__fa_slow`. -/
theorem fa_np {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) {N : Needs}
    (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N) (hr4 : L.r = 4) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (hd : y.a.d < 2 ^ 64)
    (hS14 : t.regs.r14.toBitVec = y.S) (hB15 : t.regs.r15.toBitVec = y.B)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (harea : StackArea y.lo t.regs.rsp.toBitVec)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (htop : y.φ ≤ fuelTop) (hn : y.φ ≤ f + 1) (hφ2 : 2 ≤ y.φ)
    (hrep : KRep (KView.withEnv W) y.fe y.x y.σ) (hacc : KAcc (KView.withEnv W) y.S y.B y.x)
    (hvi : ∃ a0 b0, y.σ.store.viewE? y.a.i = some (.app a0 b0))
    (kk hh : Nat) (hnk : Red.numArgsS y.σ.store y.a.i 0 = some kk) (hfh : Red.appFnS y.σ.store y.a.i = some hh)
    (vh : NodeE) (hvh : y.σ.store.viewE? hh = some vh)
    (s : MachineData)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hdi : s.regs.rdi.toBitVec.toNat = y.a.i) (hsi : s.regs.rsi.toBitVec.toNat = y.a.f.toNat)
    (h9 : s.regs.r9.toBitVec.toNat = y.a.d)
    (hdx : s.regs.rdx.toBitVec.toNat = hh) (hax : s.regs.rax.toBitVec.toNat = kk)
    (n0 : Nat) (hn0 : (y.φ - 2) * 2 ^ 66 + 2 ^ 65 < n0) :
    ExitS (fun a s' => Runs a s' ((ConLecheX86.F2.Prove.F7.WhnfCore.cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__fa_np") s (SepProp.Satisfies (FaMem W y R ra t)) := by
  obtain ⟨a0, b0, hvc⟩ := id hvi
  have hok := hrep.1
  have hlive : ConLecheX86.Prove.F7.LiveE y.σ.store y.a.i := by
    rw [ConLecheX86.Prove.F7.LiveE, hvc]; rfl
  obtain ⟨-, -, -, -, hi32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hlive
  obtain ⟨htag, -, hh2, hh3, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; lia
  have hSw : WrOK t.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1.1
  have hBacc : RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) := hB15 ▸ hacc.1.2.1
  have hra : RdOK t.regs.rsp.toBitVec 8 := by
    have h := (harea.guard (slack := 0) (by have := harea.1; lia)).1
    simpa using h
  have hb0 : s.regs.rdx.toBitVec.toNat < y.x.img.us.length := by lia
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst
    { s with regs := { s.regs with rsp := t.regs.rsp, r14 := t.regs.r14, r15 := t.regs.r15 } }
    (by rw [← hsp, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]) ?_
  simp only [FaMem]
  xstep 3
  ·
    exact fa_slow W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc hvi kk hh hnk hfh
      _ (by first | rfl | exact hsp) (by exact ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, rfl, rfl⟩)
      (by exact hdf) (by exact hdi) (by exact hsi) (by exact h9) (by exact hdx) (by exact hax) n0 hn0
  rename_i hz
  have hfa : y.a.f = true := by
    cases hf : y.a.f with
    | true => rfl
    | false =>
      exfalso
      have hsi0 : s.regs.rsi.toBitVec.toNat = 0 := by rw [hsi, hf]; rfl
      have h0 : BitVec.setWidth 32 s.regs.rsi.toBitVec = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, hsi0, BitVec.toNat_ofNat]
      simp [h0] at hz
  xstep 2
  ·
    exact fa_slow W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc hvi kk hh hnk hfh
      _ (by first | rfl | exact hsp) (by exact ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, rfl, rfl⟩)
      (by exact hdf) (by exact hdi) (by exact hsi) (by exact h9) (by exact hdx) (by exact hax) n0 hn0
  rename_i h11
  rw [hdx] at h11
  have h11' : tagOf (.e vh) = 11 := by
    rw [← htag, ← ConLecheX86.F2.Prove.F5.Spine.tag_byte, h11]; rfl
  obtain ⟨sn, ix, pe, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.LoopAux.proj_of_tag h11'
  obtain ⟨hsnh, hpeh, hpel⟩ := ConLecheX86.Prove.F7.WhnfCore.proj_kids hok.wf hvh
  have hpe32 : pe < 2 ^ 32 := (ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hpel).2.2.2.2
  have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsnh hh32
  have hF : u64At y.x.img.us (hh + 2) = pack sn pe ∧ u64At y.x.img.us (hh + 6) = BitVec.ofNat 64 ix :=
    fields_of hok hvh
  have hu3 : y.x.img.us.getD (hh + 3) 0 = BitVec.ofNat 32 pe := (u64At_pack hF.1 hsn32 hpe32).2
  have h4 := node4_span hok hvh rfl
  have hb3 : s.regs.rdx.toBitVec.toNat + 3 < y.x.img.us.length := by lia
  xrun hk stops ["whnf_core__fa_np_walk"]
  obtain ⟨ph, hfp, hlp⟩ := ConLecheX86.Hand.Prove.F7.WcSkip.fn_some hok.wf pe hpel
  refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => SepProp.Satisfies.mono (by dsimp only; xent) hm)
    (ConLecheX86.Hand.Prove.F7.WcFaNp.fa_np_walk
      (Q := ((t.regs.r14.toBitVec + 64#64) ↦₆₄ (BitVec.ofNat 64 y.φ - 2#64)) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((t.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗ Whnf.KRest (KView.withEnv W) y.S y.B y.x ∗ TowerCell y.S y.e ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ R) hk hok ph pe _ ?_ hpel hfp hBacc
      (fun v fl dm hvx => ?_))
  · show (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = pe
    rw [hdx]; exact unit_val hu3 hpe32
  refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (M' := SepProp.Satisfies (FaMem W y R ra t))
    (fun m hm => SepProp.Satisfies.mono (by dsimp only; simp only [FaMem]; xent) hm) ?_
  obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp hlp
  obtain ⟨htagp, hfldp, hp2, hp3, hp32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvp
  have hb0 : v.toBitVec.toNat < y.x.img.us.length := by lia
  have hb2 : v.toBitVec.toNat + 2 < y.x.img.us.length := by lia
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  simp only [FaMem, Whnf.KRest]
  rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells]
  rw [← hS14, ← fuel_sub2 hφ2 htop']
  have hI32 : v.toBitVec.toNat < 2 ^ 32 := by rw [hvx]; exact hp32
  xstep 1
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
    (MemRd.of_words32_ix0_lowU (a := t.regs.r15.toBitVec) (idx := v.toBitVec) (us := y.x.img.us) (w := .W8)
      (BitVec.add_zero _) rfl (by xent) (by decide) hb0)
    (unit_acc (c := 0) hBacc hI32 hb0 (by decide) (by decide) (by decide))) OpRdM.imm ?_
  xstep 1
  all_goals try
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (M' := SepProp.Satisfies (FaMem W y R ra t))
      (fun m hm => ?_)
      (fa_slow W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc hvi kk hh hnk hfh
        _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ n0 hn0)
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [FaMem, Whnf.KRest]
      rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← hS14, ← fuel_sub2 hφ2 htop']
      xent
    all_goals first
      | rfl
      | exact ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, rfl, rfl⟩
      | exact hdf
      | exact hdi
      | exact hsi
      | exact h9
      | exact hdx
      | exact hax
  rename_i h4c
  rw [hvx] at h4c
  have h4' : tagOf (.e vp) = 4 := by rw [← htagp, ← ConLecheX86.F2.Prove.F5.Spine.tag_byte, h4c]; rfl
  obtain ⟨cn, us', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4'
  have hfld' : u64At y.x.img.us (ph + 2) = pack cn us' := hfldp
  obtain ⟨vn, hvn⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_name' hok.wf hvp
  obtain ⟨Ls, hL⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_us hok.wf hvp
  obtain ⟨-, hus2, hus32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.ls_word hok hL
  obtain ⟨hcn2, hcn32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.node_lt hok hvn
  simp only [Handle] at hus32 hus2 hcn32 hcn2 hfld'
  obtain ⟨hcnu0, -⟩ := u64At_pack hfld' hcn32 hus32
  have hcnu : y.x.img.us.getD (ph + 2) 0#32 = BitVec.ofNat 32 cn := hcnu0
  have hcnv : (BitVec.setWidth 64 (y.x.img.us.getD (v.toBitVec.toNat + 2) 0#32)).toNat = cn := by
    rw [hvx, hcnu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hcn32
  have hnwl := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
  have hb4 : (BitVec.setWidth 64 (y.x.img.us.getD (v.toBitVec.toNat + 2) 0#32)).toNat + 4 <
      y.x.img.us.length := by lia
  have hU32 : (BitVec.setWidth 64 (y.x.img.us.getD (v.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32 := by
    rw [hcnv]; exact hcn32
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
    (MemRd.of_words32_ix (a := t.regs.r15.toBitVec) (idx := v.toBitVec) (vs := y.x.img.us) (c := 8)
      rfl rfl rfl (by decide) (by xent) hb2)
    (unit_acc hBacc hI32 hb2 (by decide) (by decide) (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
    (MemRd.of_words32_ix (a := t.regs.r15.toBitVec)
      (idx := BitVec.setWidth 64 (y.x.img.us.getD (v.toBitVec.toNat + 2) 0#32))
      (vs := y.x.img.us) (c := 16) rfl rfl rfl (by decide) (by xent) hb4)
    (unit_acc hBacc hU32 hb4 (by decide) (by decide) (by decide)))) WrM.reg32 ?_
  xnorm
  xstep 2
  all_goals try
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (M' := SepProp.Satisfies (FaMem W y R ra t))
      (fun m hm => ?_)
      (fa_slow W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc hvi kk hh hnk hfh
        _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ n0 hn0)
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [FaMem, Whnf.KRest]
      rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← hS14, ← fuel_sub2 hφ2 htop']
      xent
    all_goals first
      | rfl
      | exact ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, rfl, rfl⟩
      | exact hdf
      | exact hdi
      | exact hsi
      | exact h9
      | exact hdx
      | exact hax
  rename_i hnz
  rw [hcnv] at hnz ⊢
  have hw0 : (y.x.img.us.getD (cn + 4) 0#32).toNat ≠ 0 := ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
  have hnwv := ConLecheX86.F2.Prove.Env.nw_toNat y.x.img.us cn
  have hw : ConLecheX86.F2.Prove.Env.nw y.x.img.us cn ≠ 0 := by rw [hnwv]; exact hw0
  obtain ⟨c, hfind, hcrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hrep.2.2.1.1 hvn hw
  have hol := hcrec.1
  have het := hrep.2.2.1.1.et_le
  have hgeoE := hrep.2.2.1.1.eb_geom
  have hS1 : RdOK t.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hE1 : RdOK y.x.env.eb (8 * y.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  have hu32 := (y.x.img.us.getD (cn + 4) 0#32).isLt
  have hix : (BitVec.setWidth 64 (y.x.img.us.getD (cn + 4) 0#32) * 8#64).toNat / 8 =
      ConLecheX86.F2.Prove.Env.nw y.x.img.us cn := by
    rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; lia
  xrun hk stops ["whnf_core__fa_slow"]
  all_goals try
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (M' := SepProp.Satisfies (FaMem W y R ra t))
      (fun m hm => ?_)
      (fa_slow W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc hvi kk hh hnk hfh
        _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ n0 hn0)
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [FaMem, Whnf.KRest]
      rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← hS14, ← fuel_sub2 hφ2 htop']
      xent
    all_goals first
      | rfl
      | exact ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, rfl, rfl⟩
      | exact hdf
      | exact hdi
      | exact hsi
      | exact h9
      | exact hdx
      | exact hax
  all_goals try
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted rfl
      rfl hdf Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
  rename_i hk5 hk6 _ _
  rw [hix] at hk5 hk6
  have hφ6 : 4 ≤ y.φ - 2 := ConLecheX86.Hand.Prove.F7.WcFaNp.fuel_ge4 (by assumption) (by lia)
  obtain ⟨f', hf'⟩ : ∃ f', f + 1 = f' + 3 := ⟨f - 2, by lia⟩
  have hnc : ∀ cv a b c', y.fe.findV y.σ.store cn ≠ some (.ctorInfo cv a b c') := by
    intro cv a b c' h
    rw [hfind] at h
    cases h
    exact ConLecheX86.Hand.Prove.F7.WcSkip.kind_ne_ctor hcrec hk5 cv a b c' rfl
  have hnr : ∀ cv mI rP isK rules, y.fe.findV y.σ.store cn ≠ some (.recInfo cv mI rP isK rules) := by
    intro cv mI rP isK rules h
    rw [hfind] at h
    cases h
    exact ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_kind_ne hcrec hk6 cv mI rP isK rules rfl
  have hmod : (K y.fe (f' + 3) y.e).whnfCore true y.a.d y.a.i y.σ = .ok (y.a.i, y.σ) :=
    ConLecheX86.Hand.Prove.F7.WcFaNp.app_model (L := L) H.hKC hok.wf hvc hfh hvh hpel hfp hvp
      ⟨Ls.length, by simp only [Store.lsLen?, hL, Option.map_some]⟩ hnr hnc
  rw [ConLecheX86.Hand.Prove.F7.WcFaNp.fuel_sub4 hφ6 (by lia)]
  xend
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ y.a.i y.σ y.x (y.φ - 2 - 4) ?_ (by first | rfl | exact hdf)
    ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
    ⟨?_, ⟨ConLecheX86.Prove.F7.Whnf.zext32 hdi hi32, hlive⟩, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
      Store.Ext.refl _, by lia, fun _ _ _ => rfl⟩ ?_
  · rfl
  · show (K y.fe (f + 1) y.e).whnfCore y.a.f y.a.d y.a.i y.σ = _
    rw [hfa, hf', hmod]
  · refine SepProp.Satisfies.mono (ConLecheX86.Prove.F7.Whnf.ret_cell (v := ra.toBitVec) ?_) hm
    rw [ConLecheX86.F2.Prove.F7.Whnf.KCells_eq_at _ _ hB15]
    simp only [ConLecheX86.F2.Prove.F7.Whnf.KRest, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F7.FuelCell]
    rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    simp only [← hS14]
    xent

set_option maxHeartbeats 4000000 in
/-- **From `whnf_core__fa_head`**: the head `hh` of `i` (in `rdx`), a node that is not an application, and the count
`kk` of its arguments (in `rax`). A constant head whose environment word is not 0 and whose record is not a
recursor's: `whnf_core` returns `i`; a head that is not a constant: `whnf_core__fa_np`; any other head:
`whnf_core__fa_slow`. -/
theorem fa_head {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) {N : Needs}
    (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N) (hr4 : L.r = 4) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (hd : y.a.d < 2 ^ 64)
    (hS14 : t.regs.r14.toBitVec = y.S) (hB15 : t.regs.r15.toBitVec = y.B)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (harea : StackArea y.lo t.regs.rsp.toBitVec)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hra : RdOK t.regs.rsp.toBitVec 8)
    (htop : y.φ ≤ fuelTop) (hn : y.φ ≤ f + 1) (hφ2 : 2 ≤ y.φ)
    (hrep : KRep (KView.withEnv W) y.fe y.x y.σ) (hacc : KAcc (KView.withEnv W) y.S y.B y.x)
    (hvi : ∃ a0 b0, y.σ.store.viewE? y.a.i = some (.app a0 b0))
    (kk hh : Nat) (hnk : Red.numArgsS y.σ.store y.a.i 0 = some kk) (hfh : Red.appFnS y.σ.store y.a.i = some hh)
    (vh : NodeE) (hvh : y.σ.store.viewE? hh = some vh) (hna : ∀ a b, vh ≠ .app a b)
    (s : MachineData)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hdi : s.regs.rdi.toBitVec.toNat = y.a.i) (hsi : s.regs.rsi.toBitVec.toNat = y.a.f.toNat)
    (h9 : s.regs.r9.toBitVec.toNat = y.a.d)
    (hdx : s.regs.rdx.toBitVec.toNat = hh) (hax : s.regs.rax.toBitVec.toNat = kk)
    (n0 : Nat) (hn0 : (y.φ - 2) * 2 ^ 66 + 2 ^ 65 < n0) :
    ExitS (fun a s' => Runs a s' ((ConLecheX86.F2.Prove.F7.WhnfCore.cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__fa_head") s (SepProp.Satisfies (FaMem W y R ra t)) := by
  obtain ⟨a0, b0, hvc⟩ := id hvi
  have hok := hrep.1
  have hlive : ConLecheX86.Prove.F7.LiveE y.σ.store y.a.i := by
    rw [ConLecheX86.Prove.F7.LiveE, hvc]; rfl
  obtain ⟨-, -, -, -, hi32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hlive
  obtain ⟨htag, hfld, hh2, hh3, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14, hS14]
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; lia
  have h56 : y.S + 56#64 = t.regs.r14.toBitVec + 56#64 := by rw [hS14]
  have h64 : y.S + 64#64 = t.regs.r14.toBitVec + 64#64 := by rw [hS14]
  have hB1 : RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [hB15]; exact hacc.1.2.1
  have hb0 : s.regs.rdx.toBitVec.toNat < y.x.img.us.length := by lia
  have hb2 : s.regs.rdx.toBitVec.toNat + 2 < y.x.img.us.length := by lia
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [FaMem, ConLecheX86.F2.Prove.F7.Whnf.KRest] at hm0
  rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl] at hm0
  simp only [ConLecheX86.Prove.Env.EnvCells] at hm0
  xgoto hk hm0
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst
    { s with regs := { s.regs with rsp := t.regs.rsp, r14 := UInt64.ofBitVec y.S, r15 := t.regs.r15 } }
    (by rw [← hsp, ← h14', ← h15]) ?_
  have hI32 : s.regs.rdx.toBitVec.toNat < 2 ^ 32 := by rw [hdx]; exact hh32
  xstep 1
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
    (MemRd.of_words32_ix0_lowU (a := t.regs.r15.toBitVec) (idx := s.regs.rdx.toBitVec) (us := y.x.img.us) (w := .W8)
      (BitVec.add_zero _) rfl (by xent) (by decide) hb0)
    (unit_acc (c := 0) hB1 hI32 hb0 (by decide) (by decide) (by decide))) OpRdM.imm ?_
  xstep 1
  all_goals try
    exact fa_np W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc hvi kk hh hnk hfh
      vh hvh _ (by first | rfl | exact hsp) (by exact ⟨hbx, hbp, h12, h13, UInt64.toBitVec_inj.mp hS14.symm, rfl⟩)
      (by exact hdf) (by exact hdi) (by exact hsi) (by exact h9) (by exact hdx) (by exact hax) n0 hn0
  rename_i h4
  rw [hdx] at h4
  have h4' : tagOf (.e vh) = 4 := by rw [← htag, ← ConLecheX86.F2.Prove.F5.Spine.tag_byte, h4]; rfl
  obtain ⟨cn, us', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4'
  have hfld' : u64At y.x.img.us (hh + 2) = pack cn us' := hfld
  obtain ⟨vn, hvn⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_name' hok.wf hvh
  obtain ⟨Ls, hL⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_us hok.wf hvh
  obtain ⟨-, hus2, hus32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.ls_word hok hL
  obtain ⟨hcn2, hcn32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.node_lt hok hvn
  simp only [Handle] at hus32 hus2 hcn32 hcn2 hfld'
  obtain ⟨hcnu0, -⟩ := u64At_pack hfld' hcn32 hus32
  have hcnu : y.x.img.us.getD (hh + 2) 0#32 = BitVec.ofNat 32 cn := hcnu0
  have hcnv : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = cn := by
    rw [hdx, hcnu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hcn32
  have hnwl := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
  have hb4 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat + 4 <
      y.x.img.us.length := by lia
  have hU32 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32 := by
    rw [hcnv]; exact hcn32
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
    (MemRd.of_words32_ix (a := t.regs.r15.toBitVec) (idx := s.regs.rdx.toBitVec) (vs := y.x.img.us) (c := 8)
      rfl rfl rfl (by decide) (by xent) hb2)
    (unit_acc hB1 hI32 hb2 (by decide) (by decide) (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
    (MemRd.of_words32_ix (a := t.regs.r15.toBitVec)
      (idx := BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32))
      (vs := y.x.img.us) (c := 16) rfl rfl rfl (by decide) (by xent) hb4)
    (unit_acc hB1 hU32 hb4 (by decide) (by decide) (by decide)))) WrM.reg32 ?_
  xnorm
  xstep 2
  all_goals try
    exact fa_slow W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc hvi kk hh hnk hfh
      _ (by first | rfl | exact hsp) (by exact ⟨hbx, hbp, h12, h13, UInt64.toBitVec_inj.mp hS14.symm, rfl⟩) (by exact hdf)
      (by exact hdi) (by exact hsi) (by exact h9) (by exact hdx) (by exact hax) n0 hn0
  rename_i hnz
  rw [hcnv] at hnz ⊢
  have hw0 : (y.x.img.us.getD (cn + 4) 0#32).toNat ≠ 0 := ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
  have hnwv := ConLecheX86.F2.Prove.Env.nw_toNat y.x.img.us cn
  have hw : ConLecheX86.F2.Prove.Env.nw y.x.img.us cn ≠ 0 := by rw [hnwv]; exact hw0
  obtain ⟨c, hfind, hcrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hrep.2.2.1.1 hvn hw
  have hol := hcrec.1
  have het := hrep.2.2.1.1.et_le
  have hgeo := hrep.2.2.1.1.eb_geom
  have hS1 : RdOK y.S 4096 := RdOK.of_wr hacc.1.1
  have hE1 : RdOK y.x.env.eb (8 * y.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  have hu32 := (y.x.img.us.getD (cn + 4) 0#32).isLt
  have hix : (BitVec.setWidth 64 (y.x.img.us.getD (cn + 4) 0#32) * 8#64).toNat / 8 =
      ConLecheX86.F2.Prove.Env.nw y.x.img.us cn := by
    rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; lia
  xrun hk stops ["whnf_core__fa_slow"]
  all_goals try
    exact fa_slow W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc hvi kk hh hnk hfh
      _ (by first | rfl | exact hsp) (by exact ⟨hbx, hbp, h12, h13, UInt64.toBitVec_inj.mp hS14.symm, rfl⟩) (by exact hdf)
      (by exact hdi) (by exact hsi) (by exact h9) (by exact hdx) (by exact hax) n0 hn0
  rename_i hk6
  rw [hix] at hk6
  have hnr : ∀ cv mI rP isK rules, y.fe.findV y.σ.store cn ≠ some (.recInfo cv mI rP isK rules) := by
    intro cv mI rP isK rules h
    rw [hfind] at h
    cases h
    exact ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_kind_ne hcrec hk6 cv mI rP isK rules rfl
  xend
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ y.a.i y.σ y.x (y.φ - 2) ?_ hdf
    ⟨hbx, hbp, h12, h13, UInt64.toBitVec_inj.mp hS14.symm, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
    ⟨?_, ⟨ConLecheX86.Prove.F7.Whnf.zext32 hdi hi32, hlive⟩, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
      Store.Ext.refl _, by lia, fun _ _ _ => rfl⟩ ?_
  · rfl
  · show (K y.fe (f + 1) y.e).whnfCore y.a.f y.a.d y.a.i y.σ = _
    rw [H.hKC, start_eq hvc, ConLecheX86.Prove.F7.WhnfCore.fuel_succ,
      ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.app_done hvc hfh hvh rfl (stuck_norec hvh hnr), finH_nil]
    rfl
  · refine SepProp.Satisfies.mono (ConLecheX86.Prove.F7.Whnf.ret_cell (v := ra.toBitVec) ?_) (by assumption)
    rw [ConLecheX86.F2.Prove.F7.Whnf.KCells_eq_at _ _ hB15]
    simp only [ConLecheX86.F2.Prove.F7.Whnf.KRest, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F7.FuelCell]
    rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [h56, h64, fuel_sub2 hφ2 htop']
    xent

set_option maxHeartbeats 4000000 in
theorem fa_one {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) {N : Needs}
    (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N) (hr4 : L.r = 4) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (hd : y.a.d < 2 ^ 64)
    (hS14 : t.regs.r14.toBitVec = y.S) (hB15 : t.regs.r15.toBitVec = y.B)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (harea : StackArea y.lo t.regs.rsp.toBitVec)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hra : RdOK t.regs.rsp.toBitVec 8)
    (htop : y.φ ≤ fuelTop) (hn : y.φ ≤ f + 1) (hφ2 : 2 ≤ y.φ)
    (hrep : KRep (KView.withEnv W) y.fe y.x y.σ) (hacc : KAcc (KView.withEnv W) y.S y.B y.x)
    (hvi : ∃ a0 b0, y.σ.store.viewE? y.a.i = some (.app a0 b0))
    (kk hh : Nat) (hnk : Red.numArgsS y.σ.store y.a.i 0 = some kk) (hfh : Red.appFnS y.σ.store y.a.i = some hh)
    (vh : NodeE) (hvh : y.σ.store.viewE? hh = some vh) (hna : ∀ a b, vh ≠ .app a b)
    (s : MachineData)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hdi : s.regs.rdi.toBitVec.toNat = y.a.i) (hsi : s.regs.rsi.toBitVec.toNat = y.a.f.toNat)
    (h9 : s.regs.r9.toBitVec.toNat = y.a.d)
    (hdx : s.regs.rdx.toBitVec.toNat = hh) (hax : (s.regs.rax.toBitVec + 1#64).toNat = kk)
    (n0 : Nat) (hn0 : (y.φ - 2) * 2 ^ 66 + 2 ^ 65 < n0) :
    ExitS (fun a s' => Runs a s' ((ConLecheX86.F2.Prove.F7.WhnfCore.cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__fa_one") s (SepProp.Satisfies (FaMem W y R ra t)) := by
  obtain ⟨a0, b0, hvc⟩ := id hvi
  have hok := hrep.1
  have hlive : ConLecheX86.Prove.F7.LiveE y.σ.store y.a.i := by
    rw [ConLecheX86.Prove.F7.LiveE, hvc]; rfl
  obtain ⟨-, -, -, -, hi32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hlive
  obtain ⟨htag, hfld, hh2, hh3, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14, hS14]
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; lia
  have h56 : y.S + 56#64 = t.regs.r14.toBitVec + 56#64 := by rw [hS14]
  have h64 : y.S + 64#64 = t.regs.r14.toBitVec + 64#64 := by rw [hS14]
  have hB1 : RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [hB15]; exact hacc.1.2.1
  have hb0 : s.regs.rdx.toBitVec.toNat < y.x.img.us.length := by lia
  have hb2 : s.regs.rdx.toBitVec.toNat + 2 < y.x.img.us.length := by lia
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [FaMem, ConLecheX86.F2.Prove.F7.Whnf.KRest] at hm0
  rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl] at hm0
  simp only [ConLecheX86.Prove.Env.EnvCells] at hm0
  xgoto hk hm0
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst
    { s with regs := { s.regs with rsp := t.regs.rsp, r14 := UInt64.ofBitVec y.S, r15 := t.regs.r15 } }
    (by rw [← hsp, ← h14', ← h15]) ?_
  have hI32 : s.regs.rdx.toBitVec.toNat < 2 ^ 32 := by rw [hdx]; exact hh32
  xstep 2
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
    (MemRd.of_words32_ix0_lowU (a := t.regs.r15.toBitVec) (idx := s.regs.rdx.toBitVec) (us := y.x.img.us) (w := .W8)
      (BitVec.add_zero _) rfl (by xent) (by decide) hb0)
    (unit_acc (c := 0) hB1 hI32 hb0 (by decide) (by decide) (by decide))) OpRdM.imm ?_
  xstep 1
  all_goals try
    exact fa_np W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc hvi kk hh hnk hfh
      vh hvh _ (by first | rfl | exact hsp) (by exact ⟨hbx, hbp, h12, h13, UInt64.toBitVec_inj.mp hS14.symm, rfl⟩)
      (by exact hdf) (by exact hdi) (by exact hsi) (by exact h9) (by exact hdx) (by exact hax) n0 hn0
  rename_i h4
  rw [hdx] at h4
  have h4' : tagOf (.e vh) = 4 := by rw [← htag, ← ConLecheX86.F2.Prove.F5.Spine.tag_byte, h4]; rfl
  obtain ⟨cn, us', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4'
  have hfld' : u64At y.x.img.us (hh + 2) = pack cn us' := hfld
  obtain ⟨vn, hvn⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_name' hok.wf hvh
  obtain ⟨Ls, hL⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_us hok.wf hvh
  obtain ⟨-, hus2, hus32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.ls_word hok hL
  obtain ⟨hcn2, hcn32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.node_lt hok hvn
  simp only [Handle] at hus32 hus2 hcn32 hcn2 hfld'
  obtain ⟨hcnu0, -⟩ := u64At_pack hfld' hcn32 hus32
  have hcnu : y.x.img.us.getD (hh + 2) 0#32 = BitVec.ofNat 32 cn := hcnu0
  have hcnv : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = cn := by
    rw [hdx, hcnu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hcn32
  have hnwl := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
  have hb4 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat + 4 <
      y.x.img.us.length := by lia
  have hU32 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32 := by
    rw [hcnv]; exact hcn32
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
    (MemRd.of_words32_ix (a := t.regs.r15.toBitVec) (idx := s.regs.rdx.toBitVec) (vs := y.x.img.us) (c := 8)
      rfl rfl rfl (by decide) (by xent) hb2)
    (unit_acc hB1 hI32 hb2 (by decide) (by decide) (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
    (MemRd.of_words32_ix (a := t.regs.r15.toBitVec)
      (idx := BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32))
      (vs := y.x.img.us) (c := 16) rfl rfl rfl (by decide) (by xent) hb4)
    (unit_acc hB1 hU32 hb4 (by decide) (by decide) (by decide)))) WrM.reg32 ?_
  xnorm
  xstep 2
  all_goals try
    exact fa_slow W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc hvi kk hh hnk hfh
      _ (by first | rfl | exact hsp) (by exact ⟨hbx, hbp, h12, h13, UInt64.toBitVec_inj.mp hS14.symm, rfl⟩) (by exact hdf)
      (by exact hdi) (by exact hsi) (by exact h9) (by exact hdx) (by exact hax) n0 hn0
  rename_i hnz
  rw [hcnv] at hnz ⊢
  have hw0 : (y.x.img.us.getD (cn + 4) 0#32).toNat ≠ 0 := ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
  have hnwv := ConLecheX86.F2.Prove.Env.nw_toNat y.x.img.us cn
  have hw : ConLecheX86.F2.Prove.Env.nw y.x.img.us cn ≠ 0 := by rw [hnwv]; exact hw0
  obtain ⟨c, hfind, hcrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hrep.2.2.1.1 hvn hw
  have hol := hcrec.1
  have het := hrep.2.2.1.1.et_le
  have hgeo := hrep.2.2.1.1.eb_geom
  have hS1 : RdOK y.S 4096 := RdOK.of_wr hacc.1.1
  have hE1 : RdOK y.x.env.eb (8 * y.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  have hu32 := (y.x.img.us.getD (cn + 4) 0#32).isLt
  have hix : (BitVec.setWidth 64 (y.x.img.us.getD (cn + 4) 0#32) * 8#64).toNat / 8 =
      ConLecheX86.F2.Prove.Env.nw y.x.img.us cn := by
    rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; lia
  xrun hk stops ["whnf_core__fa_slow"]
  all_goals try
    exact fa_slow W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc hvi kk hh hnk hfh
      _ (by first | rfl | exact hsp) (by exact ⟨hbx, hbp, h12, h13, UInt64.toBitVec_inj.mp hS14.symm, rfl⟩) (by exact hdf)
      (by exact hdi) (by exact hsi) (by exact h9) (by exact hdx) (by exact hax) n0 hn0
  rename_i hk6
  rw [hix] at hk6
  have hnr : ∀ cv mI rP isK rules, y.fe.findV y.σ.store cn ≠ some (.recInfo cv mI rP isK rules) := by
    intro cv mI rP isK rules h
    rw [hfind] at h
    cases h
    exact ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_kind_ne hcrec hk6 cv mI rP isK rules rfl
  xend
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ y.a.i y.σ y.x (y.φ - 2) ?_ hdf
    ⟨hbx, hbp, h12, h13, UInt64.toBitVec_inj.mp hS14.symm, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
    ⟨?_, ⟨ConLecheX86.Prove.F7.Whnf.zext32 hdi hi32, hlive⟩, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
      Store.Ext.refl _, by lia, fun _ _ _ => rfl⟩ ?_
  · rfl
  · show (K y.fe (f + 1) y.e).whnfCore y.a.f y.a.d y.a.i y.σ = _
    rw [H.hKC, start_eq hvc, ConLecheX86.Prove.F7.WhnfCore.fuel_succ,
      ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.app_done hvc hfh hvh rfl (stuck_norec hvh hnr), finH_nil]
    rfl
  · refine SepProp.Satisfies.mono (ConLecheX86.Prove.F7.Whnf.ret_cell (v := ra.toBitVec) ?_) (by assumption)
    rw [ConLecheX86.F2.Prove.F7.Whnf.KCells_eq_at _ _ hB15]
    simp only [ConLecheX86.F2.Prove.F7.Whnf.KRest, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F7.FuelCell]
    rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [h56, h64, fuel_sub2 hφ2 htop']
    xent

set_option maxHeartbeats 4000000 in
/-- **The walk from `whnf_core__fa_loop`**: `rdx` = the current node `cur`, an application node, `rax` = the count
`n` of arguments passed, `n + cur ≤ i`; the count and the head of `cur` with `n` give those of `i`. Every run
reaches the end of `whnf_core` (the term itself, or a give-up) or a cut with a measure below `n0`. -/
theorem fa_loop {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) {N : Needs}
    (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N) (hr4 : L.r = 4) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (hd : y.a.d < 2 ^ 64)
    (hS14 : t.regs.r14.toBitVec = y.S) (hB15 : t.regs.r15.toBitVec = y.B)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (harea : StackArea y.lo t.regs.rsp.toBitVec)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hra : RdOK t.regs.rsp.toBitVec 8)
    (htop : y.φ ≤ fuelTop) (hn : y.φ ≤ f + 1) (hφ2 : 2 ≤ y.φ)
    (hrep : KRep (KView.withEnv W) y.fe y.x y.σ) (hacc : KAcc (KView.withEnv W) y.S y.B y.x)
    (hvi : ∃ a0 b0, y.σ.store.viewE? y.a.i = some (.app a0 b0))
    (cur n : Nat) (s : MachineData)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hdi : s.regs.rdi.toBitVec.toNat = y.a.i) (hsi : s.regs.rsi.toBitVec.toNat = y.a.f.toNat)
    (h9 : s.regs.r9.toBitVec.toNat = y.a.d)
    (hdx : s.regs.rdx.toBitVec.toNat = cur) (hax : s.regs.rax.toBitVec.toNat = n)
    (hnum : Red.numArgsS y.σ.store y.a.i 0 = Red.numArgsS y.σ.store cur n)
    (hfn : Red.appFnS y.σ.store y.a.i = Red.appFnS y.σ.store cur)
    (hcv : ∃ a b, y.σ.store.viewE? cur = some (.app a b)) (hbd : n + cur ≤ y.a.i)
    (n0 : Nat) (hn0 : (y.φ - 2) * 2 ^ 66 + 2 ^ 65 < n0) :
    ExitS (fun a s' => Runs a s' ((ConLecheX86.F2.Prove.F7.WhnfCore.cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__fa_loop") s (SepProp.Satisfies (FaMem W y R ra t)) := by
  induction cur using Nat.strongRecOn generalizing n s with
  | _ cur ih =>
  obtain ⟨fc, ac, hv⟩ := hcv
  have hok := hrep.1
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, ha, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hu1' : y.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 fc := hu1
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [FaMem] at hm0
  xgoto hk hm0
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst { s with regs := { s.regs with r15 := t.regs.r15 } }
    (by rw [← h15]) ?_
  have hdx' : s.regs.rdx.toBitVec.toNat + 1 < y.x.img.us.length := by lia
  have hi64 : y.a.i < 2 ^ 64 := hdi ▸ s.regs.rdi.toBitVec.isLt
  have hB1 : RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [hB15]; exact hacc.1.2.1
  have hfv : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = fc := by
    rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by lia)
  have hb1 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1 <
      y.x.img.us.length := by lia
  xstep 4
  rotate_left
  ·
    have hb : BitVec.setWidth 8 (y.x.img.us.getD
        (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hfv] at hb
    obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
    obtain ⟨hw1, -⟩ := hflf
    have hw1' : y.x.img.us.getD (fc + 1) 0#32 = BitVec.ofNat 32 f' := hw1
    obtain ⟨hf', -, hlf', -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
    obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
    obtain ⟨htagf', -, -, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
    have hf'v : (BitVec.setWidth 64 (y.x.img.us.getD
        ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
      rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by lia)
    have hb2 : (BitVec.setWidth 64 (y.x.img.us.getD
        ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
        y.x.img.us.length := by lia
    xstep 4
    ·
      have hb' : BitVec.setWidth 8 (y.x.img.us.getD (BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) = 5#8 := by
        assumption
      rw [hf'v] at hb'
      obtain ⟨f'', a'', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf' hb'
      refine ih f' (Nat.lt_trans hf' hf) (n + 1 + 1) _ hsp ⟨hbx, hbp, h12, h13, h14, rfl⟩ hdf hdi hsi h9 hf'v
        ?_ ?_ ?_ ⟨f'', a'', hvf'⟩ (by lia)
      · show (s.regs.rax.toBitVec + 2#64).toNat = n + 1 + 1
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
        lia
      · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf']
      · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf']
    ·
      xrun hk stops ["whnf_core__fa_head"]
      have hb' : (BitVec.setWidth 8 (y.x.img.us.getD (BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) == 5#8) = false := by
        assumption
      rw [hf'v] at hb'
      have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf' hb'
      refine fa_head W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo hra htop hn hφ2 hrep hacc hvi (n + 1 + 1) f' ?_ ?_ vf' hvf' hna _ (by exact hsp) (by exact ⟨hbx, hbp, h12, h13, h14, rfl⟩)
        (by exact hdf) (by exact hdi) (by exact hsi) (by exact h9) (by exact hf'v)
        ?_ n0 hn0
      · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf', ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf' hna]
      · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf', ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf' hna]
      · show (s.regs.rax.toBitVec + 2#64).toNat = n + 1 + 1
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
        lia
  ·
    have hb : (BitVec.setWidth 8 (y.x.img.us.getD
        (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
        false := by
      assumption
    rw [hfv] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    refine fa_one W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo hra htop hn hφ2 hrep hacc hvi (n + 1) fc ?_ ?_ vf hvf hna _ (by exact hsp) (by exact ⟨hbx, hbp, h12, h13, h14, rfl⟩)
        (by exact hdf) (by exact hdi) (by exact hsi) (by exact h9) (by exact hfv)
      ?_ n0 hn0
    · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf hna]
    · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]
    · show (s.regs.rax.toBitVec + 1#64).toNat = n + 1
      rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
      lia

end ConLecheX86.Hand.Prove.F7.WcFast
