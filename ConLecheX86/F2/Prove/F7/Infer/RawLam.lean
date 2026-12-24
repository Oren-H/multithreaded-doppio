import ConLecheX86.F2.Prove.F7.Infer.RawBase
import ConLecheX86.F2.Prove.F7.Infer.AppLam
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.KArm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.F2.Prove.F7.InstLr (LrA lrH instLrK lrSig)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

section

variable [XHost] {L : Lim2} {W : KView} {K : EnvV → Nat → Bool → KnotH} {F : RawFns} {Bd : RM Handle} {n : Nat}
  {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {g : G W} {hd ty dom body dom' : Handle} {i : Nat} {σ₁ σ₂ σ₃ σ₄ : RState}

/-- The lambda's case, the answer is the domain, exact. -/
theorem lamStep_same (hM : AtWalk L W K F Bd n y g hd ty i g.σ) (hi : i < g.args.length) (hv : g.σ.store.viewE? ty = some (.forallE dom body))
    (hc : caseH true (keptTypeH false) dom (g.args.getD i 0) g.σ = .ok (true, g.σ)) (h1 : F.lr y.fe hd dom (pend W g i) g.σ = .ok (dom', σ₁))
    (h2 : (inferLamKH y.e y.fe fun d W a => inferLamWHF2 (probeU y.fe y.e .infer) (K y.fe n y.e) d W a) y.a.d dom' (g.args.getD i 0) σ₁ = .ok ((dom', false), σ₂)) (h3 : putUMF2 L y.fe false .infer (g.args.getD i 0) dom' σ₂ = .ok ((), σ₃)) :
    AtWalk L W K F Bd n y g hd body (i + 1) σ₃ := by
  unfold AtWalk at hM ⊢
  rw [hM, drop_consD hi]
  refine (spineR_lam_same _ _ _ _ _ _ _ _ _ hv hc h1 h2 h3).trans ?_
  rw [accOf_pushD (Nat.zero_le _) hi]

/-- The lambda's case, the answer is the domain, accepted. -/
theorem lamStep_acc (hM : AtWalk L W K F Bd n y g hd ty i g.σ) (hi : i < g.args.length) (hv : g.σ.store.viewE? ty = some (.forallE dom body))
    (hc : caseH true (keptTypeH false) dom (g.args.getD i 0) g.σ = .ok (true, g.σ)) (h1 : F.lr y.fe hd dom (pend W g i) g.σ = .ok (dom', σ₁))
    (h2 : (inferLamKH y.e y.fe fun d W a => inferLamWHF2 (probeU y.fe y.e .infer) (K y.fe n y.e) d W a) y.a.d dom' (g.args.getD i 0) σ₁ = .ok ((dom', true), σ₂)) :
    AtWalk L W K F Bd n y g hd body (i + 1) σ₂ := by
  unfold AtWalk at hM ⊢
  rw [hM, drop_consD hi]
  refine (spineR_lam_acc _ _ _ _ _ _ _ _ _ hv hc h1 h2).trans ?_
  rw [accOf_pushD (Nat.zero_le _) hi]

/-- The lambda's case, the answer is another handle. -/
theorem lamStep_other {ta : Handle} {b : Bool} (hM : AtWalk L W K F Bd n y g hd ty i g.σ) (hi : i < g.args.length)
    (hv : g.σ.store.viewE? ty = some (.forallE dom body))
    (hc : caseH true (keptTypeH false) dom (g.args.getD i 0) g.σ = .ok (true, g.σ)) (h1 : F.lr y.fe hd dom (pend W g i) g.σ = .ok (dom', σ₁))
    (h2 : (inferLamKH y.e y.fe fun d W a => inferLamWHF2 (probeU y.fe y.e .infer) (K y.fe n y.e) d W a) y.a.d dom' (g.args.getD i 0) σ₁ = .ok ((ta, b), σ₂)) (hne : ta ≠ dom')
    (h3 : putUMF2 L y.fe false .infer (g.args.getD i 0) ta σ₂ = .ok ((), σ₃)) (h4 : defeqArgH (K y.fe n y.e) y.fe y.a.d (g.args.getD i 0) ta dom' σ₃ = .ok (true, σ₄)) :
    AtWalk L W K F Bd n y g hd body (i + 1) σ₄ := by
  unfold AtWalk at hM ⊢
  rw [hM, drop_consD hi]
  refine (spineR_lam_other _ _ _ _ _ _ _ _ _ hv hc h1 h2 hne h3 h4).trans ?_
  rw [accOf_pushD (Nat.zero_le _) hi]

end

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (F : RawFns)

set_option maxHeartbeats 12000000 in
/-- `infer_body__rlam`, `infer_body__rlno`. -/
theorem rw_lam {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (hF : RawFnsOK F)
    (hlr : (instLrQ (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "inst_lr"))
    (hdarg : (dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_darg"))
    (hlamW : ∀ P, (lamWC W K P n).Meets 0 (Kraken.Labels.label! "infer_body"))
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (hpT : ∀ (fe : EnvV) (h : Handle) (σ : RState), fe.ovl = [] → probeT fe false h σ = keptTypeH false h σ)
    (hKi : ∀ (fe : EnvV) (d : Nat) (i r : Handle) (σ : RState), 1 ≤ n → probeT fe false i σ = .ok (some r, σ) → (K fe n false).infer d i σ = .ok (r, σ))
    {ngt : Nat} (hngt : ngt + 512 ≤ cStackSlack)
    (htg : (ConLecheX86.F2.Prove.F7.Infer.Entry.typeGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT ngt).Meets 0 (Kraken.Labels.label! "kr_type_get"))
    (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hputE : ∀ fe h v s, putT fe false h v s = putUMF2 L fe false .infer h v s)
    {np : Nat} (hnp : np + 512 ≤ cStackSlack)
    (hput : (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putT np).Meets 0
      (Kraken.Labels.label! "kr_type_put"))
    {ng : Nat} (hng : ng + 512 ≤ cStackSlack)
    (hwg : (ConLecheX86.F2.Prove.F7.Infer.Entry.wantGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    {nw : Nat} (hnw : nw + 512 ≤ cStackSlack)
    (hwp : (ConLecheX86.F2.Prove.F7.Infer.Entry.wantPutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nw).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (Bd : RM Handle) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (hd : Handle) (g : G W) :
    (rcuts L W K F Bd n y R ra t hd).Region ((bodyC L W K n).Outcome 0 y R ra t) (.lam g) := by
  xenter hk
  obtain ⟨hR, hi', hM, hdi, hdx, ⟨dom, body, hv0⟩, lty, lb, hva⟩ := hpre
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, he, hH, hb, ha0, hrg⟩ := id hR
  simp only [RawMem, KCells_eq, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.F7.TowerCell] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hacc.1.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hφ64 : g.φ < 2 ^ 64 := by have : fuelTop = 4611686018427387904 := rfl; omega
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hlo8 : y.lo.toNat + lrSig.need + 8 ≤ s.regs.rsp.toBitVec.toNat := by simp only [lrSig]; unfold cStackSlack at hslack; omega
  have hlo7 : y.lo.toNat + ngt + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack hngt; omega
  have hlo9 : y.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack hnp; omega
  have hlo6 : y.lo.toNat + ng + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack hng; omega
  have hlo5 : y.lo.toNat + nw + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack hnw; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  obtain ⟨-, hty3, -, -, hty32⟩ := live_facts hok hlty
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  rw [← h15', ← h14']
  have hk64 : g.args.length < 2 ^ 64 := by omega
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  obtain ⟨hld, hlb⟩ := pi_live hok.wf hv0
  have hd32 := (live_facts hok hld).2.2.2.2
  have hb32 := (live_facts hok hlb).2.2.2.2
  have ha32 : g.args.getD s.regs.r13.toBitVec.toNat 0 < 2 ^ 32 := h32 _ (getD_mem hi')
  have hla : LiveE g.σ.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hlargs.getD hi'
  have h32p : ∀ a ∈ accOf g.args 0 s.regs.r13.toBitVec.toNat, a < 2 ^ 32 := fun a ha => h32 a (accOf_mem ha)
  have hhd32 : hd < 2 ^ 32 := by
    obtain ⟨nm, us, usL, c, hvh, -⟩ := hH
    exact (live_facts hok (show LiveE g.σ.store hd by unfold LiveE; rw [hvh]; rfl)).2.2.2.2
  have hlen : (g.args.map (BitVec.ofNat 32)).length = g.args.length := List.length_map ..
  have hi : s.regs.r13.toBitVec.toNat < (g.args.map (BitVec.ofNat 32)).length := by rw [hlen]; exact hi'
  have hsat : s.regs.r13.toBitVec.toNat < satLbr := by have : satLbr = 65535 := rfl; have := hb.2; omega
  obtain ⟨hside, hfits⟩ := lr_side W hR hld (pi_range hok.wf hv0 hrg hsat).1
  obtain ⟨vd, hvd⟩ := Option.isSome_iff_exists.1 hld
  xstep 2
  xstep 1
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15
      (by first | rfl | exact hdf) hkept (end_any hm (by xent))
  rename_i hfu
  have hφ1 := sl_fuel_pos hfu hφ64
  rw [sl_fuel_sub1 hφ1 hφ64]
  xrun hk
  xcallK htg with (kargs W y g.x g.σ (g.φ - 1) (g.args.getD s.regs.r13.toBitVec.toNat 0)) (frame := F0)
  case hmem =>
    simp only [KAt, KCells_eq, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.F7.TowerCell]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs => exact ⟨hdi, hla⟩
  case hrep => exact hrep
  case hn => show g.φ - 1 ≤ fuelTop; omega
  case htop => show g.φ - 1 ≤ fuelTop; omega
  case hlo => exact hslack
  case hneed => exact hlo7
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
  intro s0 o σ0 x0 φ0 hm0 hres0 hrep0 hgeo0 hext0 hφ0 hpk0
  simp only [KAt, KCells_eq]
  rw [← h14', ← h15']
  have hm0' : keptTypeH false (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ = .ok (o, σ0) := by
    rw [← hpT y.fe _ _ hb.1, ← he]; exact hm0
  obtain ⟨ho, rfl⟩ : ((g.σ.memos false).get .infer).get? (g.args.getD s.regs.r13.toBitVec.toNat 0) = o ∧ g.σ = σ0 := by
    rw [keptTypeH_ok] at hm0'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hm0'
    exact hm0'
  have hΦ0 : φ0 ≤ y.φ := Nat.le_trans hφ0 (Nat.le_trans (Nat.sub_le _ _) hφ)
  have hok1 := hrep0.1
  obtain ⟨-, hty3', -, -, -⟩ := live_facts hok1 hlty
  have hwB : RdOK s.regs.r15.toBitVec (4 * x0.img.us.length) := h15' ▸ (hacc.of_geom hgeo0).1.2.1
  have hpw := pi_word hok1.arena hv0
  obtain ⟨-, hd3, -, -, -⟩ := live_facts hok1 hld
  have hty1 : s.regs.rbx.toBitVec.toNat + 2 < x0.img.us.length := by omega
  have hdomU : (BitVec.setWidth 64 (x0.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = dom := zx_unit hpw.1 hd32
  have hdlen : (BitVec.setWidth 64 (x0.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat < x0.img.us.length := by
    rw [hdomU]; omega
  have hR0 : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → Kept t q → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 → q.regs.rbx = s.regs.rbx → RawRegs W n y t ⟨g.args, g.nd, g.σ, x0, φ0⟩ hd q := fun q e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
    hR.step W hrep0 hgeo0 (Store.Ext.refl _) hΦ0 hpk0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  cases o with
  | some r =>
    obtain ⟨hrax, hrl⟩ := (hres0 : s0.regs.rax.toBitVec.toNat = r ∧ LiveE g.σ.store r)
    replace hrax : s0.regs.rax.toBitVec.toNat = r := hrax
    obtain ⟨hr0, -, -, -, hr32⟩ := live_facts hok1 hrl
    xrun hk
    case ht =>
      xcut (.got ⟨g.args, g.nd, g.σ, x0, φ0⟩ r)
      case pre =>
        have hinf : (K y.fe n y.e).infer y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ = .ok (r, g.σ) := by
          rw [he]
          refine hKi y.fe y.a.d _ r g.σ (by omega) ?_
          rw [hpT y.fe _ _ hb.1, keptTypeH_ok, ho]
        exact ⟨⟨hR0 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hrl, dom, body, g.σ, hv0, hv0, hM,
          caseH_kept hva (by rw [keptTypeH_ok, ho]), hinf⟩, hrax⟩
      case mem =>
        simp only [RawMem, KCells_eq]
        rw [← h15', ← h14']
        xsep hm
      case meas => omega
    all_goals
      exfalso
      have h0 : BitVec.setWidth 32 s0.regs.rax.toBitVec = 0#32 := by assumption
      have h1 := congrArg BitVec.toNat h0
      rw [BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt hr32] at h1
      exact hr0 (h1.trans (by decide))
  | none =>
  have hrax : s0.regs.rax.toBitVec.toNat = 0 := hres0
  have hkt : keptTypeH false (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ = .ok (none, g.σ) := by rw [keptTypeH_ok, ho]
  xrun hk
  ·
    exfalso
    have h0 : (BitVec.setWidth 32 s0.regs.rax.toBitVec == 0#32) = false := by assumption
    rw [beq_eq_false_iff_ne] at h0
    apply h0
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, hrax, BitVec.toNat_ofNat]
  ·
    rename_i h7
    rw [hdomU] at h7
    have hne := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_ne7b hok1 hvd h7
    xcut (.nio ⟨g.args, g.nd, g.σ, x0, φ0⟩)
    case pre =>
      exact ⟨hR0 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hM, by rw [argw32 hi']; exact zx_unit rfl ha32, h12, dom, body, hv0,
        caseH_not_pi hva hkt hvd hne⟩
    case mem =>
      simp only [RawMem, KCells_eq]
      rw [← h15', ← h14']
      xsep hm
    case meas => omega
  rename_i _ h7
  rw [hdomU] at h7
  obtain ⟨domA, domB, rfl⟩ := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_eq7b hok1 hvd h7
  have hcase : caseH true (keptTypeH false) dom (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ = .ok (true, g.σ) := caseH_yes hva hkt hvd
  rw [arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) hi' rfl, ← xcells_lr hd dom _ _]
  refine ConLecheX86.F2.Prove.Head.wpS_callQ _ (F := ?F1) (by xtgt) hlr (kargs W y x0 g.σ φ0
      (⟨hd, dom, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, (accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32)⟩ : LrA))
    ?hmem ?h14 ?h15 ?hregs ?hpf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [KAt, KCells_eq, lrSig]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨hdomU, rfl, ?_, ?_, hside.1, hside.2.1, hside.2.2⟩
    · show s.regs.r13.toBitVec.toNat = _
      rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi'), Nat.sub_zero]
    · show (BitVec.ofNat 64 hd).toNat = hd
      exact ofNat64_toNat hhd32
  case hpf => exact hfits
  case hrep => exact hrep0
  case hn => exact Nat.le_trans hΦ0 hφt
  case htop => exact Nat.le_trans hΦ0 hφt
  case hlo => exact hslack
  case hneed => exact hlo8
  case hacc => exact hacc.of_geom hgeo0
  case hxacc =>
    show RdOK _ (4 * ((accOf g.args 0 _).map (BitVec.ofNat 32)).length)
    refine RdOK.within_wr hw2 ?_
    rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi')]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 P σ1 x1 φ1 hm1 hres1 hrep1 hgeo1' hext1 hφ1' hext1_pk' _
    simp only [KAt, KCells_eq, lrSig]
    have hgeo1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x1 := hgeo0.trans hgeo1'
    have hext1_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans (Store.Ext.refl _) hext1 hpk0 hext1_pk'
    rw [← h14', ← h15']
    obtain ⟨hax1, hlP⟩ := hres1
    have hX1 : g.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hΦ1 : φ1 ≤ y.φ := Nat.le_trans hφ1' hΦ0
    have hm1' : F.lr y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) g.σ = .ok (P, σ1) := by
      have h : lrH y.fe hd dom (LrA.args ⟨hd, dom, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64,
        (accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32)⟩) g.σ = .ok (P, σ1) := hm1
      rw [lr_args hd dom _ h32p] at h
      rw [hF.lr]; exact h
    have hla1 : LiveE σ1.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hla.ext hX1
    have hP32 : P < 2 ^ 32 := (live_facts hrep1.1 hlP).2.2.2.2
    have hax1' : s1.regs.rax.toBitVec.toNat = P := hax1
    xrun hk
    xcallK hwg with (kargs W y x1 σ1 φ1 (g.args.getD s.regs.r13.toBitVec.toNat 0)) (frame := F7)
    case hmem =>
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs => exact ⟨zx_unit rfl ha32, rfl, hla1⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 hφt
    case htop => exact Nat.le_trans hΦ1 hφt
    case hlo => exact hslack
    case hneed => exact hlo6
    case hacc => exact hacc.of_geom hgeo1
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
    intro s6 o σ6 x6 φ6 hm6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    have hm6' : wantGetH y.e y.fe (g.args.getD s.regs.r13.toBitVec.toNat 0) σ1 = .ok (o, σ6) := hm6
    obtain rfl := wantGetH_same hm6'
    obtain ⟨hax6, h632⟩ := hres6
    have hG06 := hgeo1.trans hgeo6
    have hX1_pk6 := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 (Store.Ext.refl _) hX1_pk hext6_pk
    have hΦ6 : φ6 ≤ y.φ := Nat.le_trans hφ6 hΦ1
    have hP0 : P ≠ 0 := (live_facts hrep1.1 hlP).1
    xrun hk
    case ht =>
      rename_i hlo6'
      have ho : o = some P := want_eq hax6 h632 hax1' hP32 hP0 hlo6'
      subst ho
      xcut (.next ⟨g.args, g.nd, σ1, x6, φ6⟩)
      case pre =>
        refine ⟨hR.step W hrep6 hG06 hX1 hΦ6 hX1_pk6 rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', dom, body, hX1.viewE? hv0, ?_⟩
        show Bd y.σ = spR L W K F n y hd body (pend W g (s.regs.r13.toBitVec.toNat + 1)) (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) σ1
        exact lamStep_acc (g := g) hM hi' hv0 hcase hm1' (lamK_hit hm6')
      case mem =>
        simp only [RawMem, KCells_eq]
        rw [← h15', ← h14', arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) hi' rfl, ← xcells_lr hd dom _ _]
        xsep hm
      case meas => omega
    have hlo6' : (BitVec.setWidth 32 s6.regs.rax.toBitVec == BitVec.setWidth 32 s1.regs.rax.toBitVec) = false := by assumption
    have ho : o ≠ some P := want_ne hax6 hax1' hlo6'
    xcallK (hlamW P) with (kargs W y x6 σ1 φ6 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, false, y.a.d⟩ : HFD))
      (frame := F2)
    case hmem =>
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs =>
      exact ⟨zx_unit rfl ha32, lam_shl hax1' hP32, h12, rfl, hla1, Or.inr hlP, lty, lb, hX1.viewE? hva⟩
    case hrep => exact hrep6
    case hn => exact Nat.le_trans hΦ6 hφn
    case htop => exact Nat.le_trans hΦ6 hφt
    case hlo => exact hslack
    case hneed => exact hlo0
    case hacc => exact hacc.of_geom hG06
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s2 r σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      obtain ⟨T, fl⟩ := r
      obtain ⟨hax2, hlT⟩ := hres2
      have hax2' : s2.regs.rax.toBitVec.toNat = T + fl.toNat * 2 ^ 32 := hax2
      have hm2' : inferLamWHF2 (probeU y.fe y.e .infer) (K y.fe n y.e) y.a.d P (g.args.getD s.regs.r13.toBitVec.toNat 0) σ1 =
          .ok ((T, fl), σ2) := hm2
      have hX2 : σ1.store.Ext σ2.store := hext2
      have hX02 : g.σ.store.Ext σ2.store := hX1.trans hX2
      have hX02_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX2 hX1_pk6 hext2_pk
      have hG02 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x2 := hG06.trans hgeo2
      have hΦ2 : φ2 ≤ y.φ := Nat.le_trans hφ2 hΦ6
      have hla2 : LiveE σ2.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hla.ext hX02
      have hT32 : T < 2 ^ 32 := (live_facts hrep2.1 hlT).2.2.2.2
      have hlP2 : LiveE σ2.store P := hlP.ext hX2
      have hPw : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = P := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hax1', Nat.mod_eq_of_lt hP32, Nat.mod_eq_of_lt (by omega)]
      have hPlen : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat < x2.img.us.length := by
        rw [hPw]; have := live_facts hrep2.1 hlP2; omega
      have hwB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := h15' ▸ (hacc.of_geom hG02).1.2.1
      have hv2 : σ2.store.viewE? s.regs.rbx.toBitVec.toNat = some (.forallE dom body) := hX02.viewE? hv0
      xrun hk
      case ht =>
        have hlo : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.setWidth 32 s1.regs.rax.toBitVec := by assumption
        have hhi : (s2.regs.rax.toBitVec >>> 32 == 0#64) = false := by assumption
        have hTP : T = P := lam_eq hax2' hT32 hax1' hP32 hlo
        have hfl : fl = true := lam_flag1 hax2' hT32 hhi
        subst hfl
        rw [hTP] at hm2'
        have hbt : (x2.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat 0#32 &&& 1024#32 == 0#32) = false := by assumption
        have hbit : σ2.store.resBit P = false := by rw [← want_bit hrep2.1 hlP2, ← hPw]; exact hbt
        xcut (.next ⟨g.args, g.nd, σ2, x2, φ2⟩)
        case pre =>
          refine ⟨hR.step W hrep2 hG02 hX02 hΦ2 hX02_pk rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', dom, body, hX02.viewE? hv0, ?_⟩
          show Bd y.σ = spR L W K F n y hd body (pend W g (s.regs.r13.toBitVec.toNat + 1)) (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) σ2
          exact lamStep_acc (g := g) hM hi' hv0 hcase hm1' (lamK_acc hm6' ho hm2' (wantPutH_no hbit))
        case mem =>
          simp only [RawMem, KCells_eq]
          rw [← h15', ← h14', arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) hi' rfl, ← xcells_lr hd dom _ _]
          xsep hm
        case meas => omega
      ·
        rename_i hlo _ _ hhi
        have hTP : T = P := lam_eq hax2' hT32 hax1' hP32 hlo
        have hfl : fl = false := lam_flag0 hax2' hT32 hhi
        subst hTP
        subst hfl
        have hax2'' : s2.regs.rax.toBitVec.toNat = T := by rw [hax2']; simp
        xcallK hput with (kargs W y x2 σ2 φ2 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, T⟩ : HH)) (frame := F3)
        case hmem =>
          simp only [KAt, KCells_eq]
          rw [← h14', ← h15']
          xent
        case h14 => exact h14'
        case h15 => exact h15'
        case hregs => exact ⟨zx_unit rfl ha32, hax2'', hla2, hlT⟩
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hΦ2 hφt
        case htop => exact Nat.le_trans hΦ2 hφt
        case hlo => exact hslack
        case hneed => exact hlo9
        case hacc => exact hacc.of_geom hG02
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
        case hret =>
          intro s3 _u σ3 x3 φ3 hm3 _ hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [KAt, KCells_eq]
          rw [← h14', ← h15']
          have hm3' : putUMF2 L y.fe false .infer (g.args.getD s.regs.r13.toBitVec.toNat 0) T σ2 = .ok ((), σ3) := by
            rw [← hputE, ← he]; exact hm3
          have hX3 : σ2.store.Ext σ3.store := hext3
          have hX03 : g.σ.store.Ext σ3.store := hX02.trans hX3
          have hX03_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX02 hX3 hX02_pk hext3_pk
          have hG03 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x3 := hG02.trans hgeo3
          have hΦ3 : φ3 ≤ y.φ := Nat.le_trans hφ3 hΦ2
          xrun hk
          xcut (.next ⟨g.args, g.nd, σ3, x3, φ3⟩)
          case pre =>
            refine ⟨hR.step W hrep3 hG03 hX03 hΦ3 hX03_pk rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', dom, body, hX3.viewE? hv2, ?_⟩
            show Bd y.σ = spR L W K F n y hd body (pend W g (s.regs.r13.toBitVec.toNat + 1)) (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) σ3
            exact lamStep_same (g := g) hM hi' hv0 hcase hm1' (lamK_own hm6' ho hm2') hm3'
          case mem =>
            simp only [RawMem, KCells_eq]
            rw [← h15', ← h14', arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) hi' rfl, ← xcells_lr hd dom _ _]
            xsep hm
          case meas => omega
      ·
        rename_i hlo
        have hTP : T ≠ P := lam_ne hax2' hT32 hax1' hP32 hlo
        have hfl : fl = false := by
          cases fl
          · rfl
          · exact absurd (inferLamW_flag hm2') hTP
        subst hfl
        have hax2'' : s2.regs.rax.toBitVec.toNat = T := by rw [hax2']; simp
        xcallK hput with (kargs W y x2 σ2 φ2 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, T⟩ : HH)) (frame := F5)
        case hmem =>
          simp only [KAt, KCells_eq]
          rw [← h14', ← h15']
          xent
        case h14 => exact h14'
        case h15 => exact h15'
        case hregs => exact ⟨zx_unit rfl ha32, zx_unit (lam_lo hax2' hT32) hT32, hla2, hlT⟩
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hΦ2 hφt
        case htop => exact Nat.le_trans hΦ2 hφt
        case hlo => exact hslack
        case hneed => exact hlo9
        case hacc => exact hacc.of_geom hG02
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
        case hret =>
          intro s3 _u σ3 x3 φ3 hm3 _ hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [KAt, KCells_eq]
          rw [← h14', ← h15']
          have hm3' : putUMF2 L y.fe false .infer (g.args.getD s.regs.r13.toBitVec.toNat 0) T σ2 = .ok ((), σ3) := by
            rw [← hputE, ← he]; exact hm3
          have hX3 : σ2.store.Ext σ3.store := hext3
          have hX03 : g.σ.store.Ext σ3.store := hX02.trans hX3
          have hX03_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX02 hX3 hX02_pk hext3_pk
          have hG03 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x3 := hG02.trans hgeo3
          have hΦ3 : φ3 ≤ y.φ := Nat.le_trans hφ3 hΦ2
          xrun hk
          xcallK hdarg with (kargs W y x3 σ3 φ3 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, T, P, y.a.d⟩ : DA))
            (frame := F6)
          case hmem =>
            simp only [KAt, KCells_eq]
            rw [← h14', ← h15']
            xent
          case h14 => exact h14'
          case h15 => exact h15'
          case hregs => exact ⟨hax2'', hax1', h12, zx_unit rfl ha32, hla.ext hX03, hlT.ext hX3, hlP.ext (hX2.trans hX3)⟩
          case hrep => exact hrep3
          case hn => exact Nat.le_trans hΦ3 hφn
          case htop => exact Nat.le_trans hΦ3 hφt
          case hlo => exact hslack
          case hneed => exact hlo0
          case hacc => exact hacc.of_geom hG03
          case hxacc => trivial
          case harea => exact harea8
          case hal => exact hal0
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
          case hret =>
            intro s4 b σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
            simp only [KAt, KCells_eq]
            rw [← h14', ← h15']
            have hX4 : σ3.store.Ext σ4.store := hext4
            have hX04 : g.σ.store.Ext σ4.store := hX03.trans hX4
            have hX04_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX03 hX4 hX03_pk hext4_pk
            have hG04 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x4 := hG03.trans hgeo4
            have hΦ4 : φ4 ≤ y.φ := Nat.le_trans hφ4 hΦ3
            xrun hk
            case ht =>
              xend
              exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (end_any hm (by xent))
            rename_i hb0
            have hbt : b = true := resB_true hres4 hb0
            subst hbt
            have hm4' : defeqArgH (K y.fe n y.e) y.fe y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) T P σ3
                = .ok (true, σ4) := hm4
            xcut (.next ⟨g.args, g.nd, σ4, x4, φ4⟩)
            case pre =>
              refine ⟨hR.step W hrep4 hG04 hX04 hΦ4 hX04_pk rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', dom, body, hX04.viewE? hv0, ?_⟩
              show Bd y.σ = spR L W K F n y hd body (pend W g (s.regs.r13.toBitVec.toNat + 1)) (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) σ4
              exact lamStep_other (g := g) hM hi' hv0 hcase hm1' (lamK_own hm6' ho hm2') hTP hm3' hm4'
            case mem =>
              simp only [RawMem, KCells_eq]
              rw [← h15', ← h14', arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) hi' rfl, ← xcells_lr hd dom _ _]
              xsep hm
            case meas => omega
      ·
        have hlo : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.setWidth 32 s1.regs.rax.toBitVec := by assumption
        have hhi : (s2.regs.rax.toBitVec >>> 32 == 0#64) = false := by assumption
        have hTP : T = P := lam_eq hax2' hT32 hax1' hP32 hlo
        have hfl : fl = true := lam_flag1 hax2' hT32 hhi
        subst hfl
        rw [hTP] at hm2'
        have hbt : x2.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat 0#32 &&& 1024#32 = 0#32 := by assumption
        have hbit : σ2.store.resBit P = true := by rw [← want_bit hrep2.1 hlP2, ← hPw]; exact beq_iff_eq.mpr hbt
        xcallK hwp with (kargs W y x2 σ2 φ2 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, P⟩ : HH)) (frame := F8)
        case hmem =>
          simp only [KAt, KCells_eq]
          rw [← h14', ← h15']
          xent
        case h14 => exact h14'
        case h15 => exact h15'
        case hregs => exact ⟨zx_unit rfl ha32, rfl, hPw, hla2, hlP2, fun f a hv1 => nomatch (((ConLecheX86.Prove.F7.viewE_stays hX02 hla).1.trans hva).symm.trans hv1)⟩
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hΦ2 hφt
        case htop => exact Nat.le_trans hΦ2 hφt
        case hlo => exact hslack
        case hneed => exact hlo5
        case hacc => exact hacc.of_geom hG02
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
        case hret =>
          intro s7 _u σ7 x7 φ7 hm7 _ hrep7 hgeo7 hext7 hφ7 hext7_pk
          simp only [KAt, KCells_eq]
          rw [← h14', ← h15']
          have hm7' : wantPut1H y.e y.fe (g.args.getD s.regs.r13.toBitVec.toNat 0) P σ2 = .ok ((), σ7) := hm7
          have hX7 : σ2.store.Ext σ7.store := hext7
          have hX07 : g.σ.store.Ext σ7.store := hX02.trans hX7
          have hX07_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX02 hX7 hX02_pk hext7_pk
          have hG07 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x7 := hG02.trans hgeo7
          have hΦ7 : φ7 ≤ y.φ := Nat.le_trans hφ7 hΦ2
          xrun hk
          xcut (.next ⟨g.args, g.nd, σ7, x7, φ7⟩)
          case pre =>
            refine ⟨hR.step W hrep7 hG07 hX07 hΦ7 hX07_pk rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', dom, body, hX07.viewE? hv0, ?_⟩
            show Bd y.σ = spR L W K F n y hd body (pend W g (s.regs.r13.toBitVec.toNat + 1)) (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) σ7
            exact lamStep_acc (g := g) hM hi' hv0 hcase hm1' (lamK_acc hm6' ho hm2' ((wantPutH_yes hbit).trans hm7'))
          case mem =>
            simp only [RawMem, KCells_eq]
            rw [← h15', ← h14', arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) hi' rfl, ← xcells_lr hd dom _ _]
            xsep hm
          case meas => omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
