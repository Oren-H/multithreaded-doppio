import ConLecheX86.F2.Prove.Head.RProjOpenPv
import ConLecheX86.F2.Prove.Head.RPkAns

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.POpen

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6400000 in
/-- **`wm_run__pq`.** -/
theorem r_pq {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {lr : EnvV → Handle → Handle → Array Handle → RM Handle} (hc : Callees11 K C wm lr n y)
    {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (hpost : EndsAt t R post) (S : Handle) (i : Nat) (x : Handle)
    {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) {n₀ : Nat} (hm : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1) (g' : G W) (a : Handle) :
    (ocuts L K C wm n y R ra t b S i x g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.pq g' a) := by
  obtain ⟨nd, hnd, hmkp⟩ := hc.mkp
  obtain ⟨ng, hng, hget⟩ := hc.get
  xenter hk
  obtain ⟨ho, hdi, hcl⟩ := hpre
  obtain ⟨h14, h15, hB, hS, hA, hA2, hacc⟩ := ho.regs h
  obtain ⟨z, hv⟩ := ho.view
  obtain ⟨hw2, -, -, -, hS32, -, hlen, hi64, hwi, vS, hvS⟩ := proj_words ho.fway.rep.1 hv
  obtain ⟨-, -, -, hh, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts ho.fway.rep.1 (by rw [LiveE, hv]; rfl : LiveE g'.σ.store g'.s.t)
  obtain ⟨-, -, -, -, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts ho.fway.rep.1 hcl.live
  have hbn : s.regs.rbx.toBitVec.toNat = g'.s.t := by rw [ho.rbx, BitVec.toNat_ofNat]; omega
  have hφ : g'.φ ≤ fuelTop := Nat.le_trans (Nat.le_trans ho.fway.fuel h.fuel) h.run.top
  obtain ⟨hal, hlo, harea⟩ := h.stk ho.fway.rsp hnd
  obtain rfl := ho.fway.rbp
  simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC] at hmem ⊢
  rw [← h15] at hmem ⊢
  xrun hk
  have hSn : (g'.σ.store.decodeN S).isSome := by
    obtain ⟨_, T, _, hd, -⟩ := ho.env
    rw [ConLecheX86.Link.decodeE_of_view ho.fway.rep.1.wf hv] at hd
    dsimp only at hd
    cases hN : g'.σ.store.decodeN S with
    | none => rw [hN] at hd; simp [opt2] at hd
    | some N => rfl
  have hdi32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = a := by
    rw [hdi]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  xcallK2 hmkp with { y with x := g'.x, σ := g'.σ, φ := g'.φ, a := (⟨S, i, a⟩ : ConLecheX86.Prove.F7.HNH) } (frame := F)
  case F => exact (HwC s.regs.rbp.toBitVec { g'.w with nt := 0#64, w96 := putW g'.w.w96 0 .W32 (BitVec.setWidth 32 s.regs.rdi.toBitVec) } ∗
    AreaC s.regs.rbp.toBitVec g'.s.A) ∗ (WFrame ra t ∗ R)
  case hmem => simp only [KAt, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]; rw [← h15, ho.fway.rsp]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, ?_, hdi32, ?_, hcl.live⟩
    · show (BitVec.setWidth 64 (g'.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = S
      rw [hbn, hw2, zx hS32, BitVec.toNat_ofNat]; omega
    · show (u64At g'.x.img.us (s.regs.rbx.toBitVec.toNat + 6)).toNat = i
      rw [hbn, hwi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi64
    · exact hSn
  case hrep => exact ho.fway.rep
  case hn => exact hφ
  case htop => exact hφ
  case hlo => exact h.run.slack
  case hneed => exact hlo
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => exact ho.fway.df
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (Or.inl (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg ho.fway.r14 ho.fway.r15 Kept.intro) (any_absorb (any_absorb hm')))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨hax1, hlv1⟩ := h2
    obtain ⟨hv1, T1, hd1, hb1, hg1⟩ := mkProjF2_ok ho.fway.rep.1.wf hSn hcl h1
    obtain ⟨-, -, -, -, hv132⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h3.1 hlv1
    have hacc1 := hacc.of_geom h4
    have hax1' : s1.regs.rax.toBitVec.toNat = v1 := hax1
    have hax32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hax1']; omega
    simp only [KAt, HwC]
    xrun hk
    obtain ⟨hal2, hlo2, harea2⟩ := h.stk ho.fway.rsp hng
    xcallK2 hget with { y with x := x1, σ := σ1, φ := φ1, a := (v1 : Handle) } (frame := F2)
    case F2 => exact (HwC s.regs.rbp.toBitVec { g'.w with nt := 0#64, w96 := putW g'.w.w96 0 .W32 (BitVec.setWidth 32 s.regs.rdi.toBitVec) } ∗
      AreaC s.regs.rbp.toBitVec g'.s.A) ∗ (WFrame ra t ∗ R)
    case hmem => simp only [KAt, HwC]; xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨⟨?_, hlv1⟩, isFv_of_view hv1 (fun _ _ => nofun)⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1
      exact hax32
    case hrep => exact h3
    case hn => show φ1 ≤ fuelTop; exact Nat.le_trans h6 hφ
    case htop => show φ1 ≤ fuelTop; exact Nat.le_trans h6 hφ
    case hlo => exact h.run.slack
    case hneed => exact hlo2
    case hacc => exact hacc1
    case hxacc => trivial
    case harea => exact harea2
    case hal => exact hal2
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (Or.inl (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg ho.fway.r14 ho.fway.r15 Kept.intro) (any_absorb (any_absorb hm')))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 k1 k2 k3 k4 k5 k6 k7
      obtain ⟨w, hw⟩ : ∃ w : HW, w = { g'.w with nt := 0#64, w96 := putW g'.w.w96 0 .W32 (BitVec.setWidth 32 s.regs.rdi.toBitVec) } := ⟨_, rfl⟩
      have hv2 := k5.viewE? hv1
      have hlv2 : LiveE σ2.store v1 := by rw [LiveE, hv2]; rfl
      have hbx : BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec) = BitVec.ofNat 64 v1 := by
        apply BitVec.eq_of_toNat_eq; rw [hax32, BitVec.toNat_ofNat]; omega
      have h9 := ho.hw
      have way1 : FWay L K C n y t s.regs.rbp.toBitVec .disp g (fun σ => (whnfCoreLookupH y.fe y.e false v1 >>= fun o => match o with
          | some v => rPkAns { g'.s with t := v1 } v
          | none => openRest (runP K C n y) { g'.s with t := v1 } S i a g'.s.e) σ) ⟨{ g'.s with t := v1 }, σ1, x1, φ1, w⟩ s :=
        way_call ho.fway (by unfold openAsk; rw [runBind h1]; rfl) h3 h4 h5 h6 h7 _ _ ⟨rfl, rfl, ho.fway.df, rfl, rfl⟩
      have way2 : ∀ (run' : RM Next) (q' : MachineData), (whnfCoreLookupH y.fe y.e false v1 >>= fun o => match o with
          | some v => rPkAns { g'.s with t := v1 } v
          | none => openRest (runP K C n y) { g'.s with t := v1 } S i a g'.s.e) σ1 = run' σ2 →
          (q'.regs.rbp = s.regs.rbp ∧ q'.regs.rsp = s.regs.rsp ∧ q'.df = false ∧ q'.regs.r14 = s.regs.r14 ∧ q'.regs.r15 = s.regs.r15) →
          FWay L K C n y t s.regs.rbp.toBitVec .disp g run' ⟨{ g'.s with t := v1 }, σ2, x2, φ2, w⟩ q' :=
        fun run' q' e1 e2 => way_call way1 e1 k3 k4 k5 k6 k7 _ _ e2
      have hback : ∀ m, SepProp.Satisfies (KCells (KView.withEnv W) y.S y.B x2 ∗ KnotWords y.S y.lim φ2 y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗
          (HwC s.regs.rbp.toBitVec w ∗ AreaC s.regs.rbp.toBitVec g'.s.A) ∗ (WFrame ra t ∗ R)) m →
          SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec ⟨{ g'.s with t := v1 }, σ2, x2, φ2, w⟩) m := by
        intro m hm'
        simp only [Mem]; rw [← ho.fway.rsp]; exact hm'
      have hnt : w.nt = 0#64 := by rw [hw]
      have hhw : HwOK (runP K C n y) s.regs.rbp.toBitVec .disp { g'.s with t := v1 } w := by
        rw [hw]; exact ⟨h9.d, h9.want, h9.sn, h9.i, h9.mode, h9.rk, h9.sb, h9.nx, h9.c, h9.u, h9.l⟩
      have hhp : HwOK (runP K C n y) s.regs.rbp.toBitVec .pk { g'.s with t := v1 } w :=
        hhw.to (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [KAt]
      rw [← hw]
      xrun hk stops ["wm_run__pk_ans"]
      case ht =>
        rename_i hz
        cases v2 with
        | none =>
          exfalso
          have hax : s2.regs.rax.toBitVec.toNat = 0 := k2
          have : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hax]; rfl)
          rw [this] at hz; exact absurd hz (by decide)
        | some v =>
          obtain ⟨hax, hvl⟩ := k2
          have hax' : s2.regs.rax.toBitVec.toNat = v := hax
          have hv32 : v < 2 ^ 32 := (ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts k3.1 hvl).2.2.2.2
          exact exit_in (ExitS_mono hback (pk_ans_runs hk hkp hf h hm ⟨{ g'.s with t := v1 }, σ2, x2, φ2, w⟩ v _
            (way2 _ _ (by rw [runBind (show whnfCoreLookupH y.fe y.e false v1 σ1 = .ok (some v, σ2) from k1)]) ⟨rfl, rfl, rfl, rfl, rfl⟩) hvl hlv2
            ⟨hbx, ho.r13, ho.r12⟩ (by show (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = v; rw [BitVec.toNat_setWidth, hax']; exact Nat.mod_eq_of_lt hv32) ho.c hhp hnt))
      rename_i hz
      have hv0 : v2 = none := by
        cases v2 with
        | none => rfl
        | some v =>
          exfalso
          obtain ⟨hax, hvl⟩ := k2
          have hax' : s2.regs.rax.toBitVec.toNat = v := hax
          obtain ⟨hn0, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts k3.1 hvl
          have h8 := congrArg BitVec.toNat hz
          rw [BitVec.toNat_setWidth, hax', Nat.mod_eq_of_lt hv32] at h8; exact hn0 h8
      subst hv0
      have h96 : BitVec.setWidth 64 (BitVec.setWidth 32 w.w96) = BitVec.ofNat 64 a := by
        rw [hw]
        show BitVec.setWidth 64 (BitVec.setWidth 32 (putW g'.w.w96 0 .W32 (BitVec.setWidth 32 s.regs.rdi.toBitVec))) = _
        apply BitVec.eq_of_toNat_eq
        have e1 := toNat_putW g'.w.w96 0 .W32 (BitVec.setWidth 32 s.regs.rdi.toBitVec) (by decide)
        have e2 : (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = a := by
          rw [hdi]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        have e3 := g'.w.w96.isLt
        simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.mul_one] at e1
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, e1, e2, BitVec.toNat_ofNat]
        omega
      have hd2 := ConLecheX86.Link.decodeE_ext k5 hd1
      simp only [HwC]
      xrun hk
      xcut (.pe ⟨{ g'.s with t := v1 }, σ2, x2, φ2, w⟩ a g'.s.e)
      · refine ⟨?_, h96, ho.r12, (hcl.live.ext h5).ext k5⟩
        exact
          { fway := way2 _ _ (by rw [runBind (show whnfCoreLookupH y.fe y.e false v1 σ1 = .ok (none, σ2) from k1)]) ⟨rfl, rfl, rfl, rfl, rfl⟩
            rbx := hbx
            r13 := ho.r13
            r12 := ho.r12
            view := ⟨a, hv2⟩
            hw := hhw
            wf := ho.wf
            c := ho.c
            env := .node0 hd2 (by rw [lbr_ext k5 hd1]; exact hb1) hg1
            note := by rw [show (⟨{ g'.s with t := v1 }, σ2, x2, φ2, w⟩ : G W).w.nt = 0#64 from hnt]; exact NoteOK.zero }
      · refine hback _ ?_
        simp only [HwC]
        xsep hm

end

end ConLecheX86.F2.Prove.Head.POpen
