import ConLecheX86.F2.Prove.Head.RegRecrFire
import ConLecheX86.F2.Prove.Head.IotaFire

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.WhnfCore.R3Aux (r3_hi32 r3_lo32' wpS_subst r3_ofNat_ne r3_ofNat_inj r3_ult_true r3_ult_false)

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (KRest)

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-! ## The step at the major -/

variable {lr : EnvV → Handle → Handle → Array Handle → RM Handle}

open ConLecheX86.F2.Prove.F7.WmIota (WIA WmI)

set_option maxHeartbeats 4000000 in
theorem r_m {k : Nat} (hc : XInfixAt code_wm_run k) (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (hcal : Callees W K C lr wm n y)
    {post : MachineState → Prop} (hpost : EndsAt t R post) {g : G W} {r : RcA} {q₀ : MachineData} {n₀ : Nat} (h : Facts L hs K C wm n y t b M .recr g q₀)
    (hm0 : wmMeas g.σ.store g.φ .recr g.s ≤ n₀ + 1) (hx : RcFix y g r) (g' : G W) (x : Handle) :
    (rcuts L K C wm n y R ra t b g r).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.m g' x) := by
  xenter hc
  obtain ⟨hS, h12, hcx, hlx, hstep⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [hS.way.r15]; exact h.run.h15
  obtain ⟨c1, c2, c3, c4, -⟩ := hcal.recs h.rep hx.find
  have hE := hS.way.ext
  have hx32 : x < 4294967296 := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlx
    exact (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hS.way.rep.1 hv).2.2.2.2
  have ht32 : (g.s.t : Nat) < 4294967296 := (ConLecheX86.F2.Prove.F5.HLB.live_facts2 h.rep.1 hx.view).2.2.2.2
  have egt : g'.s.t = g.s.t := by rw [hS.s]
  simp only [Mem, HwC, hS.w64, hS.w72, hS.w96]
  xrun hc
  refine wpS_knot (ra := ra) (R := R) (b := s.regs.rbp.toBitVec) (g' := { g' with w := { g'.w with nt := 0#64 } }) hcal.iota
    ⟨r.Rr, r.Rb, g.s.t, r.us, x, y.a.d, r.c, r.cv, r.mI, r.rP, r.isK, r.rules⟩ rfl trivial (by decide) (l := .recr) (by decide) h
    (hS.way.upd g'.s { g'.w with nt := 0#64 } rfl rfl rfl rfl rfl NoteOK.zero) (by xtgt) ?_ ?_ ?_ rfl hpost (fun _ _ h => Runs.done (Or.inl (Or.inl h))) ?_
  · simp only [Mem, HwC, hS.w64, hS.w72, hS.w96]
    xent
  · have hname : ∀ a, ConLecheX86.Prove.F7.IotaB.IsName g.σ.store a → ConLecheX86.Prove.F7.IotaB.IsName g'.σ.store a := fun a ⟨v, hv⟩ => ⟨v, hE.node? hv⟩
    refine ⟨rfl, rfl, ?_, ?_, ?_, hlx, ?_, c1, ?_, fun rl hr => hname _ (c3 rl hr), hname _ c4⟩
    · show (BitVec.ofNat 64 g.s.t).toNat = g.s.t
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))
    · show s.regs.rcx.toBitVec.toNat = x
      rw [hcx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hx32 (by decide))
    · show g'.w.d.toNat = y.a.d
      rw [hS.hw.d, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h.run.d
    · show g'.σ.store.viewE? g.s.t = some (.const r.c r.us)
      exact viewE_grow hE hx.view
    · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp c2
      show (g'.σ.store.decodeE r.cv.type).isSome
      rw [ConLecheX86.Link.decodeE_ext hE hT]; rfl
  · show ConLecheX86.Prove.Env.CRecAt g'.x.env r.ci r.Rr r.Rb ∧ r.Rb = g'.x.env.eb
    rw [hS.way.geom.2.2.1]; exact ⟨hx.crec.crec, hx.crec.base⟩
  intro s2 v σ2 im2 φ2 h2 hres hext hφ w2
  have hS2 := hS.knot (nt' := 0#64) hext w2 rfl
  have hiota : (runP K C n y).C.iota (runP K C n y).d r.c g'.s.t r.ci x g'.σ = .ok (v, σ2) := by
    show (runP K C n y).C.iota y.a.d r.c g'.s.t (.recInfo r.cv r.mI r.rP r.isK r.rules) x g'.σ = _
    rw [hcal.iotaF, egt]; exact h2
  have hst : wmStepF2 L (runP K C n y) .recr g.s g.σ = (match v with
      | .no => pure (Lab.stop, g'.s)
      | .ask => rRecOld (runP K C n y) g'.s r.c r.us r.ci (r.mI + 1)
      | .fire body major nf => do
        if (← lbrM major) ≠ 0 then rRecOld (runP K C n y) g'.s r.c r.us r.ci (r.mI + 1) else rFire g'.s (r.mI + 1) (min r.rP (r.mI + 1)) body major nf : RM Next) σ2 := by
    rw [hstep]; unfold rcIota; rw [runBind hiota]; cases v <;> rfl
  have hlv : LiveE σ2.store g.s.t := by
    have := viewE_grow w2.ext hx.view
    unfold ConLecheX86.Prove.F7.LiveE; rw [this]; rfl
  have hold : ∀ (q : MachineData) (P : DataMem → Prop), q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → q.regs.r14 = s.regs.r14 →
      q.regs.r15 = s.regs.r15 → q.regs.r13 = s.regs.r13 →
      wmStepF2 L (runP K C n y) .recr g.s g.σ = rRecOld (runP K C n y) g'.s r.c r.us r.ci (r.mI + 1) σ2 →
      (∀ m, P m → m ⊨ Mem y R ra t s.regs.rbp.toBitVec { g' with σ := σ2, x := im2, φ := φ2, w := { g'.w with nt := 0#64 } }) →
      ExitS (fun a s' => Runs a s' ((rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r).Tgt ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post n₀) 9000))
        (Kraken.Labels.label! "wm_run__rec_old") q P := fun q P e1 e2 e3 e4 e5 e6 hst2 hP =>
    exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.old _) rfl fun m hm => ⟨⟨hS2.regs e1 e2 e3 e4 e5 e6, hst2⟩, hP m hm, by show 8000 < 9000; decide⟩
  have hmo : Mem y R ra t s.regs.rbp.toBitVec { g' with σ := σ2, x := im2, φ := φ2, w := { g'.w with nt := 0#64 } } =
      Mem y R ra t s.regs.rbp.toBitVec { g' with σ := σ2, x := im2, φ := φ2, w := { g'.w with nt := 0#64 } } := rfl
  conv at hmo =>
    lhs
    simp only [Mem, HwC, hS.w64, hS.w88, hS.w96, KCells, StoreCells2]
    rw [← hr15]
  have hwst : ∀ w' : HW, w' = { g'.w with nt := 0#64 } → HwOK (runP K C n y) s.regs.rbp.toBitVec .stop g'.s w' := fun w' e => by
    rw [e]; exact hS2.hw.relabel (by decide) (fun x => x) (by decide) (by decide)
  have hstop : ∀ (q : MachineData) (P : DataMem → Prop), q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → q.regs.r14 = s.regs.r14 →
      q.regs.r15 = s.regs.r15 → q.regs.r13 = s.regs.r13 → q.regs.r12 = s.regs.r12 → q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t →
      wmStepF2 L (runP K C n y) .recr g.s g.σ = .ok ((.stop, g'.s), σ2) →
      (∀ m, P m → m ⊨ Mem y R ra t s.regs.rbp.toBitVec { g' with σ := σ2, x := im2, φ := φ2, w := { g'.w with nt := 0#64 } }) →
      ExitS (fun a s' => Runs a s' ((rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r).Tgt ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post n₀) 9000))
        (Kraken.Labels.label! "wm_run__stop") q P := fun q P e1 e2 e3 e4 e5 e6 e7 e8 hst2 hP =>
    rc_exit (exit_lab hk hf h hm0 .stop rfl fun m hm => ⟨{ g' with σ := σ2, x := im2, φ := φ2, w := { g'.w with nt := 0#64 } },
      Way.did (hS2.regs (q' := { q with dmem := m }) e1 e2 e3 e4 e5 e6).way (by decide) (by decide) hst2 (by show LiveE σ2.store g'.s.t; rw [egt]; exact hlv)
        ⟨by show q.regs.rbx.toBitVec = BitVec.ofNat 64 g'.s.t; rw [egt]; exact e8, by show q.regs.r13.toBitVec = slotAt _ g'.s.a; rw [hS.s, e6]; exact hS.r13,
          by show q.regs.r12.toBitVec = slotAt _ g'.s.e; rw [hS.s, e7]; exact h12, trivial⟩ (hwst _ rfl), hP m hm⟩)
  cases v with
  | no =>
    obtain ⟨hax, hdx⟩ : s2.regs.rax.toBitVec = 0#64 ∧ s2.regs.rdx.toBitVec = 0#64 := hres
    rw [← hmo]
    xrun hc stops ["wm_run__rec_old", "wm_run__stop"]
    · rename_i h0; rw [hax] at h0; exact absurd h0 (by decide)
    · rename_i h0; rw [hdx] at h0; exact absurd h0 (by decide)
    ·
      exact hstop _ _ rfl rfl rfl rfl rfl rfl rfl rfl (hst.trans rfl) (fun m hm => hmo ▸ hm)
  | ask =>
    obtain ⟨hax, hdx⟩ : s2.regs.rax.toBitVec = 0#64 ∧ s2.regs.rdx.toBitVec = 1#64 := hres
    rw [← hmo]
    xrun hc stops ["wm_run__rec_old", "wm_run__stop"]
    · rename_i h0; rw [hax] at h0; exact absurd h0 (by decide)
    · exact hold _ _ rfl rfl rfl rfl rfl rfl (hst.trans rfl) (fun m hm => hmo ▸ hm)
    · rename_i h0; rw [hdx] at h0; exact absurd h0 (by decide)
  | fire body major nf =>
    obtain ⟨hax, hlb, hdx, hlm, hcx2, Lm, hLm, hnL⟩ : s2.regs.rax.toBitVec.toNat = body ∧ LiveE σ2.store body ∧ s2.regs.rdx.toBitVec.toNat = major ∧ LiveE σ2.store major ∧
      s2.regs.rcx.toBitVec.toNat = nf ∧ ∃ L, Red.appArgsAccS σ2.store major [] = some L ∧ nf ≤ L.length := hres
    have hb0 := ne_zero_of_live w2.rep.1.wf hlb
    obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
    obtain ⟨-, -, -, -, hb32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 w2.rep.1 hvb
    obtain ⟨vm, hvm⟩ := Option.isSome_iff_exists.mp hlm
    obtain ⟨-, -, -, hmend, hm32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 w2.rep.1 hvm
    obtain ⟨H, fs, hdec, hlen⟩ := app_of_args w2.rep.1.wf hlm hLm hnL
    have hrB : RdOK s.regs.r15.toBitVec (4 * im2.img.us.length) := by rw [hr15]; exact (KAcc.of_geom h.acc w2.geom).1.2.1
    have hml : s2.regs.rdx.toBitVec.toNat < im2.img.us.length := by
      rw [hdx]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.units_pos _)) hmend
    have hcr2 : ConLecheX86.Prove.Env.CRecAt im2.env r.ci r.Rr r.Rb := by
      have e : im2.env = g.x.env := w2.geom.2.2.1
      rw [e]; exact hx.crec.crec
    obtain ⟨ws, lim, o, hA, hR9, ho61, hcok, hlim, hbw, hrdE⟩ := crec_place w2.rep.2.2.1.1 (KAcc.of_geom h.acc w2.geom).2.2.1 hcr2
    obtain ⟨rest, hE2⟩ := ConLecheX86.F2.Prove.F7.IotaRecD.env_split y.S hA
    obtain ⟨hol, -, -, -, ⟨-, -, -, hrP, -⟩⟩ := id hcok
    have hon : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; omega
    have hrP' : ConLecheX86.Prove.Store.fld (ws.getD (o + 3) 0#64) 32 32 = r.rP := hrP
    have hrP32 : r.rP < 2 ^ 32 := by rw [← hrP']; exact Nat.mod_lt _ (by decide)
    rw [show (KView.withEnv W).envCells y.S s.regs.r15.toBitVec im2.env = ConLecheX86.Prove.Env.EnvCells y.S im2.env from rfl, hE2, hR9] at hmo
    have hlbm := ConLecheX86.F2.Prove.F7.Infer.Body.App.rng_lbr w2.rep.1 hvm
    have hfire : σ2.store.lbr major = 0 → ∀ (q : MachineData) (P : DataMem → Prop), q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false →
        q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.regs.r13 = s.regs.r13 → q.regs.r12 = s.regs.r12 → q.regs.rax = s2.regs.rax → q.regs.rdx = s2.regs.rdx →
        q.regs.rcx = s2.regs.rcx → q.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * min r.rP (r.mI + 1)) → q.regs.r10.toBitVec = BitVec.ofNat 64 (4 * (r.mI + 1)) →
        (∀ m, P m → m ⊨ Mem y R ra t s.regs.rbp.toBitVec { g' with σ := σ2, x := im2, φ := φ2, w := { g'.w with nt := 0#64 } }) →
        ExitS (fun a s' => Runs a s' ((rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r).Tgt ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post n₀) 9000))
          (Kraken.Labels.label! "wm_run__rec_p") q P := by
      intro h0 q P e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 hP m hm
      refine (fpT L K C wm n y R ra t s.regs.rbp.toBitVec g r _ body major nf H fs).runs_label
        (fun _ => r_p hc hk hf h hm0 hx (by decide) { g' with σ := σ2, x := im2, φ := φ2, w := { g'.w with nt := 0#64 } } body major nf H fs) () rfl (s := { q with dmem := m })
        ⟨⟨hS2.regs e1 e2 e3 e4 e5 e6, rfl, ?_, ?_, ?_, ?_, hlb, hdec, hlen, ?_⟩, e11, e12⟩ (hP m hm)
      · show q.regs.r12.toBitVec = _; rw [e7]; exact h12
      · show q.regs.rax.toBitVec = _; rw [e8]
        apply BitVec.eq_of_toNat_eq; rw [hax, BitVec.toNat_ofNat]; omega
      · show q.regs.rdx.toBitVec = _; rw [e9]
        apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat]; omega
      · show q.regs.rcx.toBitVec = _; rw [e10]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hcx2]
        exact (Nat.mod_eq_of_lt (by rw [← hcx2]; exact BitVec.isLt _)).symm
      · refine hst.trans ?_
        show (lbrM major >>= fun z => if z ≠ 0 then rRecOld (runP K C n y) g'.s r.c r.us r.ci (r.mI + 1) else rFire g'.s (r.mI + 1) (min r.rP (r.mI + 1)) body major nf) σ2 = _
        rw [runBind (show lbrM major σ2 = .ok (σ2.store.lbr major, σ2) from rfl), ite_eq_right (by rw [h0]; exact fun h => h rfl)]
    have hma := hx.args
    have hsb : g.s.sb ≤ 1024 := h.safe.sb
    have e4m : (BitVec.ofNat 64 (4 * (r.mI + 1))).toNat = 4 * (r.mI + 1) := by rw [BitVec.toNat_ofNat]; omega
    have ehi : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((BitVec.ofNat 64 o).toNat + 3) 0#64 >>> 32)) = BitVec.ofNat 64 r.rP := by
      rw [hon, r3_hi32, hrP']
    have esh : BitVec.ofNat 64 r.rP <<< 2 = BitVec.ofNat 64 (4 * r.rP) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have e4p : (BitVec.ofNat 64 (4 * r.rP)).toNat = 4 * r.rP := by rw [BitVec.toNat_ofNat]; omega
    have hz : BitVec.setWidth 16 (im2.img.us.getD s2.regs.rdx.toBitVec.toNat 0#32 >>> 16) = 0#16 → σ2.store.lbr major = 0 := fun h0 => by
      rw [hdx] at h0; rw [← hlbm, h0]; rfl
    rw [← hmo]
    xrun hc stops ["wm_run__rec_old", "wm_run__stop", "wm_run__rec_p"]
    ·
      rename_i h0
      have h0 : σ2.store.lbr major ≠ 0 := by
        intro e
        have : BitVec.setWidth 16 (im2.img.us.getD s2.regs.rdx.toBitVec.toNat 0#32 >>> 16) = 0#16 := by
          rw [hdx]; exact cvRng w2.rep.1 hvm e
        rw [this] at h0; exact absurd h0 (by decide)
      refine hold _ _ rfl rfl rfl rfl rfl rfl (hst.trans ?_) (fun m hm => hmo ▸ hm)
      show (lbrM major >>= fun z => if z ≠ 0 then rRecOld (runP K C n y) g'.s r.c r.us r.ci (r.mI + 1) else rFire g'.s (r.mI + 1) (min r.rP (r.mI + 1)) body major nf) σ2 = _
      rw [runBind (show lbrM major σ2 = .ok (σ2.store.lbr major, σ2) from rfl), ite_eq_left h0]
    ·
      have h0 := hz (by assumption)
      rename_i hle
      rw [ehi, esh, BitVec.ult, e4m, e4p] at hle
      have hle := of_decide_eq_false hle
      refine hfire h0 _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl (fun m hm => hmo ▸ hm)
      show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((BitVec.ofNat 64 o).toNat + 3) 0#64 >>> 32)) <<< 2 = _
      rw [ehi, esh]; congr 2; omega
    ·
      have h0 := hz (by assumption)
      rename_i hle
      rw [ehi, esh, BitVec.ult, e4m, e4p] at hle
      have hle := of_decide_eq_true hle
      refine hfire h0 _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl (fun m hm => hmo ▸ hm)
      show BitVec.ofNat 64 (4 * (r.mI + 1)) = _
      congr 2; omega
    all_goals
      exfalso
      have h0 : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_setWidth, hax] at this
      have e0 : (0#32).toNat = 0 := rfl
      rw [e0] at this
      exact hb0 ((Nat.mod_eq_of_lt hb32).symm.trans this)

end

end ConLecheX86.F2.Prove.Head
