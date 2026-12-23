import ConLecheX86.F2.Prove.Head.RegRecrBase
import ConLecheX86.F2.Prove.Head.RegConst
import ConLecheX86.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.F7.IotaRecD

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (CRecAt CRecOK EnvImg EnvCells)
open ConLecheX86.Prove.F7.IotaRec (RecArea)
open ConLecheX86.F2.Prove.F7.IotaRecD (env_split recArea_facts)
open ConLecheX86.Prove.F7.WhnfCore.R3Aux (r3_hi32 r3_lo32' wpS_subst r3_ofNat_ne r3_ofNat_inj r3_ult_true r3_ult_false)

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)

theorem crec_place [XHost] {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {Rr Rb : BitVec 64}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) (ha : ConLecheX86.Prove.Env.EnvAcc e) (h : CRecAt e c Rr Rb) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), RecArea e Rb ws lim ∧ Rr = Rb + BitVec.ofNat 64 o * 8#64 ∧ o < 2 ^ 61 ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      Rb.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK Rb (8 * ws.length) := by
  have key : ∀ (ws : List (BitVec 64)) (lim o : Nat), RecArea e Rb ws lim → Rr = Rb + BitVec.ofNat 64 (8 * o) → CRecOK ws lim o c →
      ∃ (ws : List (BitVec 64)) (lim o : Nat), RecArea e Rb ws lim ∧ Rr = Rb + BitVec.ofNat 64 o * 8#64 ∧ o < 2 ^ 61 ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
        Rb.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK Rb (8 * ws.length) := by
    intro ws lim o hA hR hc
    obtain ⟨h1, h2, h3⟩ := recArea_facts hr ha hA
    have h4 := hc.1
    refine ⟨ws, lim, o, hA, ?_, by omega, hc, h1, h2, h3⟩
    rw [hR]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]; omega
  obtain ⟨o, ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩⟩ := h
  · exact key e.ews e.et o (.inl ⟨h2, rfl, rfl⟩) (by rw [h2]; exact h1) hc
  · exact key e.rws e.rt o (.inr ⟨h2, rfl, rfl⟩) (by rw [h2]; exact h1) hc

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

set_option maxHeartbeats 4000000 in
theorem r_rec {k : Nat} (hc : XInfixAt code_wm_run k) (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (hcal : Callees W K C lr wm n y)
    (post : MachineState → Prop) (hpost : EndsAt t R post) (g : G W)
    (hin : ∀ (r : RcA) (n₀ : Nat) (q₀ : MachineData), Facts L hs K C wm n y t b M .recr g q₀ → wmMeas g.σ.store g.φ .recr g.s ≤ n₀ + 1 → RcFix y g r →
      ∀ c, (rcuts L K C wm n y R ra t b g r).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) c) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .recr g) := by
  xenter hc
  have h : Facts L hs K C wm n y t b M .recr g s := hpre
  obtain ⟨hbx, h13, h12, c, us, cv, mI, rP, isK, rules, hv, hfn, hcr⟩ := h.head
  have hbase := h.rbp
  subst hbase
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hrB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [hr15]; exact RdOK.of_wr h.acc.1.2.1
  obtain ⟨-, -, -, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 h.rep.1 hv
  have hlen : g.s.t + 8 ≤ g.x.img.us.length := by simpa [Node.units, Node.small, Node.words] using hend
  obtain ⟨-, ⟨l, hl⟩, hc32, hu32', hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 h.rep.1 hv
  obtain ⟨-, hu3⟩ := u64At_pack hpk hc32 hu32'
  obtain ⟨hlw, hul, hu32, hll⟩ := lev_word h.rep.1 hl
  have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; omega
  have hb3 : s.regs.rbx.toBitVec.toNat + 3 < g.x.img.us.length := by rw [hbn]; exact Nat.lt_of_lt_of_le (by omega) hlen
  have hedx : BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 us := by
    have h0 : g.x.img.us.getD (g.s.t + 3) 0#32 = BitVec.ofNat 32 us := hu3
    rw [hbn, h0]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hun : (BitVec.ofNat 64 us).toNat = us := by rw [BitVec.toNat_ofNat]; omega
  have hu2 : (BitVec.ofNat 64 us).toNat + 2 + 1 < g.x.img.us.length := by rw [hun]; omega
  obtain ⟨ws, lim, o, hA, hR9, ho61, hcok, hlim, hbw, hrdE⟩ := crec_place h.rep.2.2.1.1 h.acc.2.2.1 hcr
  obtain ⟨rest, hE⟩ := env_split y.S hA
  obtain ⟨hol, hcn, ⟨hp1, hp2, -⟩, hct, ⟨-, -, hmI, hrP, -⟩⟩ := id hcok
  have hon : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; omega
  simp only [Mem, KCells, StoreCells2, HwC] at hmem ⊢
  rw [← hr15] at hmem ⊢
  rw [show (KView.withEnv W).envCells y.S s.regs.r15.toBitVec g.x.env = EnvCells y.S g.x.env from rfl, hE] at hmem ⊢
  refine wpS_subst { s with regs := { s.regs with r9 := UInt64.ofBitVec (s.regs.r8.toBitVec + BitVec.ofNat 64 o * 8#64) } } (by rw [← hR9]) ?_
  xstep 1
  xstep 1
  simp only [hedx]
  xstep 1
  obtain ⟨p, hp⟩ : ∃ p, p = ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 := ⟨_, rfl⟩
  have hp1' : p + (cv.lps.length + 2) / 2 ≤ lim := by rw [hp]; exact hp1
  have hpl : ConLecheX86.Prove.Store.fld (ws.getD p 0#64) 0 32 = cv.lps.length := by rw [hp]; exact hp2
  have hp32 : p < 2 ^ 32 := by rw [hp]; exact Nat.mod_lt _ (by decide)
  have hpw : p < ws.length := by omega
  have hpn : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat]; omega
  have hll2 : cv.lps.length < 2 ^ 32 := by rw [← hpl]; exact Nat.mod_lt _ (by decide)
  have hmI' : ConLecheX86.Prove.Store.fld (ws.getD (o + 3) 0#64) 0 32 = mI := hmI
  have hmI32 : mI < 2 ^ 32 := by rw [← hmI']; exact Nat.mod_lt _ (by decide)
  have hpw' : (BitVec.ofNat 64 p).toNat < ws.length := by rw [hpn]; exact hpw
  rw [hon, r3_hi32, ← hp]
  have hix : BitVec.toNat (BitVec.ofNat 64 p * 8#64) / 8 = p := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hix24 : (BitVec.ofNat 64 o * 8#64 + 24#64).toNat / 8 = o + 3 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hlw' : u64At g.x.img.us ((BitVec.ofNat 64 us).toNat + 2) = BitVec.ofNat 64 l.length := by rw [hun]; exact hlw
  have hls : g.σ.store.lsLen? us = some l.length := by unfold Store.lsLen?; rw [hl]; rfl
  have hw := h.way h.note
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have hstep0 : wmStepF2 L (runP K C n y) .recr g.s g.σ = rRec (runP K C n y) g.s c us cv mI rP isK rules g.σ :=
    rc_view (P := runP K C n y) (r := ⟨c, us, cv, mI, rP, isK, rules, s.regs.r9.toBitVec, s.regs.r8.toBitVec⟩) hv hfn
  have hlive : LiveE g.σ.store g.s.t := by unfold ConLecheX86.Prove.F7.LiveE; rw [hv]; rfl
  have hstop : ∀ (q : MachineData) (P : DataMem → Prop), q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = s.df → q.regs.r14 = s.regs.r14 →
      q.regs.r15 = s.regs.r15 → q.regs.rbx = s.regs.rbx → q.regs.r13 = s.regs.r13 → q.regs.r12 = s.regs.r12 →
      rRec (runP K C n y) g.s c us cv mI rP isK rules g.σ = .ok ((.stop, g.s), g.σ) → (∀ m, P m → m ⊨ Mem y R ra t s.regs.rbp.toBitVec g) →
      ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post (wmMeas g.σ.store g.φ .recr g.s)))
        (Kraken.Labels.label! "wm_run__stop") q P := fun q P e1 e2 e3 e4 e5 e6 e7 e8 hst hP =>
    exit_lab hk hf h (Nat.le_succ _) .stop rfl fun m hm => ⟨g, (hw.upd (q' := { q with dmem := m }) g.s g.w e1 e2 e3 e4 e5 h.note).did (by decide) (by decide)
      (hstep0.trans hst) hlive ⟨by show q.regs.rbx.toBitVec = _; rw [e6]; exact hbx, by show q.regs.r13.toBitVec = _; rw [e7]; exact h13,
        by show q.regs.r12.toBitVec = _; rw [e8]; exact h12, trivial⟩ (h.hw.relabel (by decide) (fun x => x) (by decide) (by decide)), hP m hm⟩
  have hmem0 : Mem y R ra t s.regs.rbp.toBitVec g = Mem y R ra t s.regs.rbp.toBitVec g := rfl
  conv at hmem0 =>
    lhs
    simp only [Mem, KCells, StoreCells2, HwC]
    rw [← hr15, show (KView.withEnv W).envCells y.S s.regs.r15.toBitVec g.x.env = EnvCells y.S g.x.env from rfl, hE]
  xstep 1
  rw [hix, r3_lo32', hpl]
  xstep 2
  all_goals rw [hlw'] at *
  ·
    rename_i hne
    have hne : l.length ≠ cv.lps.length := r3_ofNat_ne (by omega) (by omega) hne
    exact hstop _ _ rfl rfl rfl rfl rfl rfl rfl rfl
      (rc_len (r := ⟨c, us, cv, mI, rP, isK, rules, s.regs.r9.toBitVec, s.regs.r8.toBitVec⟩) hls hne) (fun m hm => hmem0 ▸ hm)
  rename_i heq
  have hlc : l.length = cv.lps.length := r3_ofNat_inj (by omega) (by omega) heq
  rw [hlc] at hls
  have e4 : BitVec.ofNat 64 mI * 4#64 + 4#64 = BitVec.ofNat 64 (4 * (mI + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hab : g.w.sb - s.regs.r13.toBitVec = BitVec.ofNat 64 (4 * (g.s.sb - g.s.a)) := by
    rw [h.hw.sb (by decide), h13]; exact args_bytes _ h.safe.a h.safe.sb
  xstep 1
  rw [hix24, r3_lo32', hmI']
  xstep 5
  all_goals rw [hab, e4] at *
  ·
    rename_i hlt
    have hlt := r3_ult_true (by omega) (by omega) hlt
    exact hstop _ _ rfl rfl rfl rfl rfl rfl rfl rfl
      (rc_few (r := ⟨c, us, cv, mI, rP, isK, rules, s.regs.r9.toBitVec, s.regs.r8.toBitVec⟩) hls (by show _ < mI + 1; omega)) (fun m hm => hmem0 ▸ hm)
  rename_i hge
  have hge := r3_ult_false (by omega) (by omega) hge
  have hmle : mI + 1 ≤ g.s.sb - g.s.a := by omega
  have hfix : RcFix y g ⟨c, us, cv, mI, rP, isK, rules, s.regs.r9.toBitVec, s.regs.r8.toBitVec⟩ := ⟨hv, hfn, hls, hmle, hcr⟩
  have hreg := hin _ _ _ h (Nat.le_succ _) hfix
  obtain ⟨hsp, hwo, hdl⟩ := hp_at (b := s.regs.rbp.toBitVec) h.safe.wf (show g.s.a + mI < 1024 by omega) (r := slotAt s.regs.rbp.toBitVec (g.s.a + mI)) rfl hacb
  have hro := RdOK.of_wr hwo
  have g0 : 0 < (g.s.A.hp.drop (g.s.a + mI)).length := by omega
  have edi : s.regs.r13.toBitVec + BitVec.ofNat 64 (4 * (mI + 1)) - 4#64 = slotAt s.regs.rbp.toBitVec (g.s.a + mI) := by
    rw [h13]; unfold slotAt Area.off
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [AreaC]
  rw [hsp]
  xstep 6
  rw [edi]
  obtain ⟨-, -, -, Xs, -, -, -, -, -, hargs⟩ := h.safe.at'.1
  obtain ⟨hXl, hXs⟩ := hargs.slots
  have hslots : ∀ i, g.s.a ≤ i → i < g.s.sb → ∃ X, SlotR GdS (LvS y.fe) g.σ.store g.s.A g.s.sb 0 g.s.A.nx i X := fun i h1 h2 => by
    have := hXs (i - g.s.a) (by omega)
    rw [show g.s.a + (i - g.s.a) = i by omega] at this
    exact ⟨_, this.monoBt (Nat.zero_le _)⟩
  obtain ⟨w', hw'⟩ : ∃ w' : HW, w' = { g.w with l := s.regs.r9.toBitVec, w72 := s.regs.r8.toBitVec, w80 := BitVec.ofNat 64 us, w88 := BitVec.ofNat 64 (4 * (mI + 1)), w96 := BitVec.ofNat 64 g.s.t } := ⟨_, rfl⟩
  have hwo' : HwOK (runP K C n y) s.regs.rbp.toBitVec .recr g.s w' := by
    have h0 := h.hw
    rw [hw']
    exact { d := h0.d, want := h0.want, sn := h0.sn, i := h0.i, mode := h0.mode, rk := h0.rk, sb := h0.sb, nx := h0.nx, c := h0.c, u := h0.u, l := fun e => absurd e (by decide) }
  have hnt' : NoteOK wm g.s.sb w'.nt g.s.A g.σ.store g.x.kept := by rw [hw']; exact h.note
  have hS : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = s.df → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      q.regs.r13 = s.regs.r13 → RcS K C wm n y t s.regs.rbp.toBitVec g ⟨c, us, cv, mI, rP, isK, rules, s.regs.r9.toBitVec, s.regs.r8.toBitVec⟩ { g with w := w' } q :=
    fun q e1 e2 e3 e4 e5 e6 =>
    { way := hw.upd g.s w' e1 e2 e3 e4 e5 hnt', s := rfl, awf := h.safe.wf, nx := rfl, hw := hwo', w64 := by rw [hw'], w72 := by rw [hw'], w80 := by rw [hw'], w88 := by rw [hw'],
      w96 := by rw [hw'], r13 := by rw [e6]; exact h13, slots := hslots }
  have hmem1 : Mem y R ra t s.regs.rbp.toBitVec { g with w := w' } = Mem y R ra t s.regs.rbp.toBitVec { g with w := w' } := rfl
  conv at hmem1 =>
    lhs
    simp only [Mem, KCells, StoreCells2, HwC, AreaC, hw']
    rw [← hr15, show (KView.withEnv W).envCells y.S s.regs.r15.toBitVec g.x.env = EnvCells y.S g.x.env from rfl, hE, hsp, hR9, ← hbx]
  have ed0 : (g.s.A.hp.drop (g.s.a + mI)).getD 0 0#32 = BitVec.ofNat 32 (g.s.A.h (g.s.a + mI)) := by
    rw [getD_drop, Nat.add_zero, Area.h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hh32 : g.s.A.h (g.s.a + mI) < 2 ^ 32 := (g.s.A.hp.getD (g.s.a + mI) 0#32).isLt
  xstep 3
  all_goals rw [ed0] at *
  ·
    rename_i hne
    have hne : g.s.A.h (g.s.a + mI) ≠ 0 := by intro e; rw [e] at hne; exact absurd hne (by decide)
    obtain ⟨X, hX⟩ := hslots (g.s.a + mI) (by omega) (by omega)
    have hlx : LiveE g.σ.store (g.s.A.h (g.s.a + mI)) := by
      cases hX with
      | node _ _ hd _ => exact live_of_dec (by rw [hd]; rfl)
      | rcd _ h0 _ _ _ => exact absurd h0 hne
    have hforce : (runP K C n y).C.force g.s.A (g.s.a + mI) g.σ = .ok ((g.s.A.h (g.s.a + mI), g.s.A), g.σ) := by
      rw [hcal.forceF, wmForceH_eqF2, ite_eq_left hne]; rfl
    intro m hm
    refine (rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g _).runs_label hreg (.m { g with w := w' } (g.s.A.h (g.s.a + mI))) rfl
      ⟨hS _ rfl rfl rfl rfl rfl rfl, h12, ?_, hlx, hstep0.trans
        (rc_major (r := ⟨c, us, cv, mI, rP, isK, rules, s.regs.r9.toBitVec, s.regs.r8.toBitVec⟩) hls hmle hforce)⟩ ?_
    · show BitVec.setWidth 64 (BitVec.ofNat 32 (g.s.A.h (g.s.a + mI))) = _
      exact zx32_nat hh32
    · show m ⊨ Mem y R ra t s.regs.rbp.toBitVec { g with w := w' }
      rw [← hmem1]
      xsep hm
  ·
    refine wpS_force (ra := ra) (R := R) hcal h (g' := { g with w := w' }) (hw.upd g.s w' rfl rfl rfl rfl rfl hnt') h.safe.wf (by xtgt) ?_ (i := g.s.a + mI) rfl
      (hslots (g.s.a + mI) (by omega) (by omega)).choose_spec hpost (fun _ _ h => Runs.done (Or.inl h)) ?_
    · rw [← hmem1]
      xent
    intro s1 x1 A1 nt1 σ1 im1 φ1 hf1 hB1 hd1 hx1 hA1 hax1 w1 hφ1
    have hforce := hf1
    xrun hc stops ["wm_run__rec_m"]
    intro m hm
    refine (rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g _).runs_label hreg (.m _ x1) rfl
      ⟨(hS s rfl rfl rfl rfl rfl rfl).force hB1 (w1.upd _ _ rfl rfl rfl rfl rfl w1.note) rfl, h12, ?_, live_of_dec (by rw [hd1]; rfl), hstep0.trans
        (rc_major (r := ⟨c, us, cv, mI, rP, isK, rules, s.regs.r9.toBitVec, s.regs.r8.toBitVec⟩) hls hmle hf1)⟩ hm
    exact zx32_eax hax1

end

end ConLecheX86.F2.Prove.Head
