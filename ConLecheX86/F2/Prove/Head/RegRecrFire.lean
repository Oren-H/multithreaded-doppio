import ConLecheX86.F2.Prove.Head.RegRecrEntry
import ConLecheX86.F2.Prove.Head.Rounds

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

/-! ## The model -/

/-- **A rule fires** when it has room and a step is left: from the area that `putFields` leaves. -/
theorem fire_to {s : MS} {σ : RState} {m p nf : Nat} {body major : Handle} {A3 : Area} (hb : σ.store.lbr body ≤ p + nf)
    (hr : p + nf + (s.sb - (s.a + m)) ≤ min s.sb (s.a + (p + nf))) (hc : s.c ≠ 0)
    (hput : putFields (if min (s.sb - (p + nf)) s.a = s.a then s.A.copyDown (min (s.sb - (p + nf)) s.a) s.sb (s.sb - (s.a + m))
      else (s.A.copyDown (min (s.sb - (p + nf)) s.a) s.sb (s.sb - (s.a + m))).copyUp (min (s.sb - (p + nf)) s.a) s.a p)
      (min (s.sb - (p + nf)) s.a + (p + nf)) major nf σ = .ok (A3, σ)) :
    rFire s m p body major nf σ = .ok ((.disp, { s with A := A3, t := body, e := min (s.sb - (p + nf)) s.a + (p + nf), a := min (s.sb - (p + nf)) s.a - (s.sb - (s.a + m)), sb := min (s.sb - (p + nf)) s.a, c := s.c - 1 }), σ) := by
  unfold rFire
  rw [runBind (show lbrM body σ = .ok (σ.store.lbr body, σ) from rfl)]
  simp only []
  rw [ite_eq_right (by omega), runBind hput]
  rfl

theorem app_len {st : Store} : ∀ {n : Nat} {fs : List ConLeche.Expr} {h : Handle} {H : ConLeche.Expr}, fs.length = n →
    st.decodeE h = some (ConLeche.Expr.mkAppN H fs) → fs.length ≤ h
  | 0, fs, h, H, hn, _ => by rw [hn]; exact Nat.zero_le _
  | n + 1, fs, h, H, hn, hd => by
    obtain ⟨ys, z, rfl⟩ : ∃ ys z, fs = ys ++ [z] := by
      have hne : fs ≠ [] := by intro h; rw [h] at hn; cases hn
      exact ⟨fs.dropLast, fs.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    rw [mkAppN_snoc] at hd
    obtain ⟨f, x, -, hf, -, hdf, -⟩ := ConLecheX86.Link.decodeE_app_inv hd
    rw [List.length_append, List.length_singleton] at hn ⊢
    have := app_len (n := n) (fs := ys) (by omega) hdf
    exact Nat.lt_of_le_of_lt this hf

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- A slot's address as a number. -/
theorem slotAt_nat {b : BitVec 64} (hb : b.toNat + 24880 < 2 ^ 64) {i : Nat} (hi : i ≤ 1024) : (slotAt b i).toNat = b.toNat + 128 + 4 * i := by
  unfold slotAt Area.off
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- A slot's address in the moves' form. -/
theorem at_slot (b : BitVec 64) (i : Nat) : b + 128#64 + BitVec.ofNat 64 (4 * i) = slotAt b i := by
  unfold slotAt Area.off
  rw [BitVec.add_assoc, show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, BitVec.ofNat_add_ofNat]

variable (L K C) in
/-- **The rule fires**: what holds from `wm_run__rec_p` on. -/
structure FireS (wm : WMem (KView.withEnv W)) (n : Nat) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (g : G W) (r : RcA) (g' : G W)
    (body major nf : Nat) (H : ConLeche.Expr) (fs : List ConLeche.Expr) (q : MachineData) : Prop where
  st : RcS K C wm n y t b g r g' q
  nt : g'.w.nt = 0#64
  r12 : q.regs.r12.toBitVec = slotAt b g.s.e
  rax : q.regs.rax.toBitVec = BitVec.ofNat 64 body
  rdx : q.regs.rdx.toBitVec = BitVec.ofNat 64 major
  rcx : q.regs.rcx.toBitVec = BitVec.ofNat 64 nf
  lb : LiveE g'.σ.store body
  dec : g'.σ.store.decodeE major = some (ConLeche.Expr.mkAppN H fs)
  len : nf ≤ fs.length
  step : wmStepF2 L (runP K C n y) .recr g.s g.σ = rFire g'.s (r.mI + 1) (min r.rP (r.mI + 1)) body major nf g'.σ

/-- The place `wm_run__rec_low`: `rdi` the lower one of the first argument's address and the new environment's when it ends at the arguments' end. -/
def flT (L : Lim2) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns) (wm : WMem (KView.withEnv W)) (n : Nat)
    (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) (r : RcA) (g' : G W)
    (body major nf : Nat) (H : ConLeche.Expr) (fs : List ConLeche.Expr) : Cuts Unit where
  lab _ := "wm_run__rec_low"
  pre _ := fun q => FireS L K C wm n y t b g r g' body major nf H fs q ∧ q.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * min r.rP (r.mI + 1)) ∧
    q.regs.r10.toBitVec = slotAt b (g.s.a + (r.mI + 1)) ∧ q.regs.r11.toBitVec = slotAt b g.s.sb ∧
    q.regs.rbx.toBitVec = BitVec.ofNat 64 (4 * (min r.rP (r.mI + 1) + nf)) ∧ min r.rP (r.mI + 1) + nf ≤ 1024 ∧
    g'.σ.store.lbr body ≤ min r.rP (r.mI + 1) + nf ∧
    q.regs.rdi.toBitVec.toNat = min (b.toNat + 128 + 4 * g.s.sb - 4 * (min r.rP (r.mI + 1) + nf)) (b.toNat + 128 + 4 * g.s.a)
  mem _ _ := SepProp.Satisfies (Mem y R ra t b g')
  meas _ _ := 1

set_option maxHeartbeats 4000000 in
theorem r_low {k : Nat} (hc : XInfixAt code_wm_run k) (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) {post : MachineState → Prop}
    {g : G W} {r : RcA} {q₀ : MachineData} {n₀ n₁ : Nat} (h : Facts L hs K C wm n y t b M .recr g q₀) (hm0 : wmMeas g.σ.store g.φ .recr g.s ≤ n₀ + 1)
    (hx : RcFix y g r) (h1 : 0 < n₁) (g' : G W) (body major nf : Nat) (H : ConLeche.Expr) (fs : List ConLeche.Expr) :
    (flT L K C wm n y R ra t b g r g' body major nf H fs).Region
      ((rcuts L K C wm n y R ra t b g r).Tgt ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) n₁) () := by
  xenter hc
  obtain ⟨hF, hsi, h10, h11, hbx, hq, hlb, hdi⟩ := hpre
  have hbase := hF.st.way.rbp
  subst hbase
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hb64 : s.regs.rbp.toBitVec.toNat + 24880 < 2 ^ 64 := h.run.acc.2
  have hlow : 266240 ≤ s.regs.rbp.toBitVec.toNat := h.run.low
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [hF.st.way.r15]; exact h.run.h15
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have hab := h.safe.a
  have hma := hx.args
  obtain ⟨p, hp⟩ : ∃ p, p = min r.rP (r.mI + 1) := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', m' = r.mI + 1 := ⟨_, rfl⟩
  have hstep := hF.step
  rw [← hp, ← hm'] at hstep
  rw [← hp] at hsi hbx hq hlb hdi
  rw [← hm'] at h10 hma hp
  have hpm : p ≤ m' := by rw [hp]; exact Nat.min_le_right _ _
  have e10 := slotAt_nat hb64 (i := g.s.a + m') (by omega)
  have e11 := slotAt_nat hb64 (i := g.s.sb) (by omega)
  have h8 : (s.regs.rdi.toBitVec + s.regs.r10.toBitVec - s.regs.r11.toBitVec).toNat = s.regs.rdi.toBitVec.toNat - 4 * (g.s.sb - (g.s.a + m')) := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, h10, h11, e10, e11, hdi]; omega
  have h9 : (s.regs.rbp.toBitVec + 128#64).toNat = s.regs.rbp.toBitVec.toNat + 128 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hsS := hF.st.s
  have hfl := hF.len
  have hfull : (p + nf < g'.σ.store.lbr body ∨ min g'.s.sb (g'.s.a + (p + nf)) < p + nf + (g'.s.sb - (g'.s.a + m')) ∨ g'.s.c = 0) →
      wmStepF2 L (runP K C n y) .recr g.s g.σ = .ok ((.hand, g'.s), g'.σ) := fun hh => hstep.trans (rFire_hand hh)
  have esb : g'.s.sb = g.s.sb := by rw [hsS]
  have ea : g'.s.a = g.s.a := by rw [hsS]
  have ec : g'.s.c = g.s.c := by rw [hsS]
  have hcc : g'.w.c = BitVec.ofNat 64 g'.s.c := (hF.st.hw.c (by decide)).resolve_right (fun x => x.1)
  have hc4 : g'.s.c ≤ 4096 := by rw [ec]; exact h.safe.c
  rw [mem_open g' (S := y.S) (B := s.regs.r15.toBitVec) rfl hr15]
  simp only [HwC, hcc]
  have h8' : (s.regs.r10.toBitVec + s.regs.rdi.toBitVec - s.regs.r11.toBitVec).toNat = s.regs.rdi.toBitVec.toNat - 4 * (g.s.sb - (g.s.a + m')) := by
    rw [BitVec.add_comm]; exact h8
  have hS : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = s.df → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      q.regs.r13 = s.regs.r13 → RcS K C wm n y t s.regs.rbp.toBitVec g r g' q := fun q e1 e2 e3 e4 e5 e6 => hF.st.regs e1 e2 e3 e4 e5 e6
  have hwh : HwOK (runP K C n y) s.regs.rbp.toBitVec .hand g'.s g'.w := hF.st.hw.relabel (by decide) (fun x => x) (by decide) (by decide)
  have hnt0 : NoteOK wm g.s.sb g'.w.nt g'.s.A g'.σ.store g'.x.kept := by rw [hF.nt]; exact NoteOK.zero
  have hcN : (BitVec.ofNat 64 g'.s.c).toNat = g'.s.c := by rw [BitVec.toNat_ofNat]; omega
  xrun hc stops ["wm_run__rec_full", "wm_run__rec_pre", "wm_run__rec_r"]
  ·
    rename_i hlt
    rw [BitVec.ult, h8', h9, hdi] at hlt
    have hlt := of_decide_eq_true hlt
    refine rc_exit (exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.full g') rfl fun m hm =>
      ⟨⟨hS _ rfl rfl rfl rfl rfl rfl, hF.r12, hfull (.inr (.inl (by rw [esb, ea]; omega)))⟩, ⟨g'.w, hF.st.w96, hwh, hnt0, ?_⟩, h1⟩)
    rw [mem_open _ (S := y.S) (B := s.regs.r15.toBitVec) rfl hr15]
    simp only [HwC, hcc]
    exact hm
  ·
    rename_i hge hc0
    have hc0 : g'.s.c = 0 := by
      rw [BitVec.ult, hcN] at hc0
      have := of_decide_eq_true hc0
      have e1 : (1#64).toNat = 1 := rfl
      omega
    refine rc_exit (exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.full g') rfl fun m hm =>
      ⟨⟨hS _ rfl rfl rfl rfl rfl rfl, hF.r12, hfull (.inr (.inr hc0))⟩, ⟨{ g'.w with c := BitVec.ofNat 64 g'.s.c - 1#64 }, hF.st.w96, ?_, hnt0, ?_⟩, h1⟩)
    · exact { d := hwh.d, want := hwh.want, sn := hwh.sn, i := hwh.i, mode := hwh.mode, rk := hwh.rk, sb := hwh.sb, nx := hwh.nx, u := hwh.u, l := hwh.l
              c := fun _ => .inr ⟨trivial, hc0, by show BitVec.ofNat 64 g'.s.c - 1#64 = _; rw [hc0]; decide⟩ }
    · rw [mem_open _ (S := y.S) (B := s.regs.r15.toBitVec) rfl hr15]
      simp only [HwC]
      xsep hm
  all_goals
    have hge0 : BitVec.ult (s.regs.r10.toBitVec + s.regs.rdi.toBitVec - s.regs.r11.toBitVec) (s.regs.rbp.toBitVec + 128#64) = false := by assumption
    have hc0 : (BitVec.ofNat 64 g'.s.c).ult 1#64 = false := by assumption
    rw [BitVec.ult, h8', h9, hdi] at hge0
    have hge0 := of_decide_eq_false hge0
    have hc1 : 1 ≤ g'.s.c := by
      rw [BitVec.ult, hcN] at hc0
      have := of_decide_eq_false hc0
      have e1 : (1#64).toNat = 1 := rfl
      omega
    obtain ⟨bb, hbb⟩ : ∃ bb, bb = min (g'.s.sb - (p + nf)) g'.s.a := ⟨_, rfl⟩
    obtain ⟨rest, hrest⟩ : ∃ rest, rest = g'.s.sb - (g'.s.a + m') := ⟨_, rfl⟩
    have hqs : p + nf ≤ g'.s.sb := by omega
    have hrb : rest ≤ bb := by omega
    have hdi2 : s.regs.rdi.toBitVec = slotAt s.regs.rbp.toBitVec bb := by
      apply BitVec.eq_of_toNat_eq
      rw [hdi, slotAt_nat hb64 (by omega)]; omega
    have c1 : Area.Copied g'.s.A (g'.s.A.copyDown bb g'.s.sb rest) (bb - rest) (g'.s.a + m') rest := by
      have := Area.copied_down rest hF.st.awf (i := bb - rest) (j := g'.s.a + m') (by simp only [Area.nSlots]; omega) (by simp only [Area.nSlots]; omega) (by omega)
      rwa [show bb - rest + rest = bb by omega, show g'.s.a + m' + rest = g'.s.sb by omega] at this
    obtain ⟨A2, hA2⟩ : ∃ A2, A2 = (if bb = g'.s.a then g'.s.A.copyDown bb g'.s.sb rest else (g'.s.A.copyDown bb g'.s.sb rest).copyUp bb g'.s.a p) := ⟨_, rfl⟩
    have c2 : A2.Wf ∧ A2.rc = g'.s.A.rc ∧ A2.nx = g'.s.A.nx := by
      rw [hA2]
      split
      · exact ⟨c1.wf, c1.rc, c1.nx⟩
      · have := Area.copied_up p c1.wf (i := bb) (j := g'.s.a) (by simp only [Area.nSlots]; omega) (by simp only [Area.nSlots]; omega) (.inl (by omega))
        exact ⟨this.wf, this.rc.trans c1.rc, this.nx.trans c1.nx⟩
    obtain ⟨xs, hput, hxl, hxd⟩ := putFields_run nf (A := A2) (i := bb + (p + nf)) hF.dec hF.len
    have c3 : Area.Filled A2 (A2.fillDown (bb + (p + nf)) xs) (bb + (p + nf)) xs := Area.filled xs c2.1 (by omega) (by simp only [Area.nSlots]; omega) (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have h0 := hxd k hk
      rw [List.getElem?_eq_getElem (by omega)] at h0
      exact (dec_bounds hF.st.way.rep.1.wf h0).2)
    obtain ⟨A3, hA3⟩ : ∃ A3, A3 = A2.fillDown (bb + (p + nf)) xs := ⟨_, rfl⟩
    rw [← hA3] at hput c3
    have hfire := hstep.trans (fire_to (s := g'.s) (m := m') (body := body) hlb (by omega) (by omega) (by rw [← hbb, ← hrest, ← hA2]; exact hput))
    rw [← hbb, ← hrest] at hfire
    obtain ⟨w3, hw3⟩ : ∃ w3 : HW, w3 = { g'.w with sb := slotAt s.regs.rbp.toBitVec bb, c := BitVec.ofNat 64 (g'.s.c - 1) } := ⟨_, rfl⟩
    have hwd : HwOK (runP K C n y) s.regs.rbp.toBitVec .disp { g'.s with A := A3, t := body, e := bb + (p + nf), a := bb - rest, sb := bb, c := g'.s.c - 1 } w3 := by
      rw [hw3]
      exact { d := hwh.d, want := hwh.want, sn := hwh.sn, i := hwh.i, mode := hwh.mode, rk := hwh.rk, sb := fun _ => rfl
              nx := fun _ => by show g'.w.nx = BitVec.ofNat 64 A3.nx; rw [c3.nx, c2.2.2]; exact hwh.nx (by decide)
              c := fun _ => .inl rfl, u := fun _ => .inl ((hwh.u (by decide)).resolve_right (fun x => absurd x.1 (by decide))), l := fun e => absurd e (by decide) }
    have ec1 : BitVec.ofNat 64 g'.s.c - 1#64 = BitVec.ofNat 64 (g'.s.c - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hcN]; simp only [BitVec.toNat_ofNat]; omega
    have e12 : s.regs.rdi.toBitVec + s.regs.rbx.toBitVec = slotAt s.regs.rbp.toBitVec (bb + (p + nf)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hdi2, slotAt_nat hb64 (by omega), hbx, slotAt_nat hb64 (by omega), BitVec.toNat_ofNat]; omega
    have ebx : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) = BitVec.ofNat 64 body := by
      rw [hF.rax]
      have hb32 : body < 2 ^ 32 := by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hF.lb
        exact (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hF.st.way.rep.1 hv).2.2.2.2
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hnfN : (BitVec.ofNat 64 nf).toNat = nf := by rw [BitVec.toNat_ofNat]; omega
    have hmjN : (BitVec.ofNat 64 major).toNat = major := by
      have := (dec_bounds hF.st.way.rep.1.wf hF.dec).2
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans this (by decide))
    let x : RecMoves.Mv := { P := s.regs.rbp.toBitVec + 128#64, B := s.regs.r15.toBitVec, img := g'.x.img, σ := g'.σ, a := g'.s.a, b := bb, a' := bb - rest,
                             e' := bb + (p + nf), p := p, nf := nf, major := major, A1 := g'.s.A.copyDown bb g'.s.sb rest, A2 := A2, A3 := A3 }
    have hrB : RdOK s.regs.r15.toBitVec (4 * g'.x.img.us.length) := by rw [hr15]; exact (KAcc.of_geom h.acc hF.st.way.geom).1.2.1
    have hPw : WrOK (s.regs.rbp.toBitVec + 128#64) 8192 := hacb.within (by rw [X86WP.bv_add_sub_cancel_left]; decide)
    have ok : ∀ q : MachineData, q.regs.r15 = s.regs.r15 → q.regs.r12.toBitVec = s.regs.rdi.toBitVec + s.regs.rbx.toBitVec → RecMoves.Ok x q := fun q e15 e12' =>
      { acc := hPw, lt := by show (s.regs.rbp.toBitVec + 128#64).toNat + 8192 ≤ _; omega
        r15 := by rw [e15], r12 := by rw [e12', e12]; exact (at_slot _ _).symm
        arena := hrB, img := hF.st.way.rep.1, ha := by show g'.s.a ≤ 1024; omega, hb := by show bb ≤ 1024; omega, he := by show bb + (p + nf) ≤ 1024; omega
        ha' := by show bb - rest ≤ 1024; omega, hp := by show g'.s.a + p ≤ 1024; omega, hbp := by show bb + p ≤ 1024; omega, hnf := by show nf ≤ bb + (p + nf); omega
        w1 := c1.wf, w2 := c2.1, up := hA2.symm, put := hput }
    let F : SepProp := KRest (KView.withEnv W) y.S s.regs.r15.toBitVec g'.x ∗ KnotWords y.S y.lim g'.φ y.e ∗
      memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ HwC s.regs.rbp.toBitVec w3 ∗
        X86WP.Heap.pointsToWords32 (s.regs.rbp.toBitVec + 8320#64) g'.s.A.rc ∗ (WFrame ra t ∗ R)
    have hdone : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = s.df → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
        q.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) →
        q.regs.r12.toBitVec = s.regs.rdi.toBitVec + s.regs.rbx.toBitVec →
        RecMoves.Done x F q ((flT L K C wm n y R ra t s.regs.rbp.toBitVec g r g' body major nf H fs).Tgt
          ((rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r).Tgt ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post n₀) n₁) 1) := by
      intro q e1 e2 e3 e4 e5 e6 e7 s2 m2 hsame h13' hm2
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := hsame
      refine rc_exit (rc_exit (exit_lab hk hf h hm0 .disp rfl
        (A := fun m => m ⊨ X86WP.Heap.pointsToWords32 (s.regs.rbp.toBitVec + 128#64) A3.hp ∗ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g'.x.img.us ∗ F) (fun m hm =>
        ⟨{ g' with s := { g'.s with A := A3, t := body, e := bb + (p + nf), a := bb - rest, sb := bb, c := g'.s.c - 1 }, w := w3 },
          (hF.st.way.upd (q' := { s2 with dmem := m }) _ w3 (a1.trans e1) (a2.trans e2) (a7.trans e3) (a3.trans e4) (a4.trans e5) ?_).did (by decide) (by decide) hfire hF.lb
            ⟨?_, ?_, ?_, trivial⟩ hwd, ?_⟩))) m2 hm2
      · rw [hw3]; show NoteOK wm bb g'.w.nt A3 _ _; rw [hF.nt]; exact NoteOK.zero
      · show s2.regs.rbx.toBitVec = _; rw [a5, e6, ebx]
      · show s2.regs.r13.toBitVec = _; rw [h13']; exact at_slot _ _
      · show s2.regs.r12.toBitVec = _; rw [a6, e7, e12]
      · rw [mem_open _ (S := y.S) (B := s.regs.r15.toBitVec) rfl hr15]
        simp only [AreaC]
        rw [c3.rc, c2.2.1]
        simp only [F] at hm
        xsep hm
    have hgo : ∀ (l : RecMoves.Pl) (q : MachineData), q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = s.df → q.regs.r14 = s.regs.r14 →
        q.regs.r15 = s.regs.r15 → q.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) →
        q.regs.r12.toBitVec = s.regs.rdi.toBitVec + s.regs.rbx.toBitVec → (RecMoves.cuts x F q).pre l q → (RecMoves.cuts x F q).mem l q q.dmem →
        Runs (Kraken.Labels.label! ((RecMoves.cuts x F q).lab l)) q ((flT L K C wm n y R ra t s.regs.rbp.toBitVec g r g' body major nf H fs).Tgt
          ((rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r).Tgt ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post n₀) n₁) 1) :=
      fun l q e1 e2 e3 e4 e5 e6 e7 hp hm => RecMoves.moves_runs hc (ok q e5 e7) (hdone q e1 e2 e3 e4 e5 e6 e7) l hp hm
  ·
    have heq : s.regs.r11.toBitVec = s.regs.r10.toBitVec := by assumption
    intro m hm
    have hr0 : rest = 0 := by
      have e := congrArg BitVec.toNat heq
      rw [h10, h11, e10, e11] at e; omega
    refine hgo .pre _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 7 rfl
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Kept.intro⟩, by rw [hdi2]; show _ = x.at (bb - rest); rw [hr0]; exact (at_slot _ _).symm,
        by rw [hdi2]; exact (at_slot _ _).symm, hsi, by rw [hF.rcx]; exact hnfN, by rw [hF.rdx]; exact hmjN, by rw [hF.st.r13, ← ea]; exact (at_slot _ _).symm⟩
    · show m ⊨ X86WP.Heap.pointsToWords32 (s.regs.rbp.toBitVec + 128#64) (g'.s.A.copyDown bb g'.s.sb rest).hp ∗ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g'.x.img.us ∗ F
      rw [hr0]
      show m ⊨ X86WP.Heap.pointsToWords32 (s.regs.rbp.toBitVec + 128#64) g'.s.A.hp ∗ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g'.x.img.us ∗ F
      simp only [F, HwC, hw3]
      simp only [AreaC] at hm
      rw [← hdi2, ← ec1]
      xsep hm
  ·
    have hne : (s.regs.r11.toBitVec == s.regs.r10.toBitVec) = false := by assumption
    intro m hm
    have hr1 : 1 ≤ rest := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have e : s.regs.r11.toBitVec = s.regs.r10.toBitVec := by rw [h10, h11]; congr 1; omega
      rw [e] at hne; simp at hne
    refine hgo (.r g'.s.A bb g'.s.sb rest) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 7 rfl
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Kept.intro⟩, hF.st.awf, hr1, hrb, by omega, by omega, by omega, rfl, by rw [hdi2]; exact (at_slot _ _).symm,
        by rw [h11, ← esb]; exact (at_slot _ _).symm, by rw [h10, ← ea, show g'.s.a + m' = g'.s.sb - rest by omega]; exact (at_slot _ _).symm, rfl,
        by rw [hdi2]; exact (at_slot _ _).symm, hsi, by rw [hF.rcx]; exact hnfN, by rw [hF.rdx]; exact hmjN, by rw [hF.st.r13, ← ea]; exact (at_slot _ _).symm⟩
    · show m ⊨ X86WP.Heap.pointsToWords32 (s.regs.rbp.toBitVec + 128#64) g'.s.A.hp ∗ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g'.x.img.us ∗ F
      simp only [F, HwC, hw3]
      simp only [AreaC] at hm
      rw [← hdi2, ← ec1]
      xsep hm

/-- The place `wm_run__rec_p`: `rsi` the bytes of the arguments that the rule takes, `r10` those of the arguments up to the major. -/
def fpT (L : Lim2) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns) (wm : WMem (KView.withEnv W)) (n : Nat)
    (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) (r : RcA) (g' : G W)
    (body major nf : Nat) (H : ConLeche.Expr) (fs : List ConLeche.Expr) : Cuts Unit where
  lab _ := "wm_run__rec_p"
  pre _ := fun q => FireS L K C wm n y t b g r g' body major nf H fs q ∧ q.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * min r.rP (r.mI + 1)) ∧
    q.regs.r10.toBitVec = BitVec.ofNat 64 (4 * (r.mI + 1))
  mem _ _ := SepProp.Satisfies (Mem y R ra t b g')
  meas _ _ := 1

set_option maxHeartbeats 4000000 in
theorem r_p {k : Nat} (hc : XInfixAt code_wm_run k) (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) {post : MachineState → Prop}
    {g : G W} {r : RcA} {q₀ : MachineData} {n₀ n₁ : Nat} (h : Facts L hs K C wm n y t b M .recr g q₀) (hm0 : wmMeas g.σ.store g.φ .recr g.s ≤ n₀ + 1)
    (hx : RcFix y g r) (h1 : 0 < n₁) (g' : G W) (body major nf : Nat) (H : ConLeche.Expr) (fs : List ConLeche.Expr) :
    (fpT L K C wm n y R ra t b g r g' body major nf H fs).Region
      ((rcuts L K C wm n y R ra t b g r).Tgt ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) n₁) () := by
  xenter hc
  obtain ⟨hF, hsi, h10⟩ := hpre
  have hbase := hF.st.way.rbp
  subst hbase
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hb64 : s.regs.rbp.toBitVec.toNat + 24880 < 2 ^ 64 := h.run.acc.2
  have hlow : 266240 ≤ s.regs.rbp.toBitVec.toNat := h.run.low
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [hF.st.way.r15]; exact h.run.h15
  have hrB : RdOK s.regs.r15.toBitVec (4 * g'.x.img.us.length) := by rw [hr15]; exact (KAcc.of_geom h.acc hF.st.way.geom).1.2.1
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have hab := h.safe.a
  have hma := hx.args
  have hsS := hF.st.s
  have hfl := hF.len
  have hmj := app_len rfl hF.dec
  have hmj2 := (dec_bounds hF.st.way.rep.1.wf hF.dec).2
  have hnf32 : nf < 4294967296 := Nat.lt_of_le_of_lt (Nat.le_trans hfl hmj) hmj2
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hF.lb
  obtain ⟨-, -, -, hbend, hb32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hF.st.way.rep.1 hvb
  have hbN : s.regs.rax.toBitVec.toNat = body := by rw [hF.rax, BitVec.toNat_ofNat]; omega
  have hbl : s.regs.rax.toBitVec.toNat < g'.x.img.us.length := by
    rw [hbN]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.units_pos _)) hbend
  have hlb := ConLecheX86.F2.Prove.F7.Infer.Body.App.rng_lbr hF.st.way.rep.1 hvb
  have esb : g'.s.sb = g.s.sb := by rw [hsS]
  have ea : g'.s.a = g.s.a := by rw [hsS]
  have hwsb : g'.w.sb = slotAt s.regs.rbp.toBitVec g'.s.sb := hF.st.hw.sb (by decide)
  have hpm : min r.rP (r.mI + 1) ≤ r.mI + 1 := Nat.min_le_right _ _
  have hfull : (min r.rP (r.mI + 1) + nf < g'.σ.store.lbr body ∨
      min g'.s.sb (g'.s.a + (min r.rP (r.mI + 1) + nf)) < min r.rP (r.mI + 1) + nf + (g'.s.sb - (g'.s.a + (r.mI + 1))) ∨ g'.s.c = 0) →
      wmStepF2 L (runP K C n y) .recr g.s g.σ = .ok ((.hand, g'.s), g'.σ) := fun hh => hF.step.trans (rFire_hand hh)
  have hS : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = s.df → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      q.regs.r13 = s.regs.r13 → RcS K C wm n y t s.regs.rbp.toBitVec g r g' q := fun q e1 e2 e3 e4 e5 e6 => hF.st.regs e1 e2 e3 e4 e5 e6
  have hwh : HwOK (runP K C n y) s.regs.rbp.toBitVec .hand g'.s g'.w := hF.st.hw.relabel (by decide) (fun x => x) (by decide) (by decide)
  have hnt0 : NoteOK wm g.s.sb g'.w.nt g'.s.A g'.σ.store g'.x.kept := by rw [hF.nt]; exact NoteOK.zero
  have hmo := mem_open (R := R) (ra := ra) (t := t) (b := s.regs.rbp.toBitVec) g' (S := y.S) (B := s.regs.r15.toBitVec) rfl hr15
  simp only [HwC, hwsb] at hmo
  rw [hmo]
  obtain ⟨p, hp⟩ : ∃ p, p = min r.rP (r.mI + 1) := ⟨_, rfl⟩
  have ebx : s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 = BitVec.ofNat 64 (4 * (min r.rP (r.mI + 1) + nf)) := by
    rw [hsi, hF.rcx]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have ebn : (BitVec.ofNat 64 (4 * (min r.rP (r.mI + 1) + nf))).toNat = 4 * (min r.rP (r.mI + 1) + nf) := by rw [BitVec.toNat_ofNat]; omega
  rw [← hp] at hsi ebx ebn hfull hpm
  have ert : (slotAt s.regs.rbp.toBitVec g'.s.sb - BitVec.ofNat 64 (4 * (p + nf))).toNat = s.regs.rbp.toBitVec.toNat + 128 + 4 * g'.s.sb - 4 * (p + nf) ∨ 1024 < p + nf := by
    by_cases hq : p + nf ≤ 1024
    · left
      rw [BitVec.toNat_sub, slotAt_nat hb64 (by omega), ebn]; omega
    · right; omega
  have e13 : s.regs.r13.toBitVec.toNat = s.regs.rbp.toBitVec.toNat + 128 + 4 * g.s.a := by rw [hF.st.r13, slotAt_nat hb64 (by omega)]
  have h10' : s.regs.r10.toBitVec + s.regs.r13.toBitVec = slotAt s.regs.rbp.toBitVec (g.s.a + (r.mI + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h10, e13, slotAt_nat hb64 (by omega), BitVec.toNat_ofNat]; omega
  have hFull : (p + nf < g'.σ.store.lbr body ∨ min g'.s.sb (g'.s.a + (p + nf)) < p + nf + (g'.s.sb - (g'.s.a + (r.mI + 1))) ∨ g'.s.c = 0) →
      ∀ (q : MachineData) (P : DataMem → Prop), q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = s.df → q.regs.r14 = s.regs.r14 →
      q.regs.r15 = s.regs.r15 → q.regs.r13 = s.regs.r13 → q.regs.r12 = s.regs.r12 → (∀ m, P m → m ⊨ Mem y R ra t s.regs.rbp.toBitVec g') →
      ExitS (fun a s' => Runs a s' ((fpT L K C wm n y R ra t s.regs.rbp.toBitVec g r g' body major nf H fs).Tgt
        ((rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r).Tgt ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post n₀) n₁) 1))
        (Kraken.Labels.label! "wm_run__rec_full") q P := fun hh q P e1 e2 e3 e4 e5 e6 e7 hP =>
    rc_exit (exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.full g') rfl fun m hm =>
      ⟨⟨hS _ e1 e2 e3 e4 e5 e6, by show q.regs.r12.toBitVec = _; rw [e7]; exact hF.r12, hfull hh⟩, ⟨g'.w, hF.st.w96, hwh, hnt0, hP m hm⟩, h1⟩)
  have hLow : p + nf ≤ 1024 → g'.σ.store.lbr body ≤ p + nf → ∀ (q : MachineData) (P : DataMem → Prop), q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp →
      q.df = s.df → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.regs.r13 = s.regs.r13 → q.regs.r12 = s.regs.r12 →
      q.regs.rax = s.regs.rax → q.regs.rdx = s.regs.rdx → q.regs.rcx = s.regs.rcx → q.regs.rsi = s.regs.rsi →
      q.regs.r10.toBitVec = s.regs.r10.toBitVec + s.regs.r13.toBitVec → q.regs.r11.toBitVec = slotAt s.regs.rbp.toBitVec g'.s.sb →
      q.regs.rbx.toBitVec = s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 →
      q.regs.rdi.toBitVec.toNat = min (s.regs.rbp.toBitVec.toNat + 128 + 4 * g.s.sb - 4 * (p + nf)) (s.regs.rbp.toBitVec.toNat + 128 + 4 * g.s.a) →
      (∀ m, P m → m ⊨ Mem y R ra t s.regs.rbp.toBitVec g') →
      ExitS (fun a s' => Runs a s' ((fpT L K C wm n y R ra t s.regs.rbp.toBitVec g r g' body major nf H fs).Tgt
        ((rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r).Tgt ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post n₀) n₁) 1))
        (Kraken.Labels.label! "wm_run__rec_low") q P := by
    intro hq hl q P e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e14 e15 e16 e17 hP m hm
    refine Runs.mono ((flT L K C wm n y R ra t s.regs.rbp.toBitVec g r g' body major nf H fs).runs_label
      (fun _ => r_low hc hk hf h hm0 hx h1 g' body major nf H fs) () rfl (s := { q with dmem := m }) ⟨⟨hS _ e1 e2 e3 e4 e5 e6, hF.nt, ?_, ?_, ?_, ?_, hF.lb, hF.dec, hF.len, hF.step⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (hP m hm)) (fun _ h => Or.inl h)
    · show q.regs.r12.toBitVec = _; rw [e7]; exact hF.r12
    · show q.regs.rax.toBitVec = _; rw [e8]; exact hF.rax
    · show q.regs.rdx.toBitVec = _; rw [e9]; exact hF.rdx
    · show q.regs.rcx.toBitVec = _; rw [e10]; exact hF.rcx
    · show q.regs.rsi.toBitVec = _; rw [e11, ← hp]; exact hsi
    · show q.regs.r10.toBitVec = _; rw [e14]; exact h10'
    · show q.regs.r11.toBitVec = _; rw [e15, esb]
    · show q.regs.rbx.toBitVec = _; rw [e16, ← hp]; exact ebx
    · rw [← hp]; exact hq
    · rw [← hp]; exact hl
    · rw [← hp]; exact e17
  have hlb16 : g'.σ.store.lbr body < 65536 := by
    rw [← hlb]; have := (BitVec.setWidth 16 (g'.x.img.us.getD body 0#32 >>> 16)).isLt
    rw [BitVec.toNat_setWidth (x := BitVec.setWidth 16 _)]; omega
  have hlbw : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (g'.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32 >>> 16))) <<< 2).toNat =
      4 * g'.σ.store.lbr body := by
    rw [hbN, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hlb, Nat.shiftLeft_eq]; omega
  have hq1 : (4096#64).ult (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64) = false → p + nf ≤ 1024 := fun h0 => by
    rw [ebx, BitVec.ult, ebn] at h0
    have h0 := of_decide_eq_false h0
    have e1 : (4096#64).toNat = 4096 := rfl
    omega
  have U := fun (_ : Unit) => (⟨h, hm0, hx, h1, @hk, @hf, hF, hsi, h10, hb64, hlow, hsb, hab, hma, hsS, hfl, hmj, hmj2, hnf32, hvb, hbend, hb32, hbN, hlb, esb, ea, hwsb, hpm, hfull, hS, hwh, hnt0, hp, ebx, ebn, ert, e13, h10', hFull, hLow, hlb16, hlbw, hq1, hmo, hr15⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear h hm0 hx h1 hk hf hF hsi h10 hb64 hlow hsb hab hma hsS hfl hmj hmj2 hnf32 hvb hbend hb32 hbN hlb esb ea hwsb hpm hfull hS hwh hnt0 hp ebx ebn ert e13 h10' hFull hLow hlb16 hlbw hq1 hmo hr15
  xrun hc stops ["wm_run__rec_full", "wm_run__rec_low"]
  all_goals refine match U () with | ⟨h, hm0, hx, h1, hk, hf, hF, hsi, h10, hb64, hlow, hsb, hab, hma, hsS, hfl, hmj, hmj2, hnf32, hvb, hbend, hb32, hbN, hlb, esb, ea, hwsb, hpm, hfull, hS, hwh, hnt0, hp, ebx, ebn, ert, e13, h10', hFull, hLow, hlb16, hlbw, hq1, hmo, hr15⟩ => ?_
  ·
    rename_i h4
    rw [ebx, BitVec.ult, ebn] at h4
    have h4 := of_decide_eq_true h4
    have e1 : (4096#64).toNat = 4096 := rfl
    exact hFull (.inr (.inl (by omega))) _ _ rfl rfl rfl rfl rfl rfl rfl (fun m hm => hmo ▸ hm)
  ·
    rename_i hlt
    rw [BitVec.ult, hlbw, ebx, ebn] at hlt
    have hlt := of_decide_eq_true hlt
    exact hFull (.inl (by omega)) _ _ rfl rfl rfl rfl rfl rfl rfl (fun m hm => hmo ▸ hm)
  ·
    rename_i h4 _ _ hlt hle
    rw [BitVec.ult, hlbw, ebx, ebn] at hlt
    have hlt := of_decide_eq_false hlt
    have hq := hq1 h4
    have ert := ert.resolve_right (by omega)
    rw [BitVec.ult, ebx, ert, e13] at hle
    have hle := of_decide_eq_false hle
    refine hLow hq (by omega) _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (BitVec.add_comm _ _) rfl rfl ?_ (fun m hm => hmo ▸ hm)
    show (slotAt s.regs.rbp.toBitVec g'.s.sb - (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64)).toNat = _
    rw [ebx, ert]; omega
  ·
    rename_i h4 _ _ hlt hle
    rw [BitVec.ult, hlbw, ebx, ebn] at hlt
    have hlt := of_decide_eq_false hlt
    have hq := hq1 h4
    have ert := ert.resolve_right (by omega)
    rw [BitVec.ult, ebx, ert, e13] at hle
    have hle := of_decide_eq_true hle
    refine hLow hq (by omega) _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (BitVec.add_comm _ _) rfl rfl ?_ (fun m hm => hmo ▸ hm)
    show s.regs.r13.toBitVec.toNat = _
    rw [e13]; omega

end

end ConLecheX86.F2.Prove.Head
