import ConLecheX86.F2.Prove.Head.RegRecrHotSet
import ConLecheX86.F2.Prove.Head.RegRecrHotTake
import ConLecheX86.F2.Prove.Head.RegRecrMake
import ConLecheX86.F2.Prove.Head.RegRecrChainR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)

/-! ## The model's ways -/

section

variable {P : WmP} {s : MS} {σ : RState} {r : RcA} {p q : Handle} {st : Store} {A : Area} {c a i : Nat}

theorem spine_other {v : NodeE} (hv : st.viewE? p = some v) (hn : ∀ f x, v ≠ .app f x) : spineIs st A c a (i + 1) p = false := by
  unfold spineIs
  rw [hv]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

theorem spine_app {f x : Handle} (hv : st.viewE? p = some (.app f x)) : spineIs st A c a (i + 1) p = (decide (A.h (a + i) = x) && spineIs st A c a i f) := by
  conv => lhs; unfold spineIs
  rw [hv]

theorem spine_isApp (h : spineIs st A c a (i + 1) p = true) : ∃ f x, st.viewE? p = some (.app f x) := by
  unfold spineIs at h
  split at h
  · exact ⟨_, _, by assumption⟩
  · exact absurd h (by decide)

theorem rHotHit_other {m : Nat} (h : s.mode ≠ 1) (h1 : spineIs σ.store s.A s.t s.a m p = false) : rHotHit P s m p σ = .ok (none, σ) := by
  unfold rHotHit
  rw [ite_eq_right h, runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl), ite_eq_left (by rw [h1]; rfl)]; rfl

theorem rHotHit_noForm {m : Nat} (h : s.mode ≠ 1) (h1 : spineIs σ.store s.A s.t s.a m p = true) (h2 : wantGetH P.eager P.fe p σ = .ok (none, σ)) :
    rHotHit P s m p σ = .ok (none, σ) := by
  unfold rHotHit
  rw [ite_eq_right h, runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl), ite_eq_right (by rw [h1]; decide), runBind h2]; rfl

theorem rcHit_form (h : s.mode ≠ 1) (h1 : spineIs σ.store s.A s.t s.a (r.mI + 1) p = true) (h2 : wantGetH P.eager P.fe p σ = .ok (some q, σ)) (h3 : σ.store.lbr q = 0) :
    rcHit P s r p σ = rcLams P s r q σ := by
  have e : rHotHit P s (r.mI + 1) p σ = (if lamsLe σ.store (s.sb - (s.a + (r.mI + 1))) q = true then
      (rChain P s.c { s with t := q, a := s.a + (r.mI + 1) } >>= fun x => pure (some x) : RM (Option Next)) else pure none) σ := by
    unfold rHotHit
    rw [ite_eq_right h, runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl), ite_eq_right (by rw [h1]; decide), runBind h2]
    dsimp only
    rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
    by_cases hl : lamsLe σ.store (s.sb - (s.a + (r.mI + 1))) q = true
    · rw [ite_eq_left ⟨h3, hl⟩, ite_eq_left hl]
    · rw [ite_eq_right (fun x => hl x.2), ite_eq_right hl]
  by_cases hl : lamsLe σ.store (s.sb - (s.a + (r.mI + 1))) q = true
  · rw [ite_eq_left hl] at e
    rw [rcLams_yes hl]
    unfold rcHit rcTake
    simp only [bind, StateT.bind] at e ⊢
    rw [e]
    cases rChain P s.c { s with t := q, a := s.a + (r.mI + 1) } σ <;> rfl
  · rw [ite_eq_right hl] at e
    rw [rcLams_no (by simpa using hl)]
    exact rcHit_none e

end

/-! ## The region -/

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`wm_run__rec_xg`**: one argument of the node against its slot; behind the last one the head, and the form. -/
theorem r_xg {k : Nat} (hc : XInfixAt code_wm_run k) (hG : ChainGet W) {post : MachineState → Prop} (hpost : EndsAt t R post) {g : G W} {r : RcA}
    {q₀ : MachineData} {n₀ : Nat} (h : Facts L hs K C wm n y t b M .recr g q₀) (hx : RcFix y g r) (g' : G W) (N p : Handle) (i : Nat) :
    (rcuts L K C wm n y R ra t b g r).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.xg g' N p i) := by
  xenter hc
  obtain ⟨hS, h12, hax, hbx, hwt, hmo, hdi, hdx, hsi, hi1, him, hlN, hlp, hsp, hst⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hok := hS.way.rep.1
  have es := hS.s
  have ea : g'.s.a = g.s.a := by rw [es]
  have et : g'.s.t = g.s.t := by rw [es]
  have hmo' : g'.s.mode ≠ 1 := by rw [es]; exact hmo
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have hwf := hS.awf
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [hS.way.r15]; exact h.run.h15
  have hrB : RdOK s.regs.r15.toBitVec (4 * g'.x.img.us.length) := by rw [hr15]; exact (KAcc.of_geom h.acc hS.way.geom).1.2.1
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hy : ∀ (q : MachineData) (P : DataMem → Prop), q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = s.df → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      q.regs.r13 = s.regs.r13 → q.regs.r12 = s.regs.r12 → q.regs.rax = s.regs.rax → spineIs g'.σ.store g'.s.A g'.s.t g'.s.a (r.mI + 1) N = false →
      (∀ m, P m → m ⊨ Mem y R ra t s.regs.rbp.toBitVec g') →
      ExitS (fun a s' => Runs a s' ((rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r).Tgt ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post n₀) (12000 + (j + 1))))
        (Kraken.Labels.label! "wm_run__rec_y") q P := fun q P h1 h2 h3 h4 h5 h6 h7 h8 h9 hP =>
    exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.y g') rfl fun m hm =>
      ⟨⟨hS.regs h1 h2 h3 h4 h5 h6, by show q.regs.r12.toBitVec = _; rw [h7]; exact h12, by show q.regs.rax.toBitVec = _; rw [h8]; exact hax,
        hst.trans (rcHit_none (rHotHit_other hmo' h9))⟩, hP m hm, by show 9500 < 12000 + (j + 1); omega⟩
  rw [← et, ← ea] at hsp
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlp
  obtain ⟨htg, hsp3, hp32⟩ := nodeTag hok hv
  have hpn : (BitVec.ofNat 64 p).toNat = p := ofNat64_toNat hp32
  have hdxn : s.regs.rdx.toBitVec.toNat = p := by rw [hdx]; exact hpn
  have hea := slot_ea hS.r13 hsi (show 1 ≤ j + 1 by omega)
  rw [Nat.add_sub_cancel] at hea
  have hsl : IsSlot (s.regs.r13.toBitVec + s.regs.rsi.toBitVec - 4#64) s.regs.rbp.toBitVec (g.s.a + j) := ⟨hea⟩
  have hlt1 : g.s.a + j < 1024 := by omega
  have hro : RdOK (s.regs.r13.toBitVec + s.regs.rsi.toBitVec - 4#64) 4 := by
    rw [hea]
    refine RdOK.of_wr (hacb.within ?_)
    rw [slotAt, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    unfold Area.off; omega
  have hh32 : g'.s.A.h (g.s.a + j) < 2 ^ 32 := (g'.s.A.hp.getD (g.s.a + j) 0#32).isLt
  have hsame : Mem y R ra t s.regs.rbp.toBitVec g' = Mem y R ra t s.regs.rbp.toBitVec g' := rfl
  conv at hsame =>
    lhs
    simp only [Mem, KCells, StoreCells2]
    rw [← hr15]
  rw [← hsame]
  have hl0 : s.regs.rdx.toBitVec.toNat < g'.x.img.us.length := by rw [hdxn]; omega
  xstep 3
  ·
    rename_i h5
    refine hy _ _ rfl rfl rfl rfl rfl rfl rfl rfl (hsp.trans (spine_other hv fun f x e => ?_)) fun m hm => hsame ▸ hm
    subst e
    rw [hdxn, (tag8 (c := 5) (by decide)).mpr htg] at h5
    exact absurd h5 (by decide)
  rename_i h5
  obtain ⟨f, x, rfl⟩ := isApp (htg.symm.trans ((tag8 (c := 5) (by decide)).mp (hdxn ▸ h5)))
  obtain ⟨hw1, hw2, hlf, hlx, hfp⟩ := nodeApp hok hv
  have hl1 : s.regs.rdx.toBitVec.toNat + 1 < g'.x.img.us.length := by rw [hdxn]; omega
  have hl2 : s.regs.rdx.toBitVec.toNat + 2 < g'.x.img.us.length := by rw [hdxn]; omega
  xstep 3
  ·
    rename_i hne
    refine hy _ _ rfl rfl rfl rfl rfl rfl rfl rfl (hsp.trans ?_) fun m hm => hsame ▸ hm
    rw [spine_app hv, ea]
    have : g'.s.A.h (g.s.a + j) ≠ x := fun e => by
      refine beq_eq_false_iff_ne.mp hne (BitVec.eq_of_toNat_eq ?_)
      rw [hdxn, hw2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh32, e]
    rw [decide_eq_false this]; rfl
  rename_i heq
  have hsp2 : spineIs g'.σ.store g'.s.A g'.s.t g'.s.a (r.mI + 1) N = spineIs g'.σ.store g'.s.A g'.s.t g'.s.a j f := by
    rw [hsp, spine_app hv, ea]
    have : g'.s.A.h (g.s.a + j) = x := by
      have h1 := congrArg BitVec.toNat heq
      rw [hdxn, hw2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh32] at h1
      exact h1
    rw [decide_eq_true this]; rfl
  have hf32 : f < 2 ^ 32 := hlf.lt32 hok.wf
  have hdf : BitVec.setWidth 64 (g'.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32) = BitVec.ofNat 64 f := by rw [hdxn]; exact zext hw1
  have hsi' : s.regs.rsi.toBitVec - 4#64 = BitVec.ofNat 64 (4 * j) := by
    rw [hsi, show 4 * (j + 1) = 4 * j + 4 by omega, ← BitVec.ofNat_add_ofNat]; exact BitVec.add_sub_cancel _ _
  xstep 3
  ·
    rename_i hne
    have hj1 : 1 ≤ j := by
      refine Nat.pos_of_ne_zero fun e => ?_
      rw [hsi, e] at hne; exact absurd hne (by decide)
    refine exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.xg g' N f j) rfl fun m hm =>
      ⟨⟨hS.regs rfl rfl rfl rfl rfl rfl, h12, hax, hbx, hwt, hmo, hdi, hdf, hsi', hj1, by omega, hlN, hlf, by rw [← et, ← ea]; exact hsp2, hst⟩, by rw [hsame] at hm; exact hm,
        by show 12000 + j < 12000 + (j + 1); omega⟩
  rename_i hj
  have hj0 : j = 0 := by
    rw [hsi] at hj
    have h1 := congrArg BitVec.toNat hj
    rw [BitVec.toNat_ofNat] at h1
    have h0 : (4#64).toNat = 4 := rfl
    omega
  subst hj0
  obtain ⟨-, -, -, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok (viewE_grow hS.way.ext hx.view)
  have h32 : g.s.t < 2 ^ 32 := h32
  xstep 2
  ·
    rename_i hne
    refine hy _ _ rfl rfl rfl rfl rfl rfl rfl rfl (hsp2.trans (decide_eq_false fun e => ?_)) fun m hm => hsame ▸ hm
    refine beq_eq_false_iff_ne.mp hne ?_
    rw [hdxn, hbx]
    exact BitVec.eq_of_toNat_eq (by rw [hw1, e, et, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  rename_i hhd
  have hft : f = g'.s.t := by
    have h1 := congrArg BitVec.toNat hhd
    rw [hdxn, hbx, hw1, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide)), Nat.mod_eq_of_lt h32] at h1
    exact h1.trans et.symm
  have hsp3 : spineIs g'.σ.store g'.s.A g'.s.t g'.s.a (r.mI + 1) N = true := hsp2.trans (decide_eq_true hft)
  obtain ⟨fN, xN, hvN⟩ := spine_isApp hsp3
  xstep 1
  rw [hsame]
  refine wpS_want hG h (g' := g') (k := N) (hS.way.upd _ _ rfl rfl rfl rfl rfl hS.way.note) (by xtgt) (SepProp.entails_refl _) ?_ rfl hlN hpost
    (fun _ _ h => Runs.done (Or.inl (Or.inl h))) ?_
  · show s.regs.rdi.toBitVec.toNat = N
    rw [hdi]; exact ofNat64_toNat (hlN.lt32 hok.wf)
  intro s1 o hwg hra ho32 w1
  have hwtq : ∀ q, o = some q → q < 2 ^ 32 ∧ (∃ ty bd, g'.σ.store.viewE? q = some (.lam ty bd)) ∧ g'.σ.store.lbr q = 0 := fun q e => by
    subst e
    exact ⟨ho32, hG.lam hS.way.rep hvN (wantGet_some hwg)⟩
  xstep 2
  ·
    rename_i hz
    have ho : o = none := by
      rcases o with _ | q
      · rfl
      · obtain ⟨h1, ⟨ty, bd, h2⟩, -⟩ := hwtq q rfl
        have h3 := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth, show s1.regs.rax.toBitVec.toNat = q from hra, Nat.mod_eq_of_lt h1, BitVec.toNat_ofNat] at h3
        have h4 : q ≠ 0 := (ConLecheX86.F2.Prove.F7.Infer.Body.Bind.blive_facts hok (show LiveE g'.σ.store q from by rw [LiveE, h2]; rfl)).1
        exact absurd h3 h4
    subst ho
    have hst2 := hst.trans (rcHit_none (rHotHit_noForm hmo' hsp3 hwg))
    have hgt : g.s.t + 8 ≤ g'.x.img.us.length := by simpa [Node.units, Node.small, Node.words] using hend
    have hv1 := viewE_grow hS.way.ext hx.view
    obtain ⟨-, -, hc32, hu32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hv1
    obtain ⟨-, hu3⟩ := u64At_pack hpk hc32 hu32
    have hbn : (BitVec.ofNat 64 g.s.t).toNat = g.s.t := ofNat64_toNat h32
    have hb3 : (BitVec.ofNat 64 g.s.t).toNat + 3 < g'.x.img.us.length := by rw [hbn]; exact Nat.lt_of_lt_of_le (by omega) hgt
    have hedx : BitVec.setWidth 64 (g'.x.img.us.getD ((BitVec.ofNat 64 g.s.t).toNat + 3) 0#32) = BitVec.ofNat 64 r.us := by
      have h0 : g'.x.img.us.getD (g.s.t + 3) 0#32 = BitVec.ofNat 32 r.us := hu3
      rw [hbn, h0]; exact zx32_nat hu32
    refine exit_runs (fun m0 hm0 => ?_)
    simp only [Mem, HwC, KCells, StoreCells2] at hm0
    rw [← hr15, hS.w96] at hm0
    xgoto hc hm0
    xrun hc stops ["wm_run__rec_y"]
    refine exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.y g') rfl fun m hm =>
      ⟨⟨hS.regs rfl rfl hS.way.df.symm rfl rfl rfl, h12, hS.w88, hst2⟩, ?_, by show 9500 < 12000 + (0 + 1); decide⟩
    show m ⊨ Mem y R ra t s.regs.rbp.toBitVec g'
    rw [hedx] at hm
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [← hr15, hS.w96, hS.w80]
    xsep hm
  rename_i hz
  obtain ⟨q, rfl⟩ : ∃ q, o = some q := by
    rcases o with _ | q
    · refine absurd (beq_eq_false_iff_ne.mp hz) (not_not_intro (BitVec.eq_of_toNat_eq ?_))
      rw [BitVec.toNat_setWidth, show s1.regs.rax.toBitVec.toNat = 0 from hra]; rfl
    · exact ⟨q, rfl⟩
  obtain ⟨hq32, ⟨ty, bd, hvq⟩, hlb⟩ := hwtq q rfl
  have hst2 := hst.trans (rcHit_form hmo' hsp3 hwg hlb)
  have hrq : s1.regs.rax.toBitVec = BitVec.ofNat 64 q := BitVec.eq_of_toNat_eq (hra.trans (ofNat64_toNat hq32).symm)
  obtain ⟨htq, hq3, -⟩ := nodeTag hok hvq
  obtain ⟨hbd, hlbd⟩ := nodeLam hok hvq
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlbd
  obtain ⟨htb, hb3, hb32⟩ := nodeTag hok hvb
  have hrn : s1.regs.rax.toBitVec.toNat = q := hra
  have hl3 : s1.regs.rax.toBitVec.toNat + 2 < g'.x.img.us.length := by rw [hrn]; omega
  have hcx : BitVec.setWidth 64 (g'.x.img.us.getD (s1.regs.rax.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 bd := by rw [hrn]; exact zext hbd
  have hbdn : (BitVec.ofNat 64 bd).toNat = bd := ofNat64_toNat hb32
  have hl4 : (BitVec.ofNat 64 bd).toNat < g'.x.img.us.length := by rw [hbdn]; omega
  rw [← hsame]
  xstep 1
  refine wpS_rcx (v := BitVec.ofNat 64 bd) hcx ?_
  xrun hc stops ["wm_run__rec_xl", "wm_run__rec_xt"]
  ·
    rename_i h6
    exact exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.xl g' q) rfl fun m hm =>
      ⟨⟨hS.regs rfl rfl hS.way.df.symm rfl rfl rfl, h12, hrq, hwt, hmo, ⟨ty, bd, hvq⟩, hlb, hst2⟩, by rw [hsame] at hm; exact hm, by show 11800 < 12000 + (0 + 1); decide⟩
  ·
    rename_i h6
    xcut (.xt g' q)
    · refine ⟨hS.regs rfl rfl hS.way.df.symm rfl rfl rfl, h12, hrq, hwt, hmo, ⟨ty, bd, hvq⟩, hlb, hst2.trans (rcLams_yes ?_)⟩
      have esb : g'.s.sb = g.s.sb := by rw [es]
      obtain ⟨c, hc1⟩ : ∃ c, g'.s.sb - (g'.s.a + (r.mI + 1)) = c + 1 := ⟨g'.s.sb - (g'.s.a + (r.mI + 1)) - 1, by omega⟩
      rw [hc1, lamsLe_lam hvq]
      refine lamsLe_other hvb fun t2 b2 e => ?_
      subst e
      rw [hbdn, (tag8 (c := 6) (by decide)).mpr htb] at h6
      exact absurd h6 (by decide)
    · rw [hsame] at hm; exact hm

set_option maxHeartbeats 4000000 in
/-- **`wm_run__rec_xt`**: the kept form is the next head, behind the arguments up to the major; the chain goes on from it. -/
theorem r_xt {k : Nat} (hc : XInfixAt code_wm_run k) (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (hG : ChainGet W) {post : MachineState → Prop}
    (hpost : EndsAt t R post) {g : G W} {r : RcA} {q₀ : MachineData} {n₀ : Nat} (h : Facts L hs K C wm n y t b M .recr g q₀) (hm0 : wmMeas g.σ.store g.φ .recr g.s ≤ n₀ + 1)
    (g' : G W) (Q : Handle) : (rcuts L K C wm n y R ra t b g r).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.xt g' Q) := by
  xenter hc
  obtain ⟨hS, h12, hax, hwt, hmo, hv, hlb, hst⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have es := hS.s
  have h13 : g'.w.w88 + s.regs.r13.toBitVec = slotAt s.regs.rbp.toBitVec (g.s.a + (r.mI + 1)) := by rw [BitVec.add_comm, hS.r13, hS.w88, slotAt_add]
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have hc4 : g.s.c ≤ 4096 := h.safe.c
  have ec : g'.s.c = g.s.c := by rw [es]
  have ea : g'.s.a = g.s.a := by rw [es]
  have ee : g'.s.e = g.s.e := by rw [es]
  have esb : g'.s.sb = g.s.sb := by rw [es]
  have hsame : Mem y R ra t s.regs.rbp.toBitVec g' = Mem y R ra t s.regs.rbp.toBitVec g' := rfl
  conv at hsame =>
    lhs
    simp only [Mem, HwC]
  rw [← hsame]
  xrun hc stops ["wm_run__rec_xs"]
  intro m hm
  refine (chain_runs hc hk hf hG hpost h hm0 (g' := { g' with s := { g'.s with t := Q, a := g'.s.a + (r.mI + 1) } }) (c := g'.s.c) ?_ hst ?_).mono fun _ => Or.inl
  · exact
      { way := hS.way.upd _ _ rfl rfl rfl rfl rfl hS.way.note
        awf := hS.awf
        hw := { d := hS.hw.d, want := hS.hw.want, sn := hS.hw.sn, i := hS.hw.i, mode := hS.hw.mode, rk := hS.hw.rk, sb := fun _ => hS.hw.sb (by decide),
                nx := fun _ => hS.hw.nx (by decide), c := fun _ => .inl ((hS.hw.c (by decide)).resolve_right fun x => absurd x.1 (by simp [Lab.looseC])),
                u := fun _ => .inl ((hS.hw.u (by decide)).resolve_right fun x => absurd x.1 (by decide)), l := fun e => absurd e (by decide) }
        lam := hv
        ab := by show g'.s.a + (r.mI + 1) ≤ g'.s.sb; omega
        sb := by show g'.s.sb ≤ 1024; omega
        c := by omega
        rax := hax
        r13 := by show g'.w.w88 + s.regs.r13.toBitVec = _; rw [h13]; show _ = slotAt _ (g'.s.a + (r.mI + 1)); rw [ea]
        r12 := by show s.regs.r12.toBitVec = slotAt _ g'.s.e; rw [ee]; exact h12 }
  · exact hsame ▸ hm

end

end ConLecheX86.F2.Prove.Head
