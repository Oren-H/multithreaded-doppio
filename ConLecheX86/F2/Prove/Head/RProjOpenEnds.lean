import ConLecheX86.F2.Prove.Head.RProjOpenSpine
import ConLecheX86.F2.Prove.Head.Ends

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

omit [XHost] in
/-- The arguments counted behind a list. -/
theorem args_acc {st : Store} : ∀ (h : Handle) (acc : List Handle), Red.appArgsAccS st h acc = (Red.appArgsAccS st h []).map (· ++ acc) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv, Red.appArgsAccS, hv]; rfl
    | some v =>
      by_cases ha : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := ha
        by_cases hf : f < h
        · rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv hf, ih f hf (a :: acc), ih f hf [a], Option.map_map]
          congr 1; funext l; simp
        · rw [Red.appArgsAccS, hv, Red.appArgsAccS, hv]; simp only [if_neg hf]; rfl
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => ha ⟨f, a, e⟩
        rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hv hna, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hv hna]; rfl

omit [XHost] in
/-- **One application up**: a spine with an argument is an application; its last argument is its own, the others are its function's. -/
theorem args_last {st : Store} {cur : Handle} {acc : List Handle} (hl : LiveE st cur) (hwf : ∀ f a, st.viewE? cur = some (.app f a) → f < cur)
    (h : Red.appArgsAccS st cur [] = some acc) (hn : 1 ≤ acc.length) :
    ∃ f a l, st.viewE? cur = some (.app f a) ∧ Red.appArgsAccS st f [] = some l ∧ acc = l ++ [a] := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  by_cases ha : ∃ f a, v = .app f a
  · obtain ⟨f, a, rfl⟩ := ha
    rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv (hwf f a hv), args_acc] at h
    obtain ⟨l, h1, h2⟩ := Option.map_eq_some_iff.mp h
    exact ⟨f, a, l, hv, h1, h2.symm⟩
  · rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hv (fun f a e => ha ⟨f, a, e⟩)] at h
    cases h; simp at hn

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6400000 in
/-- **`wm_run__pa_l`, `wm_run__pa`.** -/
theorem r_pa {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0)
    {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (S : Handle) (i : Nat) (x : Handle)
    {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) {n₀ : Nat} (hm : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1) (g' : G W) (e : Nat)
    (f cur : Handle) (r : Nat) (acc : List Handle) :
    (ocuts L K C wm n y R ra t b S i x g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.pa g' e f cur r acc) := by
  xenter hk
  obtain ⟨ho, hdi, hsi, hax, hr1, hr32, hlc, hargs, hrl, hfe⟩ := hpre
  obtain ⟨h14, h15, hB, hS, hA, hA2, hacc⟩ := ho.regs h
  have hok := ho.fway.rep.1
  obtain ⟨-, -, -, -, hc32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok hlc
  obtain ⟨f', a, l, hv, hl, rfl⟩ := args_last hlc (fun f a hv => (app_words hok hv).2.2.2.1) hargs (by omega)
  obtain ⟨hcl, hw1, hw2, hf', ha, hlf, hla, -⟩ := app_words hok hv
  obtain ⟨-, -, -, hfl, hf32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok hlf
  obtain ⟨-, -, -, -, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok hla
  have hdn : s.regs.rdi.toBitVec.toNat = cur := by rw [hdi, BitVec.toNat_ofNat]; omega
  have hdl : s.regs.rdi.toBitVec.toNat + 3 ≤ g'.x.img.us.length := by rw [hdn]; exact hcl
  simp only [List.length_append, List.length_cons, List.length_nil] at hrl hfe
  obtain rfl := ho.fway.rbp
  simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC] at hmem ⊢
  rw [← h15] at hmem ⊢
  xrun hk stops ["wm_run__disp"]
  case ht.h =>
    rename_i hz
    have hr2 : r ≠ 1 := by rintro rfl; rw [hax] at hz; exact absurd hz (by decide)
    xcut (.pa g' e f f' (r - 1) l)
    case pre =>
      refine ⟨ho.at' rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, ?_, hsi, ?_, by omega, by omega, hlf, hl, by omega, ?_⟩
      · show BitVec.setWidth 64 (g'.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = BitVec.ofNat 64 f'
        rw [hdn, hw1]; exact zx hf32
      · show s.regs.rax.toBitVec - 1#64 = BitVec.ofNat 64 (r - 1)
        rw [hax]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      · rw [show l.length - (r - 1) = l.length + (0 + 1) - r by omega]
        rw [List.getElem?_append_left (by omega)] at hfe; exact hfe
    case mem => simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]; rw [← h15]; exact hm
    case meas => omega
  case h.hf.h.h =>
    rename_i hz
    have hr0 : r = 1 := by
      have := congrArg BitVec.toNat hz
      rw [hax, BitVec.toNat_ofNat] at this; simp only [BitVec.toNat_ofNat] at this; omega
    subst hr0
    have hfa : f = a := by
      rw [show l.length + (0 + 1) - 1 = l.length by omega, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hfe
      exact (Option.some.inj hfe).symm
    subst hfa
    refine exit_in (exit_lab hkp hf h hm .disp rfl (fun m hm' => ⟨_, ho.fway.did (s' := { g'.s with t := f, e := e }) (w' := g'.w) rfl hla rfl rfl ho.fway.df rfl rfl
      ⟨?_, ho.r13, hsi, trivial⟩ (ho.hw.to (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩) ho.note, ?_⟩))
    · show BitVec.setWidth 64 (g'.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 f
      rw [hdn, hw2]; exact zx ha32
    · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]; rw [← h15]; exact hm'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6400000 in
/-- **`wm_run__pn`.** -/
theorem r_pn {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {lr : EnvV → Handle → Handle → Array Handle → RM Handle} (hc : Callees11 K C wm lr n y)
    {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (hpost : EndsAt t R post) (S : Handle) (i : Nat) (x : Handle)
    {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) {n₀ : Nat} (hm : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1) (g' : G W) :
    (ocuts L K C wm n y R ra t b S i x g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.pn g') := by
  xenter hk
  have ho : OCom L K C wm n y t b S i g (openBuild (runP K C n y) g'.s) g' s := hpre
  obtain ⟨h14, h15, hB, hS, hA, hA2, hacc⟩ := ho.regs h
  obtain ⟨bt, T, V, hd, hsat, hgd, henv⟩ := ho.env
  have hlt : LiveE g'.σ.store g'.s.t := by obtain ⟨_, hv⟩ := ho.view; rw [LiveE, hv]; rfl
  obtain ⟨-, h3, -, -, h32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts ho.fway.rep.1 hlt
  have hbn : s.regs.rbx.toBitVec.toNat = g'.s.t := by rw [ho.rbx, BitVec.toNat_ofNat]; omega
  obtain ⟨hal, hlo, harea⟩ := h.stk ho.fway.rsp (u := 0) (by decide)
  have hφt : g'.φ ≤ fuelTop := Nat.le_trans (Nat.le_trans ho.fway.fuel h.fuel) h.run.top
  have hrsp := ho.fway.rsp
  xrun hk
  refine wpS_callA (KView.withEnv W) (y := ⟨y.S, y.B, y.fe, g'.x, g'.σ, g'.φ, y.e, y.lo, y.lim, ⟨⟨g'.s.t, g'.s.e, 0⟩, b, g'.s.A, g'.w.nt, g'.s.sb⟩⟩)
    (F := HwR b g'.w ∗ (WFrame ra t ∗ R)) (by xtgt) (hc.inst s.regs.rsp.toBitVec.toNat) ?_ h14 h15 ho.fway.rbp ⟨?_, rfl, .inr ?_⟩ ho.fway.rep hφt h.run.slack hlo
    ⟨_, _, T, T, V, hd, hsat, .inl ⟨rfl, rfl⟩, henv, hgd⟩ ho.wf ?_ ho.note hacc h.run.acc harea hal (by first | rfl | exact ho.fway.df) ?_ ?_
  · show Mem y R ra t b g' ⊢ _
    simp only [ArAt, Mem, HwC, HwR, hrsp]
    xent
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g'.s.t
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hbn]; omega
  · show s.regs.r12.toBitVec = s.regs.rbp.toBitVec + _
    rw [ho.r12, ho.fway.rbp, slotAt]
  · exact Nat.le_add_right _ _
  · intro s' v A1 nt1 σ1 x1 φ1 hrun hres hrep1 hgeo1 hext1 hφ1 hpk1 hnt1
    replace hrun : wmInstHF2 (lr y.fe) g'.s.A g'.s.t g'.s.e g'.σ = .ok ((v, A1), σ1) := hrun
    obtain ⟨hbt, hv⟩ := (all_specF2 (bt := bt) (relOK_safe y.fe) hc.lrR).2.2.2 _ _ _ _ _ _ hrun _ _ _ ho.fway.rep.1.wf ho.wf hd hsat henv hgd
    have hlv1 : LiveE σ1.store v := live_of_dec (by rw [hv])
    obtain ⟨-, k3, -, -, k32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hrep1.1 hlv1
    have hrax : (afterCall _ s').regs.rax.toBitVec.toNat = v := hres
    have hmo : ∀ q' : MachineData, q'.regs.rbp = s.regs.rbp → q'.regs.rsp = s.regs.rsp → q'.df = false → q'.regs.r14 = s.regs.r14 → q'.regs.r15 = s.regs.r15 →
        q'.regs.rbx.toBitVec = BitVec.ofNat 64 v → q'.regs.r13 = s.regs.r13 → q'.regs.r12 = s.regs.r12 →
        Did L K C wm n y t b .disp g .pk ⟨{ g'.s with A := A1, t := v }, σ1, x1, φ1, { g'.w with nt := nt1 }⟩ q' := by
      intro q' e1 e2 e3 e4 e5 e6 e7 e8
      have hw2 := way_call (q' := q') (run' := (pure (.pk, { g'.s with A := A1, t := v }) : RM Next)) ho.fway (by
        unfold openBuild
        rw [hc.instF, runBind hrun]) hrep1 hgeo1 hext1 hφ1 hpk1 { g'.s with A := A1, t := v } { g'.w with nt := nt1 } ⟨e1, e2, e3, e4, e5⟩
      refine hw2.did (s' := { g'.s with A := A1, t := v }) (w' := { g'.w with nt := nt1 }) rfl hlv1 rfl rfl e3 rfl rfl
        ⟨e6, by rw [e7]; exact ho.r13, by rw [e8]; exact ho.r12, trivial⟩ ?_ hnt1
      have h9 := ho.hw
      exact { d := h9.d, want := h9.want, sn := h9.sn, i := h9.i, mode := h9.mode, rk := h9.rk, sb := fun _ => h9.sb (by simp)
              nx := fun _ => (h9.nx (by simp)).trans (by rw [show A1.nx = g'.s.A.nx from hbt.nx])
              c := fun _ => (h9.c (by simp)).elim .inl (fun e => absurd e.1 (by simp [Lab.looseC])), u := fun _ => (h9.u (by simp)).elim .inl (fun e => absurd e.1 (by simp))
              l := fun e => absurd e (by simp) }
    simp only [ArAt]
    xrun hk stops ["wm_run__pk"]
    refine exit_in (exit_lab hkp hf h hm .pk rfl (fun m hm' => ⟨_, hmo _ rfl rfl rfl rfl rfl ?_ rfl rfl, ?_⟩))
    · show BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec) = BitVec.ofNat 64 v
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, show s'.regs.rax.toBitVec.toNat = v from hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt k32]
    · simp only [Mem, HwC, ← hrsp]
      simp only [HwR] at hm'
      xsep hm'
  · intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (Or.inl (hpost _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' ho.fway.r14 ho.fway.r15 Kept.intro) (any_absorb (any_absorb hm')))))

end

end ConLecheX86.F2.Prove.Head.POpen
