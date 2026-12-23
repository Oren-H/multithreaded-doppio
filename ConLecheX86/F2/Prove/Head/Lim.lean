import ConLecheX86.F2.Prove.Head.Defn

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-! ## The model -/

section Model

variable {P : WmP} {s : MS} {σ : RState} {us : Handle} {cv : CValH} {x : Handle} {hint : ConLeche.ReducibilityHint}

omit [XHost]

theorem limRk_below (h : rankOf hint ≤ P.rank) : rLimRk P s us cv x hint σ = .ok ((.stop, s), σ) := by
  unfold rLimRk; rw [ite_eq_left h]; rfl

theorem limRk_len (h : ¬ rankOf hint ≤ P.rank) {m : Nat} (hl : σ.store.lsLen? us = some m) (hm : m ≠ cv.lps.length) :
    rLimRk P s us cv x hint σ = .ok ((.stop, s), σ) := by
  unfold rLimRk; rw [ite_eq_right h, runBind (lsLen_run hl), ite_eq_left hm]; rfl

theorem limRk_steps (h : ¬ rankOf hint ≤ P.rank) (hl : σ.store.lsLen? us = some cv.lps.length) (hc : s.c = 0) :
    rLimRk P s us cv x hint σ = .ok ((.hand, s), σ) := by
  unfold rLimRk; rw [ite_eq_right h, runBind (lsLen_run hl), ite_eq_right (by simp), ite_eq_left hc]; rfl

theorem limRk_kept (h : ¬ rankOf hint ≤ P.rank) (hl : σ.store.lsLen? us = some cv.lps.length) (hc : s.c ≠ 0) {v : Handle}
    (hk : σ.constVal.get? s.t = some v) : rLimRk P s us cv x hint σ = rDefnV { s with c := s.c - 1 } v σ := by
  unfold rLimRk; rw [ite_eq_right h, runBind (lsLen_run hl), ite_eq_right (by simp), ite_eq_right hc]
  dsimp only
  rw [runBind keptVal_run, hk]

theorem limRk_own (h : ¬ rankOf hint ≤ P.rank) (hl : σ.store.lsLen? us = some cv.lps.length) (hc : s.c ≠ 0) (hk : σ.constVal.get? s.t = none) :
    rLimRk P s us cv x hint σ = rDefnXF2 P { s with c := s.c - 1 } x σ := by
  unfold rLimRk; rw [ite_eq_right h, runBind (lsLen_run hl), ite_eq_right (by simp), ite_eq_right hc]
  dsimp only
  rw [runBind keptVal_run, hk]

end Model

omit [XHost] in
theorem rank_lt (hint : ConLeche.ReducibilityHint) : rankOf hint < 2 ^ 64 := by
  cases hint <;> simp only [rankOf] <;> omega

omit [XHost] in
/-- One step is taken. -/
theorem step_taken {P : WmP} {b : BitVec 64} {s : MS} {w : HW} (h : HwOK P b .clink s w) (hu : w.c.ult 1#64 = false) :
    s.c ≠ 0 ∧ HwOK P b .clink { s with c := s.c - 1 } { w with c := w.c - 1#64 } := by
  have h1 : w.c = BitVec.ofNat 64 s.c := (h.c (by simp)).elim id fun h => absurd h.1 (by simp [Lab.looseC])
  have h2 : w.c.toNat = s.c % 2 ^ 64 := by rw [h1, BitVec.toNat_ofNat]
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hu
  have h0 : s.c ≠ 0 := by intro e; rw [e] at h2; omega
  refine ⟨h0, h.d, h.want, h.sn, h.i, h.mode, h.rk, h.sb, h.nx, fun _ => .inl ?_, h.u, h.l⟩
  show w.c - 1#64 = BitVec.ofNat 64 (s.c - 1)
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- No step is left: the word has been taken below 0. -/
theorem step_none {P : WmP} {b : BitVec 64} {s : MS} {w : HW} (h : HwOK P b .clink s w) (hu : w.c.ult 1#64 = true) (hs : s.c ≤ 4096) :
    s.c = 0 ∧ HwOK P b .hand s { w with c := w.c - 1#64 } := by
  have h1 : w.c = BitVec.ofNat 64 s.c := (h.c (by simp)).elim id fun h => absurd h.1 (by simp [Lab.looseC])
  have h2 : w.c.toNat = s.c % 2 ^ 64 := by rw [h1, BitVec.toNat_ofNat]
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hu
  have h0 : s.c = 0 := by omega
  refine ⟨h0, h.d, h.want, h.sn, h.i, h.mode, h.rk, fun _ => h.sb (by simp), fun _ => h.nx (by simp), fun _ => .inr ⟨trivial, h0, ?_⟩,
    fun _ => (h.u (by simp)).elim .inl fun h => absurd h.1 (by simp), fun h => absurd h (by simp)⟩
  show w.c - 1#64 = -1#64
  rw [h1, h0]; rfl

/-! ## The definition's rank -/

set_option maxHeartbeats 4000000 in
theorem r_dk {k : Nat} (hk : XInfixAt codeD k) (hK : StepKeeps L (runP K C n y)) (hF : StepFalls L (runP K C n y)) {post : MachineState → Prop} {n₀ : Nat}
    (hW : ValT9 W) {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (us : Handle)
    (cv : CValH) (x : Handle) (hint : ConLeche.ReducibilityHint) :
    (dcuts L K C wm n y R ra t b l g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.k g' us cv x hint) := by
  xenter hk
  obtain ⟨hmid, hlx, ⟨o, h9, h8, hcr⟩, hu, ⟨nm, hcst⟩, hcx, hrk, hrk64⟩ := hpre
  have hbp := hmid.rbp
  subst hbp
  have h15 : s.regs.r15.toBitVec = y.B := by rw [hmid.r15]; exact h.run.h15
  have hWA : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  obtain ⟨ob, hob9, hob, hB, hrdE, hbx3, hbx7, hidxc1b, hidxp, hXlt, hrdl, hlsb, ho6, hgeo⟩ := defn_reads (KAcc.of_geom h.acc hmid.geom) h15 hmid.rep hcst hcr h9 hmid.rbx
  have hbxN : s.regs.rbx.toBitVec.toNat = g'.s.t := by
    rw [hmid.rbx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (live_facts2 hmid.rep.1 hcst).2.2.2.2 (by decide))
  refine wpS_r9_r8 hob9 h8 ?_
  simp only [Mem, HwC, KCells, StoreCells2] at hmem ⊢
  rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl] at hmem ⊢
  simp only [ConLecheX86.Prove.Env.EnvCells] at hmem ⊢
  rw [← h15] at hmem ⊢
  have hrk' : ∀ {r : Bool}, g'.w.rk.ult s.regs.rcx.toBitVec = r → r = decide (¬ rankOf hint ≤ (runP K C n y).rank) := by
    intro r hr
    have h1 := rank_lt hint
    rw [← hr, hrk, hcx, BitVec.ult]
    simp only [BitVec.toNat_ofNat, runP, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hrk64, Nat.not_le]
  xrun hk
  ·
    rename_i hr
    have hr' : rankOf hint ≤ (runP K C n y).rank := by simpa using hrk' hr
    refine exit_in (exit_lab hK hF h hm .stop rfl ?_)
    intro m' hm'
    refine ⟨g', hmid.did (l' := .stop) (s' := g'.s) (w' := g'.w) (limRk_below hr') (Option.isSome_iff_exists.mpr ⟨_, hcst⟩) rfl rfl hmid.df rfl rfl
      ⟨hmid.rbx, hmid.r13, hmid.r12, trivial⟩ (hmid.hw' (by simp)), ?_⟩
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15]
    exact hm'
  ·
    rename_i hr hcmp
    have hr' : ¬ rankOf hint ≤ (runP K C n y).rank := by simpa using hrk' hr
    obtain ⟨mm, hne⟩ := defn_len_ne hmid.rep hcst hcr hob hmid.rbx hcmp
    refine exit_in (exit_lab hK hF h hm .stop rfl ?_)
    intro m' hm'
    refine ⟨g', hmid.did (l' := .stop) (s' := g'.s) (w' := g'.w) (limRk_len hr' hne.1 hne.2) (Option.isSome_iff_exists.mpr ⟨_, hcst⟩) rfl rfl hmid.df rfl rfl
      ⟨hmid.rbx, hmid.r13, hmid.r12, trivial⟩ (hmid.hw' (by simp)), ?_⟩
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15]
    exact hm'
  ·
    rename_i hr hcmp hub
    have hr' : ¬ rankOf hint ≤ (runP K C n y).rank := by simpa using hrk' hr
    have hl := defn_len_eq hmid.rep hcst hcr hob hmid.rbx hcmp
    obtain ⟨hu0, hw'⟩ := step_none hmid.hw hub hu
    refine exit_in (exit_lab hK hF h hm .hand rfl ?_)
    intro m' hm'
    refine ⟨{ g' with s := g'.s, w := { g'.w with c := g'.w.c - 1#64 } }, hmid.did (l' := .hand) (s' := g'.s) (limRk_steps hr' hl hu0)
      (Option.isSome_iff_exists.mpr ⟨_, hcst⟩) rfl rfl hmid.df rfl rfl ⟨hmid.rbx, hmid.r13, hmid.r12, trivial⟩ hw', ?_⟩
    refine Satisfies.mono ?_ hm'
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15]
    xent
  ·
    rename_i hr hcmp hub af hnz
    have hr' : ¬ rankOf hint ≤ (runP K C n y).rank := by simpa using hrk' hr
    have hl := defn_len_eq hmid.rep hcst hcr hob hmid.rbx hcmp
    obtain ⟨hu0, hw'⟩ := step_taken hmid.hw hub
    obtain ⟨hv, hlv⟩ := (hW hmid.rep.2.2.2.2 _ _ _ hcst).2 (by rw [← hbxN]; exact ConLecheX86.F2.Prove.Env.u32_ne_zero hnz)
    refine exit_cut (DCut.v { g' with s := { g'.s with c := g'.s.c - 1 }, w := { g'.w with c := g'.w.c - 1#64 } } (g'.x.img.us.getD (g'.s.t + 7) 0#32).toNat) rfl ?_
    intro m' hm'
    refine ⟨⟨hmid.count (limRk_kept hr' hl hu0 hv) rfl rfl rfl hw' ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, hmid.df, rfl, rfl, rfl, rfl, rfl⟩, ?_, hlv⟩, ?_,
      by show 0 < 3; decide⟩
    · show BitVec.setWidth 64 (g'.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 7) 0#32) = _
      rw [hbxN]; exact zext_ofNat _
    · refine Satisfies.mono ?_ hm'
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15]
      xent
  ·
    rename_i hr hcmp hub af hz
    have hr' : ¬ rankOf hint ≤ (runP K C n y).rank := by simpa using hrk' hr
    have hl := defn_len_eq hmid.rep hcst hcr hob hmid.rbx hcmp
    obtain ⟨hu0, hw'⟩ := step_taken hmid.hw hub
    have hv := (hW hmid.rep.2.2.2.2 _ _ _ hcst).1 (by rw [← hbxN, hz]; rfl)
    refine exit_cut (DCut.x { g' with s := { g'.s with c := g'.s.c - 1 }, w := { g'.w with c := g'.w.c - 1#64 } } cv x hint) rfl ?_
    intro m' hm'
    refine ⟨⟨hmid.count (limRk_own hr' hl hu0 hv) rfl rfl rfl hw' ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, hmid.df, rfl, rfl, rfl, rfl, rfl⟩, hlx, ⟨o, ?_, rfl, hcr⟩⟩, ?_,
      by show 2 < 3; decide⟩
    · exact hob9.symm.trans h9
    · refine Satisfies.mono ?_ hm'
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15]
      xent

end

end ConLecheX86.F2.Prove.Head
