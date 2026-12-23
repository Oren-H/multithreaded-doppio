import ConLecheX86.F2.Prove.Head.RFrStop

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- What the loop does at `frHand`. -/
noncomputable def frHandStep (L : Lim2) (P : WmP) (s : MS) : RM Next := do
  let (S, i, x) ← frameK s
  let r ← wmProjHF2 L P x S i
  rFrResF2 L P s r

/-- **What the end of a frame that handed over keeps**: `Safe` (`safe_frResF2`); and over an area that cannot be told apart the frame holds the same projection and
ends alike, over such an area again (`twin_frResF2`). `st`: the store at the hand-over. -/
structure FrKeeps (L : Lim2) (P : WmP) : Prop where
  safe : ∀ {st : Store} {s s' : MS} {l' : Lab} {σ σ' : RState} {r : Option Handle}, Safe P st .frHand s → st.Ext σ'.store → rFrResF2 L P s r σ = .ok ((l', s'), σ') →
    σ'.store.WF → LiveE σ'.store s'.t → Safe P σ'.store l' s'
  twin : ∀ {st : Store} {s s' : MS} {A₂ : Area} {l' : Lab} {σ σ' : RState} {r : Option Handle}, Safe P st .frHand s → st.WF → Twin st .frHand s A₂ →
    rFrResF2 L P s r σ = .ok ((l', s'), σ') → st.Ext σ'.store → σ'.store.WF → LiveE σ'.store s'.t →
    ∃ A₂', (∀ τ, frameK { s with A := A₂ } τ = frameK s τ) ∧ rFrResF2 L P { s with A := A₂ } r σ = .ok ((l', { s' with A := A₂' }), σ') ∧ Twin σ'.store l' s' A₂'

/-- The measure falls there (`falls_frResF2`). -/
def FrFalls (L : Lim2) (P : WmP) : Prop :=
  ∀ {st : Store} {s s' : MS} {l' : Lab} {σ σ' : RState} {φ φ' : Nat} {r : Option Handle}, Safe P st .frHand s → rFrResF2 L P s r σ = .ok ((l', s'), σ') →
    Safe P σ'.store l' s' → φ' ≤ φ → wmMeas σ'.store φ' l' s' + 1 < wmMeas st φ .frHand s

/-- The units stay. -/
theorem frRes_units {L : Lim2} {P : WmP} {s s' : MS} {l' : Lab} {σ σ' : RState} {r : Option Handle} (h : rFrResF2 L P s r σ = .ok ((l', s'), σ')) : s'.n = s.n := by
  cases r with
  | none =>
    rw [frRes_none] at h
    obtain ⟨⟨⟩, σ1, -, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    have e := (ConLecheX86.Link.RM.pure_ok.mp h2).1
    rw [show s' = _ from congrArg Prod.snd e]; rfl
  | some v =>
    rw [frRes_some] at h
    unfold rEnter at h
    obtain ⟨u, σ1, -, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    split at h2 <;> (have e := (ConLecheX86.Link.RM.pure_ok.mp h2).1; rw [show s' = _ from congrArg Prod.snd e]; rfl)

/-- `wm_proj` does not look at the caller's wish. -/
theorem wmProj_want (L : Lim2) (P : WmP) (w : Bool) (sn : Handle) (j : Nat) (pe S : Handle) (i : Nat) :
    wmProjHF2 L { P with want := w, sn := sn, i := j } pe S i = wmProjHF2 L P pe S i := by
  rw [wmProjH_eqF2, wmProjH_eqF2]; rfl

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- **What a step owes, at `frHand`.** -/
theorem Facts.goesHand (hkp : FrKeeps L (runP K C n y)) (hf : FrFalls L (runP K C n y)) {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .frHand g q₀)
    {S x : Handle} {i : Nat} (hv : g.σ.store.viewE? (g.s.A.fK g.s.mode) = some (.proj S i x)) :
    Goes L K C n y M g (wmMeas g.σ.store g.φ .frHand g.s) (frHandStep L (runP K C n y) g.s g.σ) := by
  intro l' s' σ' φ' h1 h2 h3 h4 h5
  unfold frHandStep at h1
  rw [runBind (frameK_proj hv)] at h1
  obtain ⟨r, σ1, hp, hr⟩ := ConLecheX86.Link.RM.bind_ok.mp h1
  have hs' := hkp.safe h.safe h2 hr h3 h4
  obtain ⟨A₂, ht, heq⟩ := h.eq
  obtain ⟨A₂', k1, k2, k3⟩ := hkp.twin h.safe h.rep.1.wf ht hr h2 h3 h4
  have h6 := hf h.safe hr hs' h5
  have h7 := frRes_units hr
  have h8 := h.units
  exact ⟨⟨A₂', k3, heq.trans (wmLoop_frHandF2 L ((k1 _).trans (frameK_proj hv)) hp k2)⟩, hs', by omega, h.le_m (by simp), by omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6400000 in
/-- **`wm_run__fr_h`**: the counter's word is the counter. -/
theorem fr_h_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop}
    (hpj : (wmProjC L W K C 0 n y.a.m).Meets 0 (Kraken.Labels.label! "wm_proj")) {np : Nat}
    (hput : (pputC L W np).Meets 0 (Kraken.Labels.label! "kr_wcore_put")) (hnp : np + 48 ≤ cStackSlack) (hpost : EndsAt t R post)
    {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .frHand g q₀) {n₀ : Nat} {stp : Except Stop (Next × RState)}
    (hgo : Goes L K C n y M g n₀ stp) (w' : HW) (q : MachineData) (hw : WayG y t b stp g (frHandStep L (runP K C n y) g.s) { g with w := w' } q)
    {S x : Handle} {i af sbf : Nat} (hfr : FrAt g.σ.store g.s.A g.s.mode S i x af sbf)
    (h12 : q.regs.r12.toBitVec = slotAt b g.s.e) (hhw : HwOK (runP K C n y) b .frStop g.s w') :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__fr_h") q
      (SepProp.Satisfies (Mem y R ra t b { g with w := w' })) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hAc, hA2⟩ := hw.regs h
  have hacc := h.acc
  have hφt : g.φ ≤ fuelTop := Nat.le_trans h.fuel h.run.top
  obtain ⟨hal, hlo, harea⟩ := h.stk hw.rsp (u := 0) (by decide)
  obtain ⟨h8, hu2, hu3, hu6, hS32, hx32, hK32⟩ := proj_words h.rep.1 hfr.v
  obtain ⟨hs2, hxh, hxl⟩ := ConLecheX86.Prove.F7.WhnfCore.proj_kids h.rep.1.wf hfr.v
  obtain ⟨h64, hi64⟩ := proj_field h.rep.1 hfr.v
  have hw := hw.next (q' := q) (s' := g.s) (w' := w') (run' := (do
      let r ← wmProjHF2 L (projP K C n y.fe y.e ⟨x, S, i, y.a.d, y.a.rank⟩) x S i
      rFrResF2 L (runP K C n y) g.s r)) (by
        unfold frHandStep; rw [runBind (frameK_proj hfr.v)]
        exact congrArg (fun z => (z >>= fun r => rFrResF2 L (runP K C n y) g.s r) g.σ) (wmProj_want L (projP K C n y.fe y.e ⟨x, S, i, y.a.d, y.a.rank⟩) y.a.want y.a.sn y.a.i x S i))
      ⟨rfl, rfl, hw.df, rfl, rfl⟩
  have hmo : w'.mode = BitVec.ofNat 64 g.s.mode := hhw.mode
  have hlo8 := hfr.made.lo; have hhi := hfr.made.hi; have hal' := hfr.made.al; have hwh := hfr.wf.hi
  simp only [Area.recLo, Area.recHi] at hlo8 hwh
  have hdl : (g.s.A.rc.drop ((g.s.mode - Area.recLo) / 4)).length = 4140 - (g.s.mode - 8320) / 4 := by rw [List.length_drop, hfr.wf.rc]; rfl
  have hKw : (BitVec.setWidth 64 ((g.s.A.rc.drop ((g.s.mode - Area.recLo) / 4)).getD 1 0#32)).toNat = g.s.A.fK g.s.mode := by
    rw [BitVec.toNat_setWidth, rec_word_fr]; exact Nat.mod_eq_of_lt (Nat.lt_trans hK32 (by decide))
  obtain rfl := hw.rbp
  have hWR : WrOK (q.regs.rbp.toBitVec + w'.mode) (4 * (g.s.A.rc.drop ((g.s.mode - Area.recLo) / 4)).length) := by
    rw [hmo]; exact hAc.sub g.s.mode _ (by rw [hdl]; omega)
  have hd1 : 1 < (g.s.A.rc.drop ((g.s.mode - Area.recLo) / 4)).length := by rw [hdl]; omega
  simp only [Mem, HwC, AreaC, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq] at hm0
  rw [rc_split _ hfr.wf hfr.made, ← hmo, ← h15] at hm0
  generalize hD : g.s.A.rc.drop ((g.s.mode - Area.recLo) / 4) = D at hm0 hWR hd1 hKw
  have hK7 : (BitVec.setWidth 64 (D.getD 1 0#32)).toNat + 7 < g.x.img.us.length := by rw [hKw]; have h9 : g.s.A.fK g.s.mode + 8 ≤ g.x.img.us.length := h8; omega
  have hK3 : (BitVec.setWidth 64 (D.getD 1 0#32)).toNat + 3 < g.x.img.us.length := by omega
  have hK2 : (BitVec.setWidth 64 (D.getD 1 0#32)).toNat + 2 < g.x.img.us.length := by omega
  xgoto hk hm0
  xrun hk stops ["wm_run__fr_res"]
  xcallK2 hpj with { y with x := g.x, σ := g.σ, φ := g.φ, a := (⟨x, S, i, y.a.d, y.a.rank⟩ : PjA) } (frame := F)
  case F => exact (HwC q.regs.rbp.toBitVec w' ∗ AreaC q.regs.rbp.toBitVec g.s.A) ∗ (WFrame ra t ∗ R)
  case hmem => simp only [KAt, HwC, AreaC, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq]; rw [hw.rsp, rc_split _ hfr.wf hfr.made, ← hmo, hD, ← h15]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, ?_, ?_, ?_, ConLecheX86.Prove.F7.WhnfCore.ProjAux.proj_name h.rep.1.wf hfr.v, hxl⟩
    · show (BitVec.setWidth 64 (g.x.img.us.getD ((BitVec.setWidth 64 (D.getD 1 0#32)).toNat + 3) 0#32)).toNat = x
      rw [hKw, hu3, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx32]; exact Nat.mod_eq_of_lt (Nat.lt_trans hx32 (by decide))
    · show (BitVec.setWidth 64 (g.x.img.us.getD ((BitVec.setWidth 64 (D.getD 1 0#32)).toNat + 2) 0#32)).toNat = S
      rw [hKw, hu2, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS32]; exact Nat.mod_eq_of_lt (Nat.lt_trans hS32 (by decide))
    · show (u64At g.x.img.us ((BitVec.setWidth 64 (D.getD 1 0#32)).toNat + 6)).toNat = i
      rw [hKw, h64, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi64
    · show w'.d.toNat = y.a.d
      have hd : w'.d = BitVec.ofNat 64 y.a.d := hhw.d
      rw [hd, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h.run.d
  case hrep => exact h.rep
  case hn => exact h.le_m (by simp)
  case htop => exact hφt
  case hlo => exact h.run.slack
  case hneed => exact hlo
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => exact hw.df
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg hw.r14 hw.r15 Kept.intro) (any_absorb (any_absorb hm'))))
  case hret =>
    intro s' r σ' x' φ' h1 h2 h3 h4 h5 h6 h7
    have hrsp : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := hw.rsp
    xrun hk stops ["wm_run__fr_res"]
    refine ExitS_mono (fun m hm' => ?_) (fr_res_runs hk hput hnp hpost h hgo ⟨g.s, σ', x', φ', w'⟩ _ r
      (hw.after h1 h3 h4 h5 h6 h7 g.s w' ⟨rfl, rfl, rfl, rfl, rfl⟩) (hfr.ext h5) h2 h12 hhw)
    refine Satisfies.mono ?_ hm'
    simp only [Mem, HwC, KAt]
    rw [hrsp]
    xent

set_option maxHeartbeats 3200000 in
/-- **The label `frHand`.** -/
theorem lab_frHand {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : FrKeeps L (runP K C n y))
    (hf : FrFalls L (runP K C n y)) (hpj : (wmProjC L W K C 0 n y.a.m).Meets 0 (Kraken.Labels.label! "wm_proj")) {np : Nat}
    (hput : (pputC L W np).Meets 0 (Kraken.Labels.label! "kr_wcore_put")) (hnp : np + 48 ≤ cStackSlack) (hpost : EndsAt t R post) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .frHand g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .frHand g s := hpre
  obtain ⟨h14, h15, hB, hS, hAc, hA2⟩ := h.rgs
  obtain ⟨hbx, h12⟩ := id h.head
  obtain ⟨-, hmd⟩ := id h.safe.at'
  obtain ⟨S, i, x, af, sbf, hfr⟩ := frAt_of h.safe.fr hmd h.safe.wf
  have hgo := @Facts.goesHand _ L W hs K C wm n y t b M hkp hf g s h S x i hfr.v
  have hway : ∀ (w' : HW) (q' : MachineData), q'.regs = s.regs → q'.df = s.df →
      WayG y t b (frHandStep L (runP K C n y) g.s g.σ) g (frHandStep L (runP K C n y) g.s) { g with w := w' } q' := fun w' q' hr hd =>
    ⟨rfl, by rw [hr]; exact h.rbp, by rw [hr]; exact h.rsp, by rw [hd]; exact h.df, by rw [hr]; exact h.r14, by rw [hr]; exact h.r15, h.rep, KGeom.refl _,
      Store.Ext.refl _, Nat.le_refl _, KPadsKept.refl _ _⟩
  have hhw : ∀ (c' : BitVec 64), c' = BitVec.ofNat 64 g.s.c → HwOK (runP K C n y) b .frStop g.s { g.w with c := c' } := fun c' hc' =>
    { d := h.hw.d, want := h.hw.want, sn := h.hw.sn, i := h.hw.i, mode := h.hw.mode, rk := h.hw.rk, sb := fun _ => h.hw.sb (by simp), nx := fun _ => h.hw.nx (by simp)
      c := fun _ => .inl hc', u := fun _ => (h.hw.u (by simp)).elim .inl (fun e => absurd e.1 (by simp)), l := fun e => absurd e (by simp) }
  have hc4 := h.safe.c
  have hcw := h.hw.c (by simp)
  obtain rfl := h.rbp
  simp only [Mem, HwC] at hmem ⊢
  xrun hk stops ["wm_run__fr_h"]
  case ht =>
    rename_i hz
    have hc' : g.w.c = BitVec.ofNat 64 g.s.c := hcw.elim id (fun e => by rw [e.2.2] at hz; exact absurd hz (by decide))
    refine ExitS_mono (fun m hm' => ?_) (fr_h_runs hk hpj hput hnp hpost h hgo { g.w with c := g.w.c } _ (hway _ _ rfl rfl) hfr h12 (hhw _ hc'))
    simp only [Mem, HwC]; exact hm'
  case h.hf.h =>
    rename_i hz
    have hc' : 0#64 = BitVec.ofNat 64 g.s.c := by
      rcases hcw with e | e
      · rw [e] at hz; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq, decide_eq_false_iff_not] at hz; omega
      · rw [e.2.1]
    refine ExitS_mono (fun m hm' => ?_) (fr_h_runs hk hpj hput hnp hpost h hgo { g.w with c := 0#64 } _ (hway _ _ rfl rfl) hfr h12 (hhw _ hc'))
    simp only [Mem, HwC]; xsep hm'

end

end ConLecheX86.F2.Prove.Head
