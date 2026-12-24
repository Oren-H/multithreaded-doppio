import ConLecheX86.F2.Prove.Head.RPkHead
import ConLecheX86.F2.Prove.F7.KeyNoVar
import ConLecheX86.Prove.F7.WhnfCoreBase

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

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- `kr_wcore_get` in the knot form (`WhnfCoreBase`'s `wgetC`, word for word: that module stands over the text of the version). -/
def pgetC (W : KView) (ng : Nat) : Contract (KArgs (KView.withEnv W) Handle) :=
  rmC (KView.withEnv W) { regs := ConLecheX86.F2.Prove.F7.keyRegsN, res := ConLecheX86.Prove.F7.resOH, need := ng }
    (fun h fe e => probeU fe e .whnfCore h) fuelTop

omit [XHost] in
/-- The step at `pk` with a kept answer. -/
theorem step_pk_some {P : WmP} {s : MS} {σ σ' : RState} {S x v : Handle} {i : Nat} (hv : σ.store.viewE? s.t = some (.proj S i x))
    (hp : probeU P.fe P.eager .whnfCore s.t σ = .ok (some v, σ')) : wmStepF2 L P .pk s σ = rPkAns s v σ' := by
  rw [wmStepF2]
  show rPk P s σ = _
  unfold rPk
  rw [runBind (ConLecheX86.Link.Red.view_ok.2 ⟨hv, rfl⟩)]
  dsimp only
  rw [runBind (show whnfCoreLookupH P.fe P.eager false s.t σ = .ok (some v, σ') from hp)]

omit [XHost] in
/-- The step at `pk` without a kept answer, before the look at the structure's head. -/
theorem step_pk_miss {P : WmP} {s : MS} {σ σ' : RState} {S x : Handle} {i : Nat} (hv : σ.store.viewE? s.t = some (.proj S i x))
    (hp : probeU P.fe P.eager .whnfCore s.t σ = .ok (none, σ')) : wmStepF2 L P .pk s σ = (pkHead x >>= pkRest P s i x) σ' := by
  rw [wmStepF2]
  show rPk P s σ = _
  unfold rPk
  rw [runBind (ConLecheX86.Link.Red.view_ok.2 ⟨hv, rfl⟩)]
  dsimp only
  rw [runBind (show whnfCoreLookupH P.fe P.eager false s.t σ = .ok (none, σ') from hp)]
  rfl

/-- **The way behind a first callee**: what the step is from the state it left. -/
theorem Facts.wayAfter {l : Lab} {g : G W} {q q' : MachineData} (h : Facts L hs K C wm n y t b M l g q) (hl : l ≠ .round ∧ l ≠ .old) {run : RM Next}
    {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat} (hstep : wmStepF2 L (runP K C n y) l g.s g.σ = run σ') (hrep : KRep (KView.withEnv W) y.fe x' σ')
    (hgeo : KGeom (KView.withEnv W) g.x x') (hext : g.σ.store.Ext σ'.store) (hφ : φ' ≤ g.φ) (hpads : KPadsKept g.σ.store σ'.store g.x.img x'.img)
    (s' : MS) (w' : HW) (hr : q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.df = false ∧ q'.regs.r14 = q.regs.r14 ∧ q'.regs.r15 = q.regs.r15) :
    FWay L K C n y t b l g run ⟨s', σ', x', φ', w'⟩ q' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  exact
    { step := hstep
      nr := hl
      rbp := by rw [h1]; exact h.rbp
      rsp := by rw [h2]; exact h.rsp
      df := h3
      r14 := by rw [h4]; exact h.r14
      r15 := by rw [h5]; exact h.r15
      rep := hrep
      geom := hgeo
      ext := hext
      fuel := hφ
      pads := hpads }

set_option maxHeartbeats 6400000 in
/-- **R10, the label `pk`.** -/
theorem lab_pk {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) {ns ng : Nat} (H : PkCallees W K C n ns)
    (hget : (pgetC W ng).Meets 0 (Kraken.Labels.label! "kr_wcore_get")) (hng : ng + 48 ≤ cStackSlack) (hpost : EndsAt t R post)
    (g : G W) : (cuts L hs K C wm n y R ra t b M).Region post (.lab .pk g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .pk g s := hpre
  obtain ⟨h14, h15, hB, hS, hAc, hA2⟩ := h.rgs
  obtain ⟨hbx, h13, h12, -⟩ := id h.head
  obtain ⟨-, hlbr, hmd, S, i, x, hv⟩ := id h.safe.at'
  have hw := h.fway ⟨by simp, by simp⟩
  have hacc := h.acc
  have hφt : g.φ ≤ fuelTop := Nat.le_trans h.fuel h.run.top
  obtain ⟨hal, hlo, harea⟩ := h.stk h.rsp hng
  obtain ⟨-, -, -, -, -, hx32, ht32⟩ := proj_words h.rep.1 hv
  have hlv : LiveE g.σ.store g.s.t := by rw [LiveE, hv]; rfl
  obtain rfl := h.rbp
  simp only [Mem, HwC] at hmem ⊢
  xrun hk stops ["wm_run__pk_ans", "wm_run__pk_h", "wm_run__pk_l"]
  xcallK2 hget with { y with x := g.x, σ := g.σ, φ := g.φ, a := (g.s.t : Handle) } (frame := F)
  case F => exact (HwC s.regs.rbp.toBitVec { g.w with nt := 0#64 } ∗ AreaC s.regs.rbp.toBitVec g.s.A) ∗ (WFrame ra t ∗ R)
  case hmem => simp only [KAt, HwC]; rw [h.rsp]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨⟨?_, hlv⟩, isFv_of_view hv (fun _ _ => nofun)⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g.s.t
    rw [hbx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide : (2:Nat) ^ 32 < 2 ^ 64)), Nat.mod_eq_of_lt ht32]
    exact Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))
  case hrep => exact h.rep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact h.run.slack
  case hneed => exact hlo
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => exact h.df
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg h.r14 h.r15 Kept.intro) (any_absorb (any_absorb hm'))))
  case hret =>
    intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
    have hv' : σ'.store.viewE? g.s.t = some (.proj S i x) := h5.viewE? hv
    obtain ⟨h8', -, hu3, -, -, -, -⟩ := proj_words h3.1 hv'
    obtain ⟨-, -, hxl⟩ := ConLecheX86.Prove.F7.WhnfCore.proj_kids h3.1.wf hv'
    have hacc' : KAcc (KView.withEnv W) y.S y.B x' := hacc.of_geom h4
    have hB' : RdOK s.regs.r15.toBitVec (4 * x'.img.us.length) := h15 ▸ hacc'.1.2.1
    have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))
    have hb3 : s.regs.rbx.toBitVec.toNat + 3 < x'.img.us.length := by rw [hbn]; have h9 : (g.s.t : Nat) + 8 ≤ x'.img.us.length := h8'; omega
    have hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := h.rsp
    have hdx : (BitVec.setWidth 64 (x'.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = x := by
      rw [hbn, hu3, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx32]; exact Nat.mod_eq_of_lt (Nat.lt_trans hx32 (by decide))
    obtain ⟨-, hx3, -, -, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h3.1 hxl
    have hdb : (BitVec.setWidth 64 (x'.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat < x'.img.us.length := by
      rw [hdx]; have h9 : (x : Nat) + 3 ≤ x'.img.us.length := hx3; omega
    have hback : ∀ m, SepProp.Satisfies ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x'.img.us ∗ ConLecheX86.F2.Prove.F7.Infer.Body.App.KRest (KView.withEnv W) y.S s.regs.r15.toBitVec x') ∗
        KnotWords y.S y.lim φ' y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗
        (HwC s.regs.rbp.toBitVec { g.w with nt := 0#64 } ∗ AreaC s.regs.rbp.toBitVec g.s.A) ∗ (WFrame ra t ∗ R)) m →
        SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec ⟨g.s, σ', x', φ', { g.w with nt := 0#64 }⟩) m := by
      intro m hm'
      simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq]; rw [← h15, ← hrsp]; exact hm'
    have hhw : HwOK (runP K C n y) s.regs.rbp.toBitVec .pk g.s { g.w with nt := 0#64 } :=
      ⟨h.hw.d, h.hw.want, h.hw.sn, h.hw.i, h.hw.mode, h.hw.rk, h.hw.sb, h.hw.nx, h.hw.c, h.hw.u, h.hw.l⟩
    have hle : wmMeas g.σ.store g.φ .pk g.s ≤ wmMeas g.σ.store g.φ .pk g.s + 1 := Nat.le_succ _
    have hpk : PkOK n y K C s.regs.rbp.toBitVec ⟨g.s, σ', x', φ', { g.w with nt := 0#64 }⟩ S i x := ⟨hv', hxl, h.safe.wf, h.safe.c, hhw, rfl, hmd⟩
    simp only [KAt, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq]
    rw [← h15]
    xrun hk stops ["wm_run__pk_ans", "wm_run__pk_h", "wm_run__pk_l"]
    case ht =>
      rename_i hz
      cases v with
      | none =>
        exfalso
        have hax : s'.regs.rax.toBitVec.toNat = 0 := h2
        have : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hax]; rfl)
        rw [this] at hz; exact absurd hz (by decide)
      | some v =>
      obtain ⟨hax, hvl⟩ := h2
      have hax' : s'.regs.rax.toBitVec.toNat = v := hax
      have hv32 : v < 2 ^ 32 := (ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h3.1 hvl).2.2.2.2
      exact ExitS_mono hback (pk_ans_runs hk hkp hf h hle ⟨g.s, σ', x', φ', { g.w with nt := 0#64 }⟩ v _
        (h.wayAfter ⟨by simp, by simp⟩ (step_pk_some hv h1) h3 h4 h5 h6 h7 g.s { g.w with nt := 0#64 } ⟨rfl, rfl, rfl, rfl, rfl⟩) hvl (hlv.ext h5) ⟨hbx, h13, h12⟩
        (by show (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = v; rw [BitVec.toNat_setWidth, hax']; exact Nat.mod_eq_of_lt hv32) h.safe.c hhw rfl)
    case ht =>
      rename_i hz0 hz
      have hv0 : v = none := by
        cases v with
        | none => rfl
        | some v =>
          exfalso
          obtain ⟨hax, hvl⟩ := h2
          have hax' : s'.regs.rax.toBitVec.toNat = v := hax
          obtain ⟨hn0, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h3.1 hvl
          have h9 := congrArg BitVec.toNat hz0
          rw [BitVec.toNat_setWidth, hax', Nat.mod_eq_of_lt hv32] at h9; exact hn0 h9
      subst hv0
      obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp hxl
      have ht := tag8_of h3.1 hvx
      rw [← hdx] at ht
      rw [ht] at hz
      exact ExitS_mono hback (pk_h_runs hk hkp hf H hpost h hle ⟨g.s, σ', x', φ', { g.w with nt := 0#64 }⟩ _ hpk
        (appFnS_self hvx (fun f' a' e' => by rw [e'] at hz; revert hz; simp [tagOf])) hxl
        (h.wayAfter ⟨by simp, by simp⟩ (step_pk_miss hv h1) h3 h4 h5 h6 h7 g.s { g.w with nt := 0#64 } ⟨rfl, rfl, rfl, rfl, rfl⟩) ⟨hbx, h13, h12⟩ hdx)
    rename_i hz0 hz
    have hv0 : v = none := by
      cases v with
      | none => rfl
      | some v =>
        exfalso
        obtain ⟨hax, hvl⟩ := h2
        have hax' : s'.regs.rax.toBitVec.toNat = v := hax
        obtain ⟨hn0, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h3.1 hvl
        have h9 := congrArg BitVec.toNat hz0
        rw [BitVec.toNat_setWidth, hax', Nat.mod_eq_of_lt hv32] at h9; exact hn0 h9
    subst hv0
    obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp hxl
    have ht := tag8_of h3.1 hvx
    rw [← hdx] at ht
    rw [ht] at hz
    obtain ⟨f', a', rfl⟩ : ∃ f' a', vx = .app f' a' := by
      cases vx <;> first | exact ⟨_, _, rfl⟩ | (exfalso; revert hz; simp [tagOf]; done)
    exact ExitS_mono hback (pk_l_runs hk hkp hf H hpost h hle ⟨g.s, σ', x', φ', { g.w with nt := 0#64 }⟩ hpk x f' a' _ hvx rfl
      (h.wayAfter ⟨by simp, by simp⟩ (step_pk_miss hv h1) h3 h4 h5 h6 h7 g.s { g.w with nt := 0#64 } ⟨rfl, rfl, rfl, rfl, rfl⟩) ⟨hbx, h13, h12⟩ hdx)

end

end ConLecheX86.F2.Prove.Head
