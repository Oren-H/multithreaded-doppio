import ConLecheX86.F2.Prove.Head.RPkAns
import ConLecheX86.F2.Prove.F7.KeyNoVar
import ConLecheX86.F2.Prove.Head.RPkOld
import ConLecheX86.F2.Prove.Head.ArmCuts
import ConLecheX86.F2.Models.Head.Keeps

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- **What stands at the last frame's place.** -/
theorem fr_facts {fe : EnvV} {st : Store} {A : Area} {b mode : Nat} (h : FrR fe st A b mode) (hm : 1 < mode) :
    ∃ S i x af sbf, A.Made mode ∧ Clo st (A.fK mode) ∧ st.viewE? (A.fK mode) = some (.proj S i x) ∧ A.r mode 2 = Area.off af ∧ A.r mode 3 = Area.off sbf ∧
      b ≤ af ∧ af ≤ sbf ∧ sbf ≤ Area.nSlots ∧ A.fMode mode ≠ 1 ∧ A.fMode mode < mode := by
  cases h with
  | none h => omega
  | frame h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => exact ⟨_, _, _, _, _, h2, h3, h4, h5, h6, h7, h8, h9, h12, h11⟩

theorem sw32 {x : Nat} (h : x < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- The value of `rax`, named. -/
theorem wpS_raxV {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rax.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rax := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rax := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

omit [XHost] in
theorem rec_toNat {b : BitVec 64} (hb : b.toNat + 24880 < 2 ^ 64) {o : Nat} (h : RecIn o) : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
  have := h.hi
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem rec_wr16 {b : BitVec 64} (ha : WrOK b 24880) (hb : b.toNat + 24880 < 2 ^ 64) {o : Nat} (h : RecIn o) : WrOK (b + BitVec.ofNat 64 o) 16 := by
  refine ha.within ?_
  have h1 := rec_toNat hb h
  have h2 := h.hi
  simp only [BitVec.toNat_sub, h1]
  omega

/-- `kr_wcore_put` in the knot form (`WhnfCoreBase`'s `wputC`, word for word: that module stands over the text of the version). -/
def cputC (L : Lim2) (W : KView) (np : Nat) : Contract (KArgs (KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.HV) :=
  rmC (KView.withEnv W) { regs := ConLecheX86.F2.Prove.F7.putRegsN, res := fun _ _ _ => True, need := np }
    (fun p fe e => putUMF2 L fe e .whnfCore p.h p.v) fuelTop

/-- The header behind `wm_run__fr_built`: the waiting state's. -/
def frW (b : BitVec 64) (s : MS) (w : HW) : HW :=
  { w with
    mode := BitVec.setWidth 64 (BitVec.ofNat 32 (s.A.r s.mode 0))
    sb := b + BitVec.setWidth 64 (BitVec.ofNat 32 (s.A.r s.mode 3))
    nx := BitVec.ofNat 64 s.mode
    nt := 0#64 }

set_option maxHeartbeats 6400000 in
/-- **`wm_run__fr_built`.** -/
theorem fr_built_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core")) {np : Nat}
    (hwp : (cputC L W np).Meets 0 (Kraken.Labels.label! "kr_wcore_put")) (hnp : np + 48 ≤ cStackSlack) (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (v : Handle) (q : MachineData)
    (hw : FWay L K C n y t b l g (rFrBuiltF2 L (runP K C n y) g'.s v) g' q) (hAw : g'.s.A.Wf) {lo : Nat} (hfr : FrR y.fe g'.σ.store g'.s.A lo g'.s.mode)
    (hmd : 1 < g'.s.mode) (hv : LiveE g'.σ.store v) (hbx : q.regs.rbx.toBitVec.toNat = v) (hax : q.regs.rax.toBitVec = BitVec.ofNat 64 g'.s.mode)
    (hhw : HwOK (runP K C n y) b .pk g'.s g'.w) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__fr_built") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hA, hA2⟩ := hw.regs h
  obtain ⟨S, i, x, af, sbf, hmade, hclo, hvK, hr2, hr3, hb1, hb2, hb3, hfm1, hfm2⟩ := fr_facts hfr hmd
  have hK : ConLecheX86.F2.Prove.F7.KeyE g'.σ.store (g'.s.A.fK g'.s.mode) := .of_view hvK (fun _ _ => nofun)
  obtain ⟨-, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hw.rep.1 hv
  have hrec : RecIn g'.s.mode := .of_made hAw hmade
  have hacc := KAcc.of_geom h.acc hw.geom
  have hd : g'.w.d = BitVec.ofNat 64 y.a.d := hhw.d
  have hφ : g'.φ ≤ n := Nat.le_trans hw.fuel (h.le_n hw.nr.1)
  have hφt : g'.φ ≤ fuelTop := Nat.le_trans (Nat.le_trans hw.fuel h.fuel) h.run.top
  obtain ⟨hal, hlo, harea⟩ := h.stk hw.rsp (u := 0) (by decide)
  obtain ⟨-, hlo2, -⟩ := h.stk hw.rsp (u := np) hnp
  obtain rfl := hw.rbp
  have hptr : PtrRec q.regs.rbp.toBitVec (BitVec.ofNat 64 g'.s.mode) q.regs.rbp.toBitVec g'.s.mode := ⟨rfl⟩
  have hrwr := rec_wr16 hA hA2 hrec
  simp only [Mem, HwC] at hm0
  xgoto hk hm0
  refine wpS_raxV hax ?_
  xrun hk stops ["wm_run__enter"]
  xcallK2 hwc with { y with x := g'.x, σ := g'.σ, φ := g'.φ, a := (⟨v, false, y.a.d⟩ : ConLecheX86.Prove.F7.HFD) } (frame := F)
  case F => exact (HwC q.regs.rbp.toBitVec (frW q.regs.rbp.toBitVec g'.s g'.w) ∗ AreaC q.regs.rbp.toBitVec g'.s.A) ∗ (WFrame ra t ∗ R)
  case hmem => simp only [KAt, HwC, frW]; rw [hw.rsp]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, rfl, ?_, hv⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 q.regs.rbx.toBitVec)).toNat = v
      simp only [BitVec.toNat_setWidth, hbx]; omega
    · show g'.w.d.toNat = y.a.d
      rw [hd, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h.run.d
  case hrep => exact hw.rep
  case hn => exact hφ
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
    intro s1 v1 σ1 x1 φ1 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨hax1, hlv1⟩ := h2
    obtain ⟨-, -, -, -, hv132⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h3.1 hlv1
    have hK1 := hK.ext h5
    have hax1' : s1.regs.rax.toBitVec.toNat = v1 := hax1
    have hsw : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1 := by
      simp only [BitVec.toNat_setWidth, hax1']; omega
    have hw1 := (hw.next (run' := (K y.fe n y.e).whnfCore false y.a.d v >>= fun r => putUMF2 L y.fe y.e .whnfCore (g'.s.A.fK g'.s.mode) r >>= fun _ =>
      rEnter { unframe g'.s v with t := r, e := Area.nSlots }) (s' := g'.s) (w' := g'.w) rfl ⟨rfl, rfl, hw.df, rfl, rfl⟩).after h1 h3 h4 h5 h6 h7 g'.s g'.w (q' := q)
      ⟨rfl, rfl, hw.df, rfl, rfl⟩
    simp only [KAt] at *
    xrun hk stops ["wm_run__enter"]
    xcallK2 hwp with { y with x := x1, σ := σ1, φ := φ1, a := (⟨g'.s.A.fK g'.s.mode, v1⟩ : ConLecheX86.Prove.F7.WhnfCore.HV) } (frame := F)
    case F => exact (HwC q.regs.rbp.toBitVec (frW q.regs.rbp.toBitVec g'.s g'.w) ∗ AreaC q.regs.rbp.toBitVec g'.s.A) ∗ (WFrame ra t ∗ R)
    case hmem => simp only [KAt]; xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨⟨?_, hsw, hK1.live, hlv1⟩, hK1.nv⟩
      show (BitVec.setWidth 64 (BitVec.ofNat 32 (g'.s.A.r g'.s.mode 1))).toNat = g'.s.A.r g'.s.mode 1
      rw [sw32 (Area.r_lt _ _ _), ofNat64_toNat (Area.r_lt _ _ _)]
    case hrep => exact h3
    case hn => exact Nat.le_trans h6 hφt
    case htop => exact Nat.le_trans h6 hφt
    case hlo => exact h.run.slack
    case hneed => exact hlo2
    case hacc => exact KAcc.of_geom hacc h4
    case hxacc => trivial
    case harea => exact harea
    case hal => exact hal
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg hw.r14 hw.r15 Kept.intro) (any_absorb (any_absorb hm'))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 j1 j2 j3 j4 j5 j6 j7
      have hw2 := hw1.after j1 j3 j4 j5 j6 j7 { unframe g'.s v with t := v1, e := Area.nSlots } (frW q.regs.rbp.toBitVec g'.s g'.w) (q' := q)
        ⟨rfl, rfl, hw.df, rfl, rfl⟩
      xrun hk stops ["wm_run__enter"]
      refine ExitS_mono (fun m hm' => ?_) (enter_runs hk hkp hf h hm
        ⟨{ unframe g'.s v with t := v1, e := Area.nSlots }, σ2, x2, φ2, frW q.regs.rbp.toBitVec g'.s g'.w⟩ _ (hw2.next (run' := rEnter
          { unframe g'.s v with t := v1, e := Area.nSlots }) rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) (hlv1.ext j5) ⟨?_, ?_, ?_⟩ ?_ rfl)
      · refine Satisfies.mono ?_ hm'
        simp only [Mem, KAt]
        rw [hw.rsp, show AreaC q.regs.rbp.toBitVec ({ unframe g'.s v with t := v1, e := Area.nSlots } : MS).A = AreaC q.regs.rbp.toBitVec g'.s.A from rfl]
        xent
      · apply BitVec.eq_of_toNat_eq
        show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = _
        rw [hsw, ofNat64_toNat hv132]
      · show q.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (g'.s.A.r g'.s.mode 2)) = slotAt _ (Area.ix (g'.s.A.r g'.s.mode 2))
        rw [sw32 (Area.r_lt _ _ _), hr2, Area.ix_off]; rfl
      · rfl
      · exact {
          d := hhw.d
          want := hhw.want
          sn := hhw.sn
          i := hhw.i
          mode := sw32 (Area.r_lt _ _ _)
          rk := ⟨fun e => absurd e hfm1, fun _ => hhw.rk.2 (by omega)⟩
          sb := fun _ => by
            show q.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (g'.s.A.r g'.s.mode 3)) = slotAt _ (Area.ix (g'.s.A.r g'.s.mode 3))
            rw [sw32 (Area.r_lt _ _ _), hr3, Area.ix_off]; rfl
          nx := fun _ => rfl
          c := hhw.c
          u := hhw.u
          l := fun e => by cases e }

end

end ConLecheX86.F2.Prove.Head
