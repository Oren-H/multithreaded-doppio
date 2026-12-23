import ConLecheX86.F2.Prove.Head.RPkAns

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

/-- **Behind a callee**: its part of the step is done. -/
theorem FWay.after {α : Type} {l : Lab} {g g' : G W} {x : RM α} {f : α → RM Next} {q q' : MachineData} (h : FWay L K C n y t b l g (x >>= f) g' q) {v : α}
    {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat} (hx : x g'.σ = .ok (v, σ')) (hrep : KRep (KView.withEnv W) y.fe x' σ')
    (hgeo : KGeom (KView.withEnv W) g'.x x') (hext : g'.σ.store.Ext σ'.store) (hφ : φ' ≤ g'.φ) (hpads : KPadsKept g'.σ.store σ'.store g'.x.img x'.img)
    (s' : MS) (w' : HW) (hr : q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.df = false ∧ q'.regs.r14 = q.regs.r14 ∧ q'.regs.r15 = q.regs.r15) :
    FWay L K C n y t b l g (f v) ⟨s', σ', x', φ', w'⟩ q' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  exact
    { step := h.step.trans (runBind hx)
      nr := h.nr
      rbp := by rw [h1]; exact h.rbp
      rsp := by rw [h2]; exact h.rsp
      df := h3
      r14 := by rw [h4]; exact h.r14
      r15 := by rw [h5]; exact h.r15
      rep := hrep
      geom := KGeom.trans h.geom hgeo
      ext := h.ext.trans hext
      fuel := Nat.le_trans hφ h.fuel
      pads := KPadsKept.trans h.ext hext h.pads hpads }

set_option maxHeartbeats 3200000 in
/-- **`wm_run__pk_old`.** -/
theorem pk_old_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core")) (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (q : MachineData)
    (hw : FWay L K C n y t b l g (do let v ← (K y.fe n y.e).whnfCore false y.a.d g'.s.t; rPkAns g'.s v) g' q)
    (hvt : LiveE g'.σ.store g'.s.t) (hhd : HdR b g'.s q) (hc : g'.s.c ≤ 4096) (hhw : HwOK (runP K C n y) b .pk g'.s g'.w) (hnt : g'.w.nt = 0#64) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__pk_old") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hA, hA2⟩ := hw.regs h
  obtain ⟨hbx, h13, h12⟩ := hhd
  obtain ⟨-, -, -, -, ht32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hw.rep.1 hvt
  have hacc := KAcc.of_geom h.acc hw.geom
  have hd : g'.w.d = BitVec.ofNat 64 y.a.d := hhw.d
  have hφ : g'.φ ≤ n := Nat.le_trans hw.fuel (h.le_n hw.nr.1)
  have hφt : g'.φ ≤ fuelTop := Nat.le_trans (Nat.le_trans hw.fuel h.fuel) h.run.top
  obtain ⟨hal, hlo, harea⟩ := h.stk hw.rsp (u := 0) (by decide)
  obtain rfl := hw.rbp
  simp only [Mem, HwC] at hm0
  xgoto hk hm0
  xrun hk stops ["wm_run__pk_ans"]
  xcallK2 hwc with { y with x := g'.x, σ := g'.σ, φ := g'.φ, a := (⟨g'.s.t, false, y.a.d⟩ : ConLecheX86.Prove.F7.HFD) } (frame := F)
  case F => exact (HwC q.regs.rbp.toBitVec g'.w ∗ AreaC q.regs.rbp.toBitVec g'.s.A) ∗ (WFrame ra t ∗ R)
  case hmem => simp only [KAt, HwC]; rw [hw.rsp]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, rfl, ?_, hvt⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 q.regs.rbx.toBitVec)).toNat = g'.s.t
      rw [hbx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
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
    intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
    obtain ⟨hax, hlv⟩ := h2
    obtain ⟨-, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h3.1 hlv
    xrun hk stops ["wm_run__pk_ans"]
    refine ExitS_mono (fun m hm' => ?_) (pk_ans_runs hk hkp hf h hm ⟨g'.s, σ', x', φ', g'.w⟩ v _
      (hw.after h1 h3 h4 h5 h6 h7 g'.s g'.w ⟨rfl, rfl, rfl, rfl, rfl⟩) hlv (hvt.ext h5) ⟨hbx, h13, h12⟩ ?_ hc
      hhw hnt)
    · refine Satisfies.mono ?_ hm'
      simp only [Mem, HwC, KAt]
      rw [hw.rsp]
      xent
    · have : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = v := by
        have hax' : s'.regs.rax.toBitVec.toNat = v := hax
        rw [BitVec.toNat_setWidth, hax']; exact Nat.mod_eq_of_lt hv32
      exact this

end

end ConLecheX86.F2.Prove.Head
