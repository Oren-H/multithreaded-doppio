import ConLecheX86.F2.Prove.Head.RFrRes
import ConLecheX86.F2.Prove.Head.ProjC
import ConLecheX86.F2.Prove.Head.Rounds
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.Prove.F7.WcProjAux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE RPArgs)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- The field's number of a projection's node as a word of 64 bits. -/
theorem proj_field {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h S x i : Nat} (hv : st.viewE? h = some (.proj S i x)) :
    u64At img.us (h + 6) = BitVec.ofNat 64 i ∧ i < 2 ^ 64 := by
  obtain ⟨-, hF, -⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have hF' : u64At img.us (h + 2) = pack S x ∧ u64At img.us (h + 6) = BitVec.ofNat 64 i := hF
  exact ⟨hF'.2, ConLecheX86.Prove.F7.WhnfCore.ProjAux.proj_fit hok.wf hv⟩

theorem frameK_proj {s : MS} {σ : RState} {S x : Handle} {i : Nat} (hv : σ.store.viewE? (s.A.fK s.mode) = some (.proj S i x)) :
    frameK s σ = .ok ((S, i, x), σ) := by
  unfold frameK; rw [runBind (show Red.view (s.A.fK s.mode) σ = .ok (.proj S i x, σ) from (ConLecheX86.Link.Red.view_ok (h := s.A.fK s.mode)).mpr ⟨hv, rfl⟩)]; rfl

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6400000 in
/-- **The label `frStop`.** -/
theorem lab_frStop {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) {npu np : Nat}
    (hxput : (Whnf.putC (KView.withEnv W) (fun fe e => putUMF2 L fe e .whnf) npu).Meets 0 (Kraken.Labels.label! "kr_x_put")) (hnpu : npu + 48 ≤ cStackSlack)
    (hrp : (rpC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (hput : (pputC L W np).Meets 0 (Kraken.Labels.label! "kr_wcore_put")) (hnp : np + 48 ≤ cStackSlack) (hpost : EndsAt t R post) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .frStop g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .frStop g s := hpre
  obtain ⟨h14, h15, hB, hS, hAc, hA2⟩ := h.rgs
  obtain ⟨hbx, h12⟩ := id h.head
  obtain ⟨hclo, hmd⟩ := id h.safe.at'
  obtain ⟨S, i, x, af, sbf, hfr⟩ := frAt_of h.safe.fr hmd h.safe.wf
  have hgo : Goes L K C n y M g (wmMeas g.σ.store g.φ .frStop g.s) (wmStepF2 L (runP K C n y) .frStop g.s g.σ) := h.goes hkp hf (Nat.le_succ _) ⟨by simp, by simp⟩
  have hw := (h.fway ⟨by simp, by simp⟩).g.next (q' := s) (s' := g.s) (w' := g.w) (run' := (do
      putUMF2 L (runP K C n y).fe (runP K C n y).eager .whnf x g.s.t
      let r ← reduceProjCoreHF2 (runP K C n y).fe S i g.s.t
      rFrResF2 L (runP K C n y) g.s r)) (by
        show rFrStopF2 L (runP K C n y) g.s g.σ = _
        unfold rFrStopF2; rw [runBind (frameK_proj hfr.v)]) ⟨rfl, rfl, h.df, rfl, rfl⟩
  have hacc := h.acc
  have hφt : g.φ ≤ fuelTop := Nat.le_trans h.fuel h.run.top
  obtain ⟨hal, hlo, harea⟩ := h.stk h.rsp hnpu
  obtain ⟨h8, hu2, hu3, hu6, hS32, hx32, hK32⟩ := proj_words h.rep.1 hfr.v
  obtain ⟨hs2, hxh, hxl⟩ := ConLecheX86.Prove.F7.WhnfCore.proj_kids h.rep.1.wf hfr.v
  have hlv : LiveE g.σ.store g.s.t := live_of_clo hclo
  have hmo : g.w.mode = BitVec.ofNat 64 g.s.mode := h.hw.mode
  have hlo8 := hfr.made.lo; have hhi := hfr.made.hi; have hal' := hfr.made.al; have hwh := hfr.wf.hi
  simp only [Area.recLo, Area.recHi] at hlo8 hwh
  have hdl : (g.s.A.rc.drop ((g.s.mode - Area.recLo) / 4)).length = 4140 - (g.s.mode - 8320) / 4 := by rw [List.length_drop, hfr.wf.rc]; rfl
  have hKw : (BitVec.setWidth 64 ((g.s.A.rc.drop ((g.s.mode - Area.recLo) / 4)).getD 1 0#32)).toNat = g.s.A.fK g.s.mode := by
    rw [BitVec.toNat_setWidth, rec_word_fr]; exact Nat.mod_eq_of_lt (Nat.lt_trans hK32 (by decide))
  obtain rfl := h.rbp
  have hWR : WrOK (s.regs.rbp.toBitVec + g.w.mode) (4 * (g.s.A.rc.drop ((g.s.mode - Area.recLo) / 4)).length) := by
    rw [hmo]; exact hAc.sub g.s.mode _ (by rw [hdl]; omega)
  have hd1 : 1 < (g.s.A.rc.drop ((g.s.mode - Area.recLo) / 4)).length := by rw [hdl]; omega
  simp only [Mem, HwC, AreaC, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq] at hmem ⊢
  rw [rc_split _ hfr.wf hfr.made, ← hmo, ← h15] at hmem ⊢
  generalize hD : g.s.A.rc.drop ((g.s.mode - Area.recLo) / 4) = D at hmem ⊢ hWR hd1 hKw
  have hK3 : (BitVec.setWidth 64 (D.getD 1 0#32)).toNat + 3 < g.x.img.us.length := by rw [hKw]; have h9 : g.s.A.fK g.s.mode + 8 ≤ g.x.img.us.length := h8; omega
  xrun hk stops ["wm_run__fr_res"]
  xcallK2 hxput with { y with x := g.x, σ := g.σ, φ := g.φ, a := (⟨x, g.s.t⟩ : ConLecheX86.Prove.F7.Whnf.HV) } (frame := F)
  case F => exact (HwC s.regs.rbp.toBitVec g.w ∗ AreaC s.regs.rbp.toBitVec g.s.A) ∗ (WFrame ra t ∗ R)
  case hmem => simp only [KAt, HwC, AreaC, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq]; rw [h.rsp, rc_split _ hfr.wf hfr.made, ← hmo, hD, ← h15]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, rfl, ?_, hxl, hlv⟩
    · show (BitVec.setWidth 64 (g.x.img.us.getD ((BitVec.setWidth 64 (D.getD 1 0#32)).toNat + 3) 0#32)).toNat = x
      rw [hKw, hu3, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx32]; exact Nat.mod_eq_of_lt (Nat.lt_trans hx32 (by decide))
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g.s.t
      obtain ⟨-, -, -, -, ht32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h.rep.1 hlv
      rw [hbx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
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
    have hv' := h5.viewE? hfr.v
    obtain ⟨h8', hu2', -, -, -, -, -⟩ := proj_words h3.1 hv'
    obtain ⟨h64, hi64⟩ := proj_field h3.1 hv'
    have hacc' : KAcc (KView.withEnv W) y.S y.B x' := hacc.of_geom h4
    have hB' : WrOK s.regs.r15.toBitVec (4 * x'.img.us.length) := h15 ▸ hacc'.1.2.1
    have hK8 : (BitVec.setWidth 64 (D.getD 1 0#32)).toNat + 7 < x'.img.us.length := by rw [hKw]; have h9 : g.s.A.fK g.s.mode + 8 ≤ x'.img.us.length := h8'; omega
    have hK2 : (BitVec.setWidth 64 (D.getD 1 0#32)).toNat + 2 < x'.img.us.length := by omega
    simp only [KAt, HwC, AreaC, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq]
    rw [rc_split _ hfr.wf hfr.made, ← hmo, hD, ← h15]
    xrun hk stops ["wm_run__fr_res"]
    have hw2 := hw.after (q' := s) h1 h3 h4 h5 h6 h7 g.s g.w ⟨rfl, rfl, h.df, rfl, rfl⟩
    have hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := h.rsp
    have hφ' : φ' ≤ n := Nat.le_trans h6 (h.le_n (by simp))
    obtain ⟨hal2, hlo2, harea2⟩ := h.stk h.rsp (u := 0) (by decide)
    xcallK2 hrp with { y with x := x', σ := σ', φ := φ', a := (⟨S, i, g.s.t, y.a.d⟩ : RPArgs) } (frame := F)
    case F => exact (HwC s.regs.rbp.toBitVec g.w ∗ AreaC s.regs.rbp.toBitVec g.s.A) ∗ (WFrame ra t ∗ R)
    case hmem => simp only [KAt, HwC, AreaC, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq]; rw [rc_split _ hfr.wf hfr.made, ← hmo, hD, ← h15]; xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨?_, ?_, ?_, ?_, ConLecheX86.Prove.F7.WhnfCore.ProjAux.proj_name h3.1.wf hv', hlv.ext h5⟩
      · show (BitVec.setWidth 64 (x'.img.us.getD ((BitVec.setWidth 64 (D.getD 1 0#32)).toNat + 2) 0#32)).toNat = S
        rw [hKw, hu2', BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS32]; exact Nat.mod_eq_of_lt (Nat.lt_trans hS32 (by decide))
      · show (u64At x'.img.us ((BitVec.setWidth 64 (D.getD 1 0#32)).toNat + 6)).toNat = i
        rw [hKw, h64, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi64
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g.s.t
        obtain ⟨-, -, -, -, ht32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h.rep.1 hlv
        rw [hbx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      · show g.w.d.toNat = y.a.d
        have hd : g.w.d = BitVec.ofNat 64 y.a.d := h.hw.d
        rw [hd, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h.run.d
    case hrep => exact h3
    case hn => exact hφ'
    case htop => exact Nat.le_trans h6 hφt
    case hlo => exact h.run.slack
    case hneed => exact hlo2
    case hacc => exact hacc'
    case hxacc => trivial
    case harea => exact harea2
    case hal => exact hal2
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg h.r14 h.r15 Kept.intro) (any_absorb (any_absorb hm'))))
    case hret =>
      intro s2 r σ2 x2 φ2 k1 k2 k3 k4 k5 k6 k7
      xrun hk stops ["wm_run__fr_res"]
      refine ExitS_mono (fun m hm' => ?_) (fr_res_runs hk hput hnp hpost h hgo ⟨g.s, σ2, x2, φ2, g.w⟩ _ r
        (hw2.after k1 k3 k4 k5 k6 k7 g.s g.w ⟨rfl, rfl, rfl, rfl, rfl⟩) (hfr.ext (h5.trans k5)) k2 h12 h.hw)
      refine Satisfies.mono ?_ hm'
      simp only [Mem, HwC, KAt]
      rw [hrsp]
      xent

end

end ConLecheX86.F2.Prove.Head
