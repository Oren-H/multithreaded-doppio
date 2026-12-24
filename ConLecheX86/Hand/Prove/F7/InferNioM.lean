import ConLecheX86.F2.Prove.Head.RawF
import ConLecheX86.Hand.Prove.F7.InferNioMC
import ConLecheX86.Hand.Prove.F7.InferNio
import ConLecheX86.F2.Prove.F7.Infer.EntryMeets2
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

inductive _root_.ConLecheX86.Hand.Prove.F7.InferNioM.NioMCut (V : KView) where
  | entry
  /-- a cut of `infer`'s table -/
  | inf (c : ConLecheX86.F2.Prove.F7.Infer.Entry.Cut V)

open ConLecheX86.Hand.Prove.F7.InferNio ConLecheX86.Hand.Prove.F7.InferNioM

variable [XHost] {L : Lim2} (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- `infer_nio_m`'s cut table: its entry, and `infer`'s cuts as `Infer.Entry.cuts` has them. -/
def _root_.ConLecheX86.Hand.Prove.F7.InferNioM.niomCuts (probeT : EnvV → Bool → Handle → RM (Option Handle)) (n : Nat)
    (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (NioMCut V) where
  lab
    | .entry => "infer_nio_m"
    | .inf .entry => "infer" | .inf .io => "infer__io" | .inf (.out ..) => "infer__out"
    | .inf .slow => "infer__slow" | .inf (.miss ..) => "infer__miss" | .inf (.probe ..) => "infer__probe"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (inferNioMC V K probeT n).args y s ∧ (inferNioMC V K probeT n).acc y s
    | .inf .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (inferC V K n).args y s ∧ (inferC V K n).acc y s
    | .inf .io => IoPre V n y t
    | .inf (.out σp xp φp v) => OutPre V K n y t σp xp φp v
    | .inf .slow => FuelPre V n y t
    | .inf (.miss a Fr) => MissPre V n probeT y t a Fr
    | .inf (.probe a Fr d) => ProbePre V n probeT y t a Fr d
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V y.S y.B y.x ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 (y.φ - 1)) ∗
          ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗
          memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
    | .inf .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V y.S y.B y.x ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
          ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗
          memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
    | .inf .io => fun _ => SepProp.Satisfies (FrameCells3 ra t ∗
        ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim (y.φ - 1) y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat)) ∗ R))
    | .inf (.out _ xp φp _) => fun _ => SepProp.Satisfies (FrameCells3 ra t ∗
        ((KCells V y.S y.B xp ∗ KnotWords y.S y.lim φp y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat)) ∗ R))
    | .inf .slow => fun _ => SepProp.Satisfies (FuelMem V y R ra t)
    | .inf (.miss a Fr) => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr) ∗ R))
    | .inf (.probe a Fr _) => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .inf .entry => fun _ => 2 ^ 64
    | .inf .io => fun _ => 1
    | .inf (.out ..) => fun _ => 0
    | .inf .slow => fun _ => 2
    | .inf (.miss ..) => fun _ => 3
    | .inf (.probe a _ d) => fun _ => 4 + ConLecheX86.Prove.Kept.XImg.left (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i d

/-- **A region of `infer`'s table is a region of `infer_nio_m`'s** at the same cut. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNioM.region_inf (probeT : EnvV → Bool → Handle → RM (Option Handle))
    (n : Nat) (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData) {post : MachineState → Prop}
    (c : ConLecheX86.F2.Prove.F7.Infer.Entry.Cut V)
    (h : (ConLecheX86.F2.Prove.F7.Infer.Entry.cuts V K probeT n y R ra t).Region post c) :
    (niomCuts V K probeT n y R ra t).Region post (.inf c) :=
  region_map _ _ NioMCut.inf (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl) h

set_option maxHeartbeats 8000000 in
/-- `infer_nio_m`'s entry: the stack guard (a give-up), then `rsi` cleared and the jump to `infer__miss`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNioM.r_niom_entry {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferNioM.code k)
    (probeT : EnvV → Bool → Handle → RM (Option Handle))
    (n : Nat) (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (niomCuts V K probeT n y R ra t).Region ((inferC V K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨hdi, hio, hdx, hlive⟩, hrep, hn, htop, hlo, -⟩, hφ1, ga, Fr,
    hT, hz⟩, ⟨hacc, -, harea⟩⟩ := hpre
  have heq := hT.1
  have he : y.e = false := hT.2.2.2.2.1
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  rw [he]
  rw [← h14]
  xrun hk
  all_goals try
    xend
    exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  have hge := t1_ge_of_ult (a := s.regs.rsp.toBitVec) (b := y.lim) (by assumption)
  xcut (.inf (.miss ga Fr))
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, (by first | (rw [hio]; first | rfl | simp | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | simp [hio] | (simp only [hio]; rfl)), hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hge, hacc,
      harea⟩, (t1Facts_iff V probeT y t ga Fr).2 (by rw [hrt]; exact hT), hz⟩
  · rw [← heq]
    simp only [KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hrt, ← h14]
    xsep hm
  all_goals decide

/-- **`infer_nio_m` meets its contract at rank `n`** on every host that holds its code and `infer`'s, at every
placement, from `infer`'s facts (`Infer.Entry.infer_meets_code_any`'s) with `infer_body` at the ranks below `n`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNioM.niom_meets_code_any {k k' : Nat} (hk : XInfixAt InferE.code k)
    (hk' : XInfixAt ConLecheX86.F2.Prove.F7.InferNioM.code k')
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle))
    (putX : EnvV → Bool → Nat → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (hKio : ∀ fe f e d i, (K fe (f + 1) e).inferIO d i =
      slotI (probeX fe e 1) (putX fe e 1) (fun i => inferBodyIOHF2 (K fe f e) fe d i) i)
    {ngt npt ngx npx : Nat} (hngt : ngt + 512 ≤ cStackSlack) (hnpt : npt + 512 ≤ cStackSlack)
    (hngx : ngx + 512 ≤ cStackSlack) (hnpx : npx + 512 ≤ cStackSlack)
    (htg : (typeGetK V probeT ngt).Meets 0 (Kraken.Labels.label! "kr_type_get"))
    (hT1 : T1Inline V probeT)
    (htp : (typePutK V putT npt).Meets 0 (Kraken.Labels.label! "kr_type_put")) (hPI : T1PutInline V putT)
    (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (hxg : (xGetK V probeX ngx).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hxp : (xPutK V putX npx).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (n : Nat)
    (hbody : ∀ f, 1 ≤ f → f < n → KnotBelow V K (f + 1) → (bodyR V K L f).Meets 0 (Kraken.Labels.label! "infer_body"))
    (hbelow : KnotBelow V K n) :
    (inferNioMC V K probeT n).Meets 0 (Kraken.Labels.label! "infer_nio_m") := by
  intro y R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [inferNioMC, rmCS, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (niomCuts V K probeT n y R ra t).runs_label (post := (inferC V K n).Outcome 0 y R ra t)
    (fun
      | .entry => r_niom_entry V K hk' probeT n y R ra t
      | .inf c => ConLecheX86.Hand.Prove.F7.InferNioM.region_inf V K probeT n y R ra t c
          (match c with
            | .entry => r_entry V K hk probeT putT hK hT1 n y R ra t
            | .io => r_io V K hk probeT probeX putX hKio hngx hnpx hxg hxp n hbody hbelow y R ra t
            | .out σp xp φp v => r_out V K hk probeT n y R ra t σp xp φp v
            | .slow => r_slow V K hk probeT putT hK hngt hnpt htg htp n hbody hbelow y R ra t
            | .miss a Fr => r_miss V K hk probeT putT hK hnpt htp hPI hfar n hbody hbelow y R ra t a Fr
            | .probe a Fr d => r_probe V K hk probeT putT hK n y R ra t hfar a Fr d))
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`infer_nio_m` meets its contract at rank `n`** at the view `KView.withEnv W` (any `W`), from `infer_body`'s
contract `bodyC L W K f` at every rank `f` below `n` and the facts of `niom_meets_code_any`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNioM.niom_meets_code {k k' : Nat} (hk : XInfixAt InferE.code k)
    (hk' : XInfixAt ConLecheX86.F2.Prove.F7.InferNioM.code k') (W : KView)
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle))
    (putX : EnvV → Bool → Nat → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (hKio : ∀ fe f e d i, (K fe (f + 1) e).inferIO d i =
      slotI (probeX fe e 1) (putX fe e 1) (fun i => inferBodyIOHF2 (K fe f e) fe d i) i)
    {ngt npt ngx npx : Nat} (hngt : ngt + 512 ≤ cStackSlack) (hnpt : npt + 512 ≤ cStackSlack)
    (hngx : ngx + 512 ≤ cStackSlack) (hnpx : npx + 512 ≤ cStackSlack)
    (htg : (typeGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT ngt).Meets 0 (Kraken.Labels.label! "kr_type_get"))
    (hT1 : T1Inline (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT)
    (htp : (typePutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putT npt).Meets 0 (Kraken.Labels.label! "kr_type_put"))
    (hPI : T1PutInline (ConLecheX86.F2.Prove.F7.KView.withEnv W) putT)
    (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (hxg : (xGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeX ngx).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hxp : (xPutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putX npx).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (n : Nat)
    (hbody : ∀ f, 1 ≤ f → f < n → KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K (f + 1) →
      (bodyC L W K f).Meets 0 (Kraken.Labels.label! "infer_body"))
    (hbelow : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) :
    (inferNioMC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K probeT n).Meets 0 (Kraken.Labels.label! "infer_nio_m") :=
  niom_meets_code_any (ConLecheX86.F2.Prove.F7.KView.withEnv W) K hk hk' probeT putT probeX putX hK hKio hngt hnpt
    hngx hnpx htg hT1 htp hPI hfar hxg hxp n (fun f h1 hf hb => bodyC_eq K L W f ▸ hbody f h1 hf hb) hbelow

end ConLecheX86.F2.Prove.F7.Infer.Entry
