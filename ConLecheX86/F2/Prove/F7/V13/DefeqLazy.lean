import ConLecheX86.F2.Prove.F7.V13.DefeqLazyPi
import ConLecheX86.F2.Prove.F7.V13.DefeqLazyFirst
import ConLecheX86.F2.Prove.F7.V13.DefeqLazySecond
import ConLecheX86.F2.Prove.F7.V13.DefeqLazySecondI
import ConLecheX86.F2.Prove.F7.V13.DefeqLazyTwo
import ConLecheX86.F2.Prove.F7.V13.TwoPairs
import ConLecheX86.F2.Prove.F7.V13.DefeqLazyQuick
import ConLecheX86.F2.Prove.F7.V13.DefeqLazyDelta
import ConLecheX86.F2.Prove.F7.V13.DefeqLazyEnds
import ConLecheX86.F2.Prove.F7.V13.DefeqLazyEntry

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.V13.DefeqLazy
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (st1 st2 st2b st3 tailL tailU tailP tailF LzM kc_split RM.match_some RM.match_none st2_first
  st2b_run tailL_verdict tailL_unknown headIsProj_run tailP_stuck tailP_full tailF_stuck tailF_restart rax_ob rax_ob2
  isProj_of_tag notProj_of_tag tag_of_eq tag_of_ne qd_apps WcSlot fuel_sub2 fuel_ge2 ls_word node_lt kind6_ne headZ_of headZ_of_zero ne_of_w32
  w32_eq_iff)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (PI : KnotH → EnvV → Nat → H → H → RM Bool)
  (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)

/-- `lazy_delta`'s contract at rank `n` over the loop `LR` with the new pair in `edi` and `edx`: the arguments as before (`rcx` and `r8` each 0
or the spine head of its side), the answer by `resLazyH2`; `S_FUEL` is below the loops' rounds. -/
abbrev lazyDelta2C (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := fun σ x t => HHD.regs σ x t ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.a t.regs.rcx.toBitVec ∧
      ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.b t.regs.r8.toBitVec, res := resLazyH2 }
    (fun x fe e => LR e (K fe n e) fe x.d x.a x.b) (min n (fuelTop - 1))

/-- **Every region of `defeq_lazy`'s cut table** for two different sides, given the contracts of the calls: `PI` is
`prop_irrel`'s model `PropIrrel.propIrrelP pw` (its steps are in `defeq_lazy`'s own frame), `prop_pw` meets
`propPwF V pw nd`. -/
theorem lazy_regions {k : Nat} (hk : XInfixAt code k) {k2 : Nat} (hk2 : XInfixAt TwoTypes.code k2) (n : Nat) (hn1 : 1 ≤ n)
    (hK : KnotMeets V K n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hKC : WcSlot K)
    (hqne : (quickNeC V K n).Meets 0 (Kraken.Labels.label! "quick_defeq_ne"))
    (hq : (rmC V { regs := HHD.regs, res := resOB }
      (fun x fe e => quickDefEqHF2 (K fe n e) x.d x.a x.b) n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    (pw : EnvV → Handle → RM (Option PropWhen))
    (hPI : ∀ e k fe, PI k fe = PropIrrel.propIrrelP pw e k fe)
    (hhd : ∀ fe (σ : RState) a h, Red.appFnS σ.store a = some h → pw fe a σ = pw fe h σ)
    {nd : Nat} (hpw : (PropIrrel.propPwF V pw nd).Meets 0 (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ cStackSlack)
    (hpiA : (armC V K ProofIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (hld : (lazyDelta2C V K LR n).Meets 0 (Kraken.Labels.label! "lazy_delta"))
    (hpp : (armC V K (fun e k fe => M3c.defeqProjPairGHF2 k fe (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_proj_pair"))
    (hst : (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck"))
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (hsi : (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel"))
    (x : KArgs V HHD) (hab : x.a.a ≠ x.a.b) (hxt : x.φ < fuelTop) (R : SepProp) (ra : Int64) (t : MachineData) :
    ∀ i, (cuts V K PI LDS LR n x R ra t).Region ((lazyNeC V K PI LDS LR n).Outcome 0 x R ra t) i
  | .entry => r_entry V K PI LDS LR hk n hqne x R ra t
  | .q1n σ xi φ bw dw => r_q1n V K PI LDS LR hk n pw hPI hpw hnd hpiA x R ra t σ xi φ bw dw
  | .sq1n σ xi φ bw dw => r_sq1n V K PI LDS LR hk n x R ra t σ xi φ bw dw
  | .sha σ xi φ c bw dw => r_sha V K PI LDS LR hk n pw hPI hhd hpw hnd hpiA x R ra t σ xi φ c bw dw
  | .pi0 σ xi φ bw dw => r_pi0 V K PI LDS LR hk n hn1 W hV hKC x R ra t σ xi φ bw dw
  | .spi0 σ xi φ hw bw dw => r_spi0 V K PI LDS LR hk n hn1 W hV hKC x R ra t σ xi φ hw bw dw
  | .pz1c σ xi φ bw dw => r_pz1c V K PI LDS LR hk n hK x R ra t σ xi φ bw dw
  | .spz1c σ xi φ bw dw => r_spz1c V K PI LDS LR hk n hK x R ra t σ xi φ bw dw
  | .pz2 σ xi φ a bw dw => r_pz2 V K PI LDS LR hk n hn1 W hV hKC x R ra t σ xi φ a bw dw
  | .spz2 σ xi φ a bw dw => r_spz2 V K PI LDS LR hk n hn1 W hV hKC x R ra t σ xi φ a bw dw
  | .pz2i σ xi φ bw dw => r_pz2i V K PI LDS LR hk n hn1 W hV hKC x hab R ra t σ xi φ bw dw
  | .two σ xi φ na nb bw dw => r_two V K PI LDS LR hk2 n hn1 W hV hKC x hab R ra t σ xi φ na nb bw dw
      fun _ aw b0 _ _ hfix hnow hsp hdi hsi' hm haw hbw hia hib hfa hfb hM hT =>
        TwoPairs.pairs_run V K PI LDS LR hk2.append_right hk n hn1 hK hrefl hsi x R ra t hT σ xi φ aw bw dw b0 hfix haw hbw hM hia hib hfa hfb hnow hsp hdi hsi' hm
  | .pz2c σ xi φ a bw dw => r_pz2c V K PI LDS LR hk n hK x R ra t σ xi φ a bw dw
  | .q2 σ xi φ a b bw dw => r_q2 V K PI LDS LR hk n hq x R ra t σ xi φ a b bw dw
  | .q2n σ xi φ a b bw dw => r_q2n V K PI LDS LR hk n x R ra t σ xi φ a b bw dw
  | .q2h σ xi φ a b bw dw => r_q2h V K PI LDS LR hk n x R ra t σ xi φ a b bw dw
  | .q2c σ xi φ a b bw dw => r_q2c V K PI LDS LR hk n hld hpp x hxt R ra t σ xi φ a b bw dw
  | .np σ xi φ a b bw dw => r_np V K PI LDS LR hk n x R ra t σ xi φ a b bw dw
  | .full σ xi φ a b bw dw => r_full V K PI LDS LR hk n hK x R ra t σ xi φ a b bw dw
  | .restart σ xi φ a b sw bw dw => r_restart V K PI LDS LR hk n hK x R ra t σ xi φ a b sw bw dw
  | .stuck σ xi φ a b bw dw => r_stuck V K PI LDS LR hk n hst x R ra t σ xi φ a b bw dw

/-- **`defeq_lazy`'s blocks meet the knot form at rank `n` for two different sides**, given the contracts of the calls (as
`lazy_regions`). -/
theorem defeqLazy_meets_code {k : Nat} (hk : XInfixAt code k) {k2 : Nat} (hk2 : XInfixAt TwoTypes.code k2) (n : Nat) (hn1 : 1 ≤ n)
    (hK : KnotMeets V K n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hKC : WcSlot K)
    (hqne : (quickNeC V K n).Meets 0 (Kraken.Labels.label! "quick_defeq_ne"))
    (hq : (rmC V { regs := HHD.regs, res := resOB }
      (fun x fe e => quickDefEqHF2 (K fe n e) x.d x.a x.b) n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    (pw : EnvV → Handle → RM (Option PropWhen))
    (hPI : ∀ e k fe, PI k fe = PropIrrel.propIrrelP pw e k fe)
    (hhd : ∀ fe (σ : RState) a h, Red.appFnS σ.store a = some h → pw fe a σ = pw fe h σ)
    {nd : Nat} (hpw : (PropIrrel.propPwF V pw nd).Meets 0 (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ cStackSlack)
    (hpiA : (armC V K ProofIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (hld : (lazyDelta2C V K LR n).Meets 0 (Kraken.Labels.label! "lazy_delta"))
    (hpp : (armC V K (fun e k fe => M3c.defeqProjPairGHF2 k fe (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_proj_pair"))
    (hst : (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck"))
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (hsi : (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel")) :
    (lazyNeC V K PI LDS LR n).Meets 0 (Kraken.Labels.label! "defeq_lazy") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [lazyNeC, armNeC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K PI LDS LR n x R ra t).runs_label
    (lazy_regions V K PI LDS LR hk hk2 n hn1 hK W hV hKC hqne hq pw hPI hhd hpw hnd hpiA hld hpp hst hrefl hsi x hargs.2.2.1.2
      (Nat.lt_of_le_of_lt (Nat.le_trans hargs.2.2.2.2.1 (Nat.min_le_right _ _)) (by decide)) R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem defeq_lazy_meets {k : Nat} (hk : XInfixAt code k) {k2 : Nat} (hk2 : XInfixAt TwoTypes.code k2) (n : Nat) (hn1 : 1 ≤ n)
    (hK : KnotMeets V K n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hKC : WcSlot K)
    (hqne : (quickNeC V K n).Meets 0 (Kraken.Labels.label! "quick_defeq_ne"))
    (hq : (rmC V { regs := HHD.regs, res := resOB }
      (fun x fe e => quickDefEqHF2 (K fe n e) x.d x.a x.b) n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    {nd : Nat} (hpw : (PropIrrel.propPwF V (fun fe a => M3c.proofPWLHF2 fe a) nd).Meets 0
      (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ cStackSlack)
    (hpiA : (armC V K ProofIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (hld : (lazyDelta2C V K LR n).Meets 0 (Kraken.Labels.label! "lazy_delta"))
    (hpp : (armC V K (fun e k fe => M3c.defeqProjPairGHF2 k fe (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_proj_pair"))
    (hst : (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck"))
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (hsi : (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel")) :
    (lazyNeC V K (fun k fe => M3c.propIrrelSHF2 k fe) LDS LR n).Meets 0 (Kraken.Labels.label! "defeq_lazy") :=
  defeqLazy_meets_code V K (fun k fe => M3c.propIrrelSHF2 k fe) LDS LR hk hk2 n hn1 hK W hV hKC hqne hq
    (fun fe a => M3c.proofPWLHF2 fe a) ConLecheX86.F2.Prove.F7.DefeqLazy.propIrrelSH_at (fun _ _ _ _ h => ConLecheX86.F2.Prove.F7.proofPW_head h) hpw hnd hpiA hld hpp hst hrefl hsi

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
