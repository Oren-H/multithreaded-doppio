import ConLecheX86.F2.Prove.Head.ProjRun
import ConLecheX86.F2.Prove.Head.ProjEntry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig LiveE resOH resH KnotWords cStackSlack fuelTop)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)

/-- The callees of `wm_proj` meet their contracts: `ng`, `npu`, `npl`, `ns`, `nr` the stack that they ask for. -/
structure PjCallees (ng npu npl ns nr n m : Nat) : Prop where
  get : (Whnf.getC (KView.withEnv W) (fun fe e => probeU fe e .whnf) ng).Meets 0 (Kraken.Labels.label! "kr_x_get")
  put : (Whnf.putC (KView.withEnv W) (fun fe e => putUMF2 L fe e .whnf) npu).Meets 0 (Kraken.Labels.label! "kr_x_put")
  lazy : (ConLecheX86.Hand.Prove.F7.ProjLazy.plC W K L npl m).Meets 0 (Kraken.Labels.label! "proj_lazy")
  seen : (seenK W K C ns n).Meets 0 (Kraken.Labels.label! "kr_x_seen_by")
  whnf : (whnfC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf")
  field : (rpC (KView.withEnv W) K m).Meets 0 (Kraken.Labels.label! "reduce_proj")
  ngL : ng + 48 ≤ cStackSlack
  npuL : npu + 48 ≤ cStackSlack
  nplL : npl + 48 ≤ cStackSlack
  nsL : ns + 48 ≤ cStackSlack
  nrL : nr + 48 ≤ cStackSlack
  /-- the machine's walk for levels and values is `inst_lr`'s model -/
  lr_ : ∀ fe e k, (C fe e k).lr = ConLecheX86.F2.Prove.F7.InstLr.lrH fe

/-- **`wm_proj` meets its contract** at the bound `m`, from `wm_run`'s at the same bound. -/
theorem wm_proj_meets {k : Nat} (hk : XInfixAt WmCode.code_wm_proj k) {ng npu npl ns nr n m : Nat} (hmn : m ≤ n) (hKv : Pj.KvLaw W)
    (H : PjCallees L W K C ng npu npl ns nr n m) (hrun : (wmRunC L W K C nr n m).Meets 0 (Kraken.Labels.label! "wm_run")) (np : Nat) :
    (wmProjC L W K C np n m).Meets 0 (Kraken.Labels.label! "wm_proj") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hmem' : t.dmem ⊨ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((KCells (KView.withEnv W) y.S y.B y.x ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
        ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) := by
    refine SepProp.Satisfies.mono ?_ hmem
    show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((KCells (KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ SepProp.emp ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) ⊢ _
    rw [Spine.knotWords_unf, memRegion_zero]
    xent
  exact (Pj.pcuts L W K C np n m y R ra t).runs_label (fun
      | .entry => Pj.r_entry L W K C hk np n m ng H.ngL y R ra t H.get
      | .lvl σ x φ cur => Pj.r_lvl L W K C hk np n m y R ra t σ x φ cur
      | .lvh σ x φ h => Pj.r_lvh L W K C hk np n m npl H.nplL hKv y R ra t H.lazy H.lr_ σ x φ h
      | .run σ x φ => Pj.r_run L W K C hk np n m ns nr npu H.nsL H.nrL H.npuL y R ra t H.seen hrun H.put σ x φ
      | .old σ x φ => Pj.r_old L W K C hk np n m hmn y R ra t H.whnf σ x φ
      | .field σ x φ v => Pj.r_field L W K C hk np n m y R ra t H.field σ x φ v
      | .ret σ x φ v => Pj.r_ret L W K C hk np n m y R ra t σ x φ v) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem'

/-- The code of `wm_proj` in the file's. -/
theorem proj_at {k : Nat} (hk : XInfixAt WmCode.code k) : ∃ k', XInfixAt WmCode.code_wm_proj k' :=
  ⟨_, infix_append_right (infix_append_right (infix_append_right (infix_append_right (infix_append_right (infix_append_right hk)))))⟩

end ConLecheX86.F2.Prove.Head
