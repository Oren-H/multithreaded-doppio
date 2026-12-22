module

public import ConLecheX86.F2.Model2.Copy1
public import ConLecheX86.M3k.Levels
public import ConLecheX86.M3a.SharedLink
public import ConLecheX86.M3b.Hyp
public import ConLecheX86.M3a.IotaPartsLink
public import ConLecheX86.M3a.RedLink
public import ConLecheX86.M3c.Link.Base
public import ConLecheX86.M3c.Link.Readers
public import ConLecheX86.M3c.Link.Whnf
public import ConLecheX86.M3c.Link.Lazy
public import ConLecheX86.M3c.Link.Certs
public import ConLecheX86.M4a.Front
public import ConLecheX86.M4a.NatPinsLink
public import ConLecheX86.M4b.Proof.StructParts
public import ConLecheX86.M4b.Proof.SumInstall
public import ConLecheX86.M4b.Proof.PosWalks
public import ConLecheX86.M4b.Proof.BlockShape
public import ConLecheX86.M4b.Proof.Install
public import ConLecheX86.M4b.Proof.Positivity
public import ConLecheX86.M4b.Proof.BlockInstall
public import ConLecheX86.M4b.Proof.RecCheck
public import ConLecheX86.M4b.Proof.GenRec
public import ConLecheX86.M4b.Proof.StreamRecs
public import ConLecheX86.M4b.Proof.BlockTail
public import ConLecheX86.M4b.Proof.IotaRead
public import ConLecheX86.M4b.Proof.Facts.ExprOps
public import ConLecheX86.M4b.Proof.Facts.Run
public import ConLecheX86.M4b.Proof.Facts.Specs
public import ConLecheX86.M4b.Proof.Facts.Rel
public import ConLecheX86.M5.Grows
import all ConLecheX86.M4b.Proof.BlockInstall
import all ConLecheX86.M4b.Proof.BlockTail
import all ConLecheX86.M4b.Proof.IotaRead
public meta import Lean

@[expose] public section

set_option autoImplicit false

/-! ## M3k `Levels` -/

namespace ConLecheX86.Link
open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

section
variable {P env : Env} {fe : EnvV}

/-- `internLH_spec` (M3k `Levels`) at the second form. -/
theorem internLH_specF2 {v : NodeL} {s s' : RState} {h : Handle} (hk : KOK P env fe s)
    (hkid : s.store.KidsOK (.l v)) (hr : internLHF2 v s = .ok (h, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ s'.store.node? h = some (.l v) := by
  obtain ⟨st', hi, rfl⟩ := internLH_okF2 hr
  obtain ⟨hwf', -, hN, -⟩ := intern2_spec hk.wf hkid hi
  exact ⟨hk.grow hwf' (Kept.intern_growsF2 hk.wf hkid hi), Kept.intern_growsF2 hk.wf hkid hi, hN⟩

end

namespace IP
variable {P env : Env} {fe : EnvV}

/-- `IP.intern_runs` (M3a `IotaPartsLink`) at the second form. -/
theorem intern_runsF2 {s₀ : RState} {v : Node} (hs : KOKL P env fe s₀) (hk : s₀.store.KidsOK v) :
    RunsA P env fe s₀ (Red.runW (fun st => st.intern2 v))
      (fun st h => s₀.store.intern2 v = some (h, st)) := by
  intro r s' hr
  obtain ⟨st', hi, rfl⟩ := runW_ok.mp hr
  obtain ⟨hwf', hx, -, -⟩ := intern2_spec hs.wf hk hi
  exact ⟨hs.grow hwf' (Kept.intern_growsF2 hs.wf hk hi), hx, hi⟩

end IP

end ConLecheX86.Link

/-! ## M3b `Hyp` -/

namespace ConLecheX86.Link
open ConLeche ConLecheX86.Model

section
variable {P env : Env} {fe : EnvV}

/-- `intern_runs` (M3b `Hyp`) at the second form. -/
theorem intern_runsF2 {s₀ : RState} (hs : KOKL P env fe s₀) {v : Node} (hk : s₀.store.KidsOK v) :
    Runs P env fe s₀ (liftW (·.intern2 v)) (fun st h => st.node? h = some v) := by
  intro r s' h
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp h
  obtain ⟨hwf, hx, hn, -⟩ := intern2_spec hs.wf hk hi
  exact ⟨KOKL.grow hs hwf (Kept.intern_growsF2 hs.wf hk hi), hx, hn⟩

end

end ConLecheX86.Link

/-! ## M3a `SharedLink` -/

namespace ConLecheX86.Link.SharedL
open ConLeche ConLecheX86.Model ConLecheX86.Link Std.WP

variable {P env : Env} {fe : EnvV}

end ConLecheX86.Link.SharedL

/-! ## M3c `Link.Base`, `Link.Readers`, `Link.Lazy`, `Link.Certs`, `Link.Whnf` -/

namespace ConLecheX86.Link.M3c
open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {s₀ : RState}

/-- `M3c.rd_kok_intern` (`Link/Readers`) at the second form. -/
theorem rd_kok_internF2 {s : RState} {v : Node} {h : Handle} {st' : Store} (hs : KOKL P env fe s)
    (hk : s.store.KidsOK v) (hi : s.store.intern2 v = some (h, st')) :
    KOKL P env fe { s with store := st' } :=
  hs.grow (intern2_spec hs.wf hk hi).1 (Kept.intern_growsF2 hs.wf hk hi)

/-- `M3c.lazy_kok_intern` (`Link/Lazy`) at the second form. -/
theorem lazy_kok_internF2 {s : RState} {v : Node} {h : Handle} {st' : Store} (hs : KOKL P env fe s)
    (hk : s.store.KidsOK v) (hi : s.store.intern2 v = some (h, st')) :
    KOKL P env fe { s with store := st' } :=
  KOKL.grow hs (intern2_spec hs.wf hk hi).1 (Kept.intern_growsF2 hs.wf hk hi)

/-- `M3c.certs_kokl_intern` (`Link/Certs`) at the second form. -/
theorem certs_kokl_internF2 {s : RState} {v : Node} {h : Handle} {st' : Store}
    (hs : KOKL P env fe s) (hk : s.store.KidsOK v) (hi : s.store.intern2 v = some (h, st')) :
    KOKL P env fe { s with store := st' } :=
  hs.grow (intern2_spec hs.wf hk hi).1 (Kept.intern_growsF2 hs.wf hk hi)

namespace WhnfL

/-- `M3c.WhnfL.mkNatLit_runs` (`Link/Whnf`) at the second form. -/
theorem mkNatLit_runsF2 (n : Nat) (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ (mkNatLitHF2 n) (fun st h => st.decodeE h = some (.lit (.natVal n))) := by
  intro r s' hr
  unfold mkNatLitHF2 mkEF2 at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  obtain ⟨-, hX, hd⟩ := mkNatLit2_spec hs.wf hi
  exact ⟨hs.grow (intern2_spec (v := .e (.natLit n)) hs.wf trivial hi).1
    (Kept.intern_growsF2 (v := .e (.natLit n)) hs.wf trivial hi), hX, hd⟩

/-- `M3c.WhnfL.mkConst_runs` (`Link/Whnf`) at the second form. -/
theorem mkConst_runsF2 {n us : H} {N : Name} {US : List Level} (hs : KOKL P env fe s₀)
    (hn : s₀.store.decodeN n = some N) (hu : s₀.store.decodeLs us = some US) :
    Runs P env fe s₀ (mkConstHF2 n us) (fun st h => st.decodeE h = some (.const N US)) := by
  intro r s' hr
  unfold mkConstHF2 mkEF2 at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  obtain ⟨-, hX, hd⟩ := mkConst2_spec hs.wf hn hu hi
  exact ⟨hs.grow (intern2_spec hs.wf (by simp [Store.KidsOK, hn, hu]) hi).1
    (Kept.intern_growsF2 hs.wf (by simp [Store.KidsOK, hn, hu]) hi), hX, hd⟩

end WhnfL

end ConLecheX86.Link.M3c

namespace ConLecheX86.Link.Ind
open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- `Ind.intern_run'_sp` (`StructParts`) at the second form. -/
theorem intern_run'_spF2 {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : Ind.internF2 v s = .ok (h, s')) :
    (IndCtx.store s).intern2 v = some (h, IndCtx.store s') ∧ PStep s s' := by
  unfold Ind.internF2 at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hi : (IndCtx.store s).intern2 v with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h₀, st'⟩ := p
    intro h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e2 := setStore_ok' h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    subst e2
    have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', -, -, -⟩ := intern2_spec hok.wf hk hi
    exact ⟨by rw [hst], PStep.ofGrows' (Kept.intern_growsF2 hok.wf hk hi) hwf'⟩

/-- `Ind.intern_run_sum'` (`SumInstall`) at the second form. -/
theorem intern_run_sum'F2 {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern2 v = some (h, IndCtx.store s') := by
  unfold Ind.internF2 at hrun
  rw [getStore_bind_sum'] at hrun
  revert hrun
  cases hi : (IndCtx.store s).intern2 v with
  | none => intro hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some p =>
    obtain ⟨h', st'⟩ := p
    intro hrun
    obtain ⟨u, s₁, k1, z1⟩ := AM.bind_ok hrun
    have e1 : s₁ = IndCtx.setStore s st' := AM.modify_ok k1
    subst e1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hx, -⟩ := intern2_spec hok.wf hk hi
    have hg := Link.Kept.intern_growsF2 hok.wf hk hi
    refine ⟨⟨⟨by rw [hst]; exact hwf'⟩, by rw [hst]; exact hx, fun P env V hk' => ?_⟩, by rw [hst]⟩
    exact (hI (σ := σ)).grow hk' hg hwf'

/-- `Ind.intern_run'_pw` (`PosWalks`) at the second form. -/
theorem intern_run'_pwF2 {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern2 v = some (h, IndCtx.store s') := by
  unfold Ind.internF2 at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run'_pw hg
  subst s₁
  cases hi : (IndCtx.store s).intern2 v with
  | none => rw [hi] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h', st'⟩ := p
    rw [hi] at hrun
    obtain ⟨u, s₂, hset, hp⟩ := AM.bind_ok hrun
    have hs₂ : s₂ = IndCtx.setStore s st' := AM.modify_ok hset
    subst hs₂
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hp
    have hst := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hX, -, -⟩ := intern2_spec hok.wf hk hi
    refine ⟨⟨⟨by rw [hst]; exact hwf'⟩, by rw [hst]; exact hX, fun P env V hK =>
      (hI (σ := σ)).grow hK (Kept.intern_growsF2 hok.wf hk hi) hwf'⟩, by rw [hst]⟩

/-- `Ind.intern_pstep_bs'` (`BlockShape`) at the second form. -/
theorem intern_pstep_bs'F2 {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern2 v = some (h, IndCtx.store s') := by
  obtain ⟨st', hi, rfl⟩ := intern_run_bs'F2 hrun
  have hg := Kept.intern_growsF2 hok.wf hk hi
  obtain ⟨hwf', -, -, -⟩ := intern2_spec hok.wf hk hi
  refine ⟨PStep.of_grows_bs' hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hi

/-- `Ind.intern_run_in'` (`Install`) at the second form. -/
theorem intern_run_in'F2 {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : Ind.internF2 v s = .ok (h, s')) :
    (IndCtx.store s).intern2 v = some (h, IndCtx.store s') ∧ PStep s s' := by
  unfold Ind.internF2 at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok_in' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hi : (IndCtx.store s).intern2 v with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h₀, st'⟩ := p
    intro h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e2 := setStore_ok_in' h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    subst e2
    have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', -, -, -⟩ := intern2_spec hok.wf hk hi
    exact ⟨by rw [hst], PStep.ofGrows_in' (Kept.intern_growsF2 hok.wf hk hi) hwf'⟩

/-- `Ind.intern_run_pos'` (`Positivity`) at the second form. -/
theorem intern_run_pos'F2 {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern2 v = some (h, IndCtx.store s') := by
  unfold Ind.internF2 at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_pos' hg
  subst s₁
  cases hi : (IndCtx.store s).intern2 v with
  | none => rw [hi] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h', st'⟩ := p
    rw [hi] at hrun
    obtain ⟨u, s₂, hset, hp⟩ := AM.bind_ok hrun
    have hs₂ : s₂ = IndCtx.setStore s st' := AM.modify_ok hset
    subst hs₂
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hp
    have hst := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hX, -, -⟩ := intern2_spec hok.wf hk hi
    refine ⟨⟨⟨by rw [hst]; exact hwf'⟩, by rw [hst]; exact hX, fun P env V hK =>
      (hI (σ := σ)).grow hK (Kept.intern_growsF2 hok.wf hk hi) hwf'⟩, by rw [hst]⟩

/-- `Ind.intern_run_bi'` (`BlockInstall`, private there) at the second form, stated public. -/
theorem intern_run_bi'F2 {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern2 v = some (h, IndCtx.store s') := by
  unfold Ind.internF2 at hrun
  rw [getStore_bind_bi'] at hrun
  revert hrun
  cases hi : (IndCtx.store s).intern2 v with
  | none => intro hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some p =>
    obtain ⟨h', st'⟩ := p
    intro hrun
    obtain ⟨u, s₁, k1, z1⟩ := AM.bind_ok hrun
    have e1 : s₁ = IndCtx.setStore s st' := AM.modify_ok k1
    subst e1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hx, -⟩ := intern2_spec hok.wf hk hi
    have hg := Link.Kept.intern_growsF2 hok.wf hk hi
    refine ⟨⟨⟨by rw [hst]; exact hwf'⟩, by rw [hst]; exact hx, fun P env V hk' => ?_⟩, by rw [hst]⟩
    exact (hI (σ := σ)).grow hk' hg hwf'

/-- `Ind.intern_run_rc'` (`RecCheck`) at the second form. -/
theorem intern_run_rc'F2 {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern2 v = some (h, IndCtx.store s') := by
  unfold Ind.internF2 at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_rc' hg
  subst s₁
  cases hi : (IndCtx.store s).intern2 v with
  | none => rw [hi] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h', st'⟩ := p
    rw [hi] at hrun
    obtain ⟨u, s₂, hset, hp⟩ := AM.bind_ok hrun
    have hs₂ : s₂ = IndCtx.setStore s st' := AM.modify_ok hset
    subst hs₂
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hp
    have hst := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hX, -, -⟩ := intern2_spec hok.wf hk hi
    refine ⟨⟨⟨by rw [hst]; exact hwf'⟩, by rw [hst]; exact hX, fun P env V hK =>
      (hI (σ := σ)).grow hK (Kept.intern_growsF2 hok.wf hk hi) hwf'⟩, by rw [hst]⟩

/-- `Ind.intern_run_gr'` (`GenRec`) at the second form. -/
theorem intern_run_gr'F2 {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern2 v = some (h, IndCtx.store s') := by
  unfold Ind.internF2 at hrun
  rw [getStore_bind_gr'] at hrun
  revert hrun
  cases hi : (IndCtx.store s).intern2 v with
  | none => intro hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some p =>
    obtain ⟨h', st'⟩ := p
    intro hrun
    obtain ⟨u, s₁, k1, z1⟩ := AM.bind_ok hrun
    have e1 : s₁ = IndCtx.setStore s st' := AM.modify_ok k1
    subst e1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hx, -⟩ := intern2_spec hok.wf hk hi
    have hg := Link.Kept.intern_growsF2 hok.wf hk hi
    refine ⟨⟨⟨by rw [hst]; exact hwf'⟩, by rw [hst]; exact hx, fun P env V hk' => ?_⟩, by rw [hst]⟩
    exact (hI (σ := σ)).grow hk' hg hwf'

/-- `Ind.intern_run_grB'` (`GenRec`) at the second form. -/
theorem intern_run_grB'F2 {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern2 v = some (h, IndCtx.store s') := by
  unfold Ind.internF2 at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_grB' hg
  subst s₁
  cases hi : (IndCtx.store s).intern2 v with
  | none => rw [hi] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h', st'⟩ := p
    rw [hi] at hrun
    obtain ⟨u, s₂, hset, hp⟩ := AM.bind_ok hrun
    have hs₂ : s₂ = IndCtx.setStore s st' := AM.modify_ok hset
    subst hs₂
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hp
    have hst := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hX, -, -⟩ := intern2_spec hok.wf hk hi
    refine ⟨⟨⟨by rw [hst]; exact hwf'⟩, by rw [hst]; exact hX, fun P env V hK =>
      (hI (σ := σ)).grow hK (Kept.intern_growsF2 hok.wf hk hi) hwf'⟩, by rw [hst]⟩

/-- `Ind.intern_pstep_bt'` (`BlockTail`, private there) at the second form, stated public. -/
theorem intern_pstep_bt'F2 {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern2 v = some (h, IndCtx.store s') := by
  obtain ⟨st', hi, rfl⟩ := intern_run_bt'F2 hrun
  have hg := Kept.intern_growsF2 hok.wf hk hi
  obtain ⟨hwf', -, -, -⟩ := intern2_spec hok.wf hk hi
  refine ⟨PStep.of_grows_bt' hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hi

/-- `Ind.intern_run_ir'` (`IotaRead`, private there) at the second form: its statement names `IotaRead`'s private
frame `GS_ir'`, which a public statement cannot name in the module system; it is proved here privately and added under the copy's public name below. -/
private theorem intern_run_ir'F2_hand {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ (IndCtx.store s).intern2 v = some (h, IndCtx.store s') := by
  unfold Ind.internF2 at hrun
  rw [getStore_bind_ir'] at hrun
  cases hi : (IndCtx.store s).intern2 v with
  | none => rw [hi] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h', st'⟩ := p
    rw [hi] at hrun
    obtain ⟨u, s₂, hset, hp⟩ := AM.bind_ok hrun
    have hs₂ : s₂ = IndCtx.setStore s st' := AM.modify_ok hset
    subst hs₂
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hp
    have hst := (hI (σ := σ)).store_set s st'
    refine ⟨GS_ir'.of_grows (intern2_spec hok.wf hk hi).1 (Kept.intern_growsF2 hok.wf hk hi), ?_⟩
    rw [hst]

namespace SRBgrB
open ConLecheX86.Link

end SRBgrB

namespace SRB
open ConLecheX86.Link

/-- `Ind.SRB.intern_grow_sr'` (`StreamRecs`) at the second form. -/
theorem intern_grow_sr'F2 {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v)
    (hrun : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Kept.Grows (IndCtx.store s) (IndCtx.store s') ∧
      (IndCtx.store s).intern2 v = some (h, IndCtx.store s') := by
  obtain ⟨st', hi, rfl⟩ := intern_run_sr'F2 hrun
  have hwf' := (intern2_spec hok.wf hk hi).1
  have hg := Kept.intern_growsF2 hok.wf hk hi
  have e := (hI (σ := σ)).store_set s st'
  exact ⟨PStep.of_grows_sr' hwf' hg, by rw [e]; exact hg, by rw [e]; exact hi⟩

end SRB

end ConLecheX86.Link.Ind

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let ns : Lean.Name := `ConLecheX86.Link.Ind
  let some src := env.find? (Lean.mkPrivateName env (ns.str "intern_run_ir'F2_hand"))
    | throwError "intern_run_ir'F2_hand not found"
  let nn := ns.str "intern_run_ir'F2"
  let cv : Lean.ConstantVal := ⟨nn, src.levelParams, src.type⟩
  let tv : Lean.TheoremVal := ⟨cv, Lean.mkConst src.name (src.levelParams.map Lean.Level.param), [nn]⟩
  Lean.addDecl (.thmDecl tv)

/-! ## M4b `Proof/Facts`: the `Aux` intern steps -/

namespace ConLecheX86.Link.Ind.Facts
open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link Std.WP
open scoped Lean.Order

section
variable {σ : Type} [IndCtx σ] [IndLaw σ]

end

end ConLecheX86.Link.Ind.Facts

namespace ConLecheX86.Link.Ind.Facts
open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

section
variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- `Ind.Facts.RunAux.intern_step` (`Facts/Run`) at the second form. -/
theorem RunAux.intern_stepF2 {s s' : σ} {v : Node} {h : Handle}
    (hok : StateOK s) (hk : (IndCtx.store s).KidsOK v)
    (hrun : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').node? h = some v := by
  simp only [Ind.internF2, getStore, setStore, fail, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet] at hrun
  cases hi : (IndCtx.store s).intern2 v with
  | none => simp only [hi] at hrun; exact nomatch hrun
  | some p =>
    obtain ⟨h', st'⟩ := p
    simp only [hi] at hrun
    cases hrun
    have hs := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hx, hn, -⟩ := Link.intern2_spec hok.wf hk hi
    have hg := Link.Kept.intern_growsF2 hok.wf hk hi
    exact ⟨⟨⟨by rw [hs]; exact hwf'⟩, by rw [hs]; exact hx,
      fun P env V hk0 => (hI (σ := σ)).grow hk0 hg hwf'⟩, by rw [hs]; exact hn⟩

/-- `Ind.Facts.RelAux.intern_step` (`Facts/Rel`) at the second form. -/
theorem RelAux.intern_stepF2 {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hr : (Ind.internF2 v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern2 v = some (h, IndCtx.store s') := by
  obtain ⟨st', hi, rfl⟩ := ExprOpsAux.intern_okF2 hr
  have hg := Link.Kept.intern_growsF2 hok.wf hk hi
  obtain ⟨hwf', -, -, -⟩ := Link.intern2_spec hok.wf hk hi
  obtain ⟨a, b, c⟩ := ExprOpsAux.grow_frame hok hg hwf'
  rw [(hI (σ := σ)).store_set]
  exact ⟨⟨a, b, c⟩, hi⟩

end

end ConLecheX86.Link.Ind.Facts

namespace ConLecheX86.Link.Ind.Facts
open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind
open Std.WP
open scoped Lean.Order

namespace SpecsAux
variable {σ : Type} [IndCtx σ]
section Law
variable [IndLaw σ]

end Law
end SpecsAux

end ConLecheX86.Link.Ind.Facts

/-! ## M5 `Grows` -/

namespace ConLecheX86.Link.Parse
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Store
open ConLecheX86.Link.Kept

namespace Grow
open Entries

/-- `Parse.Grow.intern_step` (M5 `Grows`) at the second form. -/
theorem intern_stepF2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.intern2 v = some (h, st')) : st'.WF ∧ Kept.Grows st st' ∧ st'.Decodes h v := by
  obtain ⟨hwf', -, hv, -⟩ := intern2_spec hwf hk hi
  exact ⟨hwf', intern_growsF2 hwf hk hi, hwf'.decodes_node hv⟩

end Grow

end ConLecheX86.Link.Parse

/-! ## M4a `NatPinsLink` -/

namespace ConLecheX86.Link.NatPins
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins

/-- `NatPins.Grows.wf_ext` at the second form. -/
theorem GrowsF2.wf_ext {st st' : Store} (hg : GrowsF2 st st') : st.WF → st'.WF ∧ Ext st st' := by
  induction hg with
  | refl => intro hwf; exact ⟨hwf, Ext.refl _⟩
  | step hk hi _ ih =>
    intro hwf
    obtain ⟨hwf₁, hx₁, -⟩ := intern2_spec hwf hk hi
    obtain ⟨hwf₂, hx₂⟩ := ih hwf₁
    exact ⟨hwf₂, Ext.trans hx₁ hx₂⟩

end ConLecheX86.Link.NatPins
