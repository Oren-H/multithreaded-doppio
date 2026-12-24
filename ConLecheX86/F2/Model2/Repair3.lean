module

public import ConLecheX86.F2.Model2.Copy3
public import ConLecheX86.M4a.Front
public import ConLecheX86.M3k.Levels
public import ConLecheX86.M4a.FrontPacked
public import ConLecheX86.M4b.Proof.Rerun
public import ConLecheX86.M4b.Proof.StructInstall
public import ConLecheX86.M4b.Proof.GenRec
public import ConLecheX86.M4b.Proof.BlockTail
public import ConLecheX86.M6.InlineMk
import all ConLecheX86.M4b.Proof.BlockTail

@[expose] public section

set_option autoImplicit false

/-! ## M3k `Levels` -/

namespace ConLecheX86.Link
open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV}

end ConLecheX86.Link

/-! ## M4a `FrontPacked` -/

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin ConLecheX86.Model.Arms

end ConLecheX86.Link

/-! ## M4b `Proof/StructInstall`, `Proof/GenRec`, `Proof/BlockTail` -/

namespace ConLecheX86.Link.Ind

set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

/-- `Ind.intern_found_si'` (`M4b/Proof/StructInstall`) at the second form. -/
theorem intern_found_si'F2 {s s' : σ} {v : Node} {h r : Handle}
    (hok : StateOK s) (hn : (IndCtx.store s).node? h = some v)
    (hrun : Ind.internF2 v s = .ok (r, s')) :
    r = h ∧ PStep s s' ∧ IndCtx.store s' = IndCtx.store s := by
  have hidx : (IndCtx.store s).index[v]? = some h := (hok.wf.index v h).mpr hn
  have hi : (IndCtx.store s).intern2 v = some (h, IndCtx.store s) := by
    unfold Store.intern2; rw [hidx]
  unfold Ind.internF2 at hrun
  rw [getStore_bind_si', hi] at hrun
  obtain ⟨u, s1, k1, z1⟩ := AM.bind_ok hrun
  unfold Ind.setStore at k1
  have hs1 : s1 = IndCtx.setStore s (IndCtx.store s) := AM.modify_ok k1
  obtain ⟨rfl, hs2⟩ := AM.pure_ok z1
  subst hs2 hs1
  have hst : IndCtx.store (IndCtx.setStore s (IndCtx.store s)) = IndCtx.store s :=
    (hI (σ := σ)).store_set _ _
  refine ⟨rfl, ⟨⟨by rw [hst]; exact hok.wf, by rw [hst]; exact hok.ctx⟩, by rw [hst]; exact Store.Ext.refl _,
    fun P env V hk => ?_⟩, hst⟩
  exact (hI (σ := σ)).grow hk (Kept.Grows.refl _) hok.wf

end ConLecheX86.Link.Ind

/-! ## M4b `Proof/Rerun` -/

namespace ConLecheX86.Link.Rerun

set_option linter.unusedSectionVars false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind

/-- `Rerun.intern_hit'` (`M4b/Proof/Rerun`) at the second form. -/
theorem intern_hit'F2 {st : Store} {v : Node} {h : Handle} (hf : st.index[v]? = some h) :
    st.intern2 v = some (h, st) := by
  delta Store.intern2; rw [hf]

/-- `Rerun.intern_replay_st` (`M4b/Proof/Rerun`) at the second form. -/
theorem intern_replay_stF2 {st st' T : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (h, st')) (hx : Ext st' T) (hT : T.WF) :
    T.intern2 v = some (h, T) := by
  have hn : st'.node? h = some v := by
    rcases intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
    · exact (hwf.index v h).mp hidx
    · exact addNode2_node_place st v
  exact intern_hit'F2 ((hT.index v h).mpr (hx.node? hn))

/-- `Rerun.intern_ext` (`M4b/Proof/Rerun`) at the second form. -/
theorem intern_extF2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (h, st')) : Ext st st' := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Ext.refl _
  · exact addNode2_ext hwf v

section Tier

variable {σ : Type} [IndCtx σ]

variable (hset : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
include hset

/-- `Rerun.intern_RR` (`M4b/Proof/Rerun`) at the second form. -/
theorem intern_RRF2 (v : Node) :
    RR (fun st => st.KidsOK v) (Ind.internF2 (σ := σ) v) (fun st h => st.node? h = some v) := by
  intro s s' h hwf hk hrun
  cases hi : (IndCtx.store s).intern2 v with
  | none =>
    unfold Ind.internF2 at hrun
    rw [getStore_bind, hi] at hrun
    exact absurd hrun (fun hc => fail_ok' hc)
  | some p =>
    obtain ⟨h₀, st'⟩ := p
    have key : ∀ s0 : σ, (IndCtx.store s0).intern2 v = some (h₀, st') →
        Ind.internF2 v s0 = .ok (h₀, IndCtx.setStore s0 st') := by
      intro s0 hi0
      unfold Ind.internF2
      rw [getStore_bind, hi0]
      rfl
    rw [key s hi] at hrun
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj hrun)
    subst e1 e2
    obtain ⟨hwf', hx, hn, -⟩ := intern2_spec hwf hk hi
    refine ⟨by rw [hset]; exact hwf', by rw [hset]; exact hx, by rw [hset]; exact hn,
      fun s3 hx3 hwf3 => ?_⟩
    rw [hset] at hx3
    have hi3 := intern_replay_stF2 hwf hi hx3 hwf3
    have key3 : Ind.internF2 v s3 = .ok (h₀, IndCtx.setStore s3 (IndCtx.store s3)) := by
      unfold Ind.internF2
      rw [getStore_bind, hi3]
      rfl
    exact ⟨_, key3, hset _ _⟩

end Tier

end ConLecheX86.Link.Rerun

/-! ## M6 `InlineMk` -/

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- `Link.intern_of_node` (`M6/InlineMk`) at the second form. -/
theorem intern_of_nodeF2 {st : Store} (hwf : st.WF) {v : Node} {h : Handle} (hn : st.node? h = some v) :
    st.intern2 v = some (h, st) := by
  unfold Store.intern2
  rw [(hwf.index v h).mpr hn]

end ConLecheX86.Link

namespace ConLecheX86.Link
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Builtin ConLecheX86.Model.Pins

section
variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

end

end ConLecheX86.Link
