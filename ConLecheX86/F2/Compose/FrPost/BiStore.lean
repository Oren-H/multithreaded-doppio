import ConLecheX86.Compose.FrPost.BiStore
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Compose.Bridge.FrPreGhost
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin (PinsOK)

namespace ConLecheX86.F2.Compose.FrPost

/-! ## `hbools` -/

/-- **From bi_init's run to the view `PinsOK`**. -/
theorem biStore_pinsOK {r0 rN : BiSt} {hs : List (BitVec 32)} (hC : r0.st.ctx = []) (hwf : r0.st.WF) (hF : FRel r0.st r0.flags [])
    (hrun : runStepsF2 biStrs biSteps r0 = some rN)
    (hH : hs.length = cBIH ∧ ∀ i h, rN.H i = some h → (hs.getD i 0).toNat = h) : PinsOK rN.st hs := by
  obtain ⟨g, hg, hgH⟩ := ConLecheX86.Prove.View.biGhost_run
  have hR0 : Rel r0.st r0.H emptyG := fun _ _ h => by simp [emptyG] at h
  obtain ⟨-, hG, hR, -⟩ := runSteps_specF2 (g := ⟨emptyG, []⟩) hC hwf hR0 hF hrun hg
  refine (ConLecheX86.Prove.View.biSlotsOK_iff_pins (hG.ext.ctx.trans hC)).mp ⟨hH.1, fun i v hv => ?_⟩
  rw [← hgH] at hv
  obtain ⟨h, hh, hd⟩ := hR i v hv
  rw [hH.2 i h hh]
  exact hd

/-- **The pinned table run from the empty slots is `biInitTF2`**. -/
theorem biStore_biInitT {st : Store} {r : BiSt} (hctx : st.ctx = []) (hwf : st.WF)
    (hr : runStepsF2 biStrs biSteps ⟨st, emptyH, []⟩ = some r) :
    ∃ o : BiOut, biInitTF2 st = some (o, r.st) ∧ o.H = r.H ∧ o.flags = r.flags := by
  have hT := ConLecheX86.Link.biTable_ok
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hT
  obtain ⟨g, hg, v, hv, rfl, -⟩ := hT
  obtain ⟨-, -, hR, -⟩ := ConLecheX86.Link.runSteps_specF2 (r := ⟨st, emptyH, []⟩)
    (g := ⟨ConLecheX86.Link.emptyG, []⟩) hctx hwf (ConLecheX86.Link.rel_empty st) (by simp [ConLecheX86.Link.FRel]) hr hg
  obtain ⟨wk, hwk, -⟩ := ConLecheX86.Link.wkOfH_spec hR hv rfl
  exact ⟨⟨r.H, r.flags, wk⟩, by simp [biInitTF2, hr, hwk], rfl, rfl⟩

/-- **The pinned table run grows the store**. -/
theorem biStore_run_grows {st : Store} {r : BiSt} (hctx : st.ctx = []) (hwf : st.WF)
    (hr : runStepsF2 biStrs biSteps ⟨st, emptyH, []⟩ = some r) :
    r.st.WF ∧ ConLecheX86.Link.Kept.Grows st r.st := by
  have hT := ConLecheX86.Link.biTable_ok
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hT
  obtain ⟨g, hg, -⟩ := hT
  have h := ConLecheX86.Link.runSteps_specF2 (r := ⟨st, emptyH, []⟩) (g := ⟨ConLecheX86.Link.emptyG, []⟩) hctx hwf
    (ConLecheX86.Link.rel_empty st) (by simp [ConLecheX86.Link.FRel]) hr hg
  exact ⟨h.1, h.2.1⟩

/-! ## `henv` -/

/-- **An environment for a store grown from the second form's empty one**: `Env.empty` meets `EnvOK`
against the empty table and `Store.ResOK`. -/
theorem biStore_env_of_grows {cap : Nat} {st : Store} (wk : Wk)
    (hg : ConLecheX86.Link.Kept.Grows (Store.empty2 cap) st) :
    ∃ env : ConLeche.Env, EnvOK st (EnvV.ofT EnvT.empty wk).base env ∧
      ConLecheX86.Model.Store.ResOK env st := by
  have hok0 : EnvOK (Store.empty2 cap) EnvT.empty Env.empty := envOK_empty rfl rfl rfl
  refine ⟨Env.empty, ?_, hg.res Env.empty (ConLecheX86.Link.Kept.ResOK.emptyF2 Env.empty cap)
    (ConLecheX86.Link.Kept.EnvOK.declRes hok0) (ConLecheX86.Link.Kept.EnvOK.litRes hok0)⟩
  exact envOK_empty (by rw [hg.decl]; rfl) (by rw [hg.natRes]; rfl) (by rw [hg.strRes]; rfl)

section Top

end Top

end ConLecheX86.F2.Compose.FrPost
