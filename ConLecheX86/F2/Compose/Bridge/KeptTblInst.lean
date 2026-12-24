import ConLecheX86.Hand.Kept.ImView
import ConLecheX86.Prove.Env.BlockView
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Prove.Env.Step
import ConLecheX86.M1.LinkIntern
import ConLecheX86.M2.Meta

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Compose.Bridge.KeptTblInst

open ConLecheX86.F2.Prove.Kept.MemoTable (TblImg TblOK KeptTblOK)

/-- **One install** of a constant whose name was not declared: the clause at the table and the store it leaves. -/
theorem keptTblOK_instStep {E : EnvT} {wk : Wk} {σ : RState} {m : TblImg} {c : CInfoH}
    (h : KeptTblOK (EnvV.ofT E wk) σ m) (hwf : σ.store.WF) (hun : σ.store.declOf c.cv.name = 0) :
    KeptTblOK (EnvV.ofT (Block.instStep wk (σ.store, E) c).2 wk)
      { σ with store := (Block.instStep wk (σ.store, E) c).1 } m := by
  have hx1 : σ.store.Ext (E.pushConst σ.store c).1 := ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩
  have hwf1 : (E.pushConst σ.store c).1.WF := ConLecheX86.Link.setDecl_WF hwf c.cv.name (E.consts.size + 1)
  have h1 : KeptTblOK (EnvV.ofT (E.pushConst σ.store c).2 wk) { σ with store := (E.pushConst σ.store c).1 } m :=
    ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK.install (c := c) h hun
      (ConLecheX86.F2.Prove.Kept.MemoTable.TblOK.ext h.tbl hwf hx1)
  unfold Block.instStep
  split
  · refine ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK.ext (σ := { σ with store := (E.pushConst σ.store c).1 })
      h1 hwf1 ?_ ?_
    · exact ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩
    · rfl
  · exact h1

/-- The store one install leaves is well formed when the old one is (it writes a name word and the literal bits). -/
theorem instStep_WF {wk : Wk} {st : Store} {E : EnvT} {c : CInfoH} (hwf : st.WF) :
    (Block.instStep wk (st, E) c).1.WF := by
  have h1 : (E.pushConst st c).1.WF := ConLecheX86.Link.setDecl_WF hwf c.cv.name (E.consts.size + 1)
  unfold Block.instStep
  split
  · refine ConLecheX86.Link.Kept.meta_WF h1 ?_
    rfl
  · exact h1

/-- The rest of a block stays undeclared after the install of its head (the names are pairwise distinct). -/
theorem fresh_instStep {wk : Wk} {st : Store} {E : EnvT} {c : CInfoH} {L : List CInfoH}
    (hfr : Block.Fresh st (c :: L)) : Block.Fresh (Block.instStep wk (st, E) c).1 L := by
  have hx : st.Ext (Block.instStep wk (st, E) c).1 := by
    unfold Block.instStep
    split
    · exact ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩
    · exact ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩
  have hdl : (Block.instStep wk (st, E) c).1.decl = (st.setDecl c.cv.name (E.consts.size + 1)).decl := by
    unfold Block.instStep
    split <;> rfl
  have hnd := hfr.nodup
  simp only [List.map_cons, List.nodup_cons] at hnd
  refine ⟨fun c' hc' => ?_, hnd.2, fun c' hc' => ?_⟩
  · obtain ⟨v, hv⟩ := hfr.names c' (by simp [hc'])
    exact ⟨v, hx.node? hv⟩
  · rw [ConLecheX86.Prove.Env.declOf_eq hdl, ConLecheX86.Prove.Env.declOf_setDecl]
    have hne : c'.cv.name ≠ c.cv.name := fun he => hnd.1 (List.mem_map.mpr ⟨c', hc', he⟩)
    simp only [hne, ↓reduceIte]
    exact hfr.undecl c' (by simp [hc'])

/-- **A block's installs**: the clause at the table and the store `Block.instAll` leaves. -/
theorem keptTblOK_instAll (wk : Wk) :
    ∀ (L : List CInfoH) {E : EnvT} {σ : RState} {m : TblImg},
      σ.store.WF → Block.Fresh σ.store L → KeptTblOK (EnvV.ofT E wk) σ m →
      KeptTblOK (EnvV.ofT (Block.instAll wk L (σ.store, E)).2 wk)
        { σ with store := (Block.instAll wk L (σ.store, E)).1 } m
  | [], _, _, _, _, _, h => h
  | c :: L, E, σ, m, hwf, hfr, h => by
    have h1 := keptTblOK_instStep (c := c) h hwf (hfr.undecl c (by simp))
    exact keptTblOK_instAll wk L (E := (Block.instStep wk (σ.store, E) c).2)
      (σ := { σ with store := (Block.instStep wk (σ.store, E) c).1 }) (instStep_WF hwf) (fresh_instStep hfr) h1

/-- **The table after a block** (`Block.envAfter`: the installs, then the appended tables), at any view on it. -/
theorem keptTblOK_envAfter {wk : Wk} {L : List CInfoH} {Q : List ProjTableH} {E : EnvT} {fe : EnvV} {σ : RState}
    {m : TblImg} (hwf : σ.store.WF) (hfr : Block.Fresh σ.store L) (h : KeptTblOK (EnvV.ofT E wk) σ m)
    (hb : fe.base = Block.envAfter wk σ.store E L Q) :
    KeptTblOK fe { σ with store := (Block.instAll wk L (σ.store, E)).1 } m := by
  have h2 := ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK.tables Q (keptTblOK_instAll wk L hwf hfr h)
  refine ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK.view ?_ h2
  exact hb

/-- **One install at any views**: the old view's table is `E`, the new view's table is the one the install leaves. -/
theorem keptTblOK_instStep_view {E : EnvT} {wk : Wk} {fe fe' : EnvV} {σ : RState} {m : TblImg} {c : CInfoH}
    (h : KeptTblOK fe σ m) (hwf : σ.store.WF) (hun : σ.store.declOf c.cv.name = 0) (hb : fe.base = E)
    (hb' : fe'.base = (Block.instStep wk (σ.store, E) c).2) :
    KeptTblOK fe' { σ with store := (Block.instStep wk (σ.store, E) c).1 } m := by
  have h0 : KeptTblOK (EnvV.ofT E wk) σ m := by
    refine ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK.view ?_ h
    exact hb.symm
  have h2 := keptTblOK_instStep (c := c) h0 hwf hun
  refine ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK.view ?_ h2
  exact hb'

end ConLecheX86.F2.Compose.Bridge.KeptTblInst
