import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.Tbl.BtTabLive
import ConLecheX86.Prove.F11.Blk.ReadBlockLps
import ConLecheX86.M4b.BlockShape

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7
  ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Blk.IndInstPremises

/-- **A constant entry of the view**, independent of the store: one of the overlay's, or one of the table's. -/
def ViewEntry (fe : EnvV) (ci : CInfoH) : Prop := ci ∈ fe.ovl ∨ ∃ k : Nat, fe.base.consts[k]? = some ci

/-- **Where a rule's constructor handle comes from** (`streamRulesShape`'s answer through `targetMajorOf`'s two
branches): a member's constructor, or the name of a constructor entry of the view `fe` (an outside inductive's,
through `nestContainer`; stated without the store, since the lookup there runs at a store of the middle of the
check). -/
def RuleCtorSrc (fe : EnvV) (p : BlockShape) : Prop :=
  ∀ rc ∈ p.recs, ∀ rl ∈ rc.rules,
    (∃ ms ∈ p.members, ∃ c ∈ ms.ctors, rl.ctor = c.1.name) ∨
      (∃ cv nPc nF T, ViewEntry fe (.ctorInfo cv nPc nF T) ∧ rl.ctor = cv.name)

/-- An entry of the view is found by its own name, as an entry of that name (`EnvRep.own_decl`: a table entry's
name word is its position; an overlay entry, or an earlier overlay entry of the same name, comes first). -/
theorem viewEntry_found {st : Store} {fe : EnvV} {img : StoreImg} {e : EnvImg} {ci : CInfoH}
    (hrep : EnvRep st fe img e) (h : ViewEntry fe ci) :
    ∃ c, fe.findV st ci.cv.name = some c ∧ c.cv.name = ci.cv.name := by
  have e1 : fe.findV st ci.cv.name = match fe.ovl.find? (fun c => c.cv.name == ci.cv.name) with
      | some c => some c
      | none => fe.base.findH st ci.cv.name := rfl
  rw [e1]
  cases ho : fe.ovl.find? (fun c => c.cv.name == ci.cv.name) with
  | some c =>
    refine ⟨c, rfl, ?_⟩
    have hc := List.find?_some ho
    simpa using hc
  | none =>
    rcases h with hm | ⟨k, hk⟩
    · have hc := List.find?_eq_none.mp ho ci hm
      simp at hc
    · refine ⟨ci, ?_, rfl⟩
      have e2 : fe.base.findH st ci.cv.name = match st.declOf ci.cv.name with
          | i + 1 => fe.base.consts[i]?
          | 0 => none := rfl
      dsimp only
      rw [e2, hrep.own_decl k ci hk]
      exact hk

/-- A rule's constructor is a name node: a member's by `G2.ShapeLive`'s `CVLiveN`, an outside one by the view's
table relation (`EnvOKW.rep`, `viewEntry_found`) and LIVES (`EnvOKW.lives`, `ConstLive`'s first conjunct). -/
theorem rule_ctor_name {st : Store} {fe : EnvV} {img : StoreImg} {e : EnvImg} {p : BlockShape}
    (hsl : G2.ShapeLive st p) (henv : EnvOKW fe st img e) (hsrc : RuleCtorSrc fe p) :
    ∀ rc ∈ p.recs, ∀ rl ∈ rc.rules, IsNameN st rl.ctor := by
  intro rc hrc rl hrl
  rcases hsrc rc hrc rl hrl with ⟨ms, hms, c, hc, he⟩ | ⟨cv, nPc, nF, T, hv, he⟩
  · rw [he]
    exact Tbl.TabLiveB.isNameN_of_decodeN ((hsl.1 ms hms).2.2 c hc).2.1
  · rw [he]
    obtain ⟨c, hf, hn⟩ := viewEntry_found henv.rep hv
    have hl : IsNameN st c.cv.name := (henv.lives _ c hf).1
    rw [hn] at hl
    exact hl

theorem inst_new_premises (I : IndCtx RState) {nPd : Nat} {block : List CInfoH} {s s' : RState}
    {p : BlockShape} {fe : EnvV} {img : StoreImg} {e : EnvImg} {σ3 : RState}
    (hM : readBlock nPd block s = .ok (.ok p, s'))
    (hsl : G2.ShapeLive σ3.store p) (henv : EnvOKW fe σ3.store img e) (hsrc : RuleCtorSrc fe p) :
    (∀ rc ∈ p.recs, ∀ rl ∈ rc.rules, IsNameN σ3.store rl.ctor) ∧
      (∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) :=
  ⟨rule_ctor_name hsl henv hsrc, ReadBlockLps.readBlock_lps hM⟩

end ConLecheX86.Prove.F11.Blk.IndInstPremises
