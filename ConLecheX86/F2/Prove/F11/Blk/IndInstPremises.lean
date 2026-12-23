import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.Tbl.BtTabLive
import ConLecheX86.Prove.F11.Blk.ReadBlockLps
import ConLecheX86.M4b.BlockShape
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.F11.Blk.IndInstPremises

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
  ConLecheX86.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Blk.IndInstPremises
open_if_ns ConLecheX86.Prove.F11.Blk.IndInstPremises
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

/-- An entry of the view is found by its own name, as an entry of that name (`EnvRep.own_decl`: a table entry's
name word is its position; an overlay entry, or an earlier overlay entry of the same name, comes first). -/
theorem viewEntry_found {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {ci : CInfoH}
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
theorem rule_ctor_name {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {p : BlockShape}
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

end ConLecheX86.F2.Prove.F11.Blk.IndInstPremises
