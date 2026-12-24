import ConLecheX86.Prove.F11.ExtKeep.NestAnchRead
import ConLecheX86.Prove.F11.ExtKeep.Replace
import ConLecheX86.F2.Prove.F11.ExtKeep.Replace
import ConLecheX86.Prove.F11.ExtKeep.NestWalk
import ConLecheX86.F2.Prove.F11.ExtKeep.NestWalk
import ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.Prove.F11.ExtKeep.NestWalk
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.NestWalk
namespace ConLecheX86.F2.Prove.F11.ExtKeep.NestAnchRead
open_if_ns ConLecheX86.Prove.F11.ExtKeep.NestAnchRead
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.ExtKeep

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.DKA
open ConLecheX86.Prove.F11.ExtKeep.Replace
open ConLecheX86.Prove.F11.ExtKeep.NestWalk

variable (T : TierI)

/-! ## 0. `LiveE`, and the two ways to get it -/

/-! ## 1. The two runs that make a node: the view and the intern -/

/-- `Ind.view` answers the store's own view and leaves the state. -/
theorem viewX_ok {σ σ' : RState} {h : Handle} {v : NodeE}
    (hrun : (@Ind.view RState T.I h) σ = .ok (v, σ')) :
    σ' = σ ∧ σ.store.viewE? h = some v := by
  unfold Ind.view at hrun
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok hrun
  obtain ⟨e1, e2⟩ := DKA.dkA_getStore_ok T h1
  subst e1; subst σ1
  revert h2
  cases hv : σ.store.viewE? h with
  | none => intro h2; exact nomatch h2
  | some w =>
    intro h2
    obtain ⟨e1, e2⟩ := dkA_pure_ok h2
    subst e1
    exact ⟨e2, rfl⟩

/-- **An intern, as a run of the tier's monad**: it extends the store, and its answer HOLDS the node interned
(`intern_node`, which needs `StOK` and not `Store.WF`). -/
theorem internX_node {v : Node} {σ σ' : RState} {r : Handle} (hok : StOK σ.store)
    (hrun : (@Ind.internF2 RState T.I v) σ = .ok (r, σ')) :
    ExtTop σ.store σ'.store ∧ σ'.store.node? r = some v := by
  unfold Ind.internF2 at hrun
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok hrun
  obtain ⟨e1, e2⟩ := DKA.dkA_getStore_ok T h1
  subst e1; subst σ1
  revert h2
  cases hfs : σ.store.intern2 v with
  | none => intro h2; exact nomatch h2
  | some q =>
    obtain ⟨a, st'⟩ := q
    intro h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e3 := DKA.dkA_setStore_ok T h3
    obtain ⟨rfl, e4⟩ := dkA_pure_ok h4
    subst e4; subst e3
    exact ⟨intern_extTop hfs, ConLecheX86.F2.Prove.F11.ExtKeep.intern_node hok hfs⟩

/-- An expression intern's answer is live at the store it answers. -/
theorem internEX_live {v : NodeE} {σ σ' : RState} {r : Handle} (hok : StOK σ.store)
    (hrun : (@internEF2 RState T.I v) σ = .ok (r, σ')) :
    ExtTop σ.store σ'.store ∧ LiveE σ'.store r := by
  obtain ⟨hx, hn⟩ := internX_node T hok hrun
  exact ⟨hx, liveE_of_node hn⟩

/-! ## 2. `mkAppN`'s answer is live -/

/-- **An application built by `mkAppN` is live**: each step interns, so the answer is either the head itself or
the last intern's node. -/
theorem mkAppN_live : ∀ (as : List Handle) (f : Handle) {σ σ' : RState} {r : Handle},
    StOK σ.store → LiveE σ.store f →
    (@mkAppNF2 RState T.I f as) σ = .ok (r, σ') → LiveE σ'.store r := by
  intro as
  induction as with
  | nil =>
    intro f σ σ' r hok hf hrun
    (first | rw [@mkAppNF2.eq_1 RState T.I] at hrun | rw [@mkAppNF2.eq_2 RState T.I] at hrun | rw [@mkAppNF2.eq_3 RState T.I] at hrun | rw [@mkAppNF2.eq_4 RState T.I] at hrun | rw [@mkAppNF2.eq_5 RState T.I] at hrun | rw [@mkAppNF2.eq_6 RState T.I] at hrun | rw [mkAppNF2] at hrun)
    obtain ⟨rfl, rfl⟩ := dkA_pure_ok hrun
    exact hf
  | cons a as ih =>
    intro f σ σ' r hok hf hrun
    (first | rw [@mkAppNF2.eq_1 RState T.I] at hrun | rw [@mkAppNF2.eq_2 RState T.I] at hrun | rw [@mkAppNF2.eq_3 RState T.I] at hrun | rw [@mkAppNF2.eq_4 RState T.I] at hrun | rw [@mkAppNF2.eq_5 RState T.I] at hrun | rw [@mkAppNF2.eq_6 RState T.I] at hrun | rw [mkAppNF2] at hrun)
    obtain ⟨g, σ1, h1, h2⟩ := dkA_bind_ok hrun
    obtain ⟨hx1, hg⟩ := internEX_live T hok h1
    exact ih g (hx1.stOK hok) hg h2

/-! ## 3. The read-back of the holes: every answer is live -/

theorem nestHoleImg_live : ∀ (n : Nat) (ctx : NestCtx) (prog : List NestHole) (i : Nat)
    {σ σ' : RState} {r : Handle}, StOK σ.store →
    (@nestHoleImgF2 RState T.I ctx prog n i) σ = .ok (some r, σ') → LiveE σ'.store r := by
  intro n
  induction n with
  | zero =>
    intro ctx prog i σ σ' r hok hrun
    unfold nestHoleImgF2 at hrun
    revert hrun
    split
    · intro hrun
      obtain ⟨hd, σ1, h1, h2⟩ := dkA_bind_ok hrun
      obtain ⟨hx1, hhd⟩ := internEX_live T hok h1
      obtain ⟨q, σ2, h3, h4⟩ := dkA_bind_ok h2
      have hq : LiveE σ2.store q := mkAppN_live T ctx.params hd (hx1.stOK hok) hhd h3
      obtain ⟨e5, rfl⟩ := dkA_pure_ok h4
      rw [Option.some.inj e5]; exact hq
    · intro hrun
      obtain ⟨e5, rfl⟩ := dkA_pure_ok hrun
      exact absurd e5 (by simp)
  | succ n ih =>
    intro ctx prog i σ σ' r hok hrun
    unfold nestHoleImgF2 at hrun
    revert hrun
    split
    · intro hrun
      obtain ⟨ds, σ1, h1, h2⟩ := dkA_bind_ok hrun
      have hx1 : ExtTop σ.store σ1.store :=
        dkx_mapM (fun x => Replace.dkx_replaceFVars T (.holeImg ctx prog n) x) _ σ ds σ1 h1
      obtain ⟨hd, σ2, h3, h4⟩ := dkA_bind_ok h2
      obtain ⟨hx2, hhd⟩ := internEX_live T (hx1.stOK hok) h3
      obtain ⟨q, σ3, h5, h6⟩ := dkA_bind_ok h4
      have hq : LiveE σ3.store q :=
        mkAppN_live T ds hd (hx2.stOK (hx1.stOK hok)) hhd h5
      obtain ⟨e7, rfl⟩ := dkA_pure_ok h6
      rw [Option.some.inj e7]; exact hq
    · intro hrun
      exact ih ctx prog i hok hrun

/-- `fvMapAt` at a hole map answers a live handle. -/
theorem fvMapAt_holeImg_live {ctx : NestCtx} {prog : List NestHole} {n i : Nat}
    {σ σ' : RState} {r : Handle} (hok : StOK σ.store)
    (hrun : (@fvMapAtF2 RState T.I (.holeImg ctx prog n) i) σ = .ok (some r, σ')) :
    LiveE σ'.store r := by
  unfold fvMapAtF2 at hrun
  exact nestHoleImg_live T n ctx prog i hok hrun

/-! ## 4. The memo, and the walk -/

/-- **PART A, the walk**: every answer of `replaceFVarsGo` at a hole map is live at the store the walk ends in,
and the memo it hands on still holds only live values. No `Store.WF`, nothing about the input. -/
theorem replaceFVarsGo_holeImg_live (ctx : NestCtx) (prog : List NestHole) (n : Nat) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle) {σ σ' : RState}
      {r : Handle} {m' : Std.HashMap Handle Handle}, StOK σ.store → MemoLive σ.store memo →
      (@replaceFVarsGoF2 RState T.I (.holeImg ctx prog n) memo fuel h) σ = .ok ((r, m'), σ') →
      LiveE σ'.store r ∧ MemoLive σ'.store m' := by
  intro fuel
  induction fuel with
  | zero =>
    intro memo h σ σ' r m' hok hm hrun
    unfold replaceFVarsGoF2 at hrun
    exact nomatch hrun
  | succ fuel ih =>
    intro memo h σ σ' r m' hok hm hrun
    unfold replaceFVarsGoF2 at hrun
    obtain ⟨v, σ1, h1, h2⟩ := dkA_bind_ok hrun
    obtain ⟨e1, hv⟩ := viewX_ok T h1
    rw [e1] at h2
    have hlh : LiveE σ.store h := liveE_of_view hv
    cases v with
    | bvar _ =>
      obtain ⟨e, rfl⟩ := dkA_pure_ok h2
      injection e with ea eb
      subst ea; subst eb
      exact ⟨hlh, hm⟩
    | sort _ =>
      obtain ⟨e, rfl⟩ := dkA_pure_ok h2
      injection e with ea eb
      subst ea; subst eb
      exact ⟨hlh, hm⟩
    | natLit _ =>
      obtain ⟨e, rfl⟩ := dkA_pure_ok h2
      injection e with ea eb
      subst ea; subst eb
      exact ⟨hlh, hm⟩
    | strLit _ =>
      obtain ⟨e, rfl⟩ := dkA_pure_ok h2
      injection e with ea eb
      subst ea; subst eb
      exact ⟨hlh, hm⟩
    | const _ _ =>
      obtain ⟨e, rfl⟩ := dkA_pure_ok h2
      injection e with ea eb
      subst ea; subst eb
      exact ⟨hlh, hm⟩
    | fvar i ty =>
      have hi : i < 2 ^ 29 := by
        by_cases hi : i < 2 ^ 29
        · exact hi
        · simp only [hi, if_false] at h2
          exact nomatch h2
      simp only [hi, if_true] at h2
      obtain ⟨o, σ2, h3, h4⟩ := dkA_bind_ok h2
      have hx2 : ExtTop σ.store σ2.store := Replace.dkx_fvMapAt T (.holeImg ctx prog n) i σ o σ2 h3
      revert h4
      cases o with
      | none =>
        intro h4
        obtain ⟨e, rfl⟩ := dkA_pure_ok h4
        injection e with ea eb
        subst ea; subst eb
        exact ⟨liveE_extTop hx2 hok hlh, hm.extTop hx2 hok⟩
      | some w =>
        intro h4
        obtain ⟨e, rfl⟩ := dkA_pure_ok h4
        injection e with ea eb
        subst ea; subst eb
        exact ⟨fvMapAt_holeImg_live T hok h3, hm.extTop hx2 hok⟩
    | app a b =>
      revert h2
      cases hmem : memo[h]? with
      | some w =>
        intro h2
        obtain ⟨e, esF2⟩ := dkA_pure_ok h2
        subst esF2
        injection e with ea eb
        subst ea; subst eb
        exact ⟨hm h r hmem, hm⟩
      | none =>
        intro h2
        obtain ⟨p1, σ1, q1, q2⟩ := dkA_bind_ok h2
        obtain ⟨x1, n1⟩ := p1
        obtain ⟨hl1, hn1⟩ := ih memo a hok hm q1
        have hs1 : StOK σ1.store :=
          (Replace.dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel memo a σ _ σ1 q1).stOK hok
        obtain ⟨p2, σ2, q3, q4⟩ := dkA_bind_ok q2
        obtain ⟨x2, n2⟩ := p2
        obtain ⟨hl2, hn2⟩ := ih n1 b hs1 hn1 q3
        have hs2 : StOK σ2.store :=
          (Replace.dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel n1 b σ1 _ σ2 q3).stOK hs1
        obtain ⟨rI, σI, qi1, qi2⟩ := dkA_bind_ok q4
        obtain ⟨hxI, hlI⟩ := internEX_live T hs2 qi1
        have hsI : StOK σI.store := hxI.stOK hs2
        have hfin : r = rI ∧ m' = n2.insert h rI ∧ σ' = σI := by
          first
            | (obtain ⟨e, esF2⟩ := dkA_pure_ok qi2
               injection e with ea eb
               exact ⟨ea, eb, esF2⟩)
            | (obtain ⟨pz, σz, qz1, qz2⟩ := dkA_bind_ok qi2
               obtain ⟨ez1, esz1⟩ := dkA_pure_ok qz1
               obtain ⟨ez2, esz2⟩ := dkA_pure_ok qz2
               subst esz1
               subst ez1
               dsimp only at ez2
               injection ez2 with ea eb
               exact ⟨ea, eb, esz2⟩)
        obtain ⟨rfl, rfl, rfl⟩ := hfin
        exact ⟨hlI, (hn2.extTop hxI hs2).insert hlI⟩
    | lam ty body =>
      revert h2
      cases hmem : memo[h]? with
      | some w =>
        intro h2
        obtain ⟨e, esF2⟩ := dkA_pure_ok h2
        subst esF2
        injection e with ea eb
        subst ea; subst eb
        exact ⟨hm h r hmem, hm⟩
      | none =>
        intro h2
        obtain ⟨p1, σ1, q1, q2⟩ := dkA_bind_ok h2
        obtain ⟨x1, n1⟩ := p1
        obtain ⟨hl1, hn1⟩ := ih memo ty hok hm q1
        have hs1 : StOK σ1.store :=
          (Replace.dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel memo ty σ _ σ1 q1).stOK hok
        obtain ⟨p2, σ2, q3, q4⟩ := dkA_bind_ok q2
        obtain ⟨x2, n2⟩ := p2
        obtain ⟨hl2, hn2⟩ := ih n1 body hs1 hn1 q3
        have hs2 : StOK σ2.store :=
          (Replace.dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel n1 body σ1 _ σ2 q3).stOK hs1
        obtain ⟨rI, σI, qi1, qi2⟩ := dkA_bind_ok q4
        obtain ⟨hxI, hlI⟩ := internEX_live T hs2 qi1
        have hsI : StOK σI.store := hxI.stOK hs2
        have hfin : r = rI ∧ m' = n2.insert h rI ∧ σ' = σI := by
          first
            | (obtain ⟨e, esF2⟩ := dkA_pure_ok qi2
               injection e with ea eb
               exact ⟨ea, eb, esF2⟩)
            | (obtain ⟨pz, σz, qz1, qz2⟩ := dkA_bind_ok qi2
               obtain ⟨ez1, esz1⟩ := dkA_pure_ok qz1
               obtain ⟨ez2, esz2⟩ := dkA_pure_ok qz2
               subst esz1
               subst ez1
               dsimp only at ez2
               injection ez2 with ea eb
               exact ⟨ea, eb, esz2⟩)
        obtain ⟨rfl, rfl, rfl⟩ := hfin
        exact ⟨hlI, (hn2.extTop hxI hs2).insert hlI⟩
    | forallE ty body =>
      revert h2
      cases hmem : memo[h]? with
      | some w =>
        intro h2
        obtain ⟨e, esF2⟩ := dkA_pure_ok h2
        subst esF2
        injection e with ea eb
        subst ea; subst eb
        exact ⟨hm h r hmem, hm⟩
      | none =>
        intro h2
        obtain ⟨p1, σ1, q1, q2⟩ := dkA_bind_ok h2
        obtain ⟨x1, n1⟩ := p1
        obtain ⟨hl1, hn1⟩ := ih memo ty hok hm q1
        have hs1 : StOK σ1.store :=
          (Replace.dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel memo ty σ _ σ1 q1).stOK hok
        obtain ⟨p2, σ2, q3, q4⟩ := dkA_bind_ok q2
        obtain ⟨x2, n2⟩ := p2
        obtain ⟨hl2, hn2⟩ := ih n1 body hs1 hn1 q3
        have hs2 : StOK σ2.store :=
          (Replace.dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel n1 body σ1 _ σ2 q3).stOK hs1
        obtain ⟨rI, σI, qi1, qi2⟩ := dkA_bind_ok q4
        obtain ⟨hxI, hlI⟩ := internEX_live T hs2 qi1
        have hsI : StOK σI.store := hxI.stOK hs2
        have hfin : r = rI ∧ m' = n2.insert h rI ∧ σ' = σI := by
          first
            | (obtain ⟨e, esF2⟩ := dkA_pure_ok qi2
               injection e with ea eb
               exact ⟨ea, eb, esF2⟩)
            | (obtain ⟨pz, σz, qz1, qz2⟩ := dkA_bind_ok qi2
               obtain ⟨ez1, esz1⟩ := dkA_pure_ok qz1
               obtain ⟨ez2, esz2⟩ := dkA_pure_ok qz2
               subst esz1
               subst ez1
               dsimp only at ez2
               injection ez2 with ea eb
               exact ⟨ea, eb, esz2⟩)
        obtain ⟨rfl, rfl, rfl⟩ := hfin
        exact ⟨hlI, (hn2.extTop hxI hs2).insert hlI⟩
    | letE ty val body =>
      revert h2
      cases hmem : memo[h]? with
      | some w =>
        intro h2
        obtain ⟨e, esF2⟩ := dkA_pure_ok h2
        subst esF2
        injection e with ea eb
        subst ea; subst eb
        exact ⟨hm h r hmem, hm⟩
      | none =>
        intro h2
        obtain ⟨p1, σ1, q1, q2⟩ := dkA_bind_ok h2
        obtain ⟨x1, n1⟩ := p1
        obtain ⟨hl1, hn1⟩ := ih memo ty hok hm q1
        have hs1 : StOK σ1.store :=
          (Replace.dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel memo ty σ _ σ1 q1).stOK hok
        obtain ⟨p2, σ2, q3, q4⟩ := dkA_bind_ok q2
        obtain ⟨x2, n2⟩ := p2
        obtain ⟨hl2, hn2⟩ := ih n1 val hs1 hn1 q3
        have hs2 : StOK σ2.store :=
          (Replace.dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel n1 val σ1 _ σ2 q3).stOK hs1
        obtain ⟨p3, σ3, q5, q6⟩ := dkA_bind_ok q4
        obtain ⟨x3, n3⟩ := p3
        obtain ⟨hl3, hn3⟩ := ih n2 body hs2 hn2 q5
        have hs3 : StOK σ3.store :=
          (Replace.dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel n2 body σ2 _ σ3 q5).stOK hs2
        obtain ⟨rI, σI, qi1, qi2⟩ := dkA_bind_ok q6
        obtain ⟨hxI, hlI⟩ := internEX_live T hs3 qi1
        have hsI : StOK σI.store := hxI.stOK hs3
        have hfin : r = rI ∧ m' = n3.insert h rI ∧ σ' = σI := by
          first
            | (obtain ⟨e, esF2⟩ := dkA_pure_ok qi2
               injection e with ea eb
               exact ⟨ea, eb, esF2⟩)
            | (obtain ⟨pz, σz, qz1, qz2⟩ := dkA_bind_ok qi2
               obtain ⟨ez1, esz1⟩ := dkA_pure_ok qz1
               obtain ⟨ez2, esz2⟩ := dkA_pure_ok qz2
               subst esz1
               subst ez1
               dsimp only at ez2
               injection ez2 with ea eb
               exact ⟨ea, eb, esz2⟩)
        obtain ⟨rfl, rfl, rfl⟩ := hfin
        exact ⟨hlI, (hn3.extTop hxI hs3).insert hlI⟩
    | proj sn idx sub =>
      revert h2
      cases hmem : memo[h]? with
      | some w =>
        intro h2
        obtain ⟨e, esF2⟩ := dkA_pure_ok h2
        subst esF2
        injection e with ea eb
        subst ea; subst eb
        exact ⟨hm h r hmem, hm⟩
      | none =>
        intro h2
        obtain ⟨p1, σ1, q1, q2⟩ := dkA_bind_ok h2
        obtain ⟨x1, n1⟩ := p1
        obtain ⟨hl1, hn1⟩ := ih memo sub hok hm q1
        have hs1 : StOK σ1.store :=
          (Replace.dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel memo sub σ _ σ1 q1).stOK hok
        obtain ⟨rI, σI, qi1, qi2⟩ := dkA_bind_ok q2
        obtain ⟨hxI, hlI⟩ := internEX_live T hs1 qi1
        have hsI : StOK σI.store := hxI.stOK hs1
        have hfin : r = rI ∧ m' = n1.insert h rI ∧ σ' = σI := by
          first
            | (obtain ⟨e, esF2⟩ := dkA_pure_ok qi2
               injection e with ea eb
               exact ⟨ea, eb, esF2⟩)
            | (obtain ⟨pz, σz, qz1, qz2⟩ := dkA_bind_ok qi2
               obtain ⟨ez1, esz1⟩ := dkA_pure_ok qz1
               obtain ⟨ez2, esz2⟩ := dkA_pure_ok qz2
               subst esz1
               subst ez1
               dsimp only at ez2
               injection ez2 with ea eb
               exact ⟨ea, eb, esz2⟩)
        obtain ⟨rfl, rfl, rfl⟩ := hfin
        exact ⟨hlI, (hn1.extTop hxI hs1).insert hlI⟩

theorem replaceFVars_holeImg_live {ctx : NestCtx} {prog : List NestHole} {n : Nat} {e : Handle}
    {σ σ' : RState} {r : Handle} (hok : StOK σ.store)
    (hrun : (@replaceFVarsF2 RState T.I (.holeImg ctx prog n) e) σ = .ok (r, σ')) :
    LiveE σ'.store r := by
  unfold replaceFVarsF2 at hrun
  obtain ⟨p, σ1, h1, h2⟩ := dkA_bind_ok hrun
  obtain ⟨rfl, rfl⟩ := dkA_pure_ok h2
  exact (replaceFVarsGo_holeImg_live T ctx prog n _ ∅ e hok MemoLive.empty h1).1

section PartB

open ConLecheX86.Prove.F11.Drv.CheckBlock
open ConLecheX86.Prove.F11.Blk.IndInstPremises (ViewEntry)
open ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc (nestContainer_post)

theorem nestGroupCtors_liveNm (fe : EnvV) (nPc : Nat) (cs : List Handle) (out : List (CValH × Nat))
    {σ σ' : RState} {r : List (CValH × Nat)} (hok : StOK σ.store)
    (hov : OvlDec σ.store fe) (hbd : EnvDec σ.store fe)
    (hout : ∀ c ∈ out, Leaf.LiveNm σ.store c.1.name)
    (hrun : (@nestGroupCtors RState T.I fe nPc cs out) σ = .ok (r, σ')) :
    ∀ c ∈ r, Leaf.LiveNm σ'.store c.1.name := by
  have hx : Store.Ext σ.store σ'.store :=
    (NestWalk.dkx_nestGroupCtors T fe nPc cs out σ r σ' hrun hok).2
  intro c hc
  refine liveNm_ext hx ?_
  rcases (@nestGroupCtors_post RState T.I fe nPc cs out) σ r σ' hrun c hc with ⟨nPc', nF, T', hv⟩ | hmem
  · exact liveNm_of_viewEntry hov hbd hv
  · exact hout c hmem

end PartB

end ConLecheX86.F2.Prove.F11.ExtKeep.NestAnchRead
