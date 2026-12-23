import ConLecheX86.Prove.F11.BelowKeep.Replace
import ConLecheX86.Prove.F11.BelowKeep.NestWalk
import ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.BelowKeep.NestAnchRead

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Replace
open scoped ConLecheX86.Prove.F11.BelowKeep.Replace
open ConLecheX86.Prove.F11.BelowKeep.NestWalk
open scoped ConLecheX86.Prove.F11.BelowKeep.NestWalk

variable (T : TierI)

/-! ## 0. `LiveE`, and the two ways to get it -/

/-- A live handle stays live in every later store. -/
theorem liveE_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle}
    (hl : LiveE st h) : LiveE st' h := by
  unfold LiveE Store.viewE? at hl ⊢
  cases hn : st.node? h with
  | none => rw [hn] at hl; simp at hl
  | some w =>
    rw [hn] at hl
    cases w with
    | e x => rw [hx.node? hn]; exact hl
    | l _ => simp at hl
    | ls _ => simp at hl
    | n _ => simp at hl
    | s _ => simp at hl
    | bs _ => simp at hl

/-- A live handle stays live along one step of the relation layer 1 carries. -/
theorem liveE_extTop {st st' : Store} (hx : ExtTop st st') (hok : StOK st) {h : Handle}
    (hl : LiveE st h) : LiveE st' h :=
  liveE_ext (hx hok).2.1 hl

/-- A handle the store VIEWS is live. -/
theorem liveE_of_view {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    LiveE st h := by
  unfold LiveE; rw [hv]; rfl

/-- A handle whose node is an expression node is live. -/
theorem liveE_of_node {st : Store} {h : Handle} {v : NodeE} (hn : st.node? h = some (.e v)) :
    LiveE st h := liveE_of_view (by unfold Store.viewE?; rw [hn])

/-! ## 1. The two runs that make a node: the view and the intern -/

/-- `Ind.view` answers the store's own view and leaves the state. -/
theorem viewX_ok {σ σ' : RState} {h : Handle} {v : NodeE}
    (hrun : (@Ind.view RState T.I h) σ = .ok (v, σ')) :
    σ' = σ ∧ σ.store.viewE? h = some v := by
  unfold Ind.view at hrun
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok hrun
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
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
    (hrun : (@Ind.intern RState T.I v) σ = .ok (r, σ')) :
    ExtTop σ.store σ'.store ∧ σ'.store.node? r = some v := by
  unfold Ind.intern at hrun
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok hrun
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  revert h2
  cases hfs : σ.store.intern v with
  | none => intro h2; exact nomatch h2
  | some q =>
    obtain ⟨a, st'⟩ := q
    intro h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e3 := dkA_setStore_ok T h3
    obtain ⟨rfl, e4⟩ := dkA_pure_ok h4
    subst e4; subst e3
    exact ⟨intern_extTop hfs, intern_node hok hfs⟩

/-- An expression intern's answer is live at the store it answers. -/
theorem internEX_live {v : NodeE} {σ σ' : RState} {r : Handle} (hok : StOK σ.store)
    (hrun : (@internE RState T.I v) σ = .ok (r, σ')) :
    ExtTop σ.store σ'.store ∧ LiveE σ'.store r := by
  obtain ⟨hx, hn⟩ := internX_node T hok hrun
  exact ⟨hx, liveE_of_node hn⟩

/-! ## 2. `mkAppN`'s answer is live -/

/-- **An application built by `mkAppN` is live**: each step interns, so the answer is either the head itself or
the last intern's node. -/
theorem mkAppN_live : ∀ (as : List Handle) (f : Handle) {σ σ' : RState} {r : Handle},
    StOK σ.store → LiveE σ.store f →
    (@mkAppN RState T.I f as) σ = .ok (r, σ') → LiveE σ'.store r := by
  intro as
  induction as with
  | nil =>
    intro f σ σ' r hok hf hrun
    unfold mkAppN at hrun
    obtain ⟨rfl, rfl⟩ := dkA_pure_ok hrun
    exact hf
  | cons a as ih =>
    intro f σ σ' r hok hf hrun
    unfold mkAppN at hrun
    obtain ⟨g, σ1, h1, h2⟩ := dkA_bind_ok hrun
    obtain ⟨hx1, hg⟩ := internEX_live T hok h1
    exact ih g (hx1.stOK hok) hg h2

/-! ## 3. The read-back of the holes: every answer is live -/

theorem nestHoleImg_live : ∀ (n : Nat) (ctx : NestCtx) (prog : List NestHole) (i : Nat)
    {σ σ' : RState} {r : Handle}, StOK σ.store →
    (@nestHoleImg RState T.I ctx prog n i) σ = .ok (some r, σ') → LiveE σ'.store r := by
  intro n
  induction n with
  | zero =>
    intro ctx prog i σ σ' r hok hrun
    unfold nestHoleImg at hrun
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
    unfold nestHoleImg at hrun
    revert hrun
    split
    · intro hrun
      obtain ⟨ds, σ1, h1, h2⟩ := dkA_bind_ok hrun
      have hx1 : ExtTop σ.store σ1.store :=
        dkx_mapM (fun x => dkx_replaceFVars T (.holeImg ctx prog n) x) _ σ ds σ1 h1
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
    (hrun : (@fvMapAt RState T.I (.holeImg ctx prog n) i) σ = .ok (some r, σ')) :
    LiveE σ'.store r := by
  unfold fvMapAt at hrun
  exact nestHoleImg_live T n ctx prog i hok hrun

/-! ## 4. The memo, and the walk -/

/-- **The memo's invariant**: every value it holds is live. It is what the memo-hit case of `replaceFVarsGo`
answers from, and it is written only with answers this file has just proved live. -/
def MemoLive (st : Store) (memo : Std.HashMap Handle Handle) : Prop :=
  ∀ (h r : Handle), memo[h]? = some r → LiveE st r

theorem MemoLive.ext {st st' : Store} (hx : Store.Ext st st') {memo : Std.HashMap Handle Handle}
    (hm : MemoLive st memo) : MemoLive st' memo :=
  fun h r hr => liveE_ext hx (hm h r hr)

theorem MemoLive.extTop {st st' : Store} (hx : ExtTop st st') (hok : StOK st)
    {memo : Std.HashMap Handle Handle} (hm : MemoLive st memo) : MemoLive st' memo :=
  MemoLive.ext (hx hok).2.1 hm

theorem MemoLive.insert {st : Store} {memo : Std.HashMap Handle Handle} {h r : Handle}
    (hm : MemoLive st memo) (hr : LiveE st r) : MemoLive st (memo.insert h r) := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rw [← Option.some.inj hk]; exact hr
  · exact hm k v hk

theorem MemoLive.empty {st : Store} : MemoLive st (∅ : Std.HashMap Handle Handle) := by
  intro k v hk
  simp at hk

/-- **PART A, the walk**: every answer of `replaceFVarsGo` at a hole map is live at the store the walk ends in,
and the memo it hands on still holds only live values. No `Store.WF`, nothing about the input. -/
theorem replaceFVarsGo_holeImg_live (ctx : NestCtx) (prog : List NestHole) (n : Nat) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle) {σ σ' : RState}
      {r : Handle} {m' : Std.HashMap Handle Handle}, StOK σ.store → MemoLive σ.store memo →
      (@replaceFVarsGo RState T.I (.holeImg ctx prog n) memo fuel h) σ = .ok ((r, m'), σ') →
      LiveE σ'.store r ∧ MemoLive σ'.store m' := by
  intro fuel
  induction fuel with
  | zero =>
    intro memo h σ σ' r m' hok hm hrun
    unfold replaceFVarsGo at hrun
    exact nomatch hrun
  | succ fuel ih =>
    intro memo h σ σ' r m' hok hm hrun
    unfold replaceFVarsGo at hrun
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
      obtain ⟨o, σ2, h3, h4⟩ := dkA_bind_ok h2
      have hx2 : ExtTop σ.store σ2.store := dkx_fvMapAt T (.holeImg ctx prog n) i σ o σ2 h3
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
        obtain ⟨e, es⟩ := dkA_pure_ok h2
        subst es
        injection e with ea eb
        subst ea; subst eb
        exact ⟨hm h r hmem, hm⟩
      | none =>
        intro h2
        obtain ⟨p1, σ1, q1, q2⟩ := dkA_bind_ok h2
        obtain ⟨x1, n1⟩ := p1
        obtain ⟨hl1, hn1⟩ := ih memo a hok hm q1
        have hs1 : StOK σ1.store :=
          (dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel memo a σ _ σ1 q1).stOK hok
        obtain ⟨p2, σ2, q3, q4⟩ := dkA_bind_ok q2
        obtain ⟨x2, n2⟩ := p2
        obtain ⟨hl2, hn2⟩ := ih n1 b hs1 hn1 q3
        have hs2 : StOK σ2.store :=
          (dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel n1 b σ1 _ σ2 q3).stOK hs1
        obtain ⟨rI, σI, qi1, qi2⟩ := dkA_bind_ok q4
        obtain ⟨hxI, hlI⟩ := internEX_live T hs2 qi1
        have hsI : StOK σI.store := hxI.stOK hs2
        have hfin : r = rI ∧ m' = n2.insert h rI ∧ σ' = σI := by
          first
            | (obtain ⟨e, es⟩ := dkA_pure_ok qi2
               injection e with ea eb
               exact ⟨ea, eb, es⟩)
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
        obtain ⟨e, es⟩ := dkA_pure_ok h2
        subst es
        injection e with ea eb
        subst ea; subst eb
        exact ⟨hm h r hmem, hm⟩
      | none =>
        intro h2
        obtain ⟨p1, σ1, q1, q2⟩ := dkA_bind_ok h2
        obtain ⟨x1, n1⟩ := p1
        obtain ⟨hl1, hn1⟩ := ih memo ty hok hm q1
        have hs1 : StOK σ1.store :=
          (dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel memo ty σ _ σ1 q1).stOK hok
        obtain ⟨p2, σ2, q3, q4⟩ := dkA_bind_ok q2
        obtain ⟨x2, n2⟩ := p2
        obtain ⟨hl2, hn2⟩ := ih n1 body hs1 hn1 q3
        have hs2 : StOK σ2.store :=
          (dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel n1 body σ1 _ σ2 q3).stOK hs1
        obtain ⟨rI, σI, qi1, qi2⟩ := dkA_bind_ok q4
        obtain ⟨hxI, hlI⟩ := internEX_live T hs2 qi1
        have hsI : StOK σI.store := hxI.stOK hs2
        have hfin : r = rI ∧ m' = n2.insert h rI ∧ σ' = σI := by
          first
            | (obtain ⟨e, es⟩ := dkA_pure_ok qi2
               injection e with ea eb
               exact ⟨ea, eb, es⟩)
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
        obtain ⟨e, es⟩ := dkA_pure_ok h2
        subst es
        injection e with ea eb
        subst ea; subst eb
        exact ⟨hm h r hmem, hm⟩
      | none =>
        intro h2
        obtain ⟨p1, σ1, q1, q2⟩ := dkA_bind_ok h2
        obtain ⟨x1, n1⟩ := p1
        obtain ⟨hl1, hn1⟩ := ih memo ty hok hm q1
        have hs1 : StOK σ1.store :=
          (dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel memo ty σ _ σ1 q1).stOK hok
        obtain ⟨p2, σ2, q3, q4⟩ := dkA_bind_ok q2
        obtain ⟨x2, n2⟩ := p2
        obtain ⟨hl2, hn2⟩ := ih n1 body hs1 hn1 q3
        have hs2 : StOK σ2.store :=
          (dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel n1 body σ1 _ σ2 q3).stOK hs1
        obtain ⟨rI, σI, qi1, qi2⟩ := dkA_bind_ok q4
        obtain ⟨hxI, hlI⟩ := internEX_live T hs2 qi1
        have hsI : StOK σI.store := hxI.stOK hs2
        have hfin : r = rI ∧ m' = n2.insert h rI ∧ σ' = σI := by
          first
            | (obtain ⟨e, es⟩ := dkA_pure_ok qi2
               injection e with ea eb
               exact ⟨ea, eb, es⟩)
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
        obtain ⟨e, es⟩ := dkA_pure_ok h2
        subst es
        injection e with ea eb
        subst ea; subst eb
        exact ⟨hm h r hmem, hm⟩
      | none =>
        intro h2
        obtain ⟨p1, σ1, q1, q2⟩ := dkA_bind_ok h2
        obtain ⟨x1, n1⟩ := p1
        obtain ⟨hl1, hn1⟩ := ih memo ty hok hm q1
        have hs1 : StOK σ1.store :=
          (dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel memo ty σ _ σ1 q1).stOK hok
        obtain ⟨p2, σ2, q3, q4⟩ := dkA_bind_ok q2
        obtain ⟨x2, n2⟩ := p2
        obtain ⟨hl2, hn2⟩ := ih n1 val hs1 hn1 q3
        have hs2 : StOK σ2.store :=
          (dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel n1 val σ1 _ σ2 q3).stOK hs1
        obtain ⟨p3, σ3, q5, q6⟩ := dkA_bind_ok q4
        obtain ⟨x3, n3⟩ := p3
        obtain ⟨hl3, hn3⟩ := ih n2 body hs2 hn2 q5
        have hs3 : StOK σ3.store :=
          (dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel n2 body σ2 _ σ3 q5).stOK hs2
        obtain ⟨rI, σI, qi1, qi2⟩ := dkA_bind_ok q6
        obtain ⟨hxI, hlI⟩ := internEX_live T hs3 qi1
        have hsI : StOK σI.store := hxI.stOK hs3
        have hfin : r = rI ∧ m' = n3.insert h rI ∧ σ' = σI := by
          first
            | (obtain ⟨e, es⟩ := dkA_pure_ok qi2
               injection e with ea eb
               exact ⟨ea, eb, es⟩)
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
        obtain ⟨e, es⟩ := dkA_pure_ok h2
        subst es
        injection e with ea eb
        subst ea; subst eb
        exact ⟨hm h r hmem, hm⟩
      | none =>
        intro h2
        obtain ⟨p1, σ1, q1, q2⟩ := dkA_bind_ok h2
        obtain ⟨x1, n1⟩ := p1
        obtain ⟨hl1, hn1⟩ := ih memo sub hok hm q1
        have hs1 : StOK σ1.store :=
          (dkx_replaceFVarsGo T (.holeImg ctx prog n) fuel memo sub σ _ σ1 q1).stOK hok
        obtain ⟨rI, σI, qi1, qi2⟩ := dkA_bind_ok q2
        obtain ⟨hxI, hlI⟩ := internEX_live T hs1 qi1
        have hsI : StOK σI.store := hxI.stOK hs1
        have hfin : r = rI ∧ m' = n1.insert h rI ∧ σ' = σI := by
          first
            | (obtain ⟨e, es⟩ := dkA_pure_ok qi2
               injection e with ea eb
               exact ⟨ea, eb, es⟩)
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
    (hrun : (@replaceFVars RState T.I (.holeImg ctx prog n) e) σ = .ok (r, σ')) :
    LiveE σ'.store r := by
  unfold replaceFVars at hrun
  obtain ⟨p, σ1, h1, h2⟩ := dkA_bind_ok hrun
  obtain ⟨rfl, rfl⟩ := dkA_pure_ok h2
  exact (replaceFVarsGo_holeImg_live T ctx prog n _ ∅ e hok MemoLive.empty h1).1

/-- **PART A, the `mapM` form**: a list read back has every answer live. -/
theorem replaceFVars_holeImg_mapM_live {ctx : NestCtx} {prog : List NestHole} {n : Nat} :
    ∀ (ds : List Handle) {σ σ' : RState} {ds2 : List Handle}, StOK σ.store →
      (ds.mapM (fun x => (@replaceFVars RState T.I (.holeImg ctx prog n) x))) σ = .ok (ds2, σ') →
      ∀ h ∈ ds2, LiveE σ'.store h := by
  intro ds
  induction ds with
  | nil =>
    intro σ σ' ds2 hok hrun
    obtain ⟨rfl, rfl⟩ := dkA_pure_ok hrun
    exact fun h hh => absurd hh List.not_mem_nil
  | cons d ds ih =>
    intro σ σ' ds2 hok hrun
    rw [List.mapM_cons] at hrun
    obtain ⟨r, σ1, h1, h2⟩ := dkA_bind_ok hrun
    have hlr : LiveE σ1.store r := replaceFVars_holeImg_live T hok h1
    have hx1 : ExtTop σ.store σ1.store :=
      dkx_replaceFVars T (.holeImg ctx prog n) d σ r σ1 h1
    obtain ⟨rs, σ2, h3, h4⟩ := dkA_bind_ok h2
    have hok1 : StOK σ1.store := hx1.stOK hok
    have hrs : ∀ h ∈ rs, LiveE σ2.store h := ih hok1 h3
    have hx2 : ExtTop σ1.store σ2.store :=
      dkx_mapM (fun x => dkx_replaceFVars T (.holeImg ctx prog n) x) ds σ1 rs σ2 h3
    obtain ⟨rfl, rfl⟩ := dkA_pure_ok h4
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh'
    · exact liveE_extTop hx2 hok1 hlr
    · exact hrs h hh'

section PartB

open ConLecheX86.Prove.F11.Drv.CheckBlock
open ConLecheX86.Prove.F11.Blk.IndInstPremises (ViewEntry)
open ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc (nestContainer_post)

/-- A `mapM` that answers tells every element's own option was `some`. -/
theorem mem_isSome_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, (f x).isSome = true
  | [], _, _, _, hx => absurd hx List.not_mem_nil
  | a :: as, ys, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, rest, hrest, -⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hb]; rfl
    · exact mem_isSome_of_mapM hrest x hx

/-- A constant that decodes has common data that decodes (every arm of `Store.decCI` binds `decCV` first). -/
theorem decCV_isSome_of_decCI {st : Store} {ci : CInfoH} (h : (st.decCI ci).isSome = true) :
    (st.decCV ci.cv).isSome = true := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  cases ci <;> dsimp only [CInfoH.cv] <;>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc <;>
    (first
      | (obtain ⟨a, ha, -⟩ := hc; rw [ha]; rfl)
      | (obtain ⟨a, ha, -, -, -⟩ := hc; rw [ha]; rfl))

/-- Common data that decodes has a NAME that decodes (`Store.decCV` binds `decodeN cv.name` first). -/
theorem liveNm_of_decCV {st : Store} {cv : CValH} (h : (st.decCV cv).isSome = true) :
    Leaf.LiveNm st cv.name := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hc
  obtain ⟨a, ha, -⟩ := hc
  unfold Leaf.LiveNm
  rw [ha]
  rfl

/-- A name that decodes keeps decoding in every later store. -/
theorem liveNm_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle}
    (hl : Leaf.LiveNm st h) : Leaf.LiveNm st' h := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hl
  unfold Leaf.LiveNm
  rw [ConLecheX86.Link.decodeN_ext hx hn]
  rfl

/-- **An entry of the view has a name that decodes**: the overlay's constants decode (`OvlDec`) and the table's
do (`EnvDec`, through `EnvT.decode`'s `mapM`). -/
theorem liveNm_of_viewEntry {st : Store} {fe : EnvV} {ci : CInfoH}
    (hov : OvlDec st fe) (hbd : EnvDec st fe) (hv : ViewEntry fe ci) :
    Leaf.LiveNm st ci.cv.name := by
  refine liveNm_of_decCV (decCV_isSome_of_decCI ?_)
  rcases hv with hm | ⟨k, hk⟩
  · exact hov ci hm
  · obtain ⟨env, he⟩ := Option.isSome_iff_exists.mp hbd
    simp only [ConLecheX86.Model.EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at he
    obtain ⟨cs, hcs, rest⟩ := he
    refine mem_isSome_of_mapM hcs ci ?_
    obtain ⟨hlt, he'⟩ := Array.getElem?_eq_some_iff.mp hk
    exact he' ▸ Array.getElem_mem_toList hlt

/-- **Where `nestGroupCtors`' answers come from**, store-free: each is an entry of the view, or came in with
the accumulator. By induction on the container list, on `nestContainer_post`. -/
theorem nestGroupCtors_post {σ : Type} [IndCtx σ] (fe : EnvV) (nPc : Nat) :
    ∀ (cs : List Handle) (out : List (CValH × Nat)),
      cbPost (nestGroupCtors fe nPc cs out : AM σ (List (CValH × Nat)))
        (fun r => ∀ c ∈ r, (∃ nPc' nF T, ViewEntry fe (.ctorInfo c.1 nPc' nF T)) ∨ c ∈ out) := by
  intro cs
  induction cs with
  | nil =>
    intro out
    unfold nestGroupCtors
    exact cbPost_pure (fun c hc => Or.inr hc)
  | cons c cs ih =>
    intro out
    unfold nestGroupCtors
    refine cbPost_bind (nestContainer_post fe c) fun o ho => ?_
    cases o with
    | none => exact cbPost_fail _ _
    | some q =>
      obtain ⟨nPc2, ctors⟩ := q
      dsimp only
      split
      · exact cbPost_fail _ _
      · refine cbPost_mono (ih (out ++ ctors)) fun r hr x hx => ?_
        rcases hr x hx with hv | hmem
        · exact Or.inl hv
        · rcases List.mem_append.mp hmem with h1 | h2
          · exact Or.inr h1
          · exact Or.inl (ho nPc2 ctors rfl x h2)

theorem nestGroupCtors_liveNm (fe : EnvV) (nPc : Nat) (cs : List Handle) (out : List (CValH × Nat))
    {σ σ' : RState} {r : List (CValH × Nat)} (hok : StOK σ.store)
    (hov : OvlDec σ.store fe) (hbd : EnvDec σ.store fe)
    (hout : ∀ c ∈ out, Leaf.LiveNm σ.store c.1.name)
    (hrun : (@nestGroupCtors RState T.I fe nPc cs out) σ = .ok (r, σ')) :
    ∀ c ∈ r, Leaf.LiveNm σ'.store c.1.name := by
  have hx : Store.Ext σ.store σ'.store :=
    (dkx_nestGroupCtors T fe nPc cs out σ r σ' hrun hok).2.1
  intro c hc
  refine liveNm_ext hx ?_
  rcases (@nestGroupCtors_post RState T.I fe nPc cs out) σ r σ' hrun c hc with ⟨nPc', nF, T', hv⟩ | hmem
  · exact liveNm_of_viewEntry hov hbd hv
  · exact hout c hmem

end PartB

end ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
