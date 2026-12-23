import ConLecheX86.F2.Compose.Supply.PartStream
import ConLecheX86.F2.Store.Link2WF2
import ConLecheX86.F2.Store.InternC2Core

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.StreamWF2

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Store
open ConLecheX86.Link
open ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F1 (bytesU)

/-! ## Small facts about the parse's monad -/

theorem bindOk {α β : Type} {e : Except Exit α} {f : α → Except Exit β} {b : β} (h : (e >>= f) = .ok b) :
    ∃ a, e = .ok a ∧ f a = .ok b := by
  cases e with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem liftOk {α : Type} {o : Option α} {a : α} (h : liftO o = .ok a) : o = some a := by
  cases o <;> simp_all [liftO]

theorem lkOk {a : Array Handle} {i : Nat} {h : Handle} (e : lk a i = .ok h) : a[i]? = some h := by
  unfold lk at e
  split at e <;> simp_all

theorem pushGet {a : Array Handle} {x : Handle} {i : Nat} {h : Handle} (e : (a.push x)[i]? = some h) :
    a[i]? = some h ∨ h = x := by
  rw [Array.getElem?_push] at e
  split at e
  · exact Or.inr (Option.some.inj e).symm
  · exact Or.inl e

theorem mapMLk {a : Array Handle} : ∀ {us : List Nat} {hs : List Handle}, List.mapM (lk a) us = .ok hs →
    ∀ u ∈ hs, ∃ i : Nat, a[i]? = some u
  | [], hs, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro u hu
    cases hu
  | x :: xs, hs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bindOk h
    obtain ⟨ys, hys, h⟩ := bindOk h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨x, lkOk hy⟩
    · exact mapMLk hys u hu

theorem someOf {α : Type} {o : Option α} (h : o.isSome = true) : ∃ a, o = some a :=
  Option.isSome_iff_exists.mp h

theorem decodeLList_some {st : Store} {hs : List Handle} (h : ∀ u ∈ hs, (st.decodeL u).isSome = true) :
    ∃ lus, st.decodeLList hs = some lus := by
  have h0 := decodeLList_isSome st hs
  rw [List.all_eq_true.mpr h] at h0
  exact someOf h0

/-! ## The invariant -/

/-- Every handle of the three id maps of `p` decodes in `st` at its kind. -/
def Maps (p : PState) (st : Store) : Prop :=
  (∀ (i : Nat) (h : Handle), p.names[i]? = some h → (st.decodeN h).isSome = true) ∧
  (∀ (i : Nat) (h : Handle), p.levels[i]? = some h → (st.decodeL h).isSome = true) ∧
  (∀ (i : Nat) (h : Handle), p.exprs[i]? = some h → (st.decodeE h).isSome = true)

/-- **The invariant of the fold**: the store is `WF2` and the id maps decode in it. -/
def PW (p : PState) : Prop := p.st.WF2 ∧ Maps p p.st

theorem Maps.ext {p : PState} {st st' : Store} (hm : Maps p st) (hx : Ext st st') : Maps p st' := by
  refine ⟨fun i h hh => ?_, fun i h hh => ?_, fun i h hh => ?_⟩
  · obtain ⟨n, hn⟩ := someOf (hm.1 i h hh)
    simp [decodeN_ext hx hn]
  · obtain ⟨n, hn⟩ := someOf (hm.2.1 i h hh)
    simp [decodeL_ext hx hn]
  · obtain ⟨n, hn⟩ := someOf (hm.2.2 i h hh)
    simp [decodeE_ext hx hn]

/-! ## The table entries -/

theorem name_pw {p p' : PState} {i : Nat} {r : NameRec} (hp : PW p) (h : nameEntryMkF2 p i r = .ok p') :
    PW p' := by
  cases r with
  | str q s =>
    simp only [nameEntryMkF2, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hq hlk
    split at h
    · cases h
    rename_i x1 hx1
    obtain ⟨hs1, st1⟩ := x1
    split at h
    · cases h
    rename_i x2 hx2
    obtain ⟨h2, st2⟩ := x2
    cases h
    obtain ⟨w1, X1, d1⟩ := internSC2_spec_WF2 hp.1 (liftOk hx1)
    obtain ⟨nq, hnq⟩ := someOf (hp.2.1 q hq (lkOk hlk))
    obtain ⟨w2, X2, d2⟩ := mkNStr2_spec_WF2 w1 (decodeN_ext X1 hnq) d1 (liftOk hx2)
    have hm := (hp.2.ext X1).ext X2
    refine ⟨w2, fun j g hg => ?_, hm.2.1, hm.2.2⟩
    rcases pushGet hg with hg | rfl
    · exact hm.1 j g hg
    · simp [d2]
  | num q k =>
    simp only [nameEntryMkF2, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hq hlk
    split at h
    · cases h
    rename_i x1 hx1
    obtain ⟨h1, st1⟩ := x1
    cases h
    obtain ⟨nq, hnq⟩ := someOf (hp.2.1 q hq (lkOk hlk))
    obtain ⟨w1, X1, d1⟩ := mkNNum2_spec_WF2 hp.1 hnq (liftOk hx1)
    have hm := hp.2.ext X1
    refine ⟨w1, fun j g hg => ?_, hm.2.1, hm.2.2⟩
    rcases pushGet hg with hg | rfl
    · exact hm.1 j g hg
    · simp [d1]

theorem levelStep_pw {p : PState} (hp : PW p) {st' : Store} {h : Handle} (w : st'.WF2) (X : Ext p.st st')
    (d : (st'.decodeL h).isSome = true) :
    PW { st := st', names := p.names, levels := p.levels.push h, exprs := p.exprs, decls := p.decls } := by
  have hm := hp.2.ext X
  refine ⟨w, hm.1, fun j g hg => ?_, hm.2.2⟩
  rcases pushGet hg with hg | rfl
  · exact hm.2.1 j g hg
  · exact d

theorem level_pw {p p' : PState} {i : Nat} {r : LevelRec} (hp : PW p) (h : levelEntryF2 p i r = .ok p') :
    PW p' := by
  unfold levelEntryF2 at h
  obtain ⟨_, -, h⟩ := bindOk h
  cases r with
  | succ u =>
    simp only at h
    obtain ⟨a, ha, h⟩ := bindOk h
    obtain ⟨⟨hh, st1⟩, he, h⟩ := bindOk h
    cases h
    obtain ⟨la, hla⟩ := someOf (hp.2.2.1 u a (lkOk ha))
    obtain ⟨w, X, d⟩ := mkLSucc2_spec_WF2 hp.1 hla (liftOk he)
    exact levelStep_pw hp w X (by simp [d])
  | max u v =>
    simp only at h
    obtain ⟨a, ha, h⟩ := bindOk h
    obtain ⟨b, hb, h⟩ := bindOk h
    obtain ⟨⟨hh, st1⟩, he, h⟩ := bindOk h
    cases h
    obtain ⟨la, hla⟩ := someOf (hp.2.2.1 u a (lkOk ha))
    obtain ⟨lb, hlb⟩ := someOf (hp.2.2.1 v b (lkOk hb))
    obtain ⟨w, X, d⟩ := mkLMax2_spec_WF2 hp.1 hla hlb (liftOk he)
    exact levelStep_pw hp w X (by simp [d])
  | imax u v =>
    simp only at h
    obtain ⟨a, ha, h⟩ := bindOk h
    obtain ⟨b, hb, h⟩ := bindOk h
    obtain ⟨⟨hh, st1⟩, he, h⟩ := bindOk h
    cases h
    obtain ⟨la, hla⟩ := someOf (hp.2.2.1 u a (lkOk ha))
    obtain ⟨lb, hlb⟩ := someOf (hp.2.2.1 v b (lkOk hb))
    obtain ⟨w, X, d⟩ := mkLIMax2_spec_WF2 hp.1 hla hlb (liftOk he)
    exact levelStep_pw hp w X (by simp [d])
  | param n =>
    simp only at h
    obtain ⟨a, ha, h⟩ := bindOk h
    obtain ⟨⟨hh, st1⟩, he, h⟩ := bindOk h
    cases h
    obtain ⟨na, hna⟩ := someOf (hp.2.1 n a (lkOk ha))
    obtain ⟨w, X, d⟩ := mkLParam2_spec_WF2 hp.1 hna (liftOk he)
    exact levelStep_pw hp w X (by simp [d])

theorem exprNode_pw {p : PState} {r : ExprRec} {h : Handle} {st' : Store} (hp : PW p)
    (e : exprNodeMkF2 p r = .ok (h, st')) :
    st'.WF2 ∧ Maps p st' ∧ (st'.decodeE h).isSome = true := by
  cases r with
  | bvar k =>
    simp only [exprNodeMkF2] at e
    obtain ⟨w, X, d⟩ := mkBVar2_spec_WF2 hp.1 (liftOk e)
    exact ⟨w, hp.2.ext X, by simp [d]⟩
  | sort u =>
    simp only [exprNodeMkF2] at e
    obtain ⟨a, ha, e⟩ := bindOk e
    obtain ⟨la, hla⟩ := someOf (hp.2.2.1 u a (lkOk ha))
    obtain ⟨w, X, d⟩ := mkSort2_spec_WF2 hp.1 hla (liftOk e)
    exact ⟨w, hp.2.ext X, by simp [d]⟩
  | const n us =>
    simp only [exprNodeMkF2] at e
    obtain ⟨a, ha, e⟩ := bindOk e
    obtain ⟨hus, hhus, e⟩ := bindOk e
    obtain ⟨⟨hl, st1⟩, he1, e⟩ := bindOk e
    have hall : ∀ u ∈ hus, (p.st.decodeL u).isSome = true := fun u hu => by
      obtain ⟨j, hj⟩ := mapMLk hhus u hu
      exact hp.2.2.1 j u hj
    obtain ⟨lus, hlus⟩ := decodeLList_some hall
    obtain ⟨w1, X1, d1⟩ := internLsC2_spec_WF2 hp.1 hlus (liftOk he1)
    obtain ⟨na, hna⟩ := someOf (hp.2.1 n a (lkOk ha))
    obtain ⟨w2, X2, d2⟩ := mkConst2_spec_WF2 w1 (decodeN_ext X1 hna) d1 (liftOk e)
    exact ⟨w2, (hp.2.ext X1).ext X2, by simp [d2]⟩
  | app f a =>
    simp only [exprNodeMkF2] at e
    obtain ⟨x, hx, e⟩ := bindOk e
    obtain ⟨y, hy, e⟩ := bindOk e
    obtain ⟨ex, hex⟩ := someOf (hp.2.2.2 f x (lkOk hx))
    obtain ⟨ey, hey⟩ := someOf (hp.2.2.2 a y (lkOk hy))
    obtain ⟨w, X, d⟩ := mkApp2_spec_WF2 hp.1 hex hey (liftOk e)
    exact ⟨w, hp.2.ext X, by simp [d]⟩
  | lam nm bi ty bd =>
    simp only [exprNodeMkF2] at e
    obtain ⟨x, hx, e⟩ := bindOk e
    obtain ⟨y, hy, e⟩ := bindOk e
    obtain ⟨ex, hex⟩ := someOf (hp.2.2.2 ty x (lkOk hx))
    obtain ⟨ey, hey⟩ := someOf (hp.2.2.2 bd y (lkOk hy))
    obtain ⟨w, X, d⟩ := mkLam2_spec_WF2 hp.1 hex hey (liftOk e)
    exact ⟨w, hp.2.ext X, by simp [d]⟩
  | forallE nm bi ty bd =>
    simp only [exprNodeMkF2] at e
    obtain ⟨x, hx, e⟩ := bindOk e
    obtain ⟨y, hy, e⟩ := bindOk e
    obtain ⟨ex, hex⟩ := someOf (hp.2.2.2 ty x (lkOk hx))
    obtain ⟨ey, hey⟩ := someOf (hp.2.2.2 bd y (lkOk hy))
    obtain ⟨w, X, d⟩ := mkForallE2_spec_WF2 hp.1 hex hey (liftOk e)
    exact ⟨w, hp.2.ext X, by simp [d]⟩
  | letE nm ty vl bd nd =>
    simp only [exprNodeMkF2] at e
    obtain ⟨x, hx, e⟩ := bindOk e
    obtain ⟨y, hy, e⟩ := bindOk e
    obtain ⟨z, hz, e⟩ := bindOk e
    obtain ⟨ex, hex⟩ := someOf (hp.2.2.2 ty x (lkOk hx))
    obtain ⟨ey, hey⟩ := someOf (hp.2.2.2 vl y (lkOk hy))
    obtain ⟨ez, hez⟩ := someOf (hp.2.2.2 bd z (lkOk hz))
    obtain ⟨w, X, d⟩ := mkLetE2_spec_WF2 hp.1 hex hey hez (liftOk e)
    exact ⟨w, hp.2.ext X, by simp [d]⟩
  | proj tn ix s =>
    simp only [exprNodeMkF2] at e
    obtain ⟨x, hx, e⟩ := bindOk e
    obtain ⟨y, hy, e⟩ := bindOk e
    obtain ⟨nx, hnx⟩ := someOf (hp.2.1 tn x (lkOk hx))
    obtain ⟨ey, hey⟩ := someOf (hp.2.2.2 s y (lkOk hy))
    obtain ⟨w, X, d⟩ := mkProj2_spec_WF2 hp.1 hnx hey (liftOk e)
    exact ⟨w, hp.2.ext X, by simp [d]⟩
  | natVal n =>
    simp only [exprNodeMkF2] at e
    obtain ⟨w, X, d⟩ := mkNatLitC2_spec_WF2 hp.1 (liftOk e)
    exact ⟨w, hp.2.ext X, by simp [d]⟩
  | strVal s =>
    simp only [exprNodeMkF2] at e
    obtain ⟨⟨hs1, st1⟩, he1, e⟩ := bindOk e
    obtain ⟨w1, X1, d1⟩ := internSC2_spec_WF2 hp.1 (liftOk he1)
    obtain ⟨w2, X2, d2⟩ := mkStrLit2_spec_WF2 w1 d1 (liftOk e)
    exact ⟨w2, (hp.2.ext X1).ext X2, by simp [d2]⟩
  | byteArrayVal s =>
    simp only [exprNodeMkF2] at e
    obtain ⟨⟨hs1, st1⟩, he1, e⟩ := bindOk e
    obtain ⟨w1, X1, d1⟩ := internBC2_spec_WF2 hp.1 (liftOk he1)
    obtain ⟨w2, X2, d2⟩ := mkByteLit2_spec_WF2 w1 d1 (liftOk e)
    exact ⟨w2, (hp.2.ext X1).ext X2, by simp [d2]⟩

theorem expr_pw {p p' : PState} {i : Nat} {r : ExprRec} (hp : PW p) (h : exprEntryF2 p i r = .ok p') :
    PW p' := by
  unfold exprEntryF2 at h
  obtain ⟨_, -, h⟩ := bindOk h
  obtain ⟨⟨hh, st1⟩, he, h⟩ := bindOk h
  cases h
  obtain ⟨w, hm, d⟩ := exprNode_pw hp he
  refine ⟨w, hm.1, hm.2.1, fun j g hg => ?_⟩
  rcases pushGet hg with hg | rfl
  · exact hm.2.2 j g hg
  · exact d

/-! ## One line, the fold, the start -/

theorem applyLineM_pw {room : Room} {p p' : PState} {r : LineRec} {n : Nat} (hp : PW p)
    (h : applyLineMF2 room p r n = .ok p') : PW p' := by
  unfold applyLineMF2 at h
  by_cases hpl : r.placed (n == 0) = true
  · rw [ite_eq_left hpl] at h
    cases r with
    | header => cases h; exact hp
    | name i x => exact name_pw hp h
    | level i x => exact level_pw hp h
    | expr i x => exact expr_pw hp h
    | decl d =>
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
        · cases h
  · rw [ite_eq_right (by simpa using hpl)] at h
    cases h

theorem linesM_pw {room : Room} : ∀ {ls : List (List UInt8)} {p p' : PState}, PW p →
    ConLecheX86.F2.Prove.F1.Lines.linesM room p ls = .ok p' → PW p'
  | [], p, p', hp, h => by cases h; exact hp
  | l :: ls, p, p', hp, h => by
    rw [ConLecheX86.F2.Prove.F1.Lines.linesM_cons] at h
    cases hl : ConLecheX86.F2.Prove.F1.Lines.lineStep room p l with
    | error e => rw [hl] at h; cases h
    | ok p₁ =>
      rw [hl] at h
      refine linesM_pw (p := p₁) ?_ h
      unfold ConLecheX86.F2.Prove.F1.Lines.lineStep at hl
      split at hl
      · exact applyLineM_pw hp hl
      · cases hl

/-- **The line fold keeps the invariant.** -/
theorem streamM_pw {room : Room} {ls : List (List UInt8)} {p p' : PState} (hp : PW p)
    (h : ConLecheX86.F2.Prove.F1.Lines.streamM room p ls = .ok p') : PW p' := by
  cases ls with
  | nil => cases h; exact hp
  | cons l ls =>
    rw [ConLecheX86.F2.Prove.F1.Lines.streamM_cons] at h
    cases hl : ConLecheX86.F2.Prove.F1.Lines.headStep room p l with
    | error e => rw [hl] at h; cases h
    | ok p₁ =>
      rw [hl] at h
      refine linesM_pw (p := p₁) ?_ h
      unfold ConLecheX86.F2.Prove.F1.Lines.headStep at hl
      split at hl
      · exact applyLineM_pw hp hl
      · cases hl

/-- **The start state satisfies the invariant** on a `WF2` store. -/
theorem startM_pw {st : Store} {p : PState} (hwf : st.WF2) (h : startMF2 st = .ok p) : PW p := by
  unfold startMF2 at h
  obtain ⟨⟨ha, st1⟩, h1, h⟩ := bindOk h
  obtain ⟨⟨hz, st2⟩, h2, h⟩ := bindOk h
  cases h
  obtain ⟨w1, X1, d1⟩ := mkNAnon2_spec_WF2 hwf (liftOk h1)
  obtain ⟨w2, X2, d2⟩ := mkLZero2_spec_WF2 w1 (liftOk h2)
  refine ⟨w2, fun j g hg => ?_, fun j g hg => ?_, fun j g hg => ?_⟩
  · have hg' : g = ha := by
      cases j with
      | zero => simpa using hg.symm
      | succ j => simp at hg
    subst hg'
    simp [decodeN_ext X2 d1]
  · have hg' : g = hz := by
      cases j with
      | zero => simpa using hg.symm
      | succ j => simp at hg
    subst hg'
    simp [d2]
  · simp at hg

/-! ## `StreamOK` with no hypothesis -/

theorem streamOK_closed_of_usize (husz : USize.size = 2 ^ 64) (room : Room) :
    ConLecheX86.F2.Prove.F10.FrMain.StreamOK room := by
  intro st p p' b hwf hb hs hstream
  have hsz : (ByteArray.mk (bytesU b).toArray).size < USize.size := by
    show (bytesU b).toArray.size < USize.size
    simpa [bytesU, husz] using hb
  have hdata : (ByteArray.mk (bytesU b).toArray).data.toList = bytesU b := by simp
  have hps : parseStreamF2 rdSpec room st (ByteArray.mk (bytesU b).toArray) = .ok (p'.st, p'.decls) :=
    ConLecheX86.F2.Compose.FrPost.parseStream_of_stream hsz hs (by rw [hdata]; exact hstream)
  obtain ⟨-, hle, r, -, hmap⟩ :=
    ConLecheX86.Link.Parse.parseStream_linkF2 rdSpec_sound hwf.toWF hps
  exact ⟨(streamM_pw (startM_pw hwf hs) hstream).1, hle,
    fun d hd => ConLecheX86.Prove.F10.FrMain.fm_isSome_of_mapM hmap d hd,
    ConLecheX86.F2.Compose.Supply.PartStream.streamM_nn0
      (ConLecheX86.F2.Prove.F1.PgView.startM_names hs) hstream⟩

/-- The same from the form the project's top theorems carry. -/
theorem streamOK_closed (h64 : System.Platform.numBits = 64) (room : Room) :
    ConLecheX86.F2.Prove.F10.FrMain.StreamOK room :=
  streamOK_closed_of_usize (by simp [USize.size, h64]) room

end ConLecheX86.F2.Compose.Supply.StreamWF2
