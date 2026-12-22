module

public import ConLecheX86.M5.LinkEntries
public import ConLecheX86.M1.LinkLit
public import ConLecheX86.M2.ResOK

@[expose] public section

namespace ConLecheX86.Link.Parse

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Store
open ConLecheX86.Link.Kept

namespace Grow

open Entries

/-- The invariant of a parse state: the store is well formed and every handle of the three id maps
decodes at its kind. -/
structure Inv (p : PState) : Prop where
  wf : p.st.WF
  names : AllDec p.st.decodeN p.names
  levels : AllDec p.st.decodeL p.levels
  exprs : AllDec p.st.decodeE p.exprs

/-! ## Helpers -/

theorem isSome_mono {α : Type} {d₁ d₂ : Handle → Option α} (hm : Mono d₁ d₂) {g : Handle}
    (hg : (d₁ g).isSome) : (d₂ g).isSome := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hg
  rw [hm g x hx]; rfl

theorem allDec_mono {α : Type} {d₁ d₂ : Handle → Option α} (hm : Mono d₁ d₂) {a : Array Handle}
    (hd : AllDec d₁ a) : AllDec d₂ a :=
  fun g hg => isSome_mono hm (hd g hg)

theorem allDec_push {α : Type} {d : Handle → Option α} {a : Array Handle} (hd : AllDec d a)
    {h : Handle} (hh : (d h).isSome) : AllDec d (a.push h) := by
  intro g hg
  rcases Array.mem_push.1 hg with hg | rfl
  · exact hd g hg
  · exact hh

theorem dec_of_get {α : Type} {d : Handle → Option α} {a : Array Handle} (hd : AllDec d a) {i : Nat}
    {h : Handle} (hai : a[i]? = some h) : (d h).isSome :=
  hd h (Array.mem_of_getElem? hai)

theorem mapM_lk_mem {a : Array Handle} :
    ∀ {l : List Nat} {hs : List Handle}, l.mapM (lk a) = .ok hs → ∀ h ∈ hs, h ∈ a
  | [], hs, hm => by
    simp only [List.mapM_nil, epure_eq_ok] at hm; subst hm; simp
  | u :: l, hs, hm => by
    simp only [List.mapM_cons, ebind_eq_ok, epure_eq_ok, lk_eq_ok] at hm
    obtain ⟨hu, hu', hl, hl', rfl⟩ := hm
    intro h hh
    rcases List.mem_cons.1 hh with rfl | hh
    · exact Array.mem_of_getElem? hu'
    · exact mapM_lk_mem hl' h hh

/-- One intern with children that decode: the store stays well formed, grows, and the new handle decodes
at the node's kind. -/
theorem intern_step {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.intern v = some (h, st')) : st'.WF ∧ Grows st st' ∧ st'.Decodes h v := by
  obtain ⟨hwf', -, hv, -⟩ := intern_spec hwf hk hi
  exact ⟨hwf', intern_grows hwf hk hi, hwf'.decodes_node hv⟩

/-- The maps of a state are kept along a growth of the store. -/
theorem inv_ext {p : PState} (hp : Inv p) {st' : Store} (_hwf' : st'.WF) (g : Grows p.st st') :
    AllDec st'.decodeN p.names ∧ AllDec st'.decodeL p.levels ∧ AllDec st'.decodeE p.exprs :=
  ⟨allDec_mono (fun _ _ => decodeN_ext g.ext) hp.names,
    allDec_mono (fun _ _ => decodeL_ext g.ext) hp.levels,
    allDec_mono (fun _ _ => decodeE_ext g.ext) hp.exprs⟩

/-! ## The entries -/

theorem nameEntry_grows {p p' : PState} {i : Nat} {r : NameRec} (hp : Inv p)
    (he : nameEntry p i r = .ok p') : Inv p' ∧ Grows p.st p'.st := by
  cases r with
  | str pre x =>
    simp only [nameEntry, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at he
    obtain ⟨_, _, hpr, hpre, ⟨hs, st₁⟩, h1, ⟨h, st₂⟩, h2, rfl⟩ := he
    obtain ⟨w1, g1, -⟩ := intern_step (v := .s x) hp.wf trivial h1
    obtain ⟨-, -, d1⟩ := internS_spec hp.wf h1
    have hk : st₁.KidsOK (.n (.str hpr hs)) :=
      ⟨isSome_mono (d₁ := p.st.decodeN) (d₂ := st₁.decodeN) (fun _ _ => decodeN_ext g1.ext)
        (dec_of_get hp.names hpre), by rw [d1]; rfl⟩
    obtain ⟨w2, g2, d2⟩ := intern_step w1 hk h2
    have g := g1.trans g2
    obtain ⟨hN, hL, hE⟩ := inv_ext hp w2 g
    exact ⟨⟨w2, allDec_push hN d2, hL, hE⟩, g⟩
  | num pre k =>
    simp only [nameEntry, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at he
    obtain ⟨_, _, hpr, hpre, ⟨h, st₁⟩, h1, rfl⟩ := he
    have hk : p.st.KidsOK (.n (.num hpr k)) := dec_of_get hp.names hpre
    obtain ⟨w1, g1, d1⟩ := intern_step hp.wf hk h1
    obtain ⟨hN, hL, hE⟩ := inv_ext hp w1 g1
    exact ⟨⟨w1, allDec_push hN d1, hL, hE⟩, g1⟩

theorem levelEntry_grows {p p' : PState} {i : Nat} {r : LevelRec} (hp : Inv p)
    (he : levelEntry p i r = .ok p') : Inv p' ∧ Grows p.st p'.st := by
  cases r with
  | succ u =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, hu, hu', ⟨h, st₁⟩, h1, rfl⟩ := he
    have hk : p.st.KidsOK (.l (.succ hu)) := dec_of_get hp.levels hu'
    obtain ⟨w1, g1, d1⟩ := intern_step hp.wf hk h1
    obtain ⟨hN, hL, hE⟩ := inv_ext hp w1 g1
    exact ⟨⟨w1, hN, allDec_push hL d1, hE⟩, g1⟩
  | max u v =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, hu, hu', hv, hv', ⟨h, st₁⟩, h1, rfl⟩ := he
    have hk : p.st.KidsOK (.l (.max hu hv)) :=
      ⟨dec_of_get hp.levels hu', dec_of_get hp.levels hv'⟩
    obtain ⟨w1, g1, d1⟩ := intern_step hp.wf hk h1
    obtain ⟨hN, hL, hE⟩ := inv_ext hp w1 g1
    exact ⟨⟨w1, hN, allDec_push hL d1, hE⟩, g1⟩
  | imax u v =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, hu, hu', hv, hv', ⟨h, st₁⟩, h1, rfl⟩ := he
    have hk : p.st.KidsOK (.l (.imax hu hv)) :=
      ⟨dec_of_get hp.levels hu', dec_of_get hp.levels hv'⟩
    obtain ⟨w1, g1, d1⟩ := intern_step hp.wf hk h1
    obtain ⟨hN, hL, hE⟩ := inv_ext hp w1 g1
    exact ⟨⟨w1, hN, allDec_push hL d1, hE⟩, g1⟩
  | param n =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, hn, hn', ⟨h, st₁⟩, h1, rfl⟩ := he
    have hk : p.st.KidsOK (.l (.param hn)) := dec_of_get hp.names hn'
    obtain ⟨w1, g1, d1⟩ := intern_step hp.wf hk h1
    obtain ⟨hN, hL, hE⟩ := inv_ext hp w1 g1
    exact ⟨⟨w1, hN, allDec_push hL d1, hE⟩, g1⟩

/-- The node of an expression line: the store grows and the new handle decodes. -/
theorem exprNode_grows {p : PState} {r : ExprRec} {h : Handle} {st₁ : Store} (hp : Inv p)
    (he : exprNode p r = .ok (h, st₁)) : st₁.WF ∧ Grows p.st st₁ ∧ (st₁.decodeE h).isSome := by
  cases r with
  | bvar k =>
    simp only [exprNode, liftO_eq_ok] at he
    exact intern_step (v := .e (.bvar k)) hp.wf trivial he
  | sort u =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hu, hu', h1⟩ := he
    have hk : p.st.KidsOK (.e (.sort hu)) := dec_of_get hp.levels hu'
    exact intern_step hp.wf hk h1
  | const n us =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hn, hn', hus, hus', ⟨hl, st₁'⟩, h1, h2⟩ := he
    have hk1 : p.st.KidsOK (.ls hus) := fun u hu => hp.levels u (mapM_lk_mem hus' u hu)
    obtain ⟨w1, g1, d1⟩ := intern_step hp.wf hk1 h1
    have hk2 : st₁'.KidsOK (.e (.const hn hl)) :=
      ⟨isSome_mono (d₁ := p.st.decodeN) (d₂ := st₁'.decodeN) (fun _ _ => decodeN_ext g1.ext)
        (dec_of_get hp.names hn'), d1⟩
    obtain ⟨w2, g2, d2⟩ := intern_step w1 hk2 h2
    exact ⟨w2, g1.trans g2, d2⟩
  | app f a =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hf, hf', ha, ha', h1⟩ := he
    have hk : p.st.KidsOK (.e (.app hf ha)) := ⟨dec_of_get hp.exprs hf', dec_of_get hp.exprs ha'⟩
    exact intern_step hp.wf hk h1
  | lam nm bi ty bd =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hf, hf', ha, ha', h1⟩ := he
    have hk : p.st.KidsOK (.e (.lam hf ha)) := ⟨dec_of_get hp.exprs hf', dec_of_get hp.exprs ha'⟩
    exact intern_step hp.wf hk h1
  | forallE nm bi ty bd =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hf, hf', ha, ha', h1⟩ := he
    have hk : p.st.KidsOK (.e (.forallE hf ha)) :=
      ⟨dec_of_get hp.exprs hf', dec_of_get hp.exprs ha'⟩
    exact intern_step hp.wf hk h1
  | letE nm ty vl bd nd =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨ht, ht', hv, hv', hb, hb', h1⟩ := he
    have hk : p.st.KidsOK (.e (.letE ht hv hb)) :=
      ⟨dec_of_get hp.exprs ht', dec_of_get hp.exprs hv', dec_of_get hp.exprs hb'⟩
    exact intern_step hp.wf hk h1
  | proj tn ix sx =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hn, hn', hs, hs', h1⟩ := he
    have hk : p.st.KidsOK (.e (.proj hn ix hs)) :=
      ⟨dec_of_get hp.names hn', dec_of_get hp.exprs hs'⟩
    exact intern_step hp.wf hk h1
  | natVal n =>
    simp only [exprNode, liftO_eq_ok] at he
    exact intern_step (v := .e (.natLit n)) hp.wf trivial he
  | strVal x =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok] at he
    obtain ⟨⟨hs, st₁'⟩, h1, h2⟩ := he
    obtain ⟨w1, g1, -⟩ := intern_step (v := .s x) hp.wf trivial h1
    obtain ⟨-, -, d1⟩ := internS_spec hp.wf h1
    have hk : st₁'.KidsOK (.e (.strLit hs)) := kidsOK_strLit w1 d1
    obtain ⟨w2, g2, d2⟩ := intern_step w1 hk h2
    exact ⟨w2, g1.trans g2, d2⟩
  | byteArrayVal b =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok] at he
    obtain ⟨⟨hb, st₁'⟩, h1, h2⟩ := he
    obtain ⟨w1, g1, -⟩ := intern_step hp.wf (kidsOK_bytes _ b) h1
    obtain ⟨-, -, d1⟩ := internB_spec hp.wf h1
    obtain ⟨w2, g2, d2⟩ := intern_step w1 (kidsOK_byteLit d1) h2
    exact ⟨w2, g1.trans g2, d2⟩

theorem exprEntry_grows {p p' : PState} {i : Nat} {r : ExprRec} (hp : Inv p)
    (he : exprEntry p i r = .ok p') : Inv p' ∧ Grows p.st p'.st := by
  simp only [exprEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok] at he
  obtain ⟨_, _, ⟨h, st₁⟩, hn, rfl⟩ := he
  obtain ⟨w1, g1, d1⟩ := exprNode_grows hp hn
  obtain ⟨hN, hL, hE⟩ := inv_ext hp w1 g1
  exact ⟨⟨w1, hN, hL, allDec_push hE d1⟩, g1⟩

/-! ## One line, the loop, the start -/

theorem applyLineM_grows {room : Room} {p p' : PState} {r : LineRec} {n : Nat} (hp : Inv p)
    (h : applyLineM room p r n = .ok p') : Inv p' ∧ Grows p.st p'.st := by
  unfold applyLineM at h
  by_cases hpl : r.placed (n == 0) = true
  · rw [ite_eq_left hpl] at h
    cases r with
    | header => cases h; exact ⟨hp, Grows.refl _⟩
    | name i x => exact nameEntry_grows hp h
    | level i x => exact levelEntry_grows hp h
    | expr i x => exact exprEntry_grows hp h
    | decl d =>
      simp only [bind, Except.bind] at h
      cases hd : declOfH p d with
      | error e => rw [hd] at h; cases h
      | ok dh =>
        rw [hd] at h
        simp only at h
        by_cases hroom : room p.decls dh = true
        · rw [ite_eq_left hroom] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact ⟨⟨hp.wf, hp.names, hp.levels, hp.exprs⟩, Grows.refl _⟩
        · rw [ite_eq_right hroom] at h
          cases h
  · rw [ite_eq_right hpl] at h
    cases h

theorem loopM_grows {rd : LineReader} {room : Room} {p p' : PState} {b : ByteArray} {i : USize}
    {n : Nat} (hp : Inv p) (h : loopM rd room p b i n = .ok p') : Inv p' ∧ Grows p.st p'.st := by
  induction p, i, n using loopM.induct (rd := rd) (room := room) (b := b) with
  | case1 p i n hi hrdn =>
    rw [loopM, dite_eq_left hi, hrdn] at h; cases h
  | case2 p i n hi r j hrdj e happ =>
    rw [loopM, dite_eq_left hi, hrdj] at h; simp only [happ] at h; cases h
  | case3 p i n hi r j hrdj p₁ happ hj0 =>
    rw [loopM, dite_eq_left hi, hrdj] at h; simp only [happ, hj0, ↓reduceIte] at h
    cases h
    exact applyLineM_grows hp happ
  | case4 p i n hi r j hrdj p₁ happ hj0 hij ih =>
    rw [loopM, dite_eq_left hi, hrdj] at h; simp only [happ, hj0, dite_eq_left hij] at h
    obtain ⟨hp₁, g₁⟩ := applyLineM_grows hp happ
    obtain ⟨hp₂, g₂⟩ := ih hp₁ h
    exact ⟨hp₂, g₁.trans g₂⟩
  | case5 p i n hi r j hrdj p₁ happ hj0 hij =>
    rw [loopM, dite_eq_left hi, hrdj] at h; simp only [happ, hj0, dite_eq_right hij] at h
    cases h
  | case6 p i n hi =>
    rw [loopM, dite_eq_right hi] at h
    cases h
    exact ⟨hp, Grows.refl _⟩

theorem startM_grows {st : Store} {p : PState} (hwf : st.WF) (hs : startM st = .ok p) :
    Inv p ∧ Grows st p.st := by
  simp only [startM, ebind_eq_ok, epure_eq_ok, liftO_eq_ok] at hs
  obtain ⟨⟨ha, st₁⟩, h1, ⟨hz, st₂⟩, h2, rfl⟩ := hs
  obtain ⟨w1, g1, d1⟩ := intern_step (v := .n .anonymous) hwf trivial h1
  obtain ⟨w2, g2, d2⟩ := intern_step (v := .l .zero) w1 trivial h2
  refine ⟨⟨w2, ?_, ?_, ?_⟩, g1.trans g2⟩
  · intro g hg
    simp only [List.mem_toArray, List.mem_singleton] at hg
    subst hg
    exact isSome_mono (d₁ := st₁.decodeN) (d₂ := st₂.decodeN) (fun _ _ => decodeN_ext g2.ext) d1
  · intro g hg
    simp only [List.mem_toArray, List.mem_singleton] at hg
    subst hg
    exact d2
  · intro g hg
    simp at hg

end Grow

open Grow

theorem parseStream_grows {rd : LineReader} {room : Room} {st st' : Store} {b : ByteArray}
    {ds : Array DeclH} (hwf : st.WF) (h : parseStream rd room st b = .ok (st', ds)) :
    ConLecheX86.Link.Kept.Grows st st' := by
  unfold parseStream at h
  by_cases hsz : b.size < USize.size
  · rw [ite_eq_left hsz] at h
    simp only [bind, Except.bind] at h
    cases hs0 : startM st with
    | error e => rw [hs0] at h; cases h
    | ok p₀ =>
      rw [hs0] at h
      simp only at h
      cases hl : loopM rd room p₀ b 0 0 with
      | error e => rw [hl] at h; cases h
      | ok p =>
        rw [hl] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hp₀, g₀⟩ := startM_grows hwf hs0
        obtain ⟨-, g⟩ := loopM_grows hp₀ hl
        exact g₀.trans g
  · rw [ite_eq_right hsz] at h
    cases h

end ConLecheX86.Link.Parse
