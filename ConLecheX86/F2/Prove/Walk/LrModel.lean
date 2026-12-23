import ConLecheX86.Hand.Lx.Sim
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (LvOK)
open ConLecheX86.Hand.Lx (Grown Replays walk_replays replays_grow TabR)

namespace Lr

/-- The levels put into a term, the walk begun with an empty table: the answer and the store. -/
noncomputable def lpGo (ks us : List Handle) (c : Handle) (st : Store) : Option (Handle × Store) :=
  match instLPGoTF2 ks us c { st := st } with
  | some (r, s) => some (r, s.st)
  | none => none

/-- The values put into a term: the answer and the store. -/
noncomputable def revEnter (args : Array Handle) (n k : Nat) (c : Handle) (d : Nat) (st : Store) : Option (Handle × Store) :=
  match instRevEnterF2 memoNever args n k c d { st := st } with
  | some (r, s) => some (r, s.st)
  | none => none

/-- **The walk**: levels and values put into a node that is open at the depth `d` and has level names. -/
noncomputable def go (ks us : List Handle) (args : Array Handle) (n k : Nat) (h : Handle) (d : Nat) (st : Store) :
    Option (Handle × Store) :=
  match st.viewE? h with
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      match (if st.hasLP f then if lbrCut st f d then lpGo ks us f st else go ks us args n k f d st
        else revEnter args n k f d st) with
      | none => none
      | some (f', st) =>
      match (if st.hasLP a then if lbrCut st a d then lpGo ks us a st else go ks us args n k a d st
        else revEnter args n k a d st) with
      | none => none
      | some (a', st) => st.mkApp2 f' a'
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then
      match (if st.hasLP ty then if lbrCut st ty d then lpGo ks us ty st else go ks us args n k ty d st
        else revEnter args n k ty d st) with
      | none => none
      | some (ty', st) =>
      match (if st.hasLP b then if lbrCut st b (d + 1) then lpGo ks us b st else go ks us args n k b (d + 1) st
        else revEnter args n k b (d + 1) st) with
      | none => none
      | some (b', st) => st.mkLam2 ty' b'
    else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
      match (if st.hasLP ty then if lbrCut st ty d then lpGo ks us ty st else go ks us args n k ty d st
        else revEnter args n k ty d st) with
      | none => none
      | some (ty', st) =>
      match (if st.hasLP b then if lbrCut st b (d + 1) then lpGo ks us b st else go ks us args n k b (d + 1) st
        else revEnter args n k b (d + 1) st) with
      | none => none
      | some (b', st) => st.mkForallE2 ty' b'
    else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then
      match (if st.hasLP ty then if lbrCut st ty d then lpGo ks us ty st else go ks us args n k ty d st
        else revEnter args n k ty d st) with
      | none => none
      | some (ty', st) =>
      match (if st.hasLP x then if lbrCut st x d then lpGo ks us x st else go ks us args n k x d st
        else revEnter args n k x d st) with
      | none => none
      | some (x', st) =>
      match (if st.hasLP b then if lbrCut st b (d + 1) then lpGo ks us b st else go ks us args n k b (d + 1) st
        else revEnter args n k b (d + 1) st) with
      | none => none
      | some (b', st) => st.mkLetE2 ty' x' b'
    else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
      match (if st.hasLP e then if lbrCut st e d then lpGo ks us e st else go ks us args n k e d st
        else revEnter args n k e d st) with
      | none => none
      | some (e', st) => st.mkProj2 sn i e'
    else none
  | _ => none
termination_by h

/-- A child at its depth. -/
noncomputable def kid (ks us : List Handle) (args : Array Handle) (n k : Nat) (c : Handle) (d : Nat) (st : Store) :
    Option (Handle × Store) :=
  if st.hasLP c then if lbrCut st c d then lpGo ks us c st else go ks us args n k c d st
  else revEnter args n k c d st

variable {ks us : List Handle} {args : Array Handle} {n k : Nat}

theorem kid_free {c : Handle} {d : Nat} {st : Store} (h : st.hasLP c = false) :
    kid ks us args n k c d st = revEnter args n k c d st := by simp [kid, h]

theorem kid_closed {c : Handle} {d : Nat} {st : Store} (h : st.hasLP c = true) (hc : lbrCut st c d = true) :
    kid ks us args n k c d st = lpGo ks us c st := by simp [kid, h, hc]

theorem kid_open {c : Handle} {d : Nat} {st : Store} (h : st.hasLP c = true) (hc : lbrCut st c d = false) :
    kid ks us args n k c d st = go ks us args n k c d st := by simp [kid, h, hc]

/-! ## The walk of a node -/

theorem go_app {st st1 st2 : Store} {h f a f' a' : Handle} {d : Nat} (hv : st.viewE? h = some (.app f a))
    (hf : f < h) (ha : a < h) (h1 : kid ks us args n k f d st = some (f', st1))
    (h2 : kid ks us args n k a d st1 = some (a', st2)) : go ks us args n k h d st = st2.mkApp2 f' a' := by
  unfold kid at h1 h2
  rw [go.eq_def]
  simp only [hv, dif_pos hf, dif_pos ha, h1, h2]

theorem go_lam {st st1 st2 : Store} {h ty b ty' b' : Handle} {d : Nat} (hv : st.viewE? h = some (.lam ty b))
    (ht : ty < h) (hb : b < h) (h1 : kid ks us args n k ty d st = some (ty', st1))
    (h2 : kid ks us args n k b (d + 1) st1 = some (b', st2)) :
    go ks us args n k h d st = st2.mkLam2 ty' b' := by
  unfold kid at h1 h2
  rw [go.eq_def]
  simp only [hv, dif_pos ht, dif_pos hb, h1, h2]

theorem go_pi {st st1 st2 : Store} {h ty b ty' b' : Handle} {d : Nat} (hv : st.viewE? h = some (.forallE ty b))
    (ht : ty < h) (hb : b < h) (h1 : kid ks us args n k ty d st = some (ty', st1))
    (h2 : kid ks us args n k b (d + 1) st1 = some (b', st2)) :
    go ks us args n k h d st = st2.mkForallE2 ty' b' := by
  unfold kid at h1 h2
  rw [go.eq_def]
  simp only [hv, dif_pos ht, dif_pos hb, h1, h2]

theorem go_letE {st st1 st2 st3 : Store} {h ty x b ty' x' b' : Handle} {d : Nat}
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h)
    (h1 : kid ks us args n k ty d st = some (ty', st1)) (h2 : kid ks us args n k x d st1 = some (x', st2))
    (h3 : kid ks us args n k b (d + 1) st2 = some (b', st3)) :
    go ks us args n k h d st = st3.mkLetE2 ty' x' b' := by
  unfold kid at h1 h2 h3
  rw [go.eq_def]
  simp only [hv, dif_pos ht, dif_pos hx, dif_pos hb, h1, h2, h3]

theorem go_proj {st st1 : Store} {h sn e e' : Handle} {i d : Nat} (hv : st.viewE? h = some (.proj sn i e))
    (he : e < h) (h1 : kid ks us args n k e d st = some (e', st1)) :
    go ks us args n k h d st = st1.mkProj2 sn i e' := by
  unfold kid at h1
  rw [go.eq_def]
  simp only [hv, dif_pos he, h1]

/-! ## Answers that stand -/

/-- **An answer that stands** at `st`: in every store grown from `st` the function answers `r` and leaves the store. -/
def Fix (f : Store → Option (Handle × Store)) (st : Store) (r : Handle) : Prop :=
  ∀ t, Grown st t → f t = some (r, t)

theorem Fix.grow {f : Store → Option (Handle × Store)} {st st' : Store} {r : Handle} (h : Fix f st r)
    (hg : Grown st st') : Fix f st' r :=
  fun t ht => h t ⟨hg.1, ht.2.1, Ext.trans hg.2.2 ht.2.2⟩

/-- The level walk's answer stands. -/
theorem lpGo_fix {c r : Handle} {st st' : Store} (hwf : st.WF2) (hl : LvOK ks us st = true) (hx : Ext st st')
    (h : lpGo ks us c st = some (r, st')) : Fix (lpGo ks us c) st' r := by
  unfold lpGo at h
  split at h
  · rename_i r0 s hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hr, -⟩ := walk_replays (s := { st := st }) hwf hl (TabR.empty ks us st) hs
    intro t ht
    obtain ⟨tb, hw⟩ := replays_grow (ConLecheX86.Prove.F5c.lvOK_ext hx hl) hr ht
    unfold lpGo
    rw [hw]
  · cases h

/-- The substitution walk's answer stands. -/
theorem revEnter_fix {As : Array Expr} (hn : n ≤ args.size) (hkn : k ≤ n) {c r : Handle} {d : Nat} {st st' : Store}
    {C : Expr} (hwf : st.WF) (ha : ArgsDec st args As) (hd : st.decodeE c = some C)
    (h : revEnter args n k c d st = some (r, st')) : Fix (revEnter args n k c d) st' r := by
  unfold revEnter at h
  split at h
  · rename_i r0 s hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro t ht
    have := (enter_stable (instRevGo_stable (As := As) hn k hkn c) (instRevGo_specF2 hn k hkn c)
      ⟨hwf, ha, MemoOK.empty _ _⟩ hd hs).2 { st := t } ht.2.1.toWF ht.2.2
    unfold revEnter
    rw [this]
  · cases h

/-- A made node is found again in every store grown from the one it was made in. -/
theorem make_fix {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF) (h : st.internE2 v = some (r, st')) :
    ∀ t, Grown st' t → t.internE2 v = some (r, t) := fun t ht =>
  intern2_hitW ht.2.1.toWF (ht.2.2.node? (intern_node_2w hwf h).1)

theorem fix_app {st st2 st3 : Store} {h f a f' a' r : Handle} {d : Nat} (hwf : st2.WF)
    (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h) (hg : Ext st st3)
    (h1 : Fix (kid ks us args n k f d) st3 f') (h2 : Fix (kid ks us args n k a d) st3 a')
    (hm : st2.mkApp2 f' a' = some (r, st3)) : Fix (go ks us args n k h d) st3 r := fun t ht => by
  rw [go_app ((Ext.trans hg ht.2.2).viewE? hv) hf ha (h1 t ht) (h2 t ht)]
  exact make_fix hwf hm t ht

theorem fix_lam {st st2 st3 : Store} {h ty b ty' b' r : Handle} {d : Nat} (hwf : st2.WF)
    (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h) (hg : Ext st st3)
    (h1 : Fix (kid ks us args n k ty d) st3 ty') (h2 : Fix (kid ks us args n k b (d + 1)) st3 b')
    (hm : st2.mkLam2 ty' b' = some (r, st3)) : Fix (go ks us args n k h d) st3 r := fun t hgt => by
  rw [go_lam ((Ext.trans hg hgt.2.2).viewE? hv) ht hb (h1 t hgt) (h2 t hgt)]
  exact make_fix hwf hm t hgt

theorem fix_pi {st st2 st3 : Store} {h ty b ty' b' r : Handle} {d : Nat} (hwf : st2.WF)
    (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hg : Ext st st3)
    (h1 : Fix (kid ks us args n k ty d) st3 ty') (h2 : Fix (kid ks us args n k b (d + 1)) st3 b')
    (hm : st2.mkForallE2 ty' b' = some (r, st3)) : Fix (go ks us args n k h d) st3 r := fun t hgt => by
  rw [go_pi ((Ext.trans hg hgt.2.2).viewE? hv) ht hb (h1 t hgt) (h2 t hgt)]
  exact make_fix hwf hm t hgt

theorem fix_letE {st st3 st4 : Store} {h ty x b ty' x' b' r : Handle} {d : Nat} (hwf : st3.WF)
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h) (hg : Ext st st4)
    (h1 : Fix (kid ks us args n k ty d) st4 ty') (h2 : Fix (kid ks us args n k x d) st4 x')
    (h3 : Fix (kid ks us args n k b (d + 1)) st4 b') (hm : st3.mkLetE2 ty' x' b' = some (r, st4)) :
    Fix (go ks us args n k h d) st4 r := fun t hgt => by
  rw [go_letE ((Ext.trans hg hgt.2.2).viewE? hv) ht hx hb (h1 t hgt) (h2 t hgt) (h3 t hgt)]
  exact make_fix hwf hm t hgt

theorem fix_proj {st st1 st2 : Store} {h sn e e' r : Handle} {i d : Nat} (hwf : st1.WF)
    (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) (hg : Ext st st2)
    (h1 : Fix (kid ks us args n k e d) st2 e') (hm : st1.mkProj2 sn i e' = some (r, st2)) :
    Fix (go ks us args n k h d) st2 r := fun t hgt => by
  rw [go_proj ((Ext.trans hg hgt.2.2).viewE? hv) he (h1 t hgt)]
  exact make_fix hwf hm t hgt

/-- The level bit and the cutoff of a handle that decodes are the same in every larger store, so a child keeps its way. -/
theorem kid_fix_free {st : Store} {c r : Handle} {d : Nat} {C : Expr} (hd : st.decodeE c = some C)
    (hc : st.hasLP c = false) (h : Fix (revEnter args n k c d) st r) : Fix (kid ks us args n k c d) st r := fun t ht => by
  rw [kid_free (by rw [← hc]; exact ConLecheX86.Hand.Lx.hasLP_ext_dec ht.2.2 (by rw [hd]; rfl))]
  exact h t ht

theorem kid_fix_closed {st : Store} {c r : Handle} {d : Nat} {C : Expr} (hd : st.decodeE c = some C)
    (hc : st.hasLP c = true) (hl : lbrCut st c d = true) (h : Fix (lpGo ks us c) st r) :
    Fix (kid ks us args n k c d) st r := fun t ht => by
  rw [kid_closed (by rw [← hc]; exact ConLecheX86.Hand.Lx.hasLP_ext_dec ht.2.2 (by rw [hd]; rfl))
    (by rw [lbrCut_ext ht.2.2 hd]; exact hl)]
  exact h t ht

theorem kid_fix_open {st : Store} {c r : Handle} {d : Nat} {C : Expr} (hd : st.decodeE c = some C)
    (hc : st.hasLP c = true) (hl : lbrCut st c d = false) (h : Fix (go ks us args n k c d) st r) :
    Fix (kid ks us args n k c d) st r := fun t ht => by
  rw [kid_open (by rw [← hc]; exact ConLecheX86.Hand.Lx.hasLP_ext_dec ht.2.2 (by rw [hd]; rfl))
    (by rw [lbrCut_ext ht.2.2 hd]; exact hl)]
  exact h t ht

end Lr

end ConLecheX86.F2.Prove.Walk
