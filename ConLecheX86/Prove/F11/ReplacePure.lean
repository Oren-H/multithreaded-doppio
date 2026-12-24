-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.Positivity
import ConLecheX86.M3a.Spine

namespace ConLecheX86.Prove.F11.Replace

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind

/-- The map at the level `n` of the nested read-backs: `holeImg`'s level replaced, the other maps unchanged. -/
def FvMap.atLevel : FvMap → Nat → FvMap
  | .holeImg ctx prog _, n => .holeImg ctx prog n
  | f, _ => f

/-- **The map's handles live in `st`** (the contracts' precondition, the facts' hypothesis): every handle the map
hands out or uses decodes; a `holeImg` map's level is at most its stack prefix's length. -/
def FvMapOK (st : Store) : FvMap → Prop
  | .holeImg ctx prog n => n ≤ prog.length ∧ (∀ x ∈ ctx.names, (st.decodeN x).isSome) ∧
      (st.decodeLs ctx.lvls).isSome ∧ (∀ x ∈ ctx.params, (st.decodeE x).isSome) ∧
      ∀ hl ∈ prog, (st.decodeN hl.key.cname).isSome ∧ (st.decodeLs hl.key.lvls).isSome ∧
        ∀ x ∈ hl.key.ds, (st.decodeE x).isSome
  | .keyMap ds holes => ∀ x ∈ ds ++ holes, (st.decodeE x).isSome
  | .erase => True
  | .canon pfvs => ∀ x ∈ pfvs, (st.decodeE x).isSome

/-! ## `replaceFVars`, `fvMapAt`, `nestHoleImg` -/

mutual

/-- The memo-free `replaceFVarsGo f _ _ h` on stores. -/
def rfv (f : FvMap) (h : Handle) (st : Store) : Option (Handle × Store) :=
  match st.viewE? h with
  | none => none
  | some (.fvar i _) =>
    match fvAt f i st with
    | none => none
    | some (some r, st') => some (r, st')
    | some (none, st') => some (h, st')
  | some (.app a b) =>
    if a < h then if b < h then
      match rfv f a st with
      | none => none
      | some (a2, st) =>
      match rfv f b st with
      | none => none
      | some (b2, st) => st.mkApp a2 b2
    else none else none
  | some (.lam t b) =>
    if t < h then if b < h then
      match rfv f t st with
      | none => none
      | some (t2, st) =>
      match rfv f b st with
      | none => none
      | some (b2, st) => st.mkLam t2 b2
    else none else none
  | some (.forallE t b) =>
    if t < h then if b < h then
      match rfv f t st with
      | none => none
      | some (t2, st) =>
      match rfv f b st with
      | none => none
      | some (b2, st) => st.mkForallE t2 b2
    else none else none
  | some (.letE t v b) =>
    if t < h then if v < h then if b < h then
      match rfv f t st with
      | none => none
      | some (t2, st) =>
      match rfv f v st with
      | none => none
      | some (v2, st) =>
      match rfv f b st with
      | none => none
      | some (b2, st) => st.mkLetE t2 v2 b2
    else none else none else none
  | some (.proj s i x) =>
    if x < h then
      match rfv f x st with
      | none => none
      | some (x2, st) => st.mkProj s i x2
    else none
  | some _ => some (h, st)
termination_by (f.rank, 0, h + 1)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, FvMap.rank] at *; (try split at *) <;> (try simp_all) <;> omega)

/-- The memo-free `fvMapAt f i` on stores. -/
def fvAt (f : FvMap) (i : Nat) (st : Store) : Option (Option Handle × Store) :=
  match f with
  | .holeImg ctx prog n => holeS ctx prog n i st
  | .keyMap ds holes => some (nestKeyMap ds holes i, st)
  | .erase =>
    match st.mkLZero with
    | none => none
    | some (z, st) =>
    match st.mkSort z with
    | none => none
    | some (s, st) =>
    match st.mkFVar i s with
    | none => none
    | some (v, st) => some (some v, st)
  | .canon pfvs => some (pfvs[i]?, st)
termination_by (f.rank, 0, 0)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, FvMap.rank] at *; (try split at *) <;> (try simp_all) <;> omega)

/-- The memo-free `nestHoleImg ctx prog n i` on stores. -/
def holeS (ctx : NestCtx) (prog : List NestHole) (n i : Nat) (st : Store) : Option (Option Handle × Store) :=
  match n with
  | 0 =>
    if ctx.nP ≤ i ∧ i < ctx.hiAt 0 then
      match st.mkConst (ctx.names.getD (i - ctx.nP) default) ctx.lvls with
      | none => none
      | some (hd, st) =>
      match mkAppNW st hd ctx.params with
      | none => none
      | some (r, st) => some (some r, st)
    else some (none, st)
  | n + 1 =>
    if i = ctx.hiAt n then
      match rfvList (.holeImg ctx prog n) (prog.getD n default).key.ds st with
      | none => none
      | some (ds, st) =>
      match st.mkConst (prog.getD n default).key.cname (prog.getD n default).key.lvls with
      | none => none
      | some (hd, st) =>
      match mkAppNW st hd ds with
      | none => none
      | some (r, st) => some (some r, st)
    else holeS ctx prog n i st
termination_by (n, 2, 0)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, FvMap.rank] at *; (try split at *) <;> (try simp_all) <;> omega)

/-- The memo-free `xs.mapM (replaceFVars f)` on stores, in order. -/
def rfvList (f : FvMap) (xs : List Handle) (st : Store) : Option (List Handle × Store) :=
  match xs with
  | [] => some ([], st)
  | x :: xs =>
    match rfv f x st with
    | none => none
    | some (y, st) =>
    match rfvList f xs st with
    | none => none
    | some (ys, st) => some (y :: ys, st)
termination_by (f.rank, 1, xs.length)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, FvMap.rank] at *; (try split at *) <;> (try simp_all) <;> omega)

end

/-! ## `replaceApps` -/

/-- The read-only `phApp? b e n` on a store (`none` = a dangling handle, M4b's failure). -/
def phAppS (b : Nat) (st : Store) : Handle → Nat → Option (Option (Handle × Handle))
  | e, 0 =>
    match st.viewE? e with
    | none => none
    | some (.const c us) => some (some (c, us))
    | some _ => some none
  | e, n + 1 =>
    match st.viewE? e with
    | none => none
    | some (.app f a) =>
      match st.viewE? a with
      | none => none
      | some (.fvar j _) => if j = b + n then phAppS b st f n else some none
      | some _ => some none
    | some _ => some none

/-- The memo-free `nestCanonSub names us n c v` on stores. -/
def canonSubS (names : List Handle) (us : Handle) (n : Nat) (c v : Handle) (st : Store) :
    Option (Option Handle × Store) :=
  if v = us then
    match names.findIdx? (· == c) with
    | none => some (none, st)
    | some m =>
      match st.mkLZero with
      | none => none
      | some (z, st) =>
      match st.mkSort z with
      | none => none
      | some (s, st) =>
      match st.mkFVar (n + m) s with
      | none => none
      | some (r, st) => some (some r, st)
  else some (none, st)

/-- The memo-free `appHole? names us b n e` on stores. -/
def appHoleS (names : List Handle) (us : Handle) (b n : Nat) (e : Handle) (st : Store) :
    Option (Option Handle × Store) :=
  match phAppS b st e n with
  | none => none
  | some none => some (none, st)
  | some (some (c, v)) => canonSubS names us n c v st

/-- The memo-free `replaceAppsGo names us b n _ _ h` on stores. -/
def rapp (names : List Handle) (us : Handle) (b n : Nat) (h : Handle) (st : Store) : Option (Handle × Store) :=
  match st.viewE? h with
  | none => none
  | some (.const _ _) =>
    match appHoleS names us b n h st with
    | none => none
    | some (some r, st') => some (r, st')
    | some (none, st') => some (h, st')
  | some (.app a x) =>
    match appHoleS names us b n h st with
    | none => none
    | some (some r, st') => some (r, st')
    | some (none, st) =>
    if a < h then if x < h then
      match rapp names us b n a st with
      | none => none
      | some (a2, st) =>
      match rapp names us b n x st with
      | none => none
      | some (x2, st) => st.mkApp a2 x2
    else none else none
  | some (.lam t bd) =>
    if t < h then if bd < h then
      match rapp names us b n t st with
      | none => none
      | some (t2, st) =>
      match rapp names us b n bd st with
      | none => none
      | some (b2, st) => st.mkLam t2 b2
    else none else none
  | some (.forallE t bd) =>
    if t < h then if bd < h then
      match rapp names us b n t st with
      | none => none
      | some (t2, st) =>
      match rapp names us b n bd st with
      | none => none
      | some (b2, st) => st.mkForallE t2 b2
    else none else none
  | some (.letE t v bd) =>
    if t < h then if v < h then if bd < h then
      match rapp names us b n t st with
      | none => none
      | some (t2, st) =>
      match rapp names us b n v st with
      | none => none
      | some (v2, st) =>
      match rapp names us b n bd st with
      | none => none
      | some (b2, st) => st.mkLetE t2 v2 b2
    else none else none else none
  | some (.proj s i x) =>
    if x < h then
      match rapp names us b n x st with
      | none => none
      | some (x2, st) => st.mkProj s i x2
    else none
  | some _ => some (h, st)
termination_by h

end ConLecheX86.Prove.F11.Replace
