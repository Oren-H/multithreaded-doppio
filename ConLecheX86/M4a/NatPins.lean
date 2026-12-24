-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.Core
public import ConLeche.Kernel.CheckDecl
public import ConLecheX86.M6.Pins

@[expose] public section

namespace ConLecheX86.Model.NatPins

open ConLeche

/-! ## 1. Tree intern (find or add) of con-leche's constant data -/

/-- Intern a name (find or add, component by component). -/
def internNameT : Name → Store → Option (Handle × Store)
  | .anonymous, st => st.mkNAnon
  | .str p x, st =>
    match internNameT p st with
    | some (hp, st₁) =>
      match st₁.internS x with
      | some (hx, st₂) => st₂.mkNStr hp hx
      | none => none
    | none => none
  | .num p k, st =>
    match internNameT p st with
    | some (hp, st₁) => st₁.mkNNum hp k
    | none => none

/-- Intern a list of names. -/
def internNamesT : List Name → Store → Option (List Handle × Store)
  | [], st => some ([], st)
  | n :: ns, st =>
    match internNameT n st with
    | some (h, st₁) =>
      match internNamesT ns st₁ with
      | some (hs, st₂) => some (h :: hs, st₂)
      | none => none
    | none => none

/-- Intern a level. -/
def internLevelT : Level → Store → Option (Handle × Store)
  | .zero, st => st.mkLZero
  | .succ u, st =>
    match internLevelT u st with
    | some (hu, st₁) => st₁.mkLSucc hu
    | none => none
  | .max u v, st =>
    match internLevelT u st with
    | some (hu, st₁) =>
      match internLevelT v st₁ with
      | some (hv, st₂) => st₂.mkLMax hu hv
      | none => none
    | none => none
  | .imax u v, st =>
    match internLevelT u st with
    | some (hu, st₁) =>
      match internLevelT v st₁ with
      | some (hv, st₂) => st₂.mkLIMax hu hv
      | none => none
    | none => none
  | .param n, st =>
    match internNameT n st with
    | some (hn, st₁) => st₁.mkLParam hn
    | none => none

/-- Intern the levels of a list, one handle each. -/
def internLevelsT : List Level → Store → Option (List Handle × Store)
  | [], st => some ([], st)
  | u :: us, st =>
    match internLevelT u st with
    | some (h, st₁) =>
      match internLevelsT us st₁ with
      | some (hs, st₂) => some (h :: hs, st₂)
      | none => none
    | none => none

/-- Intern a level LIST node. -/
def internLsT (us : List Level) (st : Store) : Option (Handle × Store) :=
  match internLevelsT us st with
  | some (hs, st₁) => st₁.internLs hs
  | none => none

/-- The memo of the term intern: con-leche term ↦ its handle (hash: con-leche's `O(1)` field; `==`:
pointer-first). -/
abbrev EMemo := Std.HashMap Expr Handle

/-- The node `h` is a variable of type `ty` that stands as number `i` in the open context. -/
def isVarAs (st : Store) (i : Nat) (ty h : Handle) : Bool :=
  match st.viewE? h with
  | some (.fvar j a) => a == ty && Store.numIn st.ctx h j == i
  | _ => false

/-- The variable that stands as number `i` with type `ty`, in every open context (`Store.numIn`): a number that is free there is made (the pins' own
case); a number that means a node is that node: the one at its place, or the one it codes. -/
def mkVarAs (st : Store) (i : Nat) (ty : Handle) : Option (Handle × Store) :=
  if i < 2 ^ 29 ∧ st.ctx[i]?.getD 0 = 0 then st.mkFVar i ty
  else if isVarAs st i ty (st.ctx[i]?.getD 0) then some (st.ctx[i]?.getD 0, st)
  else if isVarAs st i ty ((i - 2 ^ 29 - st.ctx.length) / 2) then some ((i - 2 ^ 29 - st.ctx.length) / 2, st)
  else if (i - 2 ^ 29 - st.ctx.length) / 2 < 2 ^ 29 ∧ Store.numIn st.ctx 0 ((i - 2 ^ 29 - st.ctx.length) / 2) = i then
    st.mkFVar ((i - 2 ^ 29 - st.ctx.length) / 2) ty
  else none

/-- Intern a term (find or add), memoising the compound nodes by the term itself. -/
def internExprGo : Expr → Store → EMemo → Option (Handle × Store × EMemo)
  | .bvar i, st, m =>
    match st.mkBVar i with
    | some (h, st₁) => some (h, st₁, m)
    | none => none
  | .fvar idx ty, st, m =>
    match internExprGo ty st m with
    | some (hty, st₁, m₁) =>
      match mkVarAs st₁ idx hty with
      | some (h, st₂) => some (h, st₂, m₁)
      | none => none
    | none => none
  | .sort u, st, m =>
    match internLevelT u st with
    | some (hu, st₁) =>
      match st₁.mkSort hu with
      | some (h, st₂) => some (h, st₂, m)
      | none => none
    | none => none
  | .const n us, st, m =>
    match internNameT n st with
    | some (hn, st₁) =>
      match internLsT us st₁ with
      | some (hus, st₂) =>
        match st₂.mkConst hn hus with
        | some (h, st₃) => some (h, st₃, m)
        | none => none
      | none => none
    | none => none
  | .lit (.natVal v), st, m =>
    match st.mkNatLit v with
    | some (h, st₁) => some (h, st₁, m)
    | none => none
  | .lit (.strVal x), st, m =>
    match st.internS x with
    | some (hx, st₁) =>
      match st₁.mkStrLit hx with
      | some (h, st₂) => some (h, st₂, m)
      | none => none
    | none => none
  | .lit (.byteArrayVal b), st, m =>
    match st.internB b with
    | some (hb, st₁) =>
      match st₁.mkByteLit hb with
      | some (h, st₂) => some (h, st₂, m)
      | none => none
    | none => none
  | .app f a, st, m =>
    match m[Expr.app f a]? with
    | some h => some (h, st, m)
    | none =>
      match internExprGo f st m with
      | some (hf, st₁, m₁) =>
        match internExprGo a st₁ m₁ with
        | some (ha, st₂, m₂) =>
          match st₂.mkApp hf ha with
          | some (h, st₃) => some (h, st₃, m₂.insert (Expr.app f a) h)
          | none => none
        | none => none
      | none => none
  | .lam ty b, st, m =>
    match m[Expr.lam ty b]? with
    | some h => some (h, st, m)
    | none =>
      match internExprGo ty st m with
      | some (ht, st₁, m₁) =>
        match internExprGo b st₁ m₁ with
        | some (hb, st₂, m₂) =>
          match st₂.mkLam ht hb with
          | some (h, st₃) => some (h, st₃, m₂.insert (Expr.lam ty b) h)
          | none => none
        | none => none
      | none => none
  | .forallE ty b, st, m =>
    match m[Expr.forallE ty b]? with
    | some h => some (h, st, m)
    | none =>
      match internExprGo ty st m with
      | some (ht, st₁, m₁) =>
        match internExprGo b st₁ m₁ with
        | some (hb, st₂, m₂) =>
          match st₂.mkForallE ht hb with
          | some (h, st₃) => some (h, st₃, m₂.insert (Expr.forallE ty b) h)
          | none => none
        | none => none
      | none => none
  | .letE ty v b, st, m =>
    match m[Expr.letE ty v b]? with
    | some h => some (h, st, m)
    | none =>
      match internExprGo ty st m with
      | some (ht, st₁, m₁) =>
        match internExprGo v st₁ m₁ with
        | some (hv, st₂, m₂) =>
          match internExprGo b st₂ m₂ with
          | some (hb, st₃, m₃) =>
            match st₃.mkLetE ht hv hb with
            | some (h, st₄) => some (h, st₄, m₃.insert (Expr.letE ty v b) h)
            | none => none
          | none => none
        | none => none
      | none => none
  | .proj sn i x, st, m =>
    match m[Expr.proj sn i x]? with
    | some h => some (h, st, m)
    | none =>
      match internNameT sn st with
      | some (hs, st₁) =>
        match internExprGo x st₁ m with
        | some (hx, st₂, m₂) =>
          match st₂.mkProj hs i hx with
          | some (h, st₃) => some (h, st₃, m₂.insert (Expr.proj sn i x) h)
          | none => none
        | none => none
      | none => none

/-- Intern a term (a fresh memo). -/
def internExprT (e : Expr) (st : Store) : Option (Handle × Store) :=
  match internExprGo e st {} with
  | some (h, st₁, _) => some (h, st₁)
  | none => none

/-- Intern a list of terms, one memo threaded through (the proofs of one pin variant share subterms). -/
def internExprsGo : List Expr → Store → EMemo → Option (List Handle × Store × EMemo)
  | [], st, m => some ([], st, m)
  | e :: es, st, m =>
    match internExprGo e st m with
    | some (h, st₁, m₁) =>
      match internExprsGo es st₁ m₁ with
      | some (hs, st₂, m₂) => some (h :: hs, st₂, m₂)
      | none => none
    | none => none

/-- Intern a list of terms (a fresh memo). -/
def internExprsT (es : List Expr) (st : Store) : Option (List Handle × Store) :=
  match internExprsGo es st {} with
  | some (hs, st₁, _) => some (hs, st₁)
  | none => none

/-! ## 2. Substitutions on handles -/

/-- The level list at `us` is the empty list (con-leche's `us = []`, on the node). -/
@[inline] def isNilLs (st : Store) (us : Handle) : Bool :=
  match st.viewLs? us with
  | some [] => true
  | _ => false

def substConst0H (n r : Handle) (st : Store) (e : Handle) : Option (Handle × Store) :=
  match st.viewE? e with
  | some (.const c us) => some (if c == n && isNilLs st us then r else e, st)
  | some (.app f a) =>
    if _hf : f < e then
      if _ha : a < e then
        match substConst0H n r st f with
        | some (f', st₁) =>
          match substConst0H n r st₁ a with
          | some (a', st₂) => if f' == f && a' == a then some (e, st₂) else st₂.mkApp f' a'
          | none => none
        | none => none
      else none
    else none
  | some (.proj s i x) =>
    if _hx : x < e then
      match substConst0H n r st x with
      | some (x', st₁) => if x' == x then some (e, st₁) else st₁.mkProj s i x'
      | none => none
    else none
  | _ => some (e, st)
termination_by e

/-- The memo of `substConstAllGo`: input handle ↦ result handle. -/
abbrev HMemo := Std.HashMap Handle Handle

def substConstAllGo (n r : Handle) (st : Store) (m : HMemo) (e : Handle) :
    Option (Handle × Store × HMemo) :=
  match st.viewE? e with
  | some (.const c us) => some (if c == n && isNilLs st us then r else e, st, m)
  | some (.app f a) =>
    match m[e]? with
    | some e' => some (e', st, m)
    | none =>
      if _hf : f < e then
        if _ha : a < e then
          match substConstAllGo n r st m f with
          | some (f', st₁, m₁) =>
            match substConstAllGo n r st₁ m₁ a with
            | some (a', st₂, m₂) =>
              if f' == f && a' == a then some (e, st₂, m₂.insert e e)
              else
                match st₂.mkApp f' a' with
                | some (e', st₃) => some (e', st₃, m₂.insert e e')
                | none => none
            | none => none
          | none => none
        else none
      else none
  | some (.lam ty b) =>
    match m[e]? with
    | some e' => some (e', st, m)
    | none =>
      if _hf : ty < e then
        if _ha : b < e then
          match substConstAllGo n r st m ty with
          | some (ty', st₁, m₁) =>
            match substConstAllGo n r st₁ m₁ b with
            | some (b', st₂, m₂) =>
              if ty' == ty && b' == b then some (e, st₂, m₂.insert e e)
              else
                match st₂.mkLam ty' b' with
                | some (e', st₃) => some (e', st₃, m₂.insert e e')
                | none => none
            | none => none
          | none => none
        else none
      else none
  | some (.forallE ty b) =>
    match m[e]? with
    | some e' => some (e', st, m)
    | none =>
      if _hf : ty < e then
        if _ha : b < e then
          match substConstAllGo n r st m ty with
          | some (ty', st₁, m₁) =>
            match substConstAllGo n r st₁ m₁ b with
            | some (b', st₂, m₂) =>
              if ty' == ty && b' == b then some (e, st₂, m₂.insert e e)
              else
                match st₂.mkForallE ty' b' with
                | some (e', st₃) => some (e', st₃, m₂.insert e e')
                | none => none
            | none => none
          | none => none
        else none
      else none
  | some (.letE ty v b) =>
    match m[e]? with
    | some e' => some (e', st, m)
    | none =>
      if _hf : ty < e then
        if _hv : v < e then
          if _ha : b < e then
            match substConstAllGo n r st m ty with
            | some (ty', st₁, m₁) =>
              match substConstAllGo n r st₁ m₁ v with
              | some (v', st₂, m₂) =>
                match substConstAllGo n r st₂ m₂ b with
                | some (b', st₃, m₃) =>
                  if ty' == ty && v' == v && b' == b then some (e, st₃, m₃.insert e e)
                  else
                    match st₃.mkLetE ty' v' b' with
                    | some (e', st₄) => some (e', st₄, m₃.insert e e')
                    | none => none
                | none => none
              | none => none
            | none => none
          else none
        else none
      else none
  | some (.proj sn i x) =>
    match m[e]? with
    | some e' => some (e', st, m)
    | none =>
      if _hx : x < e then
        match substConstAllGo n r st m x with
        | some (x', st₁, m₁) =>
          if x' == x then some (e, st₁, m₁.insert e e)
          else
            match st₁.mkProj sn i x' with
            | some (e', st₂) => some (e', st₂, m₁.insert e e')
            | none => none
        | none => none
      else none
  | _ => some (e, st, m)
termination_by e

/-- `Expr.substConstAll` on handles (a fresh memo). -/
def substConstAllH (n r : Handle) (e : Handle) (st : Store) : Option (Handle × Store) :=
  match substConstAllGo n r st {} e with
  | some (e', st₁, _) => some (e', st₁)
  | none => none

/-- `es.map (Expr.substConstAll N R)` on handles, one memo threaded through (con-leche's
`(divModCertProofs ps c).map (Expr.substConstAllC c value')`: each variant's proofs substituted once). -/
def substConstAllListGo (n r : Handle) : List Handle → Store → HMemo → Option (List Handle × Store × HMemo)
  | [], st, m => some ([], st, m)
  | e :: es, st, m =>
    match substConstAllGo n r st m e with
    | some (e', st₁, m₁) =>
      match substConstAllListGo n r es st₁ m₁ with
      | some (es', st₂, m₂) => some (e' :: es', st₂, m₂)
      | none => none
    | none => none

/-- `es.map (Expr.substConstAll N R)` on handles (a fresh memo). -/
def substConstAllListH (n r : Handle) (es : List Handle) (st : Store) : Option (List Handle × Store) :=
  match substConstAllListGo n r es st {} with
  | some (es', st₁, _) => some (es', st₁)
  | none => none

/-- `hs.map (Expr.substConst0 N R)` on handles. -/
def substConst0ListH (n r : Handle) : List Handle → Store → Option (List Handle × Store)
  | [], st => some ([], st)
  | e :: es, st =>
    match substConst0H n r st e with
    | some (e', st₁) =>
      match substConst0ListH n r es st₁ with
      | some (es', st₂) => some (e' :: es', st₂)
      | none => none
    | none => none

/-! ## 3. The resolution walk (`Expr.constsResolve`) -/

/-- The visited set of `crGo`: handles already known to resolve. -/
abbrev VisSet := Std.HashSet Handle

/-- The sequencing of `crGo`: a `true` goes on with `k`, a `false` ends the walk, a give-up stays one. -/
@[inline] def crThen (r : Option (Bool × VisSet)) (k : VisSet → Option (Bool × VisSet)) :
    Option (Bool × VisSet) :=
  match r with
  | some (true, v) => k v
  | some (false, v) => some (false, v)
  | none => none

/-- **`Expr.constsResolve env E`** on a handle `e` decoding to `E`, at a view `V` denoting `env`: a DAG walk
with a visited set (a handle once found to resolve is not walked again; a `false` ends the walk). `natOk`,
`strOk.1` and `strOk.2` are the literal guards of `Nat`, string and byte array literals (`natLitStored`,
`strLitStored`, `byteLitStored`: lookups), computed once by the caller (`litFlagsH`). Every `const` and `proj` name is looked up by its
handle (`EnvV.findV`); `fvar` annotations are walked, as in con-leche. Gives up only on a handle that is not a
term node or a child not below its parent (never under `WF`). -/
def crGo (st : Store) (V : EnvV) (natOk : Bool) (strOk : Bool × Bool) (vis : VisSet) (e : Handle) :
    Option (Bool × VisSet) :=
  if vis.contains e then some (true, vis)
  else
    match st.viewE? e with
    | some (.bvar _) => some (true, vis)
    | some (.sort _) => some (true, vis)
    | some (.natLit _) => some (natOk, vis)
    | some (.strLit w) => some (if w < byteMark then strOk.1 else strOk.2, vis)
    | some (.const n _) => some ((V.findV st n).isSome, vis)
    | some (.fvar _ ty) =>
      if _hty : ty < e then
        crThen (crGo st V natOk strOk vis ty) fun v₁ => some (true, v₁.insert e)
      else none
    | some (.app f a) =>
      if _hf : f < e then
        if _ha : a < e then
          crThen (crGo st V natOk strOk vis f) fun v₁ =>
            crThen (crGo st V natOk strOk v₁ a) fun v₂ => some (true, v₂.insert e)
        else none
      else none
    | some (.lam ty b) =>
      if _hf : ty < e then
        if _ha : b < e then
          crThen (crGo st V natOk strOk vis ty) fun v₁ =>
            crThen (crGo st V natOk strOk v₁ b) fun v₂ => some (true, v₂.insert e)
        else none
      else none
    | some (.forallE ty b) =>
      if _hf : ty < e then
        if _ha : b < e then
          crThen (crGo st V natOk strOk vis ty) fun v₁ =>
            crThen (crGo st V natOk strOk v₁ b) fun v₂ => some (true, v₂.insert e)
        else none
      else none
    | some (.letE ty v b) =>
      if _hf : ty < e then
        if _hv : v < e then
          if _ha : b < e then
            crThen (crGo st V natOk strOk vis ty) fun v₁ =>
              crThen (crGo st V natOk strOk v₁ v) fun v₂ =>
                crThen (crGo st V natOk strOk v₂ b) fun v₃ => some (true, v₃.insert e)
          else none
        else none
      else none
    | some (.proj sn _ x) =>
      if _hx : x < e then
        if (V.findV st sn).isSome then
          crThen (crGo st V natOk strOk vis x) fun v₁ => some (true, v₁.insert e)
        else some (false, vis)
      else none
    | none => none
termination_by e

/-! ## 4. The arms, in the core's monad -/

/-- A non-local exit. -/
@[inline] def exitW {σ α : Type} (x : Exit) : WM σ α := fun _ => .error x

variable (C : CoreI)

/-- The current store. -/
@[inline] def getSt : WM C.CS Store := fun s => .ok (C.store s, s)

/-- The name a NAME handle decodes to (a name: small data); gives up if it does not decode. -/
def nameOf (h : Handle) : WM C.CS Name := fun s =>
  match (C.store s).decodeN h with
  | some N => .ok (N, s)
  | none => .error .exhausted

/-- The names a list of NAME handles decodes to; gives up if one does not decode. -/
def namesOf (hs : List Handle) : WM C.CS (List Name) := fun s =>
  match (C.store s).decNs hs with
  | some Ns => .ok (Ns, s)
  | none => .error .exhausted

/-- The handle of a con-leche name (find or add). -/
def nameH (N : Name) : WM C.CS Handle := C.liftStore (internNameT N)

/-- The handle of a con-leche term (find or add). -/
def exprH (e : Expr) : WM C.CS Handle := C.liftStore (internExprT e)

/-- `env.find? N` at the view, by the interned name. -/
def findN (V : EnvV) (N : Name) : WM C.CS (Option CInfoH) := do
  let h ← nameH C N
  let st ← getSt C
  pure (V.findV st h)

/-- `env.find? (decode c)` at the view, by the name handle `c`. -/
def findHd (V : EnvV) (c : Handle) : WM C.CS (Option CInfoH) := do
  let st ← getSt C
  pure (V.findV st c)

/-- `h` decodes to the con-leche term `T`. -/
def isExpr (h : Handle) (T : Expr) : WM C.CS Bool := do
  let t ← exprH C T
  pure (h == t)

/-- `ConstantVal.matchesPin cv pin` on a constant value on handles: its name and level parameters decoded
(names), its type compared by handle with the pin's type interned. -/
def matchesPinH (cv : CValH) (pin : ConstantVal) : WM C.CS Bool := do
  let n ← nameOf C cv.name
  if n = pin.name then
    let lps ← namesOf C cv.lps
    if lps = pin.levelParams then isExpr C cv.type pin.type else pure false
  else pure false

/-! ### The literal guards and the `Nat` basis (`natIndOk`, `natZeroOk`, `natSuccOk`, `natLitSupported`) -/

/-- `natIndOk (env.find? natName)`. -/
def natIndOkH (o : Option CInfoH) : WM C.CS Bool :=
  match o with
  | some (.indInfo cv _) => if cv.lps.isEmpty then isExpr C cv.type (.sort (.succ .zero)) else pure false
  | _ => pure false

/-- `natZeroOk (env.find? natZeroName)`. -/
def natZeroOkH (o : Option CInfoH) : WM C.CS Bool :=
  match o with
  | some (.ctorInfo cv _ _ _) => if cv.lps.isEmpty then isExpr C cv.type (.const natName []) else pure false
  | _ => pure false

/-- `natSuccOk (env.find? natSuccName)` (its `match` on `.forallE (.const c1 []) (.const c2 [])` with
`c1 == natName && c2 == natName` is the term compare with `.forallE (.const natName []) (.const natName [])`). -/
def natSuccOkH (o : Option CInfoH) : WM C.CS Bool :=
  match o with
  | some (.ctorInfo cv _ _ _) =>
    if cv.lps.isEmpty then isExpr C cv.type (.forallE (.const natName []) (.const natName []))
    else pure false
  | _ => pure false

/-- `natLitSupported env`. -/
def natLitSupportedH (V : EnvV) : WM C.CS Bool := do
  if ← natIndOkH C (← findN C V natName) then
    if ← natZeroOkH C (← findN C V natZeroName) then natSuccOkH C (← findN C V natSuccName)
    else pure false
  else pure false

/-- `(env.find? n).isSome` for each name of a list, all of them (`List.all`). -/
def allFoundH (V : EnvV) : List Name → WM C.CS Bool
  | [] => pure true
  | n :: ns => do
    if (← findN C V n).isSome then allFoundH V ns else pure false

/-- The names whose constants a byte array literal reads (`byteLitStored`). -/
def byteLitNames : List Name :=
  [natName, natZeroName, natSuccName, byteArrayName, byteArrayMkName, arrayName, arrayMkName, uint8Name,
    uint8OfNatName, listName, listNilName, listConsName]

/-- The literal guards' lookups (`Expr.constsResolve`'s three literal clauses): the `Nat` trio found; the byte array
literal's names, `String`, `String.ofByteArray` and `Char.ofNat` found (`strLitKept`); the byte array literal's
names found. The pair of the last
two is in the order of the store's literal bits (string, byte array). -/
def litFlagsH (V : EnvV) : WM C.CS (Bool × Bool × Bool) := do
  let natOk ← allFoundH C V [natName, natZeroName, natSuccName]
  let bytOk ← allFoundH C V byteLitNames
  let strOk ← allFoundH C V [stringName, stringOfByteArrayName, charOfNatName]
  pure (natOk, bytOk && strOk, bytOk)

/-- `Expr.constsResolve env (decode e)` (the walk `crGo`, with the literal guards' flags `fl`). -/
def constsResolveH (V : EnvV) (fl : Bool × Bool × Bool) (e : Handle) : WM C.CS Bool := fun s =>
  match crGo (C.store s) V fl.1 fl.2 ∅ e with
  | some (b, _) => .ok (b, s)
  | none => .error .exhausted

/-- `Expr.looseBVarsBounded 0 (decode e)`, from the header's loose-bvar range (exact below saturation; at
saturation the model gives up). -/
def closed0H (e : Handle) : WM C.CS Bool := fun s =>
  if (C.store s).lbr e = satLbr then .error .exhausted
  else .ok ((C.store s).lbr e == 0, s)

/-- `!(decode e).hasFvar` (the header bit). -/
def noFvarH (e : Handle) : WM C.CS Bool := fun s => .ok (!(C.store s).hasFV e, s)

/-- The four syntactic guards of a pinned term (`divModPinGuard`'s and `reducePinGuard`'s first four
conjuncts, `divModCertGuard`'s on the substituted proof): `looseBVarsBounded 0`, `!hasFvar`,
`allLevelParamsDefined []` (= `!hasLevelParam`, the header bit) and `constsResolve env`. -/
def termGuardH (V : EnvV) (fl : Bool × Bool × Bool) (e : Handle) : WM C.CS Bool := do
  if ← closed0H C e then
    if ← noFvarH C e then
      let st ← getSt C
      if !st.hasLP e then constsResolveH C V fl e else pure false
    else pure false
  else pure false

/-! ### The structural-`Nat` guards (`natOpGuard`, `natOpCod`, `natOpTyPinned`, `natOpStoredOk`) -/

/-- The `Bool` constructor guard of `natOpGuard` at the name `n`: stored, level-monomorphic, at the type
`Bool`. -/
def boolCtorOkH (V : EnvV) (n : Name) : WM C.CS Bool := do
  match ← findN C V n with
  | some ci => if ci.cv.lps.isEmpty then isExpr C ci.cv.type (.const boolName []) else pure false
  | none => pure false

/-- `natOpGuard env N` (`N` the operation's name). -/
def natOpGuardH (V : EnvV) (N : Name) : WM C.CS Bool := do
  if ← natLitSupportedH C V then
    if ← allFoundH C V (natOpDeps N) then
      if N = natBeqName || N = natBleName || natDivModNames.contains N then
        if ← boolCtorOkH C V boolTrueName then boolCtorOkH C V boolFalseName else pure false
      else pure true
    else pure false
  else pure false

/-- `natOpCod env N e` on a handle `e`. -/
def natOpCodH (V : EnvV) (N : Name) (e : Handle) : WM C.CS Bool := do
  if N = natBeqName || N = natBleName then
    if ← isExpr C e (.const boolName []) then
      match ← findN C V boolName with
      | some ci => if ci.cv.lps.isEmpty then isExpr C ci.cv.type (.sort (.succ .zero)) else pure false
      | none => pure false
    else pure false
  else isExpr C e (.const natName [])

/-- `natOpTyPinned env N ty` on a handle `ty` (the two `match`es on `.forallE` read the node views). -/
def natOpTyPinnedH (V : EnvV) (N : Name) (ty : Handle) : WM C.CS Bool := do
  let st ← getSt C
  if N = natPredName then
    match st.viewE? ty with
    | some (.forallE dom body) =>
      if ← isExpr C dom (.const natName []) then natOpCodH C V N body else pure false
    | _ => pure false
  else
    match st.viewE? ty with
    | some (.forallE dom b₁) =>
      match st.viewE? b₁ with
      | some (.forallE dom2 body) =>
        if ← isExpr C dom (.const natName []) then
          if ← isExpr C dom2 (.const natName []) then natOpCodH C V N body else pure false
        else pure false
      | _ => pure false
    | _ => pure false

/-- `natOpStoredOk env N`, the operation looked up by its name handle `c` (decoding to `N`). -/
def natOpStoredOkH (V : EnvV) (N : Name) (c : Handle) : WM C.CS Bool := do
  match ← findHd C V c with
  | some (.defnInfo cv _ _) => if cv.lps.isEmpty then natOpTyPinnedH C V N cv.type else pure false
  | _ => pure false

/-- The certification loop (`certifyEqs (ops.isDefEq env) d`: the equations' variables are `fvar 0` .. `fvar (d - 1)`)
on interned equation pairs. -/
def certifyEqsH (V : EnvV) (d : Nat) : List (Handle × Handle) → WM C.CS Bool
  | [] => pure true
  | (a, b) :: rest => do
    if ← C.defeq V d a b then certifyEqsH V d rest else pure false

/-- The certification loop at depth 2 (`certifyEqs (ops.isDefEq env) 2`, the structural `Nat` operations). -/
def certifyNatEqsH (V : EnvV) : List (Handle × Handle) → WM C.CS Bool
  | [] => pure true
  | (a, b) :: rest => do
    if ← C.defeq V 2 a b then certifyNatEqsH V rest else pure false

/-- `(natOpEquations 0 N).map fun eq => (Expr.substConst0 N value' eq.1, Expr.substConst0 N value' eq.2)`
on handles (`c` the name handle of `N`, `value'` the stored value's handle). -/
def natEqsH (N : Name) (c value' : Handle) : WM C.CS (List (Handle × Handle)) :=
  go (natOpEquations 0 N)
where
  go : List (Expr × Expr) → WM C.CS (List (Handle × Handle))
    | [] => pure []
    | eq :: rest => do
      let a ← exprH C eq.1
      let b ← exprH C eq.2
      let a' ← C.liftStore (fun st => substConst0H c value' st a)
      let b' ← C.liftStore (fun st => substConst0H c value' st b)
      let tl ← go rest
      pure ((a', b') :: tl)

def natOpArmH (V : EnvV) (ci : CInfoH) (c : Handle) : WM C.CS Unit := do
  let N ← nameOf C c
  let V₂ := V.pushOvl ci
  if ← natOpGuardH C V₂ N then
    if ← natOpStoredOkH C V₂ N c then
      match ← findHd C V₂ c with
      | some (.defnInfo _ value' _) =>
        let eqs ← natEqsH C N c value'
        if ← certifyNatEqsH C V eqs then pure () else exitW .decline
      | _ => exitW .exhausted
    else exitW .decline
  else exitW .decline

/-! ### The `Nat.div`/`Nat.mod` pin (`checkDivModPin` and its parts) -/

/-- `divModEnvGuard env₂ N` (the overlay view), `c` the name handle of `N`. -/
def divModEnvGuardH (V₂ : EnvV) (N : Name) (c : Handle) : WM C.CS Bool := do
  if ← natOpGuardH C V₂ N then
    if ← natOpStoredOkH C V₂ N c then
      if (← findN C V₂ eqName).isSome then
        let tyIs : Name → WM C.CS Bool := fun n => do
          match ← findN C V₂ n with
          | some ci => isExpr C ci.cv.type (.const boolName [])
          | none => pure false
        if ← tyIs boolTrueName then tyIs boolFalseName else pure false
      else pure false
    else pure false
  else pure false

/-- `typePinStored env n`: the stored type of the name handle `hn`, or `Sort 0` when absent. -/
def typePinStoredH (V : EnvV) (hn : Handle) : WM C.CS Handle := do
  match ← findHd C V hn with
  | some ci => pure ci.cv.type
  | none => exprH C (.sort .zero)

/-- Intern a variant's type pins (name, type). -/
def typePinsInternH : List (Name × Expr) → WM C.CS (List (Handle × Handle))
  | [] => pure []
  | p :: rest => do
    let hn ← nameH C p.1
    let ht ← exprH C p.2
    let tl ← typePinsInternH rest
    pure ((hn, ht) :: tl)

/-- The type-pin conjunct of `divModPinGuard`: `(divModTypePins ps c).all fun p => (env.find? p.1).isSome
&& !(typePinStored env p.1).hasFvar && p.2.looseBVarsBounded 0 && !p.2.hasFvar && p.2.constsResolve env`. -/
def typePinsGuardH (V : EnvV) (fl : Bool × Bool × Bool) : List (Handle × Handle) → WM C.CS Bool
  | [] => pure true
  | (hn, ht) :: rest => do
    let ok ← (do
      if (← findHd C V hn).isSome then
        if ← noFvarH C (← typePinStoredH C V hn) then
          if ← closed0H C ht then
            if ← noFvarH C ht then constsResolveH C V fl ht else pure false
          else pure false
        else pure false
      else pure false)
    if ok then typePinsGuardH V fl rest else pure false

/-- `divModPinGuard ps env N`, on the interned pin and type pins. -/
def divModPinGuardH (V : EnvV) (fl : Bool × Bool × Bool) (pin : Handle) (tps : List (Handle × Handle)) :
    WM C.CS Bool := do
  if ← termGuardH C V fl pin then typePinsGuardH C V fl tps else pure false

/-- `(hs.map (Expr.substConst0 c annVal)).all (fun h => h.constsResolve env)` on substituted handles. -/
def allResolveH (V : EnvV) (fl : Bool × Bool × Bool) : List Handle → WM C.CS Bool
  | [] => pure true
  | h :: hs => do
    if ← constsResolveH C V fl h then allResolveH V fl hs else pure false

/-- `divModCertGuard env c annVal hyps eqE proof` on the SUBSTITUTED handles (`hyps'` = the hypotheses with
`substConst0`, `eqE'` = the equation with `substConst0`, `sp` = the proof with `substConstAll`), as
con-leche's cached `divModCertGuardC` takes the substituted proof. -/
def divModCertGuardH (V : EnvV) (fl : Bool × Bool × Bool) (hyps' : List Handle) (eqE' sp : Handle) :
    WM C.CS Bool := do
  if ← termGuardH C V fl sp then
    if ← allResolveH C V fl hyps' then constsResolveH C V fl eqE' else pure false
  else pure false

/-- `divModCertsGuard ps env c annVal`: every certificate's guard, over the zip of the (substituted)
statements and the (substituted) proofs. -/
def certsGuardH (V : EnvV) (fl : Bool × Bool × Bool) : List ((List Handle × Handle) × Handle) → WM C.CS Bool
  | [] => pure true
  | ((hyps', eqE'), sp) :: rest => do
    if ← divModCertGuardH C V fl hyps' eqE' sp then certsGuardH V fl rest else pure false

/-- `divModCertApplied proofS hyps` on handles (`hyps` the substituted hypotheses). -/
def certAppliedH (sp : Handle) (hyps' : List Handle) : WM C.CS Handle := do
  let natTy ← exprH C (.const natName [])
  let x ← C.liftStore (fun st => st.mkFVar 0 natTy)
  let y ← C.liftStore (fun st => st.mkFVar 1 natTy)
  let b₁ ← C.liftStore (fun st => st.mkApp sp x)
  let base ← C.liftStore (fun st => st.mkApp b₁ y)
  match hyps' with
  | [h1] => do
    let v2 ← C.liftStore (fun st => st.mkFVar 2 h1)
    C.liftStore (fun st => st.mkApp base v2)
  | [h1, h2] => do
    let v2 ← C.liftStore (fun st => st.mkFVar 2 h1)
    let a₁ ← C.liftStore (fun st => st.mkApp base v2)
    let v3 ← C.liftStore (fun st => st.mkFVar 3 h2)
    C.liftStore (fun st => st.mkApp a₁ v3)
  | _ => pure base

/-- `checkDivModCerts ops env c annVal stmts proofs` on the substituted statements and proofs (con-leche's
`checkDivModCertsC`: the guard again per certificate, then `inferType` at depth 4 and `isDefEq` at depth 4). -/
def checkDivModCertsH (V : EnvV) (fl : Bool × Bool × Bool) :
    List (List Handle × Handle) → List Handle → WM C.CS Bool
  | [], [] => pure true
  | (hyps', eqE') :: srest, sp :: prest => do
    if ← divModCertGuardH C V fl hyps' eqE' sp then
      let ap ← certAppliedH C sp hyps'
      let tp ← C.infer V 4 ap
      if ← C.defeq V 4 tp eqE' then checkDivModCertsH V fl srest prest else pure false
    else pure false
  | [], _ :: _ => pure false
  | _ :: _, [] => pure false

/-- `checkTypePins ops env tps`: each type-pinned constant's stored type against the pinned one, by
`isDefEq` at depth 0. -/
def checkTypePinsH (V : EnvV) : List (Handle × Handle) → WM C.CS Bool
  | [] => pure true
  | (hn, ht) :: rest => do
    let sty ← typePinStoredH C V hn
    if ← C.defeq V 0 sty ht then checkTypePinsH V rest else pure false

/-- `checkDivModPinAt ops env c value' ps` on the interned variant. -/
def checkDivModPinAtH (V : EnvV) (fl : Bool × Bool × Bool) (value' pin : Handle) (tps : List (Handle × Handle))
    (stmtsS : List (List Handle × Handle)) (sps : List Handle) : WM C.CS Bool := do
  if ← checkTypePinsH C V tps then
    if ← C.defeq V 0 value' pin then checkDivModCertsH C V fl stmtsS sps else pure false
  else pure false

/-- `divModCertStmts N` interned and substituted (`substConst0 c value'` on every hypothesis and on the
equation): computed once per operation, shared by every variant (the statements do not depend on it). -/
def stmtsSubstH (N : Name) (c value' : Handle) : WM C.CS (List (List Handle × Handle)) :=
  go (divModCertStmts N)
where
  go : List (List Expr × Expr) → WM C.CS (List (List Handle × Handle))
    | [] => pure []
    | (hyps, eqE) :: rest => do
      let hs ← C.liftStore (internExprsT hyps)
      let hs' ← C.liftStore (substConst0ListH c value' hs)
      let q ← exprH C eqE
      let q' ← C.liftStore (fun st => substConst0H c value' st q)
      let tl ← go rest
      pure ((hs', q') :: tl)

/-- **`pn_variant` on the core's store** (M6's `Pins.pnVariant`, the machine's step): variant `k` of the pin
state `pst`, parsed and interned (whole, in file order) on its first use, read back from the parsed records
after that; the store and the pin state written back; a give-up of the parse is that exit. -/
def pnVariantW (inl : Handle × Handle) (k : Nat) (pst : Pins.PinSt) :
    WM C.CS (Option Pins.PinSetH × Pins.PinSt) := fun s =>
  match Pins.pnVariant inl.1 inl.2 k (C.store s) pst with
  | .ok (r, st', pst') => .ok ((r, pst'), C.withStore s st')
  | .error e => .error e

/-- **The variant loop** (`checkDivModPinLoop`, the cached `checkDivModPinLoopC`), in the machine's rounds: round `k` first asks `pn_variant k` (no variant left = DECLINE,
`.notImplemented`, con-leche's `[]`; a give-up of the parse is that exit); then, on the pin list's variant
`ps` (the same variant: M6's `PinInv`), its pin, type pins and certificate proofs interned (after the parse
these are finds of the parsed handles), the proofs substituted once (`substConstAllListH`), the guards (pin,
type pins, every certificate's), then the attempt; the first variant whose guards pass and whose attempt
answers `true` ends the loop with the pin state of its round; a failed guard or attempt goes to round
`k + 1`. A variant the parse has but the pin list has not cannot happen under `PinInv`; the model gives up
there. -/
def divModLoopH (V : EnvV) (fl : Bool × Bool × Bool) (N : Name) (c value' : Handle)
    (stmtsS : List (List Handle × Handle)) (inl : Handle × Handle) :
    Nat → Pins.PinSt → List NatOpPinSet → WM C.CS Pins.PinSt
  | k, pst, [] => do
    let rp ← pnVariantW C inl k pst
    match rp with
    | (none, _) => exitW .decline
    | (some _, _) => exitW .exhausted
  | k, pst, ps :: rest => do
    let rp ← pnVariantW C inl k pst
    match rp with
    | (none, _) => exitW .decline
    | (some _, pst₁) =>
    let pin ← exprH C (divModDeclPin ps N)
    let tps ← typePinsInternH C (divModTypePins ps N)
    let proofs ← C.liftStore (internExprsT (divModCertProofs ps N))
    let sps ← C.liftStore (substConstAllListH c value' proofs)
    let g ← (do
      if ← divModPinGuardH C V fl pin tps then certsGuardH C V fl (stmtsS.zip sps) else pure false)
    if g then
      if ← checkDivModPinAtH C V fl value' pin tps stmtsS sps then pure pst₁
      else divModLoopH V fl N c value' stmtsS inl (k + 1) pst₁ rest
    else divModLoopH V fl N c value' stmtsS inl (k + 1) pst₁ rest

/-- **The `Nat.div`/`Nat.mod` pin** (`checkDivModPin ops pins env env₂ N`, the cached `checkDivModPinC`):
the environment guard at the overlay view `V.pushOvl ci`, the stored value read back there, then the variant
loop at the pre-insertion view `V`. -/
def checkDivModPinH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV) (ci : CInfoH)
    (c : Handle) : WM C.CS Pins.PinSt := do
  let N ← nameOf C c
  let V₂ := V.pushOvl ci
  if ← divModEnvGuardH C V₂ N c then
    match ← findHd C V₂ c with
    | some (.defnInfo _ value' _) =>
      let fl ← litFlagsH C V
      let stmtsS ← stmtsSubstH C N c value'
      divModLoopH C V fl N c value' stmtsS inl 0 pst pins
    | _ => exitW .exhausted
  else exitW .decline

/-! ### The compiler-trust pin (`checkReducePin`) -/

/-- `reduceStoredOk env₂ N`: the operation stored as an `axiomInfo` of the pinned type. -/
def reduceStoredOkH (V₂ : EnvV) (N : Name) (c : Handle) : WM C.CS Bool := do
  match ← findHd C V₂ c with
  | some (.axiomInfo cvR) => matchesPinH C cvR (reduceOpCvA N)
  | _ => pure false

/-- `reduceElemOk env N`. -/
def reduceElemOkH (V : EnvV) (N : Name) : WM C.CS Bool := do
  if N = reduceNatName then
    match ← findN C V natName with
    | some (.indInfo cvN _) => matchesPinH C cvN natA.toConstantVal
    | _ => pure false
  else
    match ← findN C V boolName with
    | some (.indInfo cvB _) => matchesPinH C cvB boolCvA
    | _ => pure false

/-- **The compiler-trust pin** (`checkReducePin ops env env₂ N value`, the cached `checkReducePinC`): the
stored constant at the overlay view and the element type at `V`, the pin's guards, the value against the
pin by `isDefEq` at depth 0, and the identity certificate `value x ≡ x` at depth 1. -/
def checkReducePinH (V : EnvV) (ci : CInfoH) (c value : Handle) : WM C.CS Unit := do
  let N ← nameOf C c
  let V₂ := V.pushOvl ci
  if ← reduceStoredOkH C V₂ N c then
    if ← reduceElemOkH C V N then
      let fl ← litFlagsH C V
      let pin ← exprH C (reduceDeclPin N)
      if ← termGuardH C V fl pin then
        if ← C.defeq V 0 value pin then
          let x ← exprH C (reduceCertVar N)
          let vx ← C.liftStore (fun st => st.mkApp value x)
          if ← C.defeq V 1 vx x then pure () else exitW .exhausted
        else exitW .decline
      else exitW .decline
    else exitW .decline
  else exitW .decline

/-! ### The segments the kind arms call -/

def defnPinsH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV) (ci : CInfoH)
    (c : Handle) : WM C.CS Pins.PinSt := do
  let N ← nameOf C c
  if natOpNames.contains N then natOpArmH C V ci c
  if natDivModNames.contains N then checkDivModPinH C pins pst inl V ci c else pure pst

/-- **The pinned segment of the opaque arm** (`checkDeclKind`, `.opaqueDecl`, after `checkOpaqueVal`): the
compiler-trust pin under `reduceOpNames.contains N`. `value` is the declaration's witness value. -/
def opaquePinH (V : EnvV) (ci : CInfoH) (c value : Handle) : WM C.CS Unit := do
  let N ← nameOf C c
  if reduceOpNames.contains N then checkReducePinH C V ci c value

end ConLecheX86.Model.NatPins
