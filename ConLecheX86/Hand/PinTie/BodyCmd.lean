import Lean
import ConLecheX86.Hand.Own.PinBlock
import ConLecheX86.Hand.PinTie.DataDumps

open Kraken.X64

namespace ConLecheX86.Hand.PinTie

open ConLecheX86.Hand.Own.PinCarve (quadDir blockDirs)
open ConLecheX86.Hand.Own.PinConst (pnLen)

/-- One segment before the rest: its words are the end of the chunk `a` and the start of the chunk `c`. -/
theorem body_step {s : List Directive} {a c : List Int64} {n : Nat} {L : List (List Int64)}
    {S : List (List Directive)} (h1 : s = (a.drop n ++ c.take n).map quadDir)
    (h2 : S.flatten = (c.drop n ++ L.flatten).map quadDir) :
    (s :: S).flatten = (a.drop n ++ (c :: L).flatten).map quadDir := by
  rw [List.flatten_cons, List.flatten_cons, h1, h2, ← List.map_append, List.append_assoc, ← List.append_assoc (c.take n),
    List.take_append_drop]

/-- The first segment: the two labels with the length word between them, then the start of the first chunk. -/
theorem body_first {s : List Directive} {c : List Int64} {n : Nat} {L : List (List Int64)}
    {S : List (List Directive)}
    (h1 : s = .label "pn_data__len" :: quadDir (Int64.ofNat pnLen) :: .label "pn_data__bytes" ::
      (c.take n).map quadDir)
    (h2 : S.flatten = (c.drop n ++ L.flatten).map quadDir) : (s :: S).flatten = blockDirs (c :: L).flatten := by
  rw [List.flatten_cons, List.flatten_cons, h1, h2, blockDirs, List.cons_append, List.cons_append, List.cons_append,
    ← List.map_append, ← List.append_assoc, List.take_append_drop]

/-- One chunk's length before the rest. -/
theorem words_step {c : List Int64} {L : List (List Int64)} {m s t : Nat} (h1 : c.length = m)
    (h2 : L.flatten.length = s) (h : m + s = t) : (c :: L).flatten.length = t := by
  rw [List.flatten_cons, List.length_append, h1, h2, h]

namespace BodyCmd

open Lean Elab Command

partial def leaves (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  if e.isAppOfArity ``List.append 3 then leaves e.appArg! (leaves e.appFn!.appArg! acc) else acc.push e

partial def elems (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  if e.isAppOfArity ``List.cons 3 then elems e.appArg! (acc.push e.appFn!.appArg!) else acc

partial def cells (e : Lean.Expr) (n : Nat := 0) : Nat :=
  if e.isAppOfArity ``List.cons 3 then cells e.appArg! (n + 1) else n

def z : Lean.Level := Level.zero
def i64 : Lean.Expr := mkConst ``Int64
def wT : Lean.Expr := mkApp (mkConst ``List [z]) i64
def nilX (ty : Lean.Expr) : Lean.Expr := mkApp (mkConst ``List.nil [z]) ty
def consX (ty a l : Lean.Expr) : Lean.Expr := mkApp3 (mkConst ``List.cons [z]) ty a l
def addT (n : Lean.Name) (ty v : Lean.Expr) : CoreM Unit :=
  addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := v })

def chunksOf (env : Environment) : Array Lean.Expr :=
  match (env.find? ``pinWords.chunks).bind (·.value?) with
  | some v => elems v #[]
  | none => #[]

end BodyCmd

open Lean Elab Command BodyCmd

elab "#pin_body " b:ident t:ident : command => do
  let ns ← getCurrNamespace
  let env ← getEnv
  let bn ← liftCoreM <| realizeGlobalConstNoOverload b
  let some bv := (env.find? bn).bind (·.value?) | throwError "#pin_body: no value of {bn}"
  let segs := leaves bv #[]
  let cs := chunksOf env
  unless segs.size == cs.size do throwError "#pin_body: {segs.size} segments, {cs.size} chunks"
  let dT := bv.getAppArgs[0]!
  let lT := mkApp (mkConst ``List [z]) dT
  let n := mkNatLit 253
  let q := mkConst ``ConLecheX86.Hand.Own.PinCarve.quadDir
  let mapQ (l : Lean.Expr) := mkApp4 (mkConst ``List.map [z, z]) i64 dT q l
  let takeX (c : Lean.Expr) := mkApp3 (mkConst ``List.take [z]) i64 n c
  let dropX (c : Lean.Expr) := mkApp3 (mkConst ``List.drop [z]) i64 n c
  let appX (x y : Lean.Expr) := mkApp6 (mkConst ``HAppend.hAppend [z, z, z]) wT wT wT
    (mkApp2 (mkConst ``instHAppendOfAppend [z]) wT (mkApp (mkConst ``List.instAppend [z]) i64)) x y
  let eqL (x y : Lean.Expr) := mkApp3 (mkConst ``Eq [Level.one]) lT x y
  let rflL (x : Lean.Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) lT x
  let some (.thmInfo fi) := env.find? ``body_first | throwError "#pin_body: no body_first"
  let mut S := nilX lT
  let mut L := nilX wT
  let last := cs[cs.size - 1]!
  let nilE := mkApp2 (mkConst ``List.flatten [z]) dT S
  let mut p := rflL nilE
  let nil2 := mapQ (appX (dropX last) (mkApp2 (mkConst ``List.flatten [z]) i64 L))
  liftCoreM <| addT (bn ++ `rest_words) (eqL nilE nil2) p
  p := mkConst (bn ++ `rest_words)
  for k' in [0:segs.size] do
    let k := segs.size - 1 - k'
    let s := segs[k]!
    let c := cs[k]!
    let tn := s.constName!.appendAfter "_words"
    if k == 0 then
      let ty ← liftTermElabM <| Meta.instantiateForall fi.type #[s, c, n, L, S]
      let ty1 := ty.bindingDomain!
      liftCoreM <| addT tn ty1 (rflL s)
      p := mkAppN (mkConst ``body_first) #[s, c, n, L, S, mkConst tn, p]
    else
      let a := cs[k - 1]!
      let rhs := mapQ (appX (dropX a) (takeX c))
      liftCoreM <| addT tn (eqL s rhs) (rflL s)
      p := mkAppN (mkConst ``body_step) #[s, a, c, n, L, S, mkConst tn, p]
    S := consX lT s S
    L := consX wT c L
  let sn := bn ++ `segs
  liftCoreM <| addDecl (.defnDecl { name := sn, levelParams := [], type := mkApp (mkConst ``List [z]) lT, value := S,
                                    hints := .regular 0, safety := .safe })
  let flat := mkApp2 (mkConst ``List.flatten [z]) dT (mkConst sn)
  let bl := mkApp (mkConst ``ConLecheX86.Hand.Own.PinCarve.blockDirs) (mkConst ``pinWords)
  liftCoreM <| addT (bn ++ `segs_words) (eqL flat bl) p
  let b' := Lean.mkIdent bn
  let sn' := Lean.mkIdent sn
  let sw := Lean.mkIdent (bn ++ `segs_words)
  elabCommand (← `(theorem $t : $b' = blockDirs pinWords := by
    refine Eq.trans ?_ $sw
    delta $b' $sn'
    simp only [List.flatten_cons, List.flatten_nil, List.append_assoc, List.append_eq, List.append_nil]))
  logInfo m!"{bn}: {segs.size} segments; {ns}"

elab "#pin_words_len " t:ident : command => do
  let ns ← getCurrNamespace
  let env ← getEnv
  let cs := chunksOf env
  let natT := mkConst ``Nat
  let eqN (x y : Lean.Expr) := mkApp3 (mkConst ``Eq [Level.one]) natT x y
  let rflN (x : Lean.Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) natT x
  let len (x : Lean.Expr) := mkApp2 (mkConst ``List.length [z]) i64 x
  let mut L := nilX wT
  let mut s := 0
  let mut p := rflN (mkNatLit 0)
  for k' in [0:cs.size] do
    let c := cs[cs.size - 1 - k']!
    let some cv := (env.find? c.constName!).bind (·.value?) | throwError "#pin_words_len: no value of {c}"
    let m := cells cv
    let tn := c.constName!.appendAfter "_len"
    liftCoreM <| addT tn (eqN (len c) (mkNatLit m)) (rflN (len c))
    p := mkAppN (mkConst ``words_step) #[c, L, mkNatLit m, mkNatLit s, mkNatLit (m + s), mkConst tn, p,
      rflN (mkNatLit (m + s))]
    L := consX wT c L
    s := s + m
  liftCoreM <| addT (ns ++ t.getId) (eqN (len (mkConst ``pinWords)) (mkNatLit s)) p
  logInfo m!"pinWords: {s} words"

end ConLecheX86.Hand.PinTie
