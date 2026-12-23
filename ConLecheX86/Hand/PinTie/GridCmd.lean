import ConLecheX86.Hand.PinTie.WordsDefs
import ConLecheX86.Hand.PinTie.Grid

open Kraken.X64

namespace ConLecheX86.Hand.PinTie

/-- One chunk before the rest. -/
theorem grid_step {c : List Int64} {g : List UInt8} {L : List (List Int64)} {G : List (List UInt8)}
    (h1 : chunkBytes c = g) (h2 : L.map chunkBytes = G) : (c :: L).map chunkBytes = g :: G := by
  rw [List.map_cons, h1, h2]

namespace GridCmd

open Lean Elab Command

partial def elems (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  if e.isAppOfArity ``List.cons 3 then elems e.appArg! (acc.push e.appFn!.appArg!) else acc

def z : Lean.Level := Level.zero
def bT : Lean.Expr := mkApp (mkConst ``List [z]) (mkConst ``UInt8)
def wT : Lean.Expr := mkApp (mkConst ``List [z]) (mkConst ``Int64)
def addT (n : Lean.Name) (ty v : Lean.Expr) : CoreM Unit :=
  addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := v })

def chunksOf (env : Environment) (n : Lean.Name) : Array Lean.Expr :=
  match (env.find? n).bind (·.value?) with
  | some v => elems v #[]
  | none => #[]

def okName (c : Lean.Expr) : Lean.Name := c.constName!.appendAfter "_bytes"

end GridCmd

open Lean Elab Command GridCmd

elab "#pin_grid_ok " k:num n:num : command => do
  let env ← getEnv
  let cs := chunksOf env ``pinWords.chunks
  let gs := chunksOf env ``pinGrid.chunks
  unless cs.size == gs.size do throwError "#pin_grid_ok: {cs.size} chunks of words, {gs.size} of the grid"
  for j in [0:cs.size] do
    if j % n.getNat == k.getNat then
      let l := mkApp (mkConst ``chunkBytes) cs[j]!
      liftCoreM <| addT (okName cs[j]!) (mkApp3 (mkConst ``Eq [Level.one]) bT l gs[j]!)
        (mkApp2 (mkConst ``Eq.refl [Level.one]) bT l)
  logInfo m!"{cs.size} chunks"

elab "#pin_grid_all " t:ident : command => do
  let ns ← getCurrNamespace
  let env ← getEnv
  let cs := chunksOf env ``pinWords.chunks
  let gs := chunksOf env ``pinGrid.chunks
  let llT := mkApp (mkConst ``List [z]) bT
  let f := mkConst ``chunkBytes
  let mut L := mkApp (mkConst ``List.nil [z]) wT
  let mut G := mkApp (mkConst ``List.nil [z]) bT
  let mut p := mkApp2 (mkConst ``Eq.refl [Level.one]) llT G
  for j' in [0:cs.size] do
    let j := cs.size - 1 - j'
    p := mkAppN (mkConst ``grid_step) #[cs[j]!, gs[j]!, L, G, mkConst (okName cs[j]!), p]
    L := mkApp3 (mkConst ``List.cons [z]) wT cs[j]! L
    G := mkApp3 (mkConst ``List.cons [z]) bT gs[j]! G
  let ty := mkApp3 (mkConst ``Eq [Level.one]) llT
    (mkApp4 (mkConst ``List.map [z, z]) wT bT f (mkConst ``pinWords.chunks)) (mkConst ``pinGrid.chunks)
  liftCoreM <| addT (ns ++ t.getId) ty p

end ConLecheX86.Hand.PinTie
