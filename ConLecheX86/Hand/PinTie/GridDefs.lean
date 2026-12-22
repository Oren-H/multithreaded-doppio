import Lean
import ConLecheX86.Hand.PinTie.Defs
import ConLecheX86.Hand.PinTie.DataDumps

namespace ConLecheX86.Hand.PinTie

/-- The 2 zero bytes that pad the last word. -/
def pad2 : List UInt8 := [0, 0]

/-- The five dumps, each after its 8-byte length (written as a literal), then 2 zero bytes. -/
noncomputable def buf5P : List UInt8 :=
  le8 888702 ++ (dump0 ++ (le8 887492 ++ (dump1 ++ (le8 930374 ++ (dump2 ++ (le8 853327 ++ (dump3 ++ (le8 853207 ++ (dump4 ++ pad2)))))))))

/-- A cut list rejoined in front of a rest. -/
theorem take_append_drop_append {α : Type} (n : Nat) (l r : List α) : l.take n ++ (l.drop n ++ r) = l ++ r := by
  rw [← List.append_assoc, List.take_append_drop]

open Lean Elab Command Meta

/-- The number of `List.cons` cells of a literal list. -/
partial def consCountG (e : Expr) : Nat :=
  if e.isAppOfArity ``List.cons 3 then consCountG e.appArg! + 1 else 0

/-- The chunk constants of a dump `c0 ++ (c1 ++ (... ++ []))` (written with `List.append`). -/
partial def chunkNames (e : Expr) : Array Name :=
  if e.isAppOfArity ``List.append 3 then #[e.appFn!.appArg!.constName!] ++ chunkNames e.appArg! else #[]

syntax (name := pinGridCmd) "pin_grid " ident : command

@[command_elab pinGridCmd] def elabPinGrid : CommandElab := fun stx => do
  match stx with
  | `(pin_grid $g:ident) =>
    let ns ← getCurrNamespace
    let env ← getEnv
    let u8T := mkConst ``UInt8
    let lT := mkApp (mkConst ``List [Level.zero]) u8T
    let llT := mkApp (mkConst ``List [Level.zero]) lT
    let mut parts : Array (Expr × Nat) := #[]
    for i in [0:5] do
      let dn := ns ++ Name.mkSimple s!"dump{i}"
      let some dv := (env.find? dn).bind (·.value?) | throwError "pin_grid: no value of {dn}"
      let cs := chunkNames dv
      let mut ls : Array Nat := #[]
      for c in cs do
        let some v := (env.find? c).bind (·.value?) | throwError "pin_grid: no value of {c}"
        ls := ls.push (consCountG v)
      let L := ls.foldl (· + ·) 0
      parts := parts.push (mkApp (mkConst (ns ++ `le8)) (mkNatLit L), 8)
      for j in [0:cs.size] do
        parts := parts.push (mkConst cs[j]!, ls[j]!)
    parts := parts.push (mkConst (ns ++ `pad2), 2)
    let total := parts.foldl (fun a p => a + p.2) 0
    let nch := (total + 2047) / 2048
    let chunks ← liftTermElabM do
      let mut chunks : Array Expr := #[]
      let mut pi := 0
      let mut po := 0
      for k in [0:nch] do
        let a := 2048 * k
        let b := min total (a + 2048)
        let mut pieces : Array Expr := #[]
        let mut i := pi
        let mut o := po
        while i < parts.size && o < b do
          let (t, l) := parts[i]!
          let x := (max a o) - o
          let y := (min b (o + l)) - o
          if x > 0 && y < l then throwError "pin_grid: a part spans three chunks"
          let p ← if x == 0 && y == l then pure t
            else if x == 0 then mkAppM ``List.take #[mkNatLit y, t]
            else mkAppM ``List.drop #[mkNatLit x, t]
          pieces := pieces.push p
          if o + l ≤ b then
            o := o + l; i := i + 1
          else
            break
        pi := i; po := o
        let mut e := pieces[pieces.size - 1]!
        let mut q := pieces.size - 1
        while q > 0 do
          q := q - 1
          e ← mkAppM ``HAppend.hAppend #[pieces[q]!, e]
        chunks := chunks.push e
      return chunks
    let mut tot := mkApp (mkConst ``List.nil [Level.zero]) lT
    for c' in [0:chunks.size] do
      tot := mkApp3 (mkConst ``List.cons [Level.zero]) lT chunks[chunks.size - 1 - c']! tot
    let chn := ns ++ g.getId ++ `chunks
    liftCoreM <| addDecl (.defnDecl { name := chn, levelParams := [], type := llT, value := tot, hints := .regular 0, safety := .safe })
    let flat := mkApp2 (mkConst ``List.flatten [Level.zero]) u8T (mkConst chn)
    liftCoreM <| addDecl (.defnDecl { name := ns ++ g.getId, levelParams := [], type := lT, value := flat, hints := .regular 0, safety := .safe })
    logInfo m!"pin_grid: {total} bytes in {nch} chunks, {parts.size} parts"
  | _ => throwUnsupportedSyntax

end ConLecheX86.Hand.PinTie
