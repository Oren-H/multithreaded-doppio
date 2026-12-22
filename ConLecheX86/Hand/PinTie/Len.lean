import Lean
import ConLecheX86.Hand.PinTie.DataDumps

namespace ConLecheX86.Hand.PinTie

open Lean Elab Command Meta

/-- The number of `List.cons` cells of a literal list. -/
partial def consCount (e : Expr) : Nat :=
  if e.isAppOfArity ``List.cons 3 then consCount e.appArg! + 1 else 0

/-- One step along appended chunks. -/
theorem len_step {a r : List UInt8} {m s t : Nat} (ha : a.length = m) (hr : r.length = s) (h : m + s = t) :
    (a ++ r).length = t := by
  rw [List.length_append, ha, hr, h]

/-- Add `<d>.len_c<k> : <d>.c<k>.length = <m>` for every chunk of `<d>` (kernel `Eq.refl`), and
`<thm> : <d>.length = <n>`, proved by `len_step` along the appended chunks of `<d>`'s value. -/
elab "#pin_len " d:ident thm:ident : command => do
  let dn ← liftCoreM <| realizeGlobalConstNoOverload d
  let env ← getEnv
  let u8T := mkConst ``UInt8
  let natT := mkConst ``Nat
  let eqN (l r : Expr) := mkApp3 (mkConst ``Eq [Level.one]) natT l r
  let len (x : Expr) := mkApp2 (mkConst ``List.length [Level.zero]) u8T x
  let some dv := (env.find? dn).bind (·.value?) | throwError "no value of {dn}"
  let mut chunks : Array Expr := #[]
  let mut e := dv
  while e.isAppOfArity ``HAppend.hAppend 6 || e.isAppOfArity ``List.append 3 do
    chunks := chunks.push e.appFn!.appArg!
    e := e.appArg!
  let tail := e
  let mut ms : Array Nat := #[]
  let mut lems : Array Name := #[]
  for ch in chunks do
    let cn := ch.constName!
    let some v := (env.find? cn).bind (·.value?) | throwError "no value of {cn}"
    let m := consCount v
    let ln := cn.appendAfter "_len"
    let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) natT (len ch)
    liftCoreM <| addDecl (.thmDecl { name := ln, levelParams := [], type := eqN (len ch) (mkNatLit m), value := pf })
    ms := ms.push m
    lems := lems.push ln
  let mut rest := tail
  let mut s : Nat := 0
  let mut P := mkApp2 (mkConst ``Eq.refl [Level.one]) natT (len tail)
  let mut i := chunks.size
  while i > 0 do
    i := i - 1
    let a := chunks[i]!
    let m := ms[i]!
    let t := m + s
    let h := mkApp2 (mkConst ``Eq.refl [Level.one]) natT (mkNatLit t)
    P := mkAppN (mkConst ``len_step) #[a, rest, mkNatLit m, mkNatLit s, mkNatLit t, mkConst lems[i]!, P, h]
    rest := mkApp3 (mkConst ``List.append [Level.zero]) u8T a rest
    s := t
  let tn := (← getCurrNamespace) ++ thm.getId
  liftCoreM <| addDecl (.thmDecl { name := tn, levelParams := [], type := eqN (len (mkConst dn)) (mkNatLit s), value := P })
  logInfo m!"{dn}: {chunks.size} chunks, {s} bytes"

#pin_len dump0 len_v0
#pin_len dump1 len_v1
#pin_len dump2 len_v2
#pin_len dump3 len_v3
#pin_len dump4 len_v4

end ConLecheX86.Hand.PinTie
