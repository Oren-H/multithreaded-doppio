import ConLecheX86.Prove.F11.Blk.CrecSrc

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)
open ConLecheX86.Prove.Env.Halves (halves join32)

namespace ConLecheX86.Prove.F11.Blk

/-! ## The descriptor's fields as the text reads them -/

/-- Word `i` of the descriptor. -/
abbrev dwW (x : CmE) (i : Nat) : BitVec 64 := x.dw.getD i 0#64

/-- The kind byte (`cmpb $4, 0(%rsi)`, `cmpb $6, 0(%rsi)`): 4 IND, 6 REC, anything else the CTOR arm. -/
def kindB (x : CmE) : Nat := (dwW x 0).toNat % 256

def nRul (x : CmE) : Nat := (dwW x 5).toNat % 2 ^ 32

/-- The text writes a table: IND, area 1, `ID_D6 ≠ 0`. -/
def hasTab (x : CmE) (ar : Bool) : Bool := kindB x == 4 && ar && dwW x 6 != 0#64

/-- REC has a fire record: `ID_D6 ≠ 0`. -/
def hasFire (x : CmE) : Bool := dwW x 6 != 0#64

/-! ## The source words -/

/-- **The source words the text reads** (ghost): the lps list's words, IND's `all`, `ctors` and table words, REC's rule
pairs and fire record words. Unused fields are anything. -/
structure CmG where
  lw : List (BitVec 64)
  aw : List (BitVec 64)
  cw : List (BitVec 64)
  tw : List (BitVec 64)
  rw : List (BitVec 64)
  fw : List (BitVec 64)

/-- The count (u32 0) of a counted list's words. -/
def cntW (ws : List (BitVec 64)) : Nat := ((halves ws).getD 0 0#32).toNat

/-- The words of a counted list of `n`: `(n + 2) / 2`. -/
abbrev lw2 (n : Nat) : Nat := (n + 2) / 2

/-- numFields: u32 1 of the table (`movl 4(%rcx)`). -/
def nFld (g : CmG) : Nat := ((halves g.tw).getD 1 0#32).toNat

/-- nlev: u32 1 of the fire record. -/
def nLev (g : CmG) : Nat := ((halves g.fw).getD 1 0#32).toNat

/-- `n` rounded up to even. -/
abbrev rnd2 (n : Nat) : Nat := n + n % 2

def fireKind (g : CmG) : Nat := (g.fw.getD 0 0#64).toNat % 256

/-- npins: the u32 after the levels and their pad. -/
def nPin (g : CmG) : Nat := ((halves g.fw).getD (2 + rnd2 (nLev g)) 0#32).toNat

/-- **What the machine proof reads of the sources**: each list, run, table and fire record that the text reads is
`SrcWords` of `x.src` at its address, with the bounds of every copy. -/
def SrcOK [XHost] (x : CmE) (ar : Bool) (g : CmG) : Prop :=
  SrcWords x.src x.D x.dw ∧ x.dw.length = 8 ∧
  SrcWords x.src (dwW x 2) g.lw ∧ cntW g.lw + 1 ≤ 2 * g.lw.length ∧
  (kindB x = 4 → SrcWords x.src (dwW x 4) g.aw ∧ cntW g.aw + 1 ≤ 2 * g.aw.length ∧
     SrcWords x.src (dwW x 5) g.cw ∧ cntW g.cw + 1 ≤ 2 * g.cw.length ∧
     (hasTab x ar = true → SrcWords x.src (dwW x 6) g.tw ∧ 4 + nFld g ≤ 2 * g.tw.length)) ∧
  (kindB x = 6 → (0 < nRul x → SrcWords x.src (dwW x 4) g.rw ∧ 2 * nRul x ≤ g.rw.length) ∧
     (hasFire x = true → SrcWords x.src (dwW x 6) g.fw ∧ 2 + nLev g ≤ 2 * g.fw.length ∧
       (fireKind g = 1 → 2 + rnd2 (nLev g) + nPin g + 1 ≤ 2 * g.fw.length)))

/-- The table facts of `TableIn` on its words `tw`. -/
def TabW (tw : List (BitVec 64)) (c : CInfoH) (t : ProjTableH) : Prop :=
  tw.length = tableWords t.numFields ∧
    fld (tw.getD 0 0#64) 0 32 = t.ctor ∧ fld (tw.getD 0 0#64) 32 32 = t.numFields ∧
    fld (tw.getD 1 0#64) 0 32 = t.numParams ∧ t.bodies.size = t.numFields ∧
    (∀ i (hi : i < t.bodies.size), ConLecheX86.Prove.Env.u32At tw 2 i = t.bodies[i]) ∧
    t.structName = c.cv.name ∧ t.levelParams = c.cv.lps

/-- The rule-pair facts of `RulesIn` on its words `rw`. -/
def RulesW (rw : List (BitVec 64)) (rules : List RecRuleH) : Prop :=
  rw.length = 2 * rules.length ∧
    ∀ i (hi : i < rules.length), fld (rw.getD (2 * i) 0#64) 0 32 = rules[i].ctor ∧
      fld (rw.getD (2 * i) 0#64) 32 32 = rules[i].nfields ∧ fld (rw.getD (2 * i + 1) 0#64) 0 32 = rules[i].rhs

/-- The fire-record facts of `FireIn` on its words `fw`. -/
def FireW (fw : List (BitVec 64)) : RecRuleFireH → Prop
  | .plain => False
  | .levels lvls => fw.length = 1 + (lvls.length + 1) / 2 ∧
      fld (fw.getD 0 0#64) 0 8 = 2 ∧ fld (fw.getD 0 0#64) 32 32 = lvls.length ∧
      ∀ i (hi : i < lvls.length), ConLecheX86.Prove.Env.u32At fw 1 i = lvls[i]
  | .nested lvls pins => fw.length = 1 + (lvls.length + 1) / 2 + listWords pins.length ∧
      fld (fw.getD 0 0#64) 0 8 = 1 ∧ fld (fw.getD 0 0#64) 32 32 = lvls.length ∧
      (∀ i (hi : i < lvls.length), ConLecheX86.Prove.Env.u32At fw 1 i = lvls[i]) ∧
      ListAt fw fw.length (1 + (lvls.length + 1) / 2) pins

/-- **What the decode proof knows of the sources**: the facts of `DescAtA` on the words `g` (KCallees' `LpsAt` for
the counted lists). -/
def GOK (x : CmE) (g : CmG) : Prop :=
  LpsAt x.c.cv.lps g.lw ∧
  match x.c with
  | .indInfo _ caps => LpsAt caps.all g.aw ∧ LpsAt caps.ctors g.cw ∧
      (match x.tb with
       | some t => TabW g.tw x.c t
       | none => True)
  | .recInfo _ _ _ _ rules => (0 < rules.length → RulesW g.rw rules) ∧
      (dwW x 6 ≠ 0#64 → FireW g.fw x.fv ∧ ∀ rl ∈ rules, rl.fire = x.fv)
  | _ => True

/-! ## The image the text writes -/

/-- **The size**: `6 + W(p)`, IND `+ W(|all|) + W(|ctors|)` and the table at
area 1, REC `+ 2 nRules` and the fire record. -/
def szOf (x : CmE) (ar : Bool) (g : CmG) : Nat :=
  6 + lw2 (cntW g.lw) +
    (if kindB x = 4 then lw2 (cntW g.aw) + lw2 (cntW g.cw) + (if hasTab x ar then (nFld g + 5) / 2 else 0)
     else if kindB x = 6 then
       2 * nRul x + (if hasFire x then (nLev g + 3) / 2 + (if fireKind g = 1 then lw2 (nPin g) else 0) else 0)
     else 0)

/-- **A counted list's copy**: the count and the `n` handles, a zero pad when `n` is even. -/
def listOut (ws : List (BitVec 64)) : List (BitVec 32) :=
  (halves ws).take (cntW ws + 1) ++ (if cntW ws % 2 = 0 then [0#32] else [])

/-- The table's copy: word 0, word 1's low half, the `numFields` bodies, a zero pad when `numFields` is odd. -/
def tabOut (g : CmG) : List (BitVec 32) :=
  halves [g.tw.getD 0 0#64, ((g.tw.getD 1 0#64).setWidth 32).setWidth 64] ++ ((halves g.tw).drop 4).take (nFld g) ++
    (if nFld g % 2 = 1 then [0#32] else [])

/-- The rules' copy: rule `i` = word `2i`, then word `2i + 1`'s low half `| fire << 32`. -/
def rulesOut (g : CmG) (n fire : Nat) : List (BitVec 32) :=
  halves ((List.range n).flatMap fun i =>
    [g.rw.getD (2 * i) 0#64, pack ((g.rw.getD (2 * i + 1) 0#64).toNat % 2 ^ 32) fire])

def fireOut (g : CmG) : List (BitVec 32) :=
  halves [g.fw.getD 0 0#64] ++ ((halves g.fw).drop 2).take (nLev g) ++ (if nLev g % 2 = 1 then [0#32] else []) ++
    (if fireKind g = 1 then
      ((halves g.fw).drop (2 + rnd2 (nLev g))).take (nPin g + 1) ++ (if nPin g % 2 = 0 then [0#32] else [])
     else [])

/-- The word offset (from the area's base) of the tail after the lps list (IND's `all`, REC's rules). -/
def offA (g : CmG) (o : Nat) : Nat := o + 6 + (listOut g.lw).length / 2

/-- IND's `ctors` list's offset. -/
def offC (g : CmG) (o : Nat) : Nat := offA g o + (listOut g.aw).length / 2

/-- IND's table's offset. -/
def offT (g : CmG) (o : Nat) : Nat := offC g o + (listOut g.cw).length / 2

/-- REC's fire offset: after the `2 nRules` rule words when there is a fire record, else 0. -/
def fireOff (x : CmE) (g : CmG) (o : Nat) : Nat := if hasFire x then offA g o + 2 * nRul x else 0

/-- **The tail cells** of the CREC at word `o`, in the order the text writes them. -/
def tailOut (x : CmE) (ar : Bool) (g : CmG) (o : Nat) : List (BitVec 32) :=
  if kindB x = 4 then listOut g.lw ++ listOut g.aw ++ listOut g.cw ++ (if hasTab x ar then tabOut g else [])
  else if kindB x = 6 then
    listOut g.lw ++ rulesOut g (nRul x) (fireOff x g o) ++ (if hasFire x then fireOut g else [])
  else listOut g.lw

/-- **The six header words** of the CREC at word `o` (size `sz`). -/
def hdrOut (x : CmE) (ar : Bool) (g : CmG) (o sz : Nat) : List (BitVec 64) :=
  [pack ((dwW x 0).toNat % 2 ^ 32) sz, pack ((dwW x 1).toNat % 2 ^ 32) (o + 6),
   (if kindB x = 4 ∨ kindB x = 6 then BitVec.ofNat 64 ((dwW x 1).toNat / 2 ^ 32)
    else pack ((dwW x 1).toNat / 2 ^ 32) ((dwW x 4).toNat % 2 ^ 32)),
   dwW x 3,
   (if kindB x = 4 then pack (offA g o) (offC g o) else if kindB x = 6 then pack (nRul x) (offA g o) else 0#64),
   (if hasTab x ar then BitVec.ofNat 64 (offT g o) else 0#64)]

/-- **The area's words after the make**: below `o` and from `o + sz` unchanged, the header and the tail between. -/
def crecImg (x : CmE) (ar : Bool) (g : CmG) (ws : List (BitVec 64)) (o : Nat) : List (BitVec 64) :=
  ws.take o ++ hdrOut x ar g o (szOf x ar g) ++ join32 (tailOut x ar g o) ++ ws.drop (o + szOf x ar g)

end ConLecheX86.Prove.F11.Blk
