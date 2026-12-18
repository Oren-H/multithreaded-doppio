module

public import Leap.AsmReader.Lines
public import Leap.AsmReader.Sha256
public import Kraken.X64.Parser
public meta import Leap.AsmReader.Lines
public meta import Leap.AsmReader.Sha256
public meta import Kraken.X64.Parser
public meta import Kraken.X64.PrintATT
public meta import Lean.Elab.Command


/-!
# `asm_text S from "<MANIFEST>" sha256 "<hex>" allowed "<list>"`: a pinned set of assembly files as Kraken programs

The theorems are about the assembly TEXT, as Kraken's parser reads it. This command makes that text a Lean
declaration.

What it does, in order (any failure is an error at the command, naming the file and the line):

1. Reads `<MANIFEST>` (a path relative to the directory of the Lean file that holds the command), checks its
   sha256 against the `<hex>` written in the command, then reads every file the MANIFEST lists
   (`<sha256>  <name>` per line, in link order, `sha256sum`'s format; names are plain file names in the
   MANIFEST's directory) and checks each against its line. A text changed by one byte does not elaborate.
2. Classifies every line (`AsmRead.classify`): head comments, `.text`, code (labels and instructions),
   optionally `.section .rodata` and tables (labels, `.byte/.short/.long/.quad v`, `.p2align n`), and the
   symbol metadata `.globl/.type/.size` (no bytes). Anything else is refused.
3. Gives every label, instruction and table line to KRAKEN'S OWN PARSER (`Kraken.X64.Parser.elabX64`),
   one line at a time, and takes the one directive it returns.
   `.p2align n` becomes zero bytes (`Directive.byteArray`), counted from the start of the set's table part.
4. Checks what the reader requires beyond Kraken's parser (refusals only): the strict spelling of every
   instruction line (`AsmRead.lexInstr`), 64-bit addresses, immediate and shift-count ranges, label names,
   labels unique over the set, jump targets in the code, call targets at function labels, `(%rip)` operands
   at table labels, instruction forms of the allowed list (`<list>`, a path relative to the same directory).
5. Declares, for the name `S` under the namespace open at the command:
   * `S.fn.<file stem> : Program`, the code of each file;
   * `S.code : Program`, their concatenation in MANIFEST order, as a BALANCED tree of `++` over the
     `S.fn.*` (`(S.fn.a ++ S.fn.b) ++ (S.fn.c ++ S.fn.d)`); a list longer than 256 elements (a file's code,
     `S.lines`, ...) is itself cut into segments `<name>.seg<k>` joined the same way (kernel depth);
   * `S.rodata : Program`, the table parts of all files in MANIFEST order;
   * `S.labels`, `S.rodataLabels : List (String × Nat)`: every label with its index in `S.code` / `S.rodata`;
   * `S.fns : List (String × Nat × Nat)`: each function label (a label without `__`) with the index of its
     label and the index one past its last directive in `S.code`;
   * `S.lines`, `S.rodataLines : List (String × Nat)`: the written file and line of every directive;
   * `S.manifestSha : String` (the pin) and `S.files : List (String × String)` (name, sha256).

A BLOCK (`asm_file D from "<file>" sha256 "<hex>"`, below) is one table-only file read ONCE by steps 1-3 into
version-free declarations `D.*`; a set that lists the same file (name and sha256) takes them with
`asm_text S ... files [D]` instead of reading the file again: `S.rodata := S.rodataOwn ++ (S.rodataPad ++ D.body)`.

TRUSTED: steps 2 and 3 (this file's line selection and Kraken's parser) and the zero bytes of `.p2align`.
-/

@[expose] public section

namespace AsmRead

open Lean Elab Command Term Meta

/-- One directive the reader made: its expression, its written position, what the line was. -/
structure Made where
  expr : Expr
  file : String
  line : Nat
  what : Line

/-- The single element of a list literal `[d]`. -/
meta def singleElem (e : Expr) : Option Expr :=
  if e.isAppOfArity ``List.cons 3 && e.appArg!.isAppOfArity ``List.nil 1 then some e.appFn!.appArg! else none

meta def widthBits (e : Expr) : Option Nat :=
  if e.isConstOf ``Width.W8 then some 8 else if e.isConstOf ``Width.W16 then some 16
  else if e.isConstOf ``Width.W32 then some 32 else if e.isConstOf ``Width.W64 then some 64 else none

/-- Mnemonics whose immediate is a shift or rotate count. -/
meta def isShift (mn : String) : Bool :=
  ["shl", "shr", "sar", "sal", "rol", "ror", "rcl", "rcr", "shld", "shrd"].any (mn.startsWith ·)

/-- The checks of an instruction line on its Kraken directive `d` (refusals only). -/
meta def checkInstr (lx : Lexed) (d : Expr) : Except String Unit := do
  unless d.isAppOfArity ``Kraken.Directive.instr 3 do throw "Kraken did not read this line as an instruction"
  let i := d.appArg!
  if i.isAppOfArity ``Instr.avx 3 then
    unless i.getAppArgs[0]!.isConstOf ``Width.W64 do throw "the address width is not 64 bits"
    return ()
  unless i.isAppOfArity ``Instr.regular 3 do throw "no lock prefix is allowed"
  let args := i.getAppArgs
  unless args[0]!.isConstOf ``Width.W64 do throw "the address width is not 64 bits"
  let some w := widthBits args[1]! | throw "Kraken gave no fixed operation width"
  for o in lx.operands do
    if let .imm v := o then
      if isShift lx.mnemonic then
        unless 0 ≤ v && v < (w : Int) do throw s!"shift count {v} not in 0..{w - 1}"
      else if w < 64 then
        unless -(2 ^ (w - 1) : Int) ≤ v && v < (2 ^ w : Int) do throw s!"immediate {v} does not fit {w} bits"
      else if lx.mnemonic == "movabsq" then
        unless -(2 ^ 63 : Int) ≤ v && v < (2 ^ 64 : Int) do throw s!"immediate {v} does not fit 64 bits"
      else
        unless -(2 ^ 31 : Int) ≤ v && v < (2 ^ 31 : Int) do
          throw s!"immediate {v} of a 64-bit operation must be a signed 32-bit number (or use movabsq)"

/-- Read the bytes of `path`, failing with a plain message. -/
meta def readBytes (path : System.FilePath) : IO ByteArray := do
  unless ← path.pathExists do throw <| IO.userError s!"{path}: no such file"
  IO.FS.readBinFile path

/-- The lines of a MANIFEST: `<64 hex>  <name>`. -/
meta def parseManifest (text : String) : Except String (List (String × String)) := do
  let mut out := #[]
  for l in text.splitOn "\n" do
    if l.isEmpty then continue
    match l.splitOn "  " with
    | [h, n] =>
      unless h.length == 64 && h.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
        throw s!"MANIFEST: bad sha256 '{h}'"
      unless isName ((n.dropEnd 2).toString.toList) && n.endsWith ".s" do
        throw s!"MANIFEST: bad file name '{n}' (a plain name <function>.s in the MANIFEST's directory)"
      out := out.push (n, h)
    | _ => throw s!"MANIFEST: bad line '{l}' (want '<sha256>  <name>')"
  if out.isEmpty then throw "MANIFEST: no file"
  return out.toList

/-- One line through Kraken's parser: the directive it gives. -/
meta def krakenLine (src : String) : TermElabM Expr := do
  let e ← Kraken.X64.Parser.elabX64 src
  let e ← instantiateMVars e
  if e.hasMVar then throwError "Kraken's parser left the line undetermined"
  let some d := singleElem e | throwError "Kraken's parser did not give exactly one directive"
  return d

meta def zeroBytes (n : Nat) : Expr :=
  mkApp3 (mkConst ``Kraken.Directive.byteArray) (mkConst ``Instr) (mkConst ``ConstExpr)
    (toExpr (ByteArray.mk (Array.replicate n 0)))

/-- The print-back check of a directive the reader makes itself: Kraken's own printer (`Kraken.X64.ATT.directive`)
must print `d` as the line was written, blanks collapsed; else the line is refused. -/
meta def printBack (d : Directive) (written : String) : Except String Unit := do
  let printed := Kraken.X64.ATT.directive d
  let norm (s : String) : String := " ".intercalate ((s.splitOn " ").filter (· != ""))
  unless norm printed == norm written do
    throw s!"Kraken's printer gives '{printed}' for the directive the reader made"

/-- A `.byte v` line (`classify` read ONE integer `v`, -128..255; `written` is the line as `classify` gives it):
Kraken's parser (5d7685b8) has no `.byte`. The reader makes Kraken's own directive
`Kraken.Directive.word 1 (ConstExpr.int64 v)`, checks it with
`printBack`, and declares that same value (`toExpr`). -/
meta def byteWord (v : Int) (written : String) : Except String Expr := do
  let d : Directive := .word 1 (.int64 (Int64.ofInt v))
  printBack d written
  return toExpr d


/-- Declare `n : type := value` (and compile it, so that tools can evaluate it). -/
meta def declare (n : Name) (type value : Expr) : TermElabM Unit := withCurrHeartbeats do
  let decl := Declaration.defnDecl {
    name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  addDecl decl
  compileDecl decl

meta def progType : Expr := mkConst ``Program

/-- Longest list literal written as one term. Longer lists are cut into segments `<n>.seg<k>` of this many
elements, joined by `++` in a BALANCED tree, so that no term is deeper than this plus the tree's height
(the kernel refuses deeply nested terms: a literal of 12,000 directives failed with deep recursion). -/
meta def segLen : Nat := 256

/-- `xs[0] ++ ... ++ xs[n-1]` as a balanced tree of `List.append` (`[]` when empty). -/
meta partial def joinBalanced (ty : Expr) (xs : Array Expr) : Expr :=
  if xs.size == 0 then mkApp (mkConst ``List.nil [Level.zero]) ty
  else if xs.size == 1 then xs[0]!
  else
    let mid := xs.size / 2
    mkApp3 (mkConst ``List.append [Level.zero]) ty (joinBalanced ty (xs.extract 0 mid))
      (joinBalanced ty (xs.extract mid xs.size))

/-- Declare `n : List ty` with the elements `elems`: one literal, or segments joined by `joinBalanced`. -/
meta def declareList (n : Name) (ty : Expr) (elems : Array Expr) : TermElabM Unit := do
  let listTy := mkApp (mkConst ``List [Level.zero]) ty
  if elems.size ≤ segLen then
    declare n listTy (← mkListLit ty elems.toList)
  else
    let mut segs : Array Expr := #[]
    for k in [0:(elems.size + segLen - 1) / segLen] do
      let sn := n ++ Name.mkSimple s!"seg{k}"
      declare sn listTy (← mkListLit ty (elems.extract (k * segLen) ((k + 1) * segLen)).toList)
      segs := segs.push (Lean.mkConst sn)
    declare n listTy (joinBalanced ty segs)

meta def appendP (a b : Expr) : Expr := mkApp3 (Lean.mkConst ``List.append [Level.zero]) (Lean.mkConst ``Directive) a b

syntax (name := asmText) "asm_text " ident &" from " str &" sha256 " str &" allowed " str
  (&" files " "[" ident,+ "]")? : command

/-- The OPEN form: the same command for a set whose functions call
functions that are not in the set. Every `callq` or jump target that no file of the set defines must be one
of the names after `outside`, and every name there must be such a target (no more, no fewer, no repeats); an
outside name is a function name (no `__`): a jump to it is a tail transfer to that function.
`(%rip)` tables stay inside the set. Declares, besides what `asm_text` declares, `S.outside : List String`
(the names, in the written order). `Leap/Asm.lean` uses `asm_text` only: a theorem
is about a closed set. `S.fn.<stem>` depends only on that file's bytes, so a closed set read later gives the
same `fn.<stem>` by `rfl` for every file with the same sha256. -/
syntax (name := asmTextOpen) "asm_text_open " ident &" from " str &" sha256 " str &" allowed " str
  &" outside " "[" str,+ "]" : command

/-- A block (`asm_file`) as a set's reader takes it: its constants' prefix and the values it declared. -/
structure Block where
  base : Name
  file : String
  sha : String
  align : Nat
  alignLine : Nat
  bytes : Nat
  count : Nat
  labels : Array (String × Nat)

meta def blockValue (n : Name) : TermElabM Expr := do
  let some ci := (← getEnv).find? n | throwError "asm_text: {n} is not declared (import the block's module)"
  let some v := ci.value? | throwError "asm_text: {n} has no value here (import the block's module with its values)"
  return v

meta def natOfE (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?

meta def strOfE (e : Expr) : Option String := match e with
  | .lit (.strVal s) => some s
  | _ => none

/-- The values `asm_file` declared under `base` (literals: names, numbers, at most 256 labels). -/
meta def readBlock (base : Name) : TermElabM Block := do
  let str (f : Name) : TermElabM String := do
    let some v := strOfE (← blockValue (base ++ f)) | throwError "asm_text: {base ++ f} is not a string literal"
    return v
  let nat (f : Name) : TermElabM Nat := do
    let some v := natOfE (← blockValue (base ++ f)) | throwError "asm_text: {base ++ f} is not a number literal"
    return v
  let some (_, ls) := (← blockValue (base ++ `labels)).listLit?
    | throwError "asm_text: {base ++ `labels} is not a list literal"
  let mut labels : Array (String × Nat) := #[]
  for e in ls do
    unless e.isAppOfArity ``Prod.mk 4 do throwError "asm_text: {base ++ `labels}: not a pair"
    let some n := strOfE e.appFn!.appArg! | throwError "asm_text: {base ++ `labels}: not a name"
    let some i := natOfE e.appArg! | throwError "asm_text: {base ++ `labels}: not an index"
    labels := labels.push (n, i)
  return { base, file := (← str `file), sha := (← str `sha), align := (← nat `align),
           alignLine := (← nat `alignLine), bytes := (← nat `bytes), count := (← nat `count), labels }

meta def fileOfBlock (b : Option Block) : String := match b with
  | some b => b.file
  | none => ""

meta def appendT (ty a b : Expr) : Expr := mkApp3 (Lean.mkConst ``List.append [Level.zero]) ty a b

meta def elabAsmTextWith (stx : Syntax) (outside : Option (Array String)) (reuse : Array Name := #[]) :
    CommandElabM Unit := do
  -- the words `from`, `sha256`, `allowed`, `outside` are not reserved (`&"..."`), so they stay usable as names
  let s : Ident := ⟨stx[1]⟩
  let path : StrLit := ⟨stx[3]⟩
  let pin : StrLit := ⟨stx[5]⟩
  let apath : StrLit := ⟨stx[7]⟩
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "asm_text: no directory for {← getFileName}"
  let mpath := dir / path.getString
  let mdir := mpath.parent.getD dir
  let mbytes ← readBytes mpath
  let msha := Sha256.hex mbytes
  unless msha == pin.getString do
    throwErrorAt pin "asm_text: {mpath}: the MANIFEST's sha256 is {msha}, the pin says {pin.getString}"
  let some mtext := String.fromUTF8? mbytes | throwErrorAt path "asm_text: {mpath}: not UTF-8"
  let files ← match parseManifest mtext with
    | .ok fs => pure fs
    | .error e => throwErrorAt path "asm_text: {mpath}: {e}"
  -- declared under the namespace that is open at the command
  let base := (← getCurrNamespace) ++ s.getId
  let abytes ← readBytes (dir / apath.getString)
  let some atext := String.fromUTF8? abytes | throwErrorAt apath "asm_text: the allowed list is not UTF-8"
  let allowedSet := allowedForms atext
  if allowedSet.isEmpty then throwErrorAt apath "asm_text: the allowed list has no allowed form"
  liftTermElabM do
    let blocks ← reuse.mapM readBlock
    for b in blocks do
      unless files.any (fun (f, h) => f == b.file && h == b.sha) do
        throwError "asm_text: the block {b.base} ({b.file}, {b.sha}) is not a line of the MANIFEST"
    let mut fileCode : Array (String × Array Made) := #[]
    let mut rodata : Array Made := #[]
    let mut rodataOff : Nat := 0
    -- the block taken (at most one; the last file with a table part) and the pad of its first `.p2align`
    let mut blockAt : Option Block := none
    let mut padM : Array Made := #[]
    -- (file, name) of every `.type <name>, @object`: a table's own name (a table label that is declared so
    -- need not be <function>__<name>)
    let mut objects : Std.HashSet (String × String) := {}
    for (fname, fsha) in files do
      let fpath := mdir / fname
      -- a block's line: its bytes are the block's (`D.sha` was computed by `asm_file` from the bytes it read, and it
      -- is this line's sha256), so the file is not read again here
      if blocks.any (fun b => b.file == fname || b.sha == fsha) then
        let some b := blocks.find? (fun b => b.file == fname && b.sha == fsha)
          | throwError "asm_text: {fname} ({fsha}): a block of 'files' has this name or this sha256, not both"
        if blockAt.isSome then throwError "asm_text: {fname}: a second block (one block per set)"
        let pad := (2 ^ b.align - rodataOff % 2 ^ b.align) % 2 ^ b.align
        if pad > 0 then
          padM := #[{ expr := zeroBytes pad, file := fname, line := b.alignLine, what := .p2align b.align }]
        rodataOff := rodataOff + pad + b.bytes
        blockAt := some b
        fileCode := fileCode.push ((fname.dropEnd 2).toString, #[])
        continue
      let bytes ← readBytes fpath
      let h := Sha256.hex bytes
      unless h == fsha do throwError "asm_text: {fpath}: sha256 is {h}, the MANIFEST says {fsha}"
      let some text := String.fromUTF8? bytes | throwError "asm_text: {fpath}: not UTF-8"
      let mut phase : Nat := 0   -- 0 head, 1 code, 2 tables
      let mut code : Array Made := #[]
      let mut ln : Nat := 0
      for raw in text.splitOn "\n" do
        ln := ln + 1
        let at_ := s!"{fname}:{ln}"
        let line ← match classify (phase == 2) raw with
          | .ok l => pure l
          | .error e => throwError "asm_text: {at_}: {e}"
        match line with
        | .blank => pure ()
        | .text =>
          unless phase == 0 do throwError "asm_text: {at_}: '.text' once, before the code"
          phase := 1
        | .rodata =>
          unless phase == 1 do throwError "asm_text: {at_}: '.section .rodata' once, after the code"
          phase := 2
        | .meta_ s =>
          if phase == 0 then throwError "asm_text: {at_}: '.text' must come first"
          if s.startsWith ".type" && s.endsWith "@object" then
            let n := String.ofList ((((s.drop 5).toString.splitOn ",").head!).toList.filter (fun c => c != ' ' && c != '\t'))
            objects := objects.insert (fname, n)
        | .p2align n =>
          if blockAt.isSome then
            throwError "asm_text: {at_}: a table line after the block {fileOfBlock blockAt}: the block is the last table part"
          let pad := (2 ^ n - rodataOff % 2 ^ n) % 2 ^ n
          if pad > 0 then
            rodata := rodata.push { expr := zeroBytes pad, file := fname, line := ln, what := line }
            rodataOff := rodataOff + pad
        | .label _ | .instr _ | .data _ _ _ =>
          if phase == 0 then throwError "asm_text: {at_}: '.text' must come first"
          let src := match line with
            | .label nm => nm ++ ":" | .instr c => c | .data _ _ c => c | _ => ""
          -- each line gets its own heartbeat budget (the whole set is one command); a failure of any kind,
          -- a timeout included, is refused with the file and line
          let d ← match line with
            | .data 1 v c =>
              match byteWord v c with
              | .ok e => pure e
              | .error e => throwError "asm_text: {at_}: '{c}': {e}"
            | _ => tryCatchRuntimeEx (withCurrHeartbeats (krakenLine src)) fun e => do
                throwError "asm_text: {at_}: Kraken's parser refuses '{src}': {← e.toMessageData.toString}"
          -- what Kraken read must be the kind of line the classifier saw
          match line with
          | .label nm =>
            unless d.isAppOfArity ``Kraken.Directive.label 3 && d.appArg! == toExpr nm do
              throwError "asm_text: {at_}: Kraken did not read '{src}' as the label {nm}"
          | .data k _ _ =>
            unless d.isAppOfArity ``Kraken.Directive.word 4 && d.appFn!.appArg! == toExpr k do
              throwError "asm_text: {at_}: Kraken did not read '{src}' as a {k}-byte word"
            rodataOff := rodataOff + k
          | .instr c =>
            let lx ← match lexInstr c.toList with
              | .ok lx => pure lx
              | .error e => throwError "asm_text: {at_}: {e}"
            match checkInstr lx d with
            | .ok () => pure ()
            | .error e => throwError "asm_text: {at_}: {e}: '{c}'"
            unless (formKeys lx).any allowedSet.contains do
              throwError "asm_text: {at_}: the form of '{c}' is not allowed (Leap/AsmReader/allowed-instructions.tsv): {(formKeys lx).take 3}"
          | _ => pure ()
          let m : Made := { expr := d, file := fname, line := ln, what := line }
          if phase == 2 && blockAt.isSome then
            throwError "asm_text: {at_}: a table line after the block {fileOfBlock blockAt}: the block is the last table part"
          if phase == 2 then rodata := rodata.push m else code := code.push m
      if phase == 0 then throwError "asm_text: {fname}: no '.text'"
      fileCode := fileCode.push ((fname.dropEnd 2).toString, code)
    -- labels: names, uniqueness, targets
    let allCode := fileCode.flatMap (·.2)
    let codeLabels := allCode.filterMap (fun m => match m.what with | .label n => some n | _ => none)
    let roLabels := rodata.filterMap (fun m => match m.what with | .label n => some n | _ => none) ++
      (match blockAt with | some b => b.labels.map (·.1) | none => #[])
    let mut seen : Std.HashSet String := {}
    for n in codeLabels ++ roLabels do
      if seen.contains n then throwError "asm_text: the label {n} is defined twice"
      seen := seen.insert n
    let fnLabels := codeLabels.filter (fun n => !(n.splitOn "__").length > 1)
    -- sets, so that the checks below are linear in the size of the set
    let fnSet : Std.HashSet String := Std.HashSet.ofArray fnLabels
    let codeSet : Std.HashSet String := Std.HashSet.ofArray codeLabels
    let roSet : Std.HashSet String := Std.HashSet.ofArray roLabels
    -- the open form: the outside names, each once and none defined in the set; `called` collects those used
    let outSet : Std.HashSet String := Std.HashSet.ofArray (outside.getD #[])
    if let some os := outside then
      if outSet.size != os.size then throwError "asm_text_open: a name is listed twice after 'outside'"
      for n in os do
        if seen.contains n then throwError "asm_text_open: '{n}' is listed after 'outside' but defined in the set"
        if (n.splitOn "__").length > 1 then
          throwError "asm_text_open: '{n}' is listed after 'outside' but is not a function name (it has '__')"
    let mut called : Std.HashSet String := {}
    -- the table lines of each file
    let mut roOf : Std.HashMap String (Array Made) := {}
    for m in rodata do
      let a := roOf.getD m.file #[]
      roOf := roOf.erase m.file
      roOf := roOf.insert m.file (a.push m)
    for (stem, ms) in fileCode do
      -- the function labels of this file's code
      let own : Std.HashSet String := Std.HashSet.ofArray <|
        ms.filterMap (fun m => match m.what with | .label n => if fnSet.contains n then some n else none | _ => none)
      for (m, ro) in ms.map (·, false) ++ (roOf.getD (stem ++ ".s") #[]).map (·, true) do
        if let .label n := m.what then
          let owner := (n.splitOn "__").head!
          unless own.contains owner || (ro && objects.contains (m.file, n)) do
            if ro then
              throwError "asm_text: {m.file}:{m.line}: the table label {n} is not <function>__<name> of a function of this file, nor a table declared '.type {n}, @object' in it"
            throwError "asm_text: {m.file}:{m.line}: the label {n} is not <function>__<name> of a function of this file"
      for m in ms do
        if let .instr c := m.what then
          let lx ← match lexInstr c.toList with
            | .ok lx => pure lx | .error e => throwError "asm_text: {m.file}:{m.line}: {e}"
          for o in lx.operands do
            match o with
            | .target l =>
              if lx.mnemonic == "callq" then
                if outSet.contains l then called := called.insert l
                else unless fnSet.contains l do
                  if outside.isSome then
                    throwError "asm_text_open: {m.file}:{m.line}: 'callq {l}': not a function label of the set and not listed after 'outside'"
                  throwError "asm_text: {m.file}:{m.line}: 'callq {l}': not a function label of the set"
              else if outSet.contains l && !codeSet.contains l then called := called.insert l
              else unless codeSet.contains l do
                  if outside.isSome then
                    throwError "asm_text_open: {m.file}:{m.line}: jump to {l}: no such label in the code and not listed after 'outside'"
                  throwError "asm_text: {m.file}:{m.line}: jump to {l}: no such label in the code"
            | .rip l =>
              unless roSet.contains l do
                throwError "asm_text: {m.file}:{m.line}: '{l}(%rip)': no such table label"
            | _ => pure ()
    -- declarations
    let dirTy := Lean.mkConst ``Directive
    let strNat := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) (Lean.mkConst ``String) (Lean.mkConst ``Nat)
    let posE (m : Made) : Expr := toExpr (m.file, m.line)
    let mut fnConsts : Array Expr := #[]
    for (stem, ms) in fileCode do
      let n := base ++ `fn ++ Name.mkSimple stem
      declareList n dirTy (ms.map (·.expr))
      fnConsts := fnConsts.push (Lean.mkConst n)
    declare (base ++ `code) progType (joinBalanced dirTy fnConsts)
    match blockAt with
    | none => declareList (base ++ `rodata) dirTy (rodata.map (·.expr))
    | some b =>
      declareList (base ++ `rodataOwn) dirTy (rodata.map (·.expr))
      declareList (base ++ `rodataPad) dirTy (padM.map (·.expr))
      declare (base ++ `rodata) progType (appendT dirTy (Lean.mkConst (base ++ `rodataOwn))
        (appendT dirTy (Lean.mkConst (base ++ `rodataPad)) (Lean.mkConst (b.base ++ `body))))
    let idxOf (xs : Array Made) : Array (String × Nat) := Id.run do
      let mut out := #[]
      for h : k in [0:xs.size] do
        if let .label n := xs[k].what then out := out.push (n, k)
      return out
    declareList (base ++ `labels) strNat ((idxOf allCode).map toExpr)
    let blockLabels : Array (String × Nat) := match blockAt with
      | some b => b.labels.map fun (n, i) => (n, rodata.size + padM.size + i)
      | none => #[]
    declareList (base ++ `rodataLabels) strNat (((idxOf rodata) ++ blockLabels).map toExpr)
    let mut fns : Array (String × Nat × Nat) := #[]
    let starts := (idxOf allCode).filter (fun (n, _) => fnSet.contains n)
    for h : k in [0:starts.size] do
      let (n, i) := starts[k]
      let j := if k + 1 < starts.size then starts[k + 1]!.2 else allCode.size
      fns := fns.push (n, i, j)
    declareList (base ++ `fns) (toTypeExpr (String × Nat × Nat)) (fns.map toExpr)
    declareList (base ++ `lines) strNat (allCode.map posE)
    match blockAt with
    | none => declareList (base ++ `rodataLines) strNat (rodata.map posE)
    | some b =>
      declareList (base ++ `rodataLinesOwn) strNat (rodata.map posE)
      declareList (base ++ `rodataLinesPad) strNat (padM.map posE)
      declare (base ++ `rodataLines) (mkApp (mkConst ``List [Level.zero]) strNat)
        (appendT strNat (Lean.mkConst (base ++ `rodataLinesOwn))
          (appendT strNat (Lean.mkConst (base ++ `rodataLinesPad)) (Lean.mkConst (b.base ++ `lines))))
    declare (base ++ `manifestSha) (Lean.mkConst ``String) (toExpr msha)
    if let some os := outside then
      for n in os do
        unless called.contains n do throwError "asm_text_open: '{n}' is listed after 'outside' but no file calls it or jumps to it"
      declareList (base ++ `outside) (Lean.mkConst ``String) (os.map toExpr)
    declareList (base ++ `files) (toTypeExpr (String × String)) (files.toArray.map toExpr)

@[command_elab asmText] meta def elabAsmText : CommandElab := fun stx => do
  let reuse ← if stx[8].isNone then pure #[] else
    stx[8][2].getSepArgs.mapM fun a => do
      let i : Ident := ⟨a⟩
      return (← getCurrNamespace) ++ i.getId
  elabAsmTextWith stx none reuse

syntax (name := asmFile) "asm_file " ident &" from " str &" sha256 " str : command

/-- **`asm_file D from "<file>" sha256 "<hex>"`: one table-only file read once.** The file's sha256 must be the
pin. Its lines are classified and read as `asm_text` reads a table part (Kraken's parser for every label and data
line, `byteWord` for `.byte`), with these refusals: a `.text` line and then NO code (no label, no instruction);
`.section .rodata`; its FIRST table line is `.p2align n`, and no later `.p2align` asks more than `n` (so the
block's reading does not depend on where a set places it once it is aligned to `2^n`); every label is declared
`.type <l>, @object` in the file and is defined once; at most 256 labels. Declares, under the namespace open at
the command: `D.body : Program` (the directives after the first `.p2align`), `D.labels` (each label with its index
in `body`), `D.lines` (file and line of each directive of `body`), `D.align` (`n`), `D.alignLine` (the line of
the first `.p2align`), `D.bytes` (the byte size of `body`), `D.count` (its length), `D.file` (the file's name) and
`D.sha` (the sha256 of the bytes read, computed here). -/
@[command_elab asmFile] meta def elabAsmFile : CommandElab := fun stx => do
  let s : Ident := ⟨stx[1]⟩
  let path : StrLit := ⟨stx[3]⟩
  let pin : StrLit := ⟨stx[5]⟩
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "asm_file: no directory for {← getFileName}"
  let fpath := dir / path.getString
  let some fname := fpath.fileName | throwError "asm_file: no file name in {fpath}"
  -- the file is named `<name>.s`; a set that takes the block (`asm_text ... files [D]`) must name the same file
  -- with the same sha256 in its MANIFEST
  unless fname.endsWith ".s" && isName ((fname.dropEnd 2).toString.toList) do
    throwErrorAt path "asm_file: the file must be named '<name>.s': '{path.getString}'"
  let bytes ← readBytes fpath
  let h := Sha256.hex bytes
  unless h == pin.getString do throwErrorAt pin "asm_file: {fpath}: sha256 is {h}, the pin says {pin.getString}"
  let some text := String.fromUTF8? bytes | throwErrorAt path "asm_file: {fpath}: not UTF-8"
  let base := (← getCurrNamespace) ++ s.getId
  liftTermElabM do
    let mut phase : Nat := 0   -- 0 head, 1 after `.text` (no code), 2 tables
    let mut align : Option Nat := none
    let mut alignLine : Nat := 0
    let mut off : Nat := 0     -- bytes from the block's start (aligned to 2 ^ align)
    let mut body : Array Made := #[]
    let mut objects : Std.HashSet String := {}
    let mut ln : Nat := 0
    for raw in text.splitOn "\n" do
      ln := ln + 1
      let at_ := s!"{fname}:{ln}"
      let line ← match classify (phase == 2) raw with
        | .ok l => pure l
        | .error e => throwError "asm_file: {at_}: {e}"
      match line with
      | .blank => pure ()
      | .text =>
        unless phase == 0 do throwError "asm_file: {at_}: '.text' once, first"
        phase := 1
      | .rodata =>
        unless phase == 1 do throwError "asm_file: {at_}: '.section .rodata' once, after '.text'"
        phase := 2
      | .p2align n =>
        match align with
        | none =>
          align := some n
          alignLine := ln
        | some a =>
          if n > a then
            throwError "asm_file: {at_}: '.p2align {n}' asks more than the block's first '.p2align {a}': the reading would depend on where the block lands"
          let pad := (2 ^ n - off % 2 ^ n) % 2 ^ n
          if pad > 0 then
            body := body.push { expr := zeroBytes pad, file := fname, line := ln, what := line }
            off := off + pad
      | .meta_ m =>
        if phase == 0 then throwError "asm_file: {at_}: '.text' must come first"
        if phase == 2 && align.isNone then throwError "asm_file: {at_}: the first table line must be '.p2align n'"
        if m.startsWith ".type" && m.endsWith "@object" then
          objects := objects.insert (String.ofList ((((m.drop 5).toString.splitOn ",").head!).toList.filter (fun c => c != ' ' && c != '\t')))
      | .label _ | .instr _ | .data _ _ _ =>
        if phase < 2 then throwError "asm_file: {at_}: a block has no code (a table-only file)"
        if align.isNone then throwError "asm_file: {at_}: the first table line must be '.p2align n'"
        if let .instr c := line then throwError "asm_file: {at_}: an instruction in a block: '{c}'"
        let src := match line with
          | .label nm => nm ++ ":" | .data _ _ c => c | _ => ""
        let d ← match line with
          | .data 1 v c =>
            match byteWord v c with
            | .ok e => pure e
            | .error e => throwError "asm_file: {at_}: '{c}': {e}"
          | _ => tryCatchRuntimeEx (withCurrHeartbeats (krakenLine src)) fun e => do
              throwError "asm_file: {at_}: Kraken's parser refuses '{src}': {← e.toMessageData.toString}"
        match line with
        | .label nm =>
          unless d.isAppOfArity ``Kraken.Directive.label 3 && d.appArg! == toExpr nm do
            throwError "asm_file: {at_}: Kraken did not read '{src}' as the label {nm}"
        | .data k _ _ =>
          unless d.isAppOfArity ``Kraken.Directive.word 4 && d.appFn!.appArg! == toExpr k do
            throwError "asm_file: {at_}: Kraken did not read '{src}' as a {k}-byte word"
          off := off + k
        | _ => pure ()
        body := body.push { expr := d, file := fname, line := ln, what := line }
    unless phase == 2 do throwError "asm_file: {fname}: no table part ('.section .rodata')"
    let some a := align | throwError "asm_file: {fname}: no '.p2align n' (the block's first table line)"
    let mut labels : Array (String × Nat) := #[]
    let mut seen : Std.HashSet String := {}
    for h : k in [0:body.size] do
      if let .label n := body[k].what then
        if seen.contains n then throwError "asm_file: {fname}:{body[k].line}: the label {n} is defined twice"
        unless objects.contains n do
          throwError "asm_file: {fname}:{body[k].line}: the table label {n} is not declared '.type {n}, @object'"
        seen := seen.insert n
        labels := labels.push (n, k)
    if labels.size > segLen then throwError "asm_file: {fname}: more than {segLen} labels"
    let dirTy := Lean.mkConst ``Directive
    let strNat := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) (Lean.mkConst ``String) (Lean.mkConst ``Nat)
    declareList (base ++ `body) dirTy (body.map (·.expr))
    declareList (base ++ `labels) strNat (labels.map toExpr)
    declareList (base ++ `lines) strNat (body.map fun m => toExpr (m.file, m.line))
    declare (base ++ `align) (Lean.mkConst ``Nat) (toExpr a)
    declare (base ++ `alignLine) (Lean.mkConst ``Nat) (toExpr alignLine)
    declare (base ++ `bytes) (Lean.mkConst ``Nat) (toExpr off)
    declare (base ++ `count) (Lean.mkConst ``Nat) (toExpr body.size)
    declare (base ++ `file) (Lean.mkConst ``String) (toExpr fname)
    declare (base ++ `sha) (Lean.mkConst ``String) (toExpr h)

@[command_elab asmTextOpen] meta def elabAsmTextOpen : CommandElab := fun stx => do
  let names := (stx[10].getSepArgs.map fun a => (⟨a⟩ : StrLit).getString)
  elabAsmTextWith stx (some names)

end AsmRead
