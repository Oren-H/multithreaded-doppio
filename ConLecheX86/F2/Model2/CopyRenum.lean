module

public import ConLecheX86.F2.Model2.Copy3
public import ConLecheX86.M5.RenumDense
public import ConLecheX86.F2.Model2.RepairRenum
import all ConLecheX86.F2.Model2.RepairRenum
import all ConLecheX86.M5.RenumReader
import all ConLecheX86.M5.RenumDense
import all ConLecheX86.M5.Parse
import all ConLecheX86.M5.ParseLink
import all ConLecheX86.M5.LinkSpec
import all ConLecheX86.M5.LinkEntries
import all ConLecheX86.M5.LinkInd
import all ConLecheX86.M5.Final
meta import ConLecheX86.F2.Model2.Copier
public meta import ConLecheX86.F2.Model2.Base
public meta import Lean

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd liftCoreM do
  let env ← getEnv
  let roots := ConLecheX86.F2Copy.Select.roots
  let mine := #[`ConLecheX86.M5.RenumReader, `ConLecheX86.M5.RenumDense]
  let prior := (ConLecheX86.F2Copy.scopeMods env roots ConLecheX86.F2Copy.Select.f2Side ++
    ConLecheX86.F2Copy.Select.blockMods env).filter fun m => !mine.contains m
  let rows ← ConLecheX86.F2Copy.run mine (ConLecheX86.F2Copy.Map.defs ++ ConLecheX86.F2Copy.Map.blockDefs)
    (ConLecheX86.F2Copy.Map.thms ++ ConLecheX86.F2Copy.Map.blockThms) "F2" (prior := prior ++ mine)
    (forbid := ConLecheX86.F2Copy.Select.forbid) (defer := ConLecheX86.F2Copy.Select.storeDefer)
  logInfo m!"modules {mine.size}; {ConLecheX86.F2Copy.summary rows}"
  for r in rows do
    if mine.contains r.module && r.outcome != "kept" then logInfo m!"{r.name} | {r.kind} | {r.outcome} | {r.note}"
