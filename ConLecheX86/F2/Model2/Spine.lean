module

public import ConLecheX86.M3a.SpineLink
public import ConLecheX86.F2.Model2.RepairResOK
import all ConLecheX86.M3a.WalkBase
import all ConLecheX86.M3a.InstRev
import all ConLecheX86.M3a.Inst1
import all ConLecheX86.M3a.Spine
import all ConLecheX86.M3a.WalkLinkBase
import all ConLecheX86.M4a.WkBase
import all ConLecheX86.M4a.Env
import all ConLecheX86.M3k.Iface
import all ConLecheX86.M2.EnvGrow
import all ConLecheX86.M2.Defs
import all ConLecheX86.M2.Facts
import all ConLecheX86.M2.Ext
import all ConLecheX86.M2.ResOK
import all ConLecheX86.M3a.WalkGrowLink
import all ConLecheX86.M3a.Inst1Link
import all ConLecheX86.M3a.SpineLink
meta import ConLecheX86.F2.Model2.Copier
public meta import ConLecheX86.F2.Model2.Base

open Lean Elab Command

run_cmd liftCoreM do
  let rows ← ConLecheX86.F2Copy.run ConLecheX86.F2Copy.Select.spine
    ConLecheX86.F2Copy.Map.defs ConLecheX86.F2Copy.Map.thms "F2"
  logInfo m!"{ConLecheX86.F2Copy.summary rows}"
