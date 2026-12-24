import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F5c.ILPGoArms
import ConLecheX86.F2.Prove.F5c.ILPGoEntry
import ConLecheX86.F2.Prove.F5c.ILPGoApp
import ConLecheX86.F2.Prove.F5c.ILPGoAppT
import ConLecheX86.F2.Prove.F5c.ILPGoBin
import ConLecheX86.F2.Prove.F5c.ILPGoLet
import ConLecheX86.F2.Prove.F5c.ILPGoFP
import ConLecheX86.F2.Prove.F5c.ILPGoConst
import ConLecheX86.F2.Prove.F5c.ILPGoSort
import ConLecheX86.F2.Prove.F5c.ILPGoOut
import ConLecheX86.F2.Prove.F5c.ILPTop

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F5c.ILPCode

set_option maxRecDepth 8192 in
/-- The blocks are the reader's reading of `inst_lparams.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.inst_lparams := by rfl

end ConLecheX86.F2.Prove.F5c.ILPCode

namespace ConLecheX86.F2.Prove.F5c.ILPGo

variable [XHost]

/-- The 22 regions of the arm modules, at the text's place `k`. -/
theorem arms {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k) : Arms V dm where
    entry := fun N H => r_entry hk H
    miss := fun N H => r_miss hk H
    app := fun N H => r_app hk H
    appF := fun N H => r_appF hk H
    appA := fun N H => r_appA hk H
    appT := fun N H => r_appT hk H
    const := fun N H => r_const hk H
    constLoop := fun N H => r_constLoop hk H
    constMk := fun N H => r_constMk hk H
    sort := fun N H => r_sort hk H
    bin := fun N H => r_bin hk H
    binT := fun N H => r_binT hk H
    binB := fun N H => r_binB hk H
    fvar := fun N H => r_fvar hk H
    fvarT := fun N H => r_fvarT hk H
    lett := fun N H => r_lett hk H
    letT := fun N H => r_letT hk H
    letV := fun N H => r_letV hk H
    letB := fun N H => r_letB hk H
    proj := fun N H => r_proj hk H
    projE := fun N H => r_projE hk H
    out := fun N H => r_out hk H

/-- **`inst_lparams_go` meets `ilpGoC V`** on every host that holds the text at `k`, when its callees meet theirs. -/
theorem ilpGo_meets_code {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k)
    (cal : Callees V dm) : (ilpGoC V).Meets 0 (Kraken.Labels.label! "inst_lparams_go") :=
  ilpGo_meets_of (arms hk) cal

/-- **`inst_lparams_go` meets `ilpGoKC V`** (the live slots of kind 0 kept) on every host that holds the text at `k`,
when its callees meet theirs. -/
theorem ilpGo_meets_codeK {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k)
    (cal : Callees V dm) : (ilpGoKC V).Meets 0 (Kraken.Labels.label! "inst_lparams_go") :=
  ilpGo_meets_ofK (arms hk) cal

/-- **`inst_lparams` meets `ilpKC V`** (the live slots of kind 0 kept) on every host that holds the text at `k`, when
the walk's callees meet theirs. -/
theorem ilp_meets_codeK {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k)
    (cal : Callees V dm) : (ilpKC V).Meets 0 (Kraken.Labels.label! "inst_lparams") :=
  ILPTop.ilp_meets_ofK hk (ilpGo_meets_codeK hk cal) cal.wrap

/-- **`inst_lparams` meets `ilpC V`** on every host that holds the text at `k`, when the walk's callees meet theirs. -/
theorem ilp_meets_code {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k)
    (cal : Callees V dm) : (ilpC V).Meets 0 (Kraken.Labels.label! "inst_lparams") :=
  ilpKC_meets (ilp_meets_codeK hk cal)

/-- **The same, on the pinned text** (`inst_lparams.s`). -/
theorem inst_lparams_meets {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.inst_lparams k)
    (cal : Callees V dm) : (ilpC V).Meets 0 (Kraken.Labels.label! "inst_lparams") :=
  ilp_meets_code (ConLecheX86.F2.Prove.F5c.ILPCode.code_eq_text ▸ hk) cal

/-- **`inst_lparams_go` on the pinned text** (off the path of the final theorem). -/
theorem inst_lparams_go_meets {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.inst_lparams k)
    (cal : Callees V dm) : (ilpGoC V).Meets 0 (Kraken.Labels.label! "inst_lparams_go") :=
  ilpGo_meets_code (ConLecheX86.F2.Prove.F5c.ILPCode.code_eq_text ▸ hk) cal

/-- **`inst_lparams` on the pinned text, the live slots of kind 0 kept.** -/
theorem inst_lparams_meetsK {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.inst_lparams k)
    (cal : Callees V dm) : (ilpKC V).Meets 0 (Kraken.Labels.label! "inst_lparams") :=
  ilp_meets_codeK (ConLecheX86.F2.Prove.F5c.ILPCode.code_eq_text ▸ hk) cal

end ConLecheX86.F2.Prove.F5c.ILPGo
