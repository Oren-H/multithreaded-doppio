import ConLecheX86Text.Version14
import ConLecheX86.Hand.Prove.F5c.ILPXArms2
import ConLecheX86.Hand.Prove.F5c.GxEntry2
import ConLecheX86.Hand.Prove.F5c.GxConst2
import ConLecheX86.Hand.Prove.F5c.ILPXLmiss2
import ConLecheX86.Hand.Prove.F5c.ILPXMiss2
import ConLecheX86.Hand.Prove.F5c.ILPXApp2
import ConLecheX86.Hand.Prove.F5c.ILPXBin2
import ConLecheX86.Hand.Prove.F5c.ILPXLet2
import ConLecheX86.Hand.Prove.F5c.ILPXFP2
import ConLecheX86.Hand.Prove.F5c.ILPXConst2
import ConLecheX86.Hand.Prove.F5c.ILPXSort2
import ConLecheX86.Hand.Prove.F5c.GxOut2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Hand.Lx ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.Hand.Prove.F5c.ILPX

variable [XHost]

/-- The 22 regions of the arm modules, at the text's place `k`. -/
theorem arms {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) : Arms V dm where
    entry := fun _ H => r_entry hk H
    miss := fun _ H => r_miss hk H
    app := fun _ H => r_app hk H
    appF := fun _ H => r_appF hk H
    appA := fun _ H => r_appA hk H
    const := fun _ H => r_const hk H
    lmiss := fun _ H => r_lmiss hk H
    constLoop := fun _ H => r_constLoop hk H
    constMk := fun _ H => r_constMk hk H
    sort := fun _ H => r_sort hk H
    bin := fun _ H => r_bin hk H
    binT := fun _ H => r_binT hk H
    binB := fun _ H => r_binB hk H
    fvar := fun _ H => r_fvar hk H
    fvarT := fun _ H => r_fvarT hk H
    lett := fun _ H => r_lett hk H
    letT := fun _ H => r_letT hk H
    letV := fun _ H => r_letV hk H
    letB := fun _ H => r_letB hk H
    proj := fun _ H => r_proj hk H
    projE := fun _ H => r_projE hk H
    out := fun _ H => r_out hk H

/-- **`inst_lparams_gx` meets `ilpGXC V`** on every host that holds the code at `k`, when its callees meet theirs. -/
theorem ilpGX_meets_code {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (cal : Callees V dm) : (ilpGXC V).Meets 0 (Kraken.Labels.label! "inst_lparams_gx") :=
  ilpGX_meets_of (arms hk) cal

/-- **The same, on the text of `inst_lparams_x`** (the function holds `inst_lparams_gx`). -/
theorem inst_lparams_gx_meets {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_lparams_x k)
    (cal : Callees V dm) : (ilpGXC V).Meets 0 (Kraken.Labels.label! "inst_lparams_gx") :=
  ilpGX_meets_code (ConLecheX86.Hand.Prove.F5c.ILPXCode2.code_eq_text ▸ hk) cal

end ConLecheX86.Hand.Prove.F5c.ILPX
