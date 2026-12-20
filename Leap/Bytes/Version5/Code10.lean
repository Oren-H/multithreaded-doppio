module

public import Leap.Asm
public import Leap.Bytes.Walk
public import Leap.Bytes.Labels
public import Leap.Bytes.Binary.Text
import all Leap.Asm
import all Leap.AsmPinData

/-!
# The text over the bytes: file 11 of 16 of `ConLecheX86.Text.Version5.code`

Written by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` compares it with what the
script writes).

Parts of `ConLecheX86.Text.Version5.code` over the section `.hand.text` of the binary of record: 36 parts, the
directives 24985 to 27497 of 37507. Each theorem is checked by Lean's kernel by evaluation.
-/

public section

open Leap.Bytes

theorem Leap.Bytes.Version5.fn.pa_ind_build :
    Holds Binary.labels Binary.text 83245 ConLecheX86.Text.Version5.fn.pa_ind_build 84000 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_ind_res :
    Holds Binary.labels Binary.text 84000 ConLecheX86.Text.Version5.fn.pa_ind_res 84516 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_lam :
    Holds Binary.labels Binary.text 84516 ConLecheX86.Text.Version5.fn.pa_lam 84619 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_let :
    Holds Binary.labels Binary.text 84619 ConLecheX86.Text.Version5.fn.pa_let 84736 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_limax :
    Holds Binary.labels Binary.text 84736 ConLecheX86.Text.Version5.fn.pa_limax 84838 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_lmax :
    Holds Binary.labels Binary.text 84838 ConLecheX86.Text.Version5.fn.pa_lmax 84940 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_lparam :
    Holds Binary.labels Binary.text 84940 ConLecheX86.Text.Version5.fn.pa_lparam 85034 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_lps :
    Holds Binary.labels Binary.text 85034 ConLecheX86.Text.Version5.fn.pa_lps 85147 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_lsucc :
    Holds Binary.labels Binary.text 85147 ConLecheX86.Text.Version5.fn.pa_lsucc 85237 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_natval :
    Holds Binary.labels Binary.text 85237 ConLecheX86.Text.Version5.fn.pa_natval 85420 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_nnum :
    Holds Binary.labels Binary.text 85420 ConLecheX86.Text.Version5.fn.pa_nnum 85513 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_nstr :
    Holds Binary.labels Binary.text 85513 ConLecheX86.Text.Version5.fn.pa_nstr 85612 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_pi :
    Holds Binary.labels Binary.text 85612 ConLecheX86.Text.Version5.fn.pa_pi 85715 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_proj :
    Holds Binary.labels Binary.text 85715 ConLecheX86.Text.Version5.fn.pa_proj 85846 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_push :
    Holds Binary.labels Binary.text 85846 ConLecheX86.Text.Version5.fn.pa_push 85907 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_rlist :
    Holds Binary.labels Binary.text 85907 ConLecheX86.Text.Version5.fn.pa_rlist 85956 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_sort :
    Holds Binary.labels Binary.text 85956 ConLecheX86.Text.Version5.fn.pa_sort 86050 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pa_strval :
    Holds Binary.labels Binary.text 86050 ConLecheX86.Text.Version5.fn.pa_strval 86134 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pf_nat :
    Holds Binary.labels Binary.text 86134 ConLecheX86.Text.Version5.fn.pf_nat 86478 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pg_ind :
    Holds Binary.labels Binary.text 86478 ConLecheX86.Text.Version5.fn.pg_ind 86648 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pg_line.seg0 :
    Holds Binary.labels Binary.text 86648 ConLecheX86.Text.Version5.fn.pg_line.seg0 87900 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pg_line.seg1 :
    Holds Binary.labels Binary.text 87900 ConLecheX86.Text.Version5.fn.pg_line.seg1 88890 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pg_line.seg2 :
    Holds Binary.labels Binary.text 88890 ConLecheX86.Text.Version5.fn.pg_line.seg2 89421 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pg_meta.seg0 :
    Holds Binary.labels Binary.text 89421 ConLecheX86.Text.Version5.fn.pg_meta.seg0 90280 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pg_meta.seg1 :
    Holds Binary.labels Binary.text 90280 ConLecheX86.Text.Version5.fn.pg_meta.seg1 90377 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pi_bool :
    Holds Binary.labels Binary.text 90377 ConLecheX86.Text.Version5.fn.pi_bool 90424 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pi_desc :
    Holds Binary.labels Binary.text 90424 ConLecheX86.Text.Version5.fn.pi_desc 90484 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pi_key :
    Holds Binary.labels Binary.text 90484 ConLecheX86.Text.Version5.fn.pi_key 90803 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pi_natlist :
    Holds Binary.labels Binary.text 90803 ConLecheX86.Text.Version5.fn.pi_natlist 90969 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pi_obj :
    Holds Binary.labels Binary.text 90969 ConLecheX86.Text.Version5.fn.pi_obj 91285 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pi_objlist :
    Holds Binary.labels Binary.text 91285 ConLecheX86.Text.Version5.fn.pi_objlist 91563 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pi_residual :
    Holds Binary.labels Binary.text 91563 ConLecheX86.Text.Version5.fn.pi_residual 91685 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pi_validate :
    Holds Binary.labels Binary.text 91685 ConLecheX86.Text.Version5.fn.pi_validate 91818 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pilot_nat_add :
    Holds Binary.labels Binary.text 91818 ConLecheX86.Text.Version5.fn.pilot_nat_add 91919 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pin_cv_ok :
    Holds Binary.labels Binary.text 91919 ConLecheX86.Text.Version5.fn.pin_cv_ok 92032 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pin_eq :
    Holds Binary.labels Binary.text 92032 ConLecheX86.Text.Version5.fn.pin_eq 92630 := by
  decide +kernel
