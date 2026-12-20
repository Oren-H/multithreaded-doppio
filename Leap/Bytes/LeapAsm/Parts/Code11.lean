module

public import Leap.Asm
public import Leap.Bytes.Walk
public import Leap.Bytes.LeapAsm.Labels
public import Leap.Bytes.LeapAsm.Text
import all Leap.Asm
import all Leap.AsmPinData

/-!
# The text over the bytes: file 12 of 16 of `ConLecheX86.Text.Version5.code`

Written by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` compares it with what the
script writes).

Parts of `ConLecheX86.Text.Version5.code` over the section `.hand.text` of the binary `leap-asm`: 26 parts, the
directives 27497 to 29864 of 37507. Each theorem is checked by Lean's kernel by evaluation.
-/

public section

open Leap.Bytes

theorem Leap.Bytes.LeapAsm.Version5.fn.pin_list_ok.seg0 :
    Holds LeapAsm.labels LeapAsm.text 92630 ConLecheX86.Text.Version5.fn.pin_list_ok.seg0 93546 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pin_list_ok.seg1 :
    Holds LeapAsm.labels LeapAsm.text 93546 ConLecheX86.Text.Version5.fn.pin_list_ok.seg1 93600 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pin_matches :
    Holds LeapAsm.labels LeapAsm.text 93600 ConLecheX86.Text.Version5.fn.pin_matches 93631 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pin_term_guard :
    Holds LeapAsm.labels LeapAsm.text 93631 ConLecheX86.Text.Version5.fn.pin_term_guard 93681 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pm_get :
    Holds LeapAsm.labels LeapAsm.text 93681 ConLecheX86.Text.Version5.fn.pm_get 93769 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pm_put :
    Holds LeapAsm.labels LeapAsm.text 93769 ConLecheX86.Text.Version5.fn.pm_put 93958 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pn_blob :
    Holds LeapAsm.labels LeapAsm.text 93958 ConLecheX86.Text.Version5.fn.pn_blob 94196 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pn_dump :
    Holds LeapAsm.labels LeapAsm.text 94196 ConLecheX86.Text.Version5.fn.pn_dump 94828 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pn_entry.seg0 :
    Holds LeapAsm.labels LeapAsm.text 94828 ConLecheX86.Text.Version5.fn.pn_entry.seg0 95962 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pn_entry.seg1 :
    Holds LeapAsm.labels LeapAsm.text 95962 ConLecheX86.Text.Version5.fn.pn_entry.seg1 96507 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pn_idname :
    Holds LeapAsm.labels LeapAsm.text 96507 ConLecheX86.Text.Version5.fn.pn_idname 96681 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pn_init :
    Holds LeapAsm.labels LeapAsm.text 96681 ConLecheX86.Text.Version5.fn.pn_init 96718 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pn_lit :
    Holds LeapAsm.labels LeapAsm.text 96718 ConLecheX86.Text.Version5.fn.pn_lit 96767 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pn_op :
    Holds LeapAsm.labels LeapAsm.text 96767 ConLecheX86.Text.Version5.fn.pn_op 97331 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pn_ref :
    Holds LeapAsm.labels LeapAsm.text 97331 ConLecheX86.Text.Version5.fn.pn_ref 97503 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pn_sarr :
    Holds LeapAsm.labels LeapAsm.text 97503 ConLecheX86.Text.Version5.fn.pn_sarr 97562 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pn_str :
    Holds LeapAsm.labels LeapAsm.text 97562 ConLecheX86.Text.Version5.fn.pn_str 97606 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pn_variant :
    Holds LeapAsm.labels LeapAsm.text 97606 ConLecheX86.Text.Version5.fn.pn_variant 97904 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pr_hoist.seg0 :
    Holds LeapAsm.labels LeapAsm.text 97904 ConLecheX86.Text.Version5.fn.pr_hoist.seg0 99005 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pr_hoist.seg1 :
    Holds LeapAsm.labels LeapAsm.text 99005 ConLecheX86.Text.Version5.fn.pr_hoist.seg1 100251 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pr_hoist.seg2 :
    Holds LeapAsm.labels LeapAsm.text 100251 ConLecheX86.Text.Version5.fn.pr_hoist.seg2 100596 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pr_prepare :
    Holds LeapAsm.labels LeapAsm.text 100596 ConLecheX86.Text.Version5.fn.pr_prepare 101128 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.prepare_major :
    Holds LeapAsm.labels LeapAsm.text 101128 ConLecheX86.Text.Version5.fn.prepare_major 101352 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.proj_lit_to_ctor :
    Holds LeapAsm.labels LeapAsm.text 101352 ConLecheX86.Text.Version5.fn.proj_lit_to_ctor 101428 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.proof_irrel :
    Holds LeapAsm.labels LeapAsm.text 101428 ConLecheX86.Text.Version5.fn.proof_irrel 101617 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.prop_irrel :
    Holds LeapAsm.labels LeapAsm.text 101617 ConLecheX86.Text.Version5.fn.prop_irrel 101714 := by
  decide +kernel
