module

public import Leap.Asm
public import Leap.Bytes.Walk
public import Leap.Bytes.LeapAsm.Labels
public import Leap.Bytes.LeapAsm.Text
import all Leap.Asm
import all Leap.AsmPinData

/-!
# The text over the bytes: file 2 of 16 of `ConLecheX86.Text.Version5.code`

Written by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` compares it with what the
script writes).

Parts of `ConLecheX86.Text.Version5.code` over the section `.hand.text` of the binary `leap-asm`: 30 parts, the
directives 2477 to 5074 of 37507. Each theorem is checked by Lean's kernel by evaluation.
-/

public section

open Leap.Bytes

theorem Leap.Bytes.LeapAsm.Version5.fn.defeq_binders :
    Holds LeapAsm.labels LeapAsm.text 8252 ConLecheX86.Text.Version5.fn.defeq_binders 8762 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.defeq_list :
    Holds LeapAsm.labels LeapAsm.text 8762 ConLecheX86.Text.Version5.fn.defeq_list 8850 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.defeq_offset :
    Holds LeapAsm.labels LeapAsm.text 8850 ConLecheX86.Text.Version5.fn.defeq_offset 9242 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.defeq_proj_pair :
    Holds LeapAsm.labels LeapAsm.text 9242 ConLecheX86.Text.Version5.fn.defeq_proj_pair 9331 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.defeq_spine :
    Holds LeapAsm.labels LeapAsm.text 9331 ConLecheX86.Text.Version5.fn.defeq_spine 9527 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.defeq_stuck :
    Holds LeapAsm.labels LeapAsm.text 9527 ConLecheX86.Text.Version5.fn.defeq_stuck 10190 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.div_mod_pin :
    Holds LeapAsm.labels LeapAsm.text 10190 ConLecheX86.Text.Version5.fn.div_mod_pin 10786 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.dm_cert_check :
    Holds LeapAsm.labels LeapAsm.text 10786 ConLecheX86.Text.Version5.fn.dm_cert_check 11013 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.dm_cert_guard :
    Holds LeapAsm.labels LeapAsm.text 11013 ConLecheX86.Text.Version5.fn.dm_cert_guard 11076 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.dm_tp_check :
    Holds LeapAsm.labels LeapAsm.text 11076 ConLecheX86.Text.Version5.fn.dm_tp_check 11173 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.dm_tp_guard :
    Holds LeapAsm.labels LeapAsm.text 11173 ConLecheX86.Text.Version5.fn.dm_tp_guard 11304 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.drv_fold :
    Holds LeapAsm.labels LeapAsm.text 11304 ConLecheX86.Text.Version5.fn.drv_fold 11470 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ensure_sort :
    Holds LeapAsm.labels LeapAsm.text 11470 ConLecheX86.Text.Version5.fn.ensure_sort 11502 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.entry_layout.seg0 :
    Holds LeapAsm.labels LeapAsm.text 11502 ConLecheX86.Text.Version5.fn.entry_layout.seg0 12678 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.entry_layout.seg1 :
    Holds LeapAsm.labels LeapAsm.text 12678 ConLecheX86.Text.Version5.fn.entry_layout.seg1 14229 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.entry_layout.seg2 :
    Holds LeapAsm.labels LeapAsm.text 14229 ConLecheX86.Text.Version5.fn.entry_layout.seg2 15418 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.entry_layout.seg3 :
    Holds LeapAsm.labels LeapAsm.text 15418 ConLecheX86.Text.Version5.fn.entry_layout.seg3 16435 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.env_facts_ok :
    Holds LeapAsm.labels LeapAsm.text 16435 ConLecheX86.Text.Version5.fn.env_facts_ok 16677 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.env_find :
    Holds LeapAsm.labels LeapAsm.text 16677 ConLecheX86.Text.Version5.fn.env_find 16779 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.env_find_proj :
    Holds LeapAsm.labels LeapAsm.text 16779 ConLecheX86.Text.Version5.fn.env_find_proj 16832 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.env_find_table :
    Holds LeapAsm.labels LeapAsm.text 16832 ConLecheX86.Text.Version5.fn.env_find_table 16876 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.env_install_axiom :
    Holds LeapAsm.labels LeapAsm.text 16876 ConLecheX86.Text.Version5.fn.env_install_axiom 16909 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.env_install_block :
    Holds LeapAsm.labels LeapAsm.text 16909 ConLecheX86.Text.Version5.fn.env_install_block 16967 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.env_install_cv :
    Holds LeapAsm.labels LeapAsm.text 16967 ConLecheX86.Text.Version5.fn.env_install_cv 17149 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.env_install_defn :
    Holds LeapAsm.labels LeapAsm.text 17149 ConLecheX86.Text.Version5.fn.env_install_defn 17201 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.env_install_opaque :
    Holds LeapAsm.labels LeapAsm.text 17201 ConLecheX86.Text.Version5.fn.env_install_opaque 17237 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.env_install_quot :
    Holds LeapAsm.labels LeapAsm.text 17237 ConLecheX86.Text.Version5.fn.env_install_quot 18189 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.env_install_thm :
    Holds LeapAsm.labels LeapAsm.text 18189 ConLecheX86.Text.Version5.fn.env_install_thm 18225 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.env_lit_res :
    Holds LeapAsm.labels LeapAsm.text 18225 ConLecheX86.Text.Version5.fn.env_lit_res 18492 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.eta_cert :
    Holds LeapAsm.labels LeapAsm.text 18492 ConLecheX86.Text.Version5.fn.eta_cert 18754 := by
  decide +kernel
