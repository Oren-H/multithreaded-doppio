import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.Env.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7

variable (W : KView) [XHost]

/-- What `env_find` answers for the name `nm` in the image `e`: the CREC of `findV st fe nm` (`rax`) with its list
base (`rdx`), or both 0. -/
def FindAns (fe : EnvV) (st : Store) (e : EnvImg) (nm : Handle) (s : MachineData) : Prop :=
  match fe.findV st nm with
  | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64
  | some c => CRecAt e c s.regs.rax.toBitVec s.regs.rdx.toBitVec

/-- What `env_find_table` answers for `nm`: the table of `findTableV st fe nm` (`rax`), the IND CREC (`rdx`) and
ENV's base (`rcx`), or all three 0. -/
def TableAns (fe : EnvV) (st : Store) (e : EnvImg) (nm : Handle) (s : MachineData) : Prop :=
  match fe.findTableV st nm with
  | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64 ∧ s.regs.rcx.toBitVec = 0#64
  | some tb => TableAt e tb s.regs.rax.toBitVec s.regs.rdx.toBitVec s.regs.rcx.toBitVec ∧
      ∃ o c, s.regs.rdx.toBitVec = e.eb + BitVec.ofNat 64 (8 * o) ∧ CRecOK e.ews e.et o c ∧ fe.findV st nm = some c

omit [XHost] in
theorem rsp_sub8_toNat (r : BitVec 64) (h : 8 ≤ r.toNat) : (r - 8#64).toNat = r.toNat - 8 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

end ConLecheX86.Prove.F7
