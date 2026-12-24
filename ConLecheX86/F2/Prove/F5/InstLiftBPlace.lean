import ConLecheX86.F2.Prove.F5.InstLiftBCode
import X86WP.Core

open Kraken.X64

namespace ConLecheX86.F2.Prove.F5.InstLiftBCode

def code_top : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

def code_go : Program := b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b23 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b24 ++ b25

def code_go_e : Program := e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10 ++ e11 ++ e12 ++ e13 ++ e14

theorem code_eq : code = code_top ++ (code_go ++ code_go_e) := by
  simp only [code, code_top, code_go, code_go_e, List.append_assoc]

variable [X86WP.XHost]

theorem top_infix {k : Nat} (h : X86WP.XInfixAt code k) : X86WP.XInfixAt code_top k := by
  rw [code_eq] at h
  exact X86WP.XInfixAt.append_left h

theorem go_infix {k : Nat} (h : X86WP.XInfixAt code k) : X86WP.XInfixAt code_go (k + code_top.length) := by
  rw [code_eq] at h
  exact X86WP.XInfixAt.append_left (X86WP.XInfixAt.append_right h)

theorem go_e_infix {k : Nat} (h : X86WP.XInfixAt code k) : X86WP.XInfixAt code_go_e (k + code_top.length + code_go.length) := by
  rw [code_eq] at h
  exact X86WP.XInfixAt.append_right (X86WP.XInfixAt.append_right h)

end ConLecheX86.F2.Prove.F5.InstLiftBCode
