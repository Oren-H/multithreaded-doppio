import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.LitGroupTest
import ConLecheX86.F2.Prove.Env.FieldTest
import ConLecheX86.F2.Prove.Env.TowerTest
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Store)

namespace ConLecheX86.F2.Prove.Env.Tests

/-- A part of a file's program sits at the file's place plus its offset. -/
theorem placed_mid [XHost] {p a b c : Program} {k : Nat} (h : p = a ++ (b ++ c)) (hk : XInfixAt p k) :
    XInfixAt b (k + a.length) := by
  subst h
  exact XInfixAt.append_left (XInfixAt.append_right hk)

variable [XHost] {k ks kp ko ke ki kz : Nat}

end ConLecheX86.F2.Prove.Env.Tests
