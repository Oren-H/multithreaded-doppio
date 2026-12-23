import ConLecheX86.F2.Prove.Env.InstallCvDefs
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.Env.InstallQuotLem
import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Prove.Env.Lit

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Env.InstallQuot

theorem re_nw0 {us : List (BitVec 32)} {n : Nat} (h : us.getD (n + 4) 0 = 0) :
    ConLecheX86.F2.Prove.Env.nw us n = 0 := by
  have hl := u64At_low us (n + 4)
  unfold ConLecheX86.F2.Prove.Env.nw
  show (u64At us (n + 4)).toNat / 2 ^ 0 % 2 ^ 32 = 0
  rw [Nat.pow_zero, Nat.div_one, hl, h]
  rfl

theorem re_nameSet [X86WP.XHost] :
    ConLecheX86.F2.Prove.Env.InstallCv.nameSet = ConLecheX86.F2.Prove.Env.setNW := rfl

end ConLecheX86.F2.Prove.Env.InstallQuot
