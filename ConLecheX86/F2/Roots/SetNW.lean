import ConLecheX86.F2.Prove.Env.Push

open Kraken.X64

namespace ConLecheX86.F2.Prove.Env.InstallQuot

theorem rd_setNW (us : List (BitVec 32)) (n o : Nat) :
    ConLecheX86.F2.Prove.Env.setNW us n o = us.set (n + 4) (BitVec.ofNat 32 o) := rfl

end ConLecheX86.F2.Prove.Env.InstallQuot
