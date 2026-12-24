import ConLecheX86Text.Version26
import ConLecheX86.F2.Flush.Rehash.Meets2
import ConLecheX86.F2.Flush.Rehash.NatLit2
import ConLecheX86.F2.Flush.Rehash.Stage2

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

variable [XHost]

theorem capRehash2_meets_f2 {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro] :
    CapRehashMeets2 :=
  capRehash2_meets_f2_of (ro := ro)
    (fun hk x R ra t img g h v => r_natlit2 hk x R ra t img g h v)
    (fun hk x R ra t img g h v => r_llist2 hk x R ra t img g h v)
    (fun hk x R ra t img g h v => r_tstr2 hk x R ra t img g h v)

theorem capRehashClaim2_f2 {I : ConLecheX86.Prove.F9.Decl.Iface} {F : ConLecheX86.Prove.F9.Flush.FlushI I}
    {W : ConLecheX86.Cap16.BvarSweep.BvarView I} {ro : Program}
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro] (V : RehashView2 I F W) :
    CapRehashClaim2 F W V :=
  capRehashClaim2_of_meets V (capRehash2_meets_f2 (ro := ro))

end ConLecheX86.F2.Flush.Rehash
