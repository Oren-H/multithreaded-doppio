import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Closed.ReduceNatOutC3MDis
import ConLecheX86.F2.Compose.Bridge.NatKWholeM

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full full_is)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.ReduceNatC3MDis2

theorem reduceNatOut_c3M_dis2 [XHost] (M : LMap) {L0 : Nat} (hM : M.Is L0) (V : Views)
    (nat_succ : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.nat_succ k → ∀ dg : Nat, dg + 32 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.succC.Meets (dg + 32) (Kraken.Labels.label! "nat_succ"))
    (nat_binop : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.nat_binop k → ∀ dg : Nat, dg + 136 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.binopC.Meets (dg + 136) (Kraken.Labels.label! "nat_binop"))
    (hRun : ∀ {s : RState} {fe : EnvV} {hs : List (BitVec 32)}, s.store.WF →
      ConLecheX86.Prove.View.HOKW fe s.store hs →
      (Red.natLitHF2 fe).run s = .ok (natLitH s.store fe fe.wk, s))
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata] :
    ConLecheX86.F2.Compose.PartReduceNatOutM.ReduceNatOutM M V :=
  ConLecheX86.F2.Compose.ReduceNatC3MDis.reduceNatOut_c3M_dis M hM V nat_succ nat_binop
    (fun M {_} hM {_} L => ConLecheX86.F2.Compose.Bridge.NatKM.natKLinkWhole M hM L) hRun

end ConLecheX86.F2.Compose.ReduceNatC3MDis2
