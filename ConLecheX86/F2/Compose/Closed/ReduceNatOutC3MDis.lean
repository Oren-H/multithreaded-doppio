import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Closed.ReduceNatOutC3M
import ConLecheX86.F2.Compose.Bridge.NatK
import ConLecheX86.F2.Compose.Bridge.LitKnotM
import ConLecheX86.F2.Prove.F7.SlcLink

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full full_is)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.ReduceNatC3MDis

theorem reduceNatOut_c3M_dis [XHost] (M : LMap) {L0 : Nat} (hM : M.Is L0) (V : Views)
    (nat_succ : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.nat_succ k → ∀ dg : Nat, dg + 32 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.succC.Meets (dg + 32) (Kraken.Labels.label! "nat_succ"))
    (nat_binop : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.nat_binop k → ∀ dg : Nat, dg + 136 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.binopC.Meets (dg + 136) (Kraken.Labels.label! "nat_binop"))
    (natKLinkWhole : ∀ (M : LMap) {L0 : Nat}, M.Is L0 → ∀ {L2 : Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      ConLecheX86.F2.Compose.Bridge.NatK.NatKLink (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
    (hRun : ∀ {s : RState} {fe : EnvV} {hs : List (BitVec 32)}, s.store.WF →
      ConLecheX86.Prove.View.HOKW fe s.store hs →
      (Red.natLitHF2 fe).run s = .ok (natLitH s.store fe fe.wk, s))
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] :
    ConLecheX86.F2.Compose.PartReduceNatOutM.ReduceNatOutM M V :=
  ConLecheX86.F2.Compose.ReduceNatC3M.reduceNatOut_c3M M hM V nat_succ nat_binop
    (fun M {_} hM {_} L {_ _} hd {_} h =>
      ConLecheX86.F2.Compose.Bridge.NatK.succK_of_succC (natKLinkWhole M hM L) hd h)
    (fun M {_} hM {_} L {_ _} hd {_} h =>
      ConLecheX86.F2.Compose.Bridge.NatK.binopK_of_binopC (natKLinkWhole M hM L) hd h)
    hRun

end ConLecheX86.F2.Compose.ReduceNatC3MDis
