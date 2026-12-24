import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Closed.ReduceNatOutC3MDis3
import ConLecheX86.F2.Compose.F7Edges.F7Edges07Lit

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLeche
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full full_is)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.ReduceNatC3MDis4

theorem reduceNatOut_c3M_dis4 [XHost] (M : LMap) {L0 : Nat} (hM : M.Is L0) (V : Views)
    (nat_succ : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.nat_succ k → ∀ dg : Nat, dg + 32 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.succC.Meets (dg + 32) (Kraken.Labels.label! "nat_succ"))
    (nat_binop : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.nat_binop k → ∀ dg : Nat, dg + 136 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.binopC.Meets (dg + 136) (Kraken.Labels.label! "nat_binop"))
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata] :
    ConLecheX86.F2.Compose.PartReduceNatOutM.ReduceNatOutM M V :=
  ConLecheX86.F2.Compose.ReduceNatC3MDis3.reduceNatOut_c3M_dis3 M hM V nat_succ nat_binop
    (fun hwf hH => ConLecheX86.F2.Compose.F7Edges07.redNatLitHF2_run_eq_natLitH
      (fun hwf' hd => ConLecheX86.F2.Prove.F7.Slc.nameH_hit' hwf' hd) hwf hH)

end ConLecheX86.F2.Compose.ReduceNatC3MDis4
