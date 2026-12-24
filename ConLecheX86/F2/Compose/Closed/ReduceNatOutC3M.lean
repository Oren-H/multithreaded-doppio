import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.F7Edges.PartReduceNatOutM
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.MkNatLitKM
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.Store.GenMkLit2Text
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text
import ConLecheX86.F2.Prove.Env.EnvFindXText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full full_is)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.ReduceNatC3M

theorem reduceNatOut_c3M [XHost] (M : LMap) {L0 : Nat} (hM : M.Is L0) (V : Views)
    (nat_succ : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.nat_succ k → ∀ dg : Nat, dg + 32 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.succC.Meets (dg + 32) (Kraken.Labels.label! "nat_succ"))
    (nat_binop : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.nat_binop k → ∀ dg : Nat, dg + 136 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.binopC.Meets (dg + 136) (Kraken.Labels.label! "nat_binop"))
    (succK_whole : ∀ (M : LMap) {L0 : Nat}, M.Is L0 → ∀ {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      {d nd : Nat}, d ≤ nd → ∀ {e : Int64}, ConLecheX86.F2.Prove.Nat.Node.succC.Meets d e →
        (ConLecheX86.F2.Prove.F7.ReduceNat.succK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 e)
    (binopK_whole : ∀ (M : LMap) {L0 : Nat}, M.Is L0 → ∀ {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      {d nd : Nat}, d ≤ nd → ∀ {e : Int64}, ConLecheX86.F2.Prove.Nat.Node.binopC.Meets d e →
        (ConLecheX86.F2.Prove.F7.ReduceNat.binopK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 e)
    (hRun : ∀ {s : RState} {fe : EnvV} {hs : List (BitVec 32)}, s.store.WF →
      ConLecheX86.Prove.View.HOKW fe s.store hs →
      (Red.natLitHF2 fe).run s = .ok (natLitH s.store fe fe.wk, s))
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata] :
    ConLecheX86.F2.Compose.PartReduceNatOutM.ReduceNatOutM M V := by
  obtain ⟨_, hs⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_succ
  obtain ⟨_, hb⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_binop
  obtain ⟨_, hm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_natlit
  obtain ⟨_, hl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lit_ok
  obtain ⟨_, hf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find
  refine ConLecheX86.F2.Compose.PartReduceNatOutM.reduceNatOut_of_closedM M hM
    (code := ConLecheX86.Text.Version30.code) (ro := ConLecheX86.Text.Version30.rodata) (V := V) nat_succ nat_binop ?_
    succK_whole binopK_whole hRun (ConLecheX86.F2.Prove.Env.EnvFindX.env_find_meetsX hf) hs hb hm hl
  intro _ _ k hk
  obtain ⟨_, hg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  exact ConLecheX86.F2.Prove.Store.GenMkLit.st_mk_natlit_meets_f2 hk
    (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hg)

end ConLecheX86.F2.Compose.ReduceNatC3M
