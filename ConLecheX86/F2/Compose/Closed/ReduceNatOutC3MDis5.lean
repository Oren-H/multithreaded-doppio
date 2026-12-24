import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Closed.ReduceNatOutC3MDis4
import ConLecheX86.F2.Prove.Nat.NatTopFull
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.New

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.ReduceNatC3MDis5

theorem nat_succ_c3 :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.nat_succ k → ∀ dg : Nat, dg + 32 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.succC.Meets (dg + 32) (Kraken.Labels.label! "nat_succ") := by
  intro _ _ k hk dg hdg
  obtain ⟨_, hka⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_pilot_nat_add
  obtain ⟨_, hkv⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_view
  obtain ⟨_, hkm⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_make
  obtain ⟨_, hkn⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_natlit
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, hkb⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bignat
  obtain ⟨_, hkgv⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_var
  exact (ConLecheX86.F2.Prove.Nat.Top.nat_succ_meets_full hk hka hkv hkm hkn hkf hkb hkgv).mono_room
    (by omega) hdg

theorem nat_binop_c3 :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.nat_binop k → ∀ dg : Nat, dg + 136 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.binopC.Meets (dg + 136) (Kraken.Labels.label! "nat_binop") := by
  intro _ _ k hk dg hdg
  obtain ⟨_, hkbg⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_big
  obtain ⟨_, hkv⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_view
  obtain ⟨_, hka⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_pilot_nat_add
  obtain ⟨_, hks⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_sub
  obtain ⟨_, hksq⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_sqr
  obtain ⟨_, hkm⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_mul
  obtain ⟨_, hkd⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_divmod
  obtain ⟨_, hkan⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_and
  obtain ⟨_, hkor⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_or
  obtain ⟨_, hkx⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_xor
  obtain ⟨_, hkc⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_cmp
  obtain ⟨_, hksl⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_shl
  obtain ⟨_, hksr⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_shr
  obtain ⟨_, hkg⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_gcd_limbs
  obtain ⟨_, hkp⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_pow_limbs
  obtain ⟨_, hkmk⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_nat_make
  obtain ⟨_, hkn⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_natlit
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, hkb⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bignat
  obtain ⟨_, hkgv⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_var
  exact (ConLecheX86.F2.Prove.Nat.Top.nat_binop_meets_full hk hkbg hkv hka hks hksq hkm hkd hkan hkor hkx hkc
    hksl hksr hkg hkp hkmk hkn hkf hkb hkgv).mono_room (by omega) hdg

theorem reduceNatOut_c3M_dis5 [XHost] (M : LMap) {L0 : Nat} (hM : M.Is L0) (V : Views)
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] :
    ConLecheX86.F2.Compose.PartReduceNatOutM.ReduceNatOutM M V :=
  ConLecheX86.F2.Compose.ReduceNatC3MDis4.reduceNatOut_c3M_dis4 M hM V @nat_succ_c3 @nat_binop_c3

end ConLecheX86.F2.Compose.ReduceNatC3MDis5
