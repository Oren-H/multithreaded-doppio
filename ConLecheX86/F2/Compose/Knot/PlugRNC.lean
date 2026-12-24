import ConLecheX86.F2.Compose.Knot.PlugLit
import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Knot.PlugRN
import ConLecheX86.F2.Compose.Closed.ReduceNatOutC3M
import ConLecheX86.F2.Compose.Bridge.NatKWholeM
import ConLecheX86.F2.Compose.F7Edges.F7Edges07Lit
import ConLecheX86.F2.Prove.F7.SlcLink
import ConLecheX86.F2.Prove.Nat.NatTopFull
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.New

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Knot.PlugRNC

/-- `nat_succ`'s native at every room `dg + 32` (the binder of `reduceNatOut_c3M`), every callee placed. -/
theorem natSucc [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_succ k) (dg : Nat) (hdg : dg + 32 < 2 ^ 64) :
    ConLecheX86.F2.Prove.Nat.Node.succC.Meets (dg + 32) (Kraken.Labels.label! "nat_succ") := by
  obtain ⟨_, ha⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pilot_nat_add
  obtain ⟨_, hv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_view
  obtain ⟨_, hm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_make
  obtain ⟨_, hn⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_natlit
  obtain ⟨_, hf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, hb⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bignat
  obtain ⟨_, hgv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_var
  exact (ConLecheX86.F2.Prove.Nat.Top.nat_succ_meets_full hk ha hv hm hn hf hb hgv).mono_room (by omega) hdg

/-- `nat_binop`'s native at every room `dg + 136` (the binder of `reduceNatOut_c3M`), every callee placed. -/
theorem natBinop [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_binop k) (dg : Nat) (hdg : dg + 136 < 2 ^ 64) :
    ConLecheX86.F2.Prove.Nat.Node.binopC.Meets (dg + 136) (Kraken.Labels.label! "nat_binop") := by
  obtain ⟨_, hbg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_big
  obtain ⟨_, hv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_view
  obtain ⟨_, ha⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pilot_nat_add
  obtain ⟨_, hs⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_sub
  obtain ⟨_, hsq⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_sqr
  obtain ⟨_, hmu⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_mul
  obtain ⟨_, hd⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_divmod
  obtain ⟨_, han⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_and
  obtain ⟨_, hor⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_or
  obtain ⟨_, hx⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_xor
  obtain ⟨_, hc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_cmp
  obtain ⟨_, hsl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_shl
  obtain ⟨_, hsr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_shr
  obtain ⟨_, hg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_gcd_limbs
  obtain ⟨_, hp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_pow_limbs
  obtain ⟨_, hmk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_make
  obtain ⟨_, hn⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_natlit
  obtain ⟨_, hf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, hb⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bignat
  obtain ⟨_, hgv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_var
  exact (ConLecheX86.F2.Prove.Nat.Top.nat_binop_meets_full hk hbg hv ha hs hsq hmu hd han hor hx hc hsl hsr hg hp hmk
    hn hf hb hgv).mono_room (by omega) hdg

/-- **`RnCalleesAt` at every map** (the binder `hcal` of `PlugRN.reduceNatAt`), no hypothesis. -/
theorem rnCalleesAt [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ∃ nd, nd ≤ 65536 ∧ ConLecheX86.F2.Compose.Knot.PlugRN.RnCalleesAt M V nd := by
  intro M _ hM V
  have h := ConLecheX86.F2.Compose.ReduceNatC3M.reduceNatOut_c3M M hM V
    (fun hk dg hdg => natSucc hk dg hdg) (fun hk dg hdg => natBinop hk dg hdg)
    ConLecheX86.F2.Compose.Bridge.NatKM.succK_whole ConLecheX86.F2.Compose.Bridge.NatKM.binopK_whole
    (fun hwf hh => ConLecheX86.F2.Compose.F7Edges07.redNatLitHF2_run_eq_natLitH
      (fun hwf' hd => ConLecheX86.F2.Prove.F7.Slc.nameH_hit' hwf' hd) hwf hh)
  obtain ⟨_, nd, hnd, h1, h2, h3, h4⟩ := h
  exact ⟨nd, hnd, h1, h2, h3, h4, ConLecheX86.F2.Compose.Knot.PlugLit.reduceByteAt M hM V⟩

theorem reduceNatAt_closed [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views,
  ∃ nr : Nat, nr + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.Whnf.rnC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) nr f).Meets 0 (Kraken.Labels.label! "reduce_nat") :=
  ConLecheX86.F2.Compose.Knot.PlugRN.reduceNatAt rnCalleesAt

end ConLecheX86.F2.Compose.Knot.PlugRNC
