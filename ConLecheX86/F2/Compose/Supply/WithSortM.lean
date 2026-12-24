import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Prove.F11.Blk.WithSort
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.F11.Blk.WithSortText
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text
import ConLecheX86.F2.Prove.F10.Mk0Text

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.WithSortM

theorem ib_with_sort_closed_ofM [XHost] {code ro : Program}
    (lvlEquivK_of_equivK : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {nd d : Nat} {e : Int64}, 48 ≤ nd →
      (ConLecheX86.F2.Prove.Lvl.Equiv.equivK T.V ConLecheX86.Prove.F7.fuelTop).Meets d e →
      (ConLecheX86.F2.Prove.F11.lvlEquivK T nd).Meets d e)
    (f_alloc :
      ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (f_st_mk_lzero :
      ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lzero k →
      ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    [HostOf code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {k ka kz : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_with_sort k)
    (p_ib_alloc : XInfixAt ConLecheX86.Text.F2.fn.ib_alloc ka)
    (p_st_mk_lzero : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lzero kz)
    (nd na nz nq : Nat) (hna : 32 + na ≤ nd) (hnz : 32 + nz ≤ nd) (hnq : 32 + nq ≤ nd) (h48 : 48 ≤ nq)
    (heq : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK T.V ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "lvl_equiv")) :
    (ConLecheX86.F2.Prove.F11.Drv.withSortIC T nd).Meets 0 (Kraken.Labels.label! "ib_with_sort") :=
  ConLecheX86.F2.Prove.F11.Blk.WithSort.ib_with_sort_meets T hk nd na nz nq hna hnz hnq
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC T na (f_alloc p_ib_alloc))
    (ConLecheX86.F2.Compose.Bridge.MakerKM.mkLZeroK_of_mkLZeroCM M L T hV nz (Nat.zero_le _)
      (f_st_mk_lzero p_st_mk_lzero))
    (lvlEquivK_of_equivK T h48 heq)

theorem ib_with_sort_tierOfM {code ro : Program} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
    {V : ConLecheX86.F2.Compose.Views}
    (lvlEquivK_of_equivK : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {nd d : Nat} {e : Int64}, 48 ≤ nd →
      (ConLecheX86.F2.Prove.Lvl.Equiv.equivK T.V ConLecheX86.Prove.F7.fuelTop).Meets d e →
      (ConLecheX86.F2.Prove.F11.lvlEquivK T nd).Meets d e)
    (lvl_equiv_whole_of_placements_allM : ∀ [XHost] [HostOf code ro]
      {k_eqv k_simp k_leq k_succ k_max k_imax k_zero k_get k_put k_subst : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.lvl_equiv k_eqv →
      XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k_simp →
      XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k_leq →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k_succ →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax k_max →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k_imax →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lzero k_zero →
      XInfixAt ConLecheX86.Text.F2.fn.leqv_get k_get →
      XInfixAt ConLecheX86.Text.F2.fn.leqv_put k_put →
      XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst_m k_subst →
      ∀ (n : Nat), (ConLecheX86.F2.Prove.F7.lvlEquivC
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) n).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (inf_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (inf_gf : ConLecheX86.Text.Version26.fn.st_gen_fix <:+: code)
    (inf_lz : ConLecheX86.Text.Version26.fn.st_mk_lzero <:+: code)
    (inf_eqv : ConLecheX86.Text.Version26.fn.lvl_equiv <:+: code)
    (inf_simp : ConLecheX86.Text.F2.fn.lvl_simplify <:+: code)
    (inf_leq : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: code)
    (inf_subst : ConLecheX86.Text.Version26.fn.lvl_subst_m <:+: code)
    (inf_succ : ConLecheX86.Text.Version26.fn.st_mk_lsucc <:+: code)
    (inf_max : ConLecheX86.Text.Version26.fn.st_mk_lmax <:+: code)
    (inf_imax : ConLecheX86.Text.Version26.fn.st_mk_limax <:+: code)
    (inf_get : ConLecheX86.Text.F2.fn.leqv_get <:+: code)
    (inf_put : ConLecheX86.Text.F2.fn.leqv_put <:+: code) :
    ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_with_sort k →
      ∀ nd : Nat, 80 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Drv.withSortIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_with_sort") := by
  intro _ _ k hk nd hnd
  obtain ⟨_, h_al⟩ := HostOf.placed (ro := ro) inf_alloc
  obtain ⟨_, h_lz⟩ := HostOf.placed (ro := ro) inf_lz
  obtain ⟨_, h_eqv⟩ := HostOf.placed (ro := ro) inf_eqv
  obtain ⟨_, h_simp⟩ := HostOf.placed (ro := ro) inf_simp
  obtain ⟨_, h_leq⟩ := HostOf.placed (ro := ro) inf_leq
  obtain ⟨_, h_subst⟩ := HostOf.placed (ro := ro) inf_subst
  obtain ⟨_, h_succ⟩ := HostOf.placed (ro := ro) inf_succ
  obtain ⟨_, h_max⟩ := HostOf.placed (ro := ro) inf_max
  obtain ⟨_, h_imax⟩ := HostOf.placed (ro := ro) inf_imax
  obtain ⟨_, h_get⟩ := HostOf.placed (ro := ro) inf_get
  obtain ⟨_, h_put⟩ := HostOf.placed (ro := ro) inf_put
  have hLE : (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv") :=
    lvl_equiv_whole_of_placements_allM h_eqv h_simp h_leq h_succ h_max h_imax h_lz h_get h_put h_subst
      ConLecheX86.Prove.F7.fuelTop
  exact ib_with_sort_closed_ofM (code := code) (ro := ro) lvlEquivK_of_equivK
    (fun hka => ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 hka)
    (fun hkz => by
      obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ro) inf_gf
      exact ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets hkz
        (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 h_gf))
    M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL)
    hk h_al h_lz nd 48 48 48
    (by omega) (by omega) (by omega) (Nat.le_refl 48)
    (ConLecheX86.F2.Compose.Bridge.equivK_of_lvlEquivC hLE)

end ConLecheX86.F2.Compose.Supply.WithSortM
