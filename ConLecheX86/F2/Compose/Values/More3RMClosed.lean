import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Values.IndOutM
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Tbl.RecFire
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.F11Edges.Part84
import ConLecheX86.F2.Compose.F11Edges.PartSpine
import ConLecheX86.F2.Compose.Bridge.B24
import ConLecheX86.F2.Compose.Closed.F1184
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Compose.Closed.st_mk_lzero
import ConLecheX86.F2.Compose.Closed.st_mk_sort
import ConLecheX86.F2.Compose.Bridge.WkGenM
import ConLecheX86.F2.Compose.Bridge.SFitWholeM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.DropVars
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.G0.StripText
import ConLecheX86.F2.Compose.Bridge.SFitWholeMText
import ConLecheX86.F2.Compose.Supply.WalkCallees
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Prove.F11.G0.DropVarsText
import ConLecheX86.F2.Compose.ValueViewsMText

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Values.IndOutM (WM KnM)

namespace ConLecheX86.F2.Compose.Values.More3RMClosed

/-- **`ib_rec_fire` meets `recFireC T nd`** at every tier whose view is the knot's view over the map, `64 ≤ nd`,
with no named hypothesis. -/
theorem ib_rec_fire_of_wholeM [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nd : Nat) (hnd : 64 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.Tbl.recFireC T nd).Meets 0 (Kraken.Labels.label! "ib_rec_fire") := by
  obtain ⟨_, hkrf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_ib_rec_fire
  obtain ⟨_, hksp⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis
  obtain ⟨_, hksl⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_spine
  obtain ⟨_, hkal⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨_, hkdv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_ib_drop_vars
  obtain ⟨_, hklz⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, hkso⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, hkir⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, hkap⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hkla⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hkpi⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hkbv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hkle⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hkpr⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hkwr⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  have hi1 : (ConLecheX86.F2.Prove.F11.Dread.inst1C T 32).Meets 0 (Kraken.Labels.label! "inst1_m") :=
    ConLecheX86.F2.Compose.Bridge.L38.inst1C_plainM_of_callees (dm := 16) hM L T hTV
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L) (Nat.le_refl 32)
      (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
      (fun st0 i0 => ConLecheX86.F2.Compose.Supply.StepWalk.calleesM_wk hkap hkla hkpi hkbv hkle
        hkpr hkwr i0 st0)
      hkir
  exact ConLecheX86.F2.Prove.F11.Tbl.RecFire.ib_rec_fire_meets (T := T) hkrf nd
    (ConLecheX86.F2.Compose.F11Edges.Part84.edge_ib_rec_fire__ib_strip_pis_body
      ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_body_meets T nd hksp)
    (ConLecheX86.F2.Compose.F11Edges.PartSpine.spine_len_meetsK hksl)
    (ConLecheX86.F2.Compose.F11Edges.Part84.edge_ib_rec_fire__ib_alloc
      ConLecheX86.F2.Compose.Closed.ib_alloc_closed T nd hkal)
    (ConLecheX86.F2.Compose.Bridge.B24.spine_fill_meetsG hksl)
    (ConLecheX86.F2.Compose.Closed.F1184.edge_ib_rec_fire__ib_drop_vars
      ConLecheX86.F2.Prove.F11.G0.DropVars.ib_drop_vars_meets
      T (hTV ▸ ConLecheX86.F2.Compose.Bridge.WkGenM.tgenWholeM M L) hnd hkdv
      (ConLecheX86.F2.Compose.Closed.st_mk_lzero_closed (ro := ConLecheX86.Text.Version26.rodata)
        ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix hklz)
      (ConLecheX86.F2.Compose.Closed.st_mk_sort_closed (ro := ConLecheX86.Text.Version26.rodata)
        ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix hkso)
      hi1)

theorem ib_rec_fire_closedM [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lw : Nat} (hM : M.Is Lw) (n : Nat) :
    (ConLecheX86.F2.Prove.F11.Tbl.recFireC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO) 3904).Meets 0
          (Kraken.Labels.label! "ib_rec_fire") :=
  ib_rec_fire_of_wholeM M hM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL _ rfl 3904 (by omega)

end ConLecheX86.F2.Compose.Values.More3RMClosed
