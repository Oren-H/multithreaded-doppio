import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.Supply.PartFields
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.PinsC16.DumpLemmas
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.MkLListMeets2
import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkLIMax2Text
import ConLecheX86.F2.Prove.Store.MkLMax2Text
import ConLecheX86.F2.Prove.Store.MkLSucc2Text
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Supply.PartIlp

/-- **A maker in the `mkVC2` form at `dwT V`**, from its form at `V`, when its model is one `internC2` of a node
that is no name. The
proof is `Bridge.mkVC_dw`'s, with the declaration-word step `PinsC16.Dump.declWordOK_of_intern` (at `internC2`). -/
theorem mkVC_dwC [XHost] {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop}
    (hmodel : ∀ st t h st', model st t = some (h, st') → ∃ v, st.internC2 v = some (h, st') ∧ ∀ p, v ≠ .n p)
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 (ConLecheX86.F2.Compose.Bridge.dwT V) need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hvo, hd⟩, hneed⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi⟩, emp, ?_, ⟨hso, hvo, hneed⟩, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · show _ ⊢ _ ∗ emp
    rw [sepConj_emp]
    exact entails_refl _
  · intro s
    show _ ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, _
    simp only [mkVC2, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmod, hso', hvo', hva', hgr, hfr⟩ => ?_
    obtain ⟨v, hint, hv⟩ := hmodel _ _ _ _ hmod
    have hd' := ConLecheX86.F2.Prove.PinsC16.Dump.declWordOK_of_intern hd hso hint hgr hv
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' ?_))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hmod, hso', ⟨hvo', hd'⟩, hva', hgr, hfr⟩)
    rw [sepConj_emp]
    exact entails_refl _

/-- An `internLsC2` maker: its node is a level list, no name. -/
theorem dw_internLsC2 {st st' : Store} {us : List Handle} {h : Handle}
    (hm : st.internLsC2 us = some (h, st')) :
    ∃ v', st.internC2 v' = some (h, st') ∧ ∀ p, v' ≠ .n p :=
  ⟨Node.ls us, hm, fun _ h => by cases h⟩

theorem calleesDwT_of_texts
    (lvlSubstC_dw_wTg : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst k →
      ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
      ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
      ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax") →
      ∀ (i0 : ConLecheX86.Prove.Store.StoreTImg),
      (ConLecheX86.F2.Prove.F5c.lvlSubstC
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
        (Kraken.Labels.label! "lvl_subst"))
    (mkLListVC_of_native : ∀ [XHost] {V : ConLecheX86.Prove.Store.Tables2}
      (_G : ConLecheX86.F2.Compose.Bridge.B11.GenPart V) {e : Int64},
      ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 e → ∀ {d : Nat} (hs : List (BitVec 32)),
      (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets d e) :
    ∀ [XHost] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    {kap kla kpi kso kco kfv kle kpr kll kwr kgf ksu kls klm kli : Nat},
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_app kap →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lam kla →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_pi kpi →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_sort kso →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_const kco →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_fvar kfv →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_let kle →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_proj kpr →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_llist kll →
    XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr →
    XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kgf →
    XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst ksu →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc kls →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax klm →
    XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax kli →
    ∀ i0, ConLecheX86.F2.Prove.F5c.Callees
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) 0 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p_ap p_la p_pi p_so p_co p_fv p_le p_pr p_ll p_wr p_gf p_su p_ls p_lm
    p_li i0
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 p_gf
  exact
    { app := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_ap
      swk := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 p_ap
      new := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 p_ap
      lam := ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets p_la
      pi := ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets p_pi
      keep := ConLecheX86.F2.Compose.Bridge.dwT_keep (ConLecheX86.F2.Compose.Bridge.wTg_keep i0)
      sort := ConLecheX86.F2.Compose.Bridge.mkVC_dw
        (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
        (ConLecheX86.F2.Compose.Bridge.B11.mkSortVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0)
          (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_f2 p_so hgf0))
      const := ConLecheX86.F2.Compose.Bridge.mkVC_dw
        (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
        (ConLecheX86.F2.Compose.Bridge.B11.mkConstVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0)
          (ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 p_co hgf0))
      fvar := ConLecheX86.F2.Compose.Bridge.mkVC_dw
        (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE (ConLecheX86.Link.mkFVar2_ok hm).2)
        (ConLecheX86.F2.Compose.Bridge.B11.mkFVarVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0)
          (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 p_fv hgf0))
      letE := ConLecheX86.F2.Compose.Bridge.mkVC_dw
        (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
        (ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0)
          (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 p_le))
      proj := ConLecheX86.F2.Compose.Bridge.mkVC_dw
        (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
        (ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0)
          (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 p_pr))
      llist := fun hs => mkVC_dwC (fun _ _ _ _ hm => dw_internLsC2 hm)
        (mkLListVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0)
          (ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_f2 p_ll) hs)
      subst := lvlSubstC_dw_wTg p_su
        (ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets p_ls hgf0)
        (ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets p_lm hgf0)
        (ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets p_li hgf0) i0
      wrap := ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn p_wr
      decl := fun _ _ _ h => h.2
      dm_le := by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega }

end ConLecheX86.F2.Compose.Supply.PartIlp
