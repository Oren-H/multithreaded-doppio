import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.ILPCode
import ConLecheX86.F2.Prove.F5c.ILPGoMeets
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
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.F5b

/-- An `internLsC2` maker: its node is a level list, no name. -/
theorem dw_internLs {st st' : Store} {us : List Handle} {h : Handle}
    (hm : st.internLsC2 us = some (h, st')) :
    ∃ v', st.internC2 v' = some (h, st') ∧ ∀ p, v' ≠ .n p :=
  ⟨Node.ls us, hm, fun _ h => by cases h⟩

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

variable [XHost]

/-- **The walks' callee bundle at `dwT T`**: the same edges at the view that
carries the names' declaration words, so `decl` is discharged; the five native makers move by `Bridge.mkVC_dw`
(`intern2` models), the level list by `mkVC_dwC` (its `internC2` model). -/
theorem f5c_callees_dw [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {T : Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart T)
    (keep : TablesKeep2 T) {dm : Nat}
    {k_app k_lam k_pi k_sort k_const k_fvar k_let k_proj k_llist k_wrap k_gf : Nat}
    (h_app : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_app k_app)
    (h_lam : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_pi k_pi)
    (h_sort : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_sort k_sort)
    (h_const : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_const k_const)
    (h_fvar : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_fvar k_fvar)
    (h_let : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_let k_let)
    (h_proj : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_proj k_proj)
    (h_llist : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_llist k_llist)
    (h_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (h_gf : XInfixAt ConLecheX86.Text.Version30.fn.st_gen_fix k_gf)
    (mkLListVC_of_native : ∀ [XHost] {V : ConLecheX86.Prove.Store.Tables2}
      (_G : ConLecheX86.F2.Compose.Bridge.B11.GenPart V) {e : Int64},
      ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 e → ∀ {d : Nat} (hs : List (BitVec 32)),
      (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets d e)
    (subst : (ConLecheX86.F2.Prove.F5c.lvlSubstC (ConLecheX86.F2.Compose.Bridge.dwT T)).Meets 0
      (Kraken.Labels.label! "lvl_subst"))
    (hdm : dm + 128 ≤ ConLecheX86.Prove.F7.cStackSlack) :
    ConLecheX86.F2.Prove.F5c.Callees (ConLecheX86.F2.Compose.Bridge.dwT T) dm :=
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 h_gf
  { app := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h_app
    swk := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 h_app
    new := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 h_app
    lam := ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets h_lam
    pi := ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h_pi
    keep := ConLecheX86.F2.Compose.Bridge.dwT_keep keep
    sort := ConLecheX86.F2.Compose.Bridge.mkVC_dw
      (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
      (ConLecheX86.F2.Compose.Bridge.B11.mkSortVC_of_native G
        (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_f2 h_sort hgf0))
    const := ConLecheX86.F2.Compose.Bridge.mkVC_dw
      (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
      (ConLecheX86.F2.Compose.Bridge.B11.mkConstVC_of_native G
        (ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 h_const hgf0))
    fvar := ConLecheX86.F2.Compose.Bridge.mkVC_dw
      (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE (ConLecheX86.Link.mkFVar2_ok hm).2)
      (ConLecheX86.F2.Compose.Bridge.B11.mkFVarVC_of_native G
        (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 h_fvar hgf0))
    letE := ConLecheX86.F2.Compose.Bridge.mkVC_dw
      (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
      (ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native G
        (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 h_let))
    proj := ConLecheX86.F2.Compose.Bridge.mkVC_dw
      (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
      (ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native G
        (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 h_proj))
    llist := fun hs => mkVC_dwC (fun _ _ _ _ hm => dw_internLs hm)
      (mkLListVC_of_native G
        (ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_f2 h_llist) hs)
    subst := subst
    wrap := ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn h_wrap
    decl := fun _ _ _ h => h.2
    dm_le := hdm }

/-- **The walks' callee bundle at every entry image**, at the view that carries the declaration words. -/
theorem f5c_callees_wTg_dw [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {dm : Nat}
    {k_app k_lam k_pi k_sort k_const k_fvar k_let k_proj k_llist k_wrap k_gf : Nat}
    (h_app : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_app k_app)
    (h_lam : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_pi k_pi)
    (h_sort : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_sort k_sort)
    (h_const : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_const k_const)
    (h_fvar : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_fvar k_fvar)
    (h_let : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_let k_let)
    (h_proj : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_proj k_proj)
    (h_llist : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_llist k_llist)
    (h_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (h_gf : XInfixAt ConLecheX86.Text.Version30.fn.st_gen_fix k_gf)
    (mkLListVC_of_native : ∀ [XHost] {V : ConLecheX86.Prove.Store.Tables2}
      (_G : ConLecheX86.F2.Compose.Bridge.B11.GenPart V) {e : Int64},
      ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 e → ∀ {d : Nat} (hs : List (BitVec 32)),
      (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets d e)
    (subst : ∀ i0 : StoreTImg,
      (ConLecheX86.F2.Prove.F5c.lvlSubstC
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
        (Kraken.Labels.label! "lvl_subst"))
    (hdm : dm + 128 ≤ ConLecheX86.Prove.F7.cStackSlack) :
    ∀ i0 : StoreTImg, ConLecheX86.F2.Prove.F5c.Callees
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) dm :=
  fun i0 => f5c_callees_dw (ConLecheX86.F2.Compose.Bridge.genPartG i0)
    (ConLecheX86.F2.Compose.Bridge.wTg_keep i0)
    h_app h_lam h_pi h_sort h_const h_fvar h_let h_proj h_llist h_wrap h_gf mkLListVC_of_native
    (subst i0) hdm

end ConLecheX86.F2.Compose.F5b
