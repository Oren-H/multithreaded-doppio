import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Prove.Walk.GoC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge

/-- **The hot makers keep `dwT V`**: an application, lambda or pi node is no name. -/
theorem dwT_keep {V : Tables2} (hk : TablesKeep2 V) : TablesKeep2 (dwT V) where
  app := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
    ⟨hk.app hmk hok hok' hgr hv.1,
      ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_intern (v := .e (.app f a)) hv.2 hok hmk hgr
        (Or.inl fun _ h => by cases h)⟩
  lam := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
    ⟨hk.lam hmk hok hok' hgr hv.1,
      ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_intern (v := .e (.lam f a)) hv.2 hok hmk hgr
        (Or.inl fun _ h => by cases h)⟩
  pi := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
    ⟨hk.pi hmk hok hok' hgr hv.1,
      ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_intern (v := .e (.forallE f a)) hv.2 hok hmk hgr
        (Or.inl fun _ h => by cases h)⟩

variable [XHost]

/-- **A maker in the `mkVC2` form at `dwT V`**, from its form at `V`, when its model is one `intern2` of a node
that is no name. -/
theorem mkVC_dw {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop}
    (hmodel : ∀ st t h st', model st t = some (h, st') → ∃ v, st.intern2 v = some (h, st') ∧ ∀ p, v ≠ .n p)
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 (dwT V) need model fw E eacc).Meets d e := by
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
    have hd' := ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_intern hd hso hint hgr (Or.inl hv)
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' ?_))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hmod, hso', ⟨hvo', hd'⟩, hva', hgr, hfr⟩)
    rw [sepConj_emp]
    exact entails_refl _

omit [XHost] in
/-- An `internE2` maker: its node is an expression, no name. -/
theorem dw_internE {st st' : Store} {v : NodeE} {h : Handle} (hm : st.internE2 v = some (h, st')) :
    ∃ v', st.intern2 v' = some (h, st') ∧ ∀ p, v' ≠ .n p :=
  ⟨.e v, hm, fun _ h => by cases h⟩

/-- **The walks' callees at `dwT V`**, from the callees' forms at `V`: `decl` is `dwT`'s own part. -/
theorem Walk.Callees.dw {V : Tables2} {dm : Nat}
    (app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (keep : TablesKeep2 V)
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets dm (Kraken.Labels.label! "st_mk_bvar"))
    (letE : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hdm : dm < 2 ^ 32) :
    ConLecheX86.F2.Prove.Walk.Callees (dwT V) dm where
  app := app
  lam := lam
  pi := pi
  keep := dwT_keep keep
  bvar := mkVC_dw (fun _ _ _ _ hm => dw_internE hm) bvar
  letE := mkVC_dw (fun _ _ _ _ hm => dw_internE hm) letE
  proj := mkVC_dw (fun _ _ _ _ hm => dw_internE hm) proj
  wrap := wrap
  decl := fun _ _ _ h => h.2
  dm_lt := Nat.lt_of_lt_of_le hdm (Nat.pow_le_pow_right (by decide) (by decide))

end ConLecheX86.F2.Compose.Bridge
