import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.RappK
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Pins.DumpLemmas
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.Bridge (freshT wTg dwT freshT_keep dwT_keep wTg_keep mkVC_fresh mkVC_dw dw_internE
  fresh_internE)

namespace ConLecheX86.F2.Compose.Bridge.RfvK

/-- The declaration words and the two literal flags, chained. -/
theorem lit3_trans {a b c : Store}
    (h1 : a.decl = b.decl ∧ a.natRes = b.natRes ∧ a.strRes = b.strRes)
    (h2 : b.decl = c.decl ∧ b.natRes = c.natRes ∧ b.strRes = c.strRes) :
    a.decl = c.decl ∧ a.natRes = c.natRes ∧ a.strRes = c.strRes :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

/-- **The hot makers keep `declT V st0`.** -/
theorem declT_keep {V : Tables2} (hk : TablesKeep2 V) (st0 : Store) : TablesKeep2 (declT V st0) where
  app := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
    ⟨hk.app hmk hok hok' hgr hv.1,
      lit3_trans (ConLecheX86.F2.Prove.Pins.Dump.intern_decl (v := .e (.app f a)) hmk) hv.2⟩
  lam := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
    ⟨hk.lam hmk hok hok' hgr hv.1,
      lit3_trans (ConLecheX86.F2.Prove.Pins.Dump.intern_decl (v := .e (.lam f a)) hmk) hv.2⟩
  pi := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
    ⟨hk.pi hmk hok hok' hgr hv.1,
      lit3_trans (ConLecheX86.F2.Prove.Pins.Dump.intern_decl (v := .e (.forallE f a)) hmk) hv.2⟩

theorem knotV_keep {V : Tables2} (hk : TablesKeep2 V) (st0 : Store) :
    TablesKeep2 (declT (freshT (dwT V) st0) st0) :=
  declT_keep (freshT_keep (dwT_keep hk) st0) st0

variable [XHost]

theorem rfvV_keep (vi0 : StoreTImg) (st0 : Store) : TablesKeep2 (rfvV vi0 st0) :=
  knotV_keep (wTg_keep vi0) st0

/-- **A maker in the `mkVC2` form at `declT V st0`**, from its form at `V`, when its model is one `intern2`. -/
theorem mkVC_decl {V : Tables2} (st0 : Store) {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop}
    (hmodel : ∀ st t h st', model st t = some (h, st') → ∃ v, st.intern2 v = some (h, st'))
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 (declT V st0) need model fw E eacc).Meets d e := by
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
    obtain ⟨v, hint⟩ := hmodel _ _ _ _ hmod
    have hd' : st'.decl = st0.decl ∧ st'.natRes = st0.natRes ∧ st'.strRes = st0.strRes :=
      lit3_trans (ConLecheX86.F2.Prove.Pins.Dump.intern_decl hint) hd
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' ?_))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hmod, hso', ⟨hvo', hd'⟩, hva', hgr, hfr⟩)
    rw [sepConj_emp]
    exact entails_refl _

theorem mkVC_knotE {V : Tables2} (st0 : Store) {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {E : MachineData → SepProp}
    {eacc : MachineData → Prop}
    (hmodel : ∀ st t h st', model st t = some (h, st') →
      ∃ v : NodeE, (∀ n us, v ≠ .const n us) ∧ (Node.e v).chunk2 = false ∧ st.internE2 v = some (h, st'))
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model [2] E eacc).Meets d e) :
    (mkVC2 (declT (freshT (dwT V) st0) st0) need model [2] E eacc).Meets d e :=
  mkVC_decl st0 (fun st t h st' hmd => let ⟨v, _, _, hi⟩ := hmodel st t h st' hmd; ⟨.e v, hi⟩)
    (mkVC_fresh st0 (fun st t h st' hmd => let ⟨_, hnc, hch, hi⟩ := hmodel st t h st' hmd;
        fresh_internE hnc (by show st.internC2 _ = _; rw [Store.internC2_fixed hch]; exact hi))
      (mkVC_dw (fun st t h st' hmd => let ⟨_, _, _, hi⟩ := hmodel st t h st' hmd; dw_internE hi) hm))

theorem mkConstVC_knot {V : Tables2} (st0 : Store) {d : Nat} {e : Int64}
    (hm : (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkConstVC (declT (freshT (dwT V) st0) st0)).Meets d e :=
  mkVC_decl st0 (by intro _ _ _ _ hmd; exact ⟨_, hmd⟩)
    (mkVC_fresh st0 (by
        intro st t _ _ hmd
        refine ⟨.e (.const t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat),
          by rw [Store.internC2_fixed rfl]; exact hmd, fun w hw => ?_⟩
        unfold ConLecheX86.F2.Prove.F7.cacheWords2 at hw
        split at hw
        · cases hw
        · exact hw)
      (mkVC_dw (by intro _ _ _ _ hmd; exact dw_internE hmd) hm))

theorem mkLZeroVC_knot {V : Tables2} (st0 : Store) {d : Nat} {e : Int64}
    (hm : (mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets d e) :
    (mkVC2 (declT (freshT (dwT V) st0) st0) (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets d e :=
  mkVC_decl st0 (by intro _ _ _ _ hmd; exact ⟨_, hmd⟩)
    (mkVC_fresh st0 (by
        intro st _ _ _ hmd
        refine ⟨.l .zero, by rw [Store.internC2_fixed rfl]; exact hmd, fun w hw => ?_⟩
        unfold ConLecheX86.F2.Prove.F7.cacheWords2 at hw
        split at hw
        · cases hw
        · exact hw)
      (mkVC_dw (by intro _ _ _ _ hmd; exact ⟨_, hmd, fun _ h => by cases h⟩) hm))

theorem rfvCallees_knot [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {V : Tables2} {dm : Nat} (st0 : Store)
    (app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (keep : TablesKeep2 V)
    (letE : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (sort : (ConLecheX86.F2.Prove.Store.mkSortVC V).Meets dm (Kraken.Labels.label! "st_mk_sort"))
    (const : (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets dm (Kraken.Labels.label! "st_mk_const"))
    (fvar : (ConLecheX86.F2.Prove.Store.mkFVarVC V).Meets dm (Kraken.Labels.label! "st_mk_fvar"))
    (lzero : (mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets dm
      (Kraken.Labels.label! "st_mk_lzero"))
    (appN : (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC (declT (freshT (dwT V) st0) st0)).Meets dm
      (Kraken.Labels.label! "mk_app_n"))
    (_wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hdm : dm < 2 ^ 32) :
    ConLecheX86.F2.Prove.F11.Rfv.RfvCallees (declT (freshT (dwT V) st0) st0) dm where
  app := app
  lam := lam
  pi := pi
  keep := knotV_keep keep st0
  letE := mkVC_knotE st0 (by intro _ _ _ _ hmd; exact ⟨_, (fun _ _ h => by cases h), rfl, hmd⟩) letE
  proj := mkVC_knotE st0 (by intro _ _ _ _ hmd; exact ⟨_, (fun _ _ h => by cases h), rfl, hmd⟩) proj
  sort := mkVC_knotE st0 (by intro _ _ _ _ hmd; exact ⟨_, (fun _ _ h => by cases h), rfl, hmd⟩) sort
  const := mkConstVC_knot st0 const
  fvar := mkVC_knotE st0 (by intro _ _ _ _ hmd; exact ⟨.fvar _ _, (fun _ _ h => by cases h), rfl, (ConLecheX86.Link.mkFVar2_ok hmd).2⟩) fvar
  lzero := mkLZeroVC_knot st0 lzero
  appN := appN
  clear := ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok
  look := ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok
  decl := fun _ _ _ h => h.1.1.2
  dm_lt := hdm

theorem rappCallees_knot [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {V : Tables2} {dm : Nat} (st0 : Store)
    (app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (keep : TablesKeep2 V)
    (letE : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (sort : (ConLecheX86.F2.Prove.Store.mkSortVC V).Meets dm (Kraken.Labels.label! "st_mk_sort"))
    (fvar : (ConLecheX86.F2.Prove.Store.mkFVarVC V).Meets dm (Kraken.Labels.label! "st_mk_fvar"))
    (lzero : (mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets dm
      (Kraken.Labels.label! "st_mk_lzero"))
    (_wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hdm : dm < 2 ^ 32) :
    ConLecheX86.F2.Prove.F11.Rapp.RappCallees (declT (freshT (dwT V) st0) st0) dm where
  app := app
  lam := lam
  pi := pi
  keep := knotV_keep keep st0
  letE := mkVC_knotE st0 (by intro _ _ _ _ hmd; exact ⟨_, (fun _ _ h => by cases h), rfl, hmd⟩) letE
  proj := mkVC_knotE st0 (by intro _ _ _ _ hmd; exact ⟨_, (fun _ _ h => by cases h), rfl, hmd⟩) proj
  sort := mkVC_knotE st0 (by intro _ _ _ _ hmd; exact ⟨_, (fun _ _ h => by cases h), rfl, hmd⟩) sort
  fvar := mkVC_knotE st0 (by intro _ _ _ _ hmd; exact ⟨.fvar _ _, (fun _ _ h => by cases h), rfl, (ConLecheX86.Link.mkFVar2_ok hmd).2⟩) fvar
  lzero := mkLZeroVC_knot st0 lzero
  clear := ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok
  look := ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok
  decl := fun _ _ _ h => h.1.1.2
  dm_lt := hdm

end ConLecheX86.F2.Compose.Bridge.RfvK
