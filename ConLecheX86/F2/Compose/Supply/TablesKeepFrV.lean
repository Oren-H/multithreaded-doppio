import ConLecheX86.F2.Prove.F10.FrMainC
import ConLecheX86.F2.Prove.F10.BiInit.MakerModel
import ConLecheX86.F2.Prove.F10.BiInit.MakerModelPf
import ConLecheX86.F2.Roots.Prove.F10.FrVLift
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.FrontPads2

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F10.FrMain (FlagsOK frV intern_declOf)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs e2_intern c3_intern bi_name_units)
open ConLecheX86.Prove.F10.BiInit (bi_node_of_decodeN)

namespace ConLecheX86.F2.Compose.Supply.TK

/-- An old live name's units `h + 4` and `h + 5` lie below the image's top (a name node takes at least six units). -/
theorem name_units_lt_top {st : Store} {img : StoreImg2} (hso : StoreImgOK2 st img) {h : Handle}
    (hd : (st.decodeN h).isSome) : h + 5 < img.top := by
  obtain ⟨nv, hnv⟩ := bi_node_of_decodeN hd
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hnv
  have hsp := (hso.wf2.span h ent hent).2
  have hu : 6 ≤ ent.node.units := by rw [hnode]; exact bi_name_units nv
  rw [hso.top]
  simp only [Handle] at *
  omega

/-- **An `intern2` of a node that is not a name keeps `FlagsOK`.** -/
theorem flagsOK_intern2_nonName {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hi : st.intern2 v = some (h, st')) (hv : ∀ nv, v ≠ .n nv)
    (hso : StoreImgOK2 st img) (hgr : Grow2 img img') (hfl : FlagsOK st img.us) : FlagsOK st' img'.us := by
  have hext : Ext st st' := by
    rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
    · exact ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩
    · exact addNode2_ext hso.wf v
  have hold : ∀ h1 n, st.decodeN h1 = some n →
      img'.us.getD (h1 + 4) 0 = 0 ∧
        img'.us.getD (h1 + 5) 0 = BitVec.ofNat 32 (ConLecheX86.Link.flagOf n).toNat := by
    intro h1 n hd
    have hlt := name_units_lt_top hso (by rw [hd]; rfl)
    have hlt4 : h1 + 4 < img.top := by simp only [Handle] at *; omega
    rw [hgr.old (h1 + 4) hlt4, hgr.old (h1 + 5) hlt]
    exact hfl.1 h1 n hd
  refine ⟨fun h1 n hd => ?_, fun n hn => ?_⟩
  · obtain ⟨nv, hnv⟩ := bi_node_of_decodeN (st := st') (n := h1) (by rw [hd]; rfl)
    have hnv0 : st.node? h1 = some (.n nv) := by
      rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
      · exact hnv
      · rw [addNode2_node?] at hnv
        split at hnv
        · exact absurd (Option.some.inj hnv) (hv nv)
        · exact hnv
    obtain ⟨ent, hent, hnode⟩ := node?_eq_some hnv0
    have hds : (st.decodeN h1).isSome := by
      have := hso.wf.decodes h1 ent hent
      rw [hnode] at this
      exact this
    obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp hds
    have h' := decodeN_ext hext hn0
    rw [hd] at h'
    have hnn : n = n0 := Option.some.inj h'
    subst hnn
    exact hold h1 n hn0
  · obtain ⟨h2, hd2⟩ := hfl.2 n hn
    exact ⟨h2, decodeN_ext hext hd2⟩

/-- **The front's tables law from bi_init's tables law alone**. -/
theorem tablesKeep_frV_of {T : BiTabs} (hK : TablesKeep2 T.V) : TablesKeep2 (frV T) where
  app {st st' img img' vi f a h} hm hso hso' hg hok :=
    ⟨hK.app hm hso hso' hg hok.1,
      flagsOK_intern2_nonName (v := .e (.app f a)) hm (fun _ he => nomatch he) hso hg hok.2.1,
      e2_intern (v := .e (.app f a)) hm hso hg (fun _ hs => by simp [Node.small] at hs) hok.2.2.1,
      c3_intern (v := .e (.app f a)) hm hso hg (fun ⟨_, _, he⟩ => nomatch he) hok.2.2.2.1,
      fun n => (intern_declOf (v := .e (.app f a)) hm n).trans (hok.2.2.2.2.1 n),
      FrontPads2.hot (v := .e (.app f a)) hso rfl (fun _ he => nomatch he) hm hg hok.2.2.2.2.2⟩
  lam {st st' img img' vi f a h} hm hso hso' hg hok :=
    ⟨hK.lam hm hso hso' hg hok.1,
      flagsOK_intern2_nonName (v := .e (.lam f a)) hm (fun _ he => nomatch he) hso hg hok.2.1,
      e2_intern (v := .e (.lam f a)) hm hso hg (fun _ hs => by simp [Node.small] at hs) hok.2.2.1,
      c3_intern (v := .e (.lam f a)) hm hso hg (fun ⟨_, _, he⟩ => nomatch he) hok.2.2.2.1,
      fun n => (intern_declOf (v := .e (.lam f a)) hm n).trans (hok.2.2.2.2.1 n),
      FrontPads2.hot (v := .e (.lam f a)) hso rfl (fun _ he => nomatch he) hm hg hok.2.2.2.2.2⟩
  pi {st st' img img' vi f a h} hm hso hso' hg hok :=
    ⟨hK.pi hm hso hso' hg hok.1,
      flagsOK_intern2_nonName (v := .e (.forallE f a)) hm (fun _ he => nomatch he) hso hg hok.2.1,
      e2_intern (v := .e (.forallE f a)) hm hso hg (fun _ hs => by simp [Node.small] at hs) hok.2.2.1,
      c3_intern (v := .e (.forallE f a)) hm hso hg (fun ⟨_, _, he⟩ => nomatch he) hok.2.2.2.1,
      fun n => (intern_declOf (v := .e (.forallE f a)) hm n).trans (hok.2.2.2.2.1 n),
      FrontPads2.hot (v := .e (.forallE f a)) hso rfl (fun _ he => nomatch he) hm hg hok.2.2.2.2.2⟩

end ConLecheX86.F2.Compose.Supply.TK
