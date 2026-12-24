import ConLecheX86.F2.Prove.F10.FrMainC
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Prove.F10.FrVLift
import ConLecheX86.F2.Prove.F10.BiInit.MakerModelPf
import ConLecheX86.F2.Compose.Supply.TablesKeepFrV
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenByteMakersVC
import ConLecheX86.F2.Prove.F1.PaNatVal

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F10.FrMain (FlagsOK frV)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)

namespace ConLecheX86.F2.Compose.Supply.FrVMakers

/-- **`pa_const`'s and `pa_proj`'s declaration-word premise at `frV T`**, from the view alone. -/
theorem declOK_frV {T : BiTabs} :
    ∀ st img vi, (frV T).ok st img vi → DeclWordOK2 st img.us := by
  intro st img vi h hh hs
  obtain ⟨_, ⟨hfw, _⟩, _, _, hdz, -⟩ := h
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  refine iff_of_true ?_ (hdz hh)
  rw [u64At_low, (hfw hh n hn).1]
  rfl

end ConLecheX86.F2.Compose.Supply.FrVMakers

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Link
open ConLecheX86.F2.Prove.F10.FrMain (FrKeep frKeep_intern mkVC_frV intern_declOfC2)
open ConLecheX86.F2.Prove.F10.BiInit (NewAt newAt_of_intern2 newAt_of_internC2 u64At_eq_zero e2_internC2
  c3_internC2)

namespace ConLecheX86.F2.Compose.Supply.FrVMakers

/-- `Ext` after one `intern2` step. -/
theorem ext_intern2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hi : st.intern2 v = some (h, st')) :
    Ext st st' := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩
  · exact addNode2_ext hwf v

/-- `Ext` after one `internC2` step (a chunk hit moves the top only: `padTop2_ext`). -/
theorem ext_internC2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hi : st.internC2 v = some (h, st')) :
    Ext st st' := by
  rcases Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩
  · exact Store.hitSt_ext st v
  · exact addNode2_ext hwf v

theorem flagsOK_newAt {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hN : NewAt st st' v h) (hext : Ext st st') (hok : StoreImgOK2 st img) (hok' : StoreImgOK2 st' img')
    (hg : Grow2 img img') (hf : (∃ nv, v = .n nv) → Fresh02 img img' h 2) (hfl : FlagsOK st img.us) :
    FlagsOK st' img'.us := by
  have hwf := hok.wf
  refine ⟨fun h1 n hd => ?_, fun n hn => ?_⟩
  · obtain ⟨nv, hnv⟩ := ConLecheX86.Prove.F10.BiInit.bi_node_of_decodeN (st := st') (n := h1) (by rw [hd]; rfl)
    obtain ⟨ent', hent', hnode'⟩ := node?_eq_some hnv
    rcases hN h1 ent' hent' with hold | ⟨hh, hv, htop⟩
    ·
      have hds : (st.decodeN h1).isSome := by
        have := hwf.decodes h1 ent' hold
        rw [hnode'] at this
        exact this
      obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp hds
      have h' := decodeN_ext hext hn0
      rw [hd] at h'
      have hnn : n = n0 := Option.some.inj h'
      subst hnn
      have hlt := ConLecheX86.F2.Compose.Supply.TK.name_units_lt_top hok hds
      have hlt4 : h1 + 4 < img.top := by simp only [Handle] at *; omega
      rw [hg.old (h1 + 4) hlt4, hg.old (h1 + 5) hlt]
      exact hfl.1 h1 n hn0
    ·
      subst hh
      obtain ⟨z4, z5⟩ := u64At_eq_zero (hf ⟨nv, by rw [← hv, hnode']⟩ (by rw [hok.top]; exact htop))
      have hf0 : ConLecheX86.Link.flagOf n = 0 := by
        refine Classical.byContradiction fun hne => ?_
        obtain ⟨h2, hd2⟩ := hfl.2 n hne
        have hs := isSome_nodes_of_decodeN (st := st) (c := h2) (by rw [hd2]; rfl)
        obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hs
        have hlt3 := Nat.lt_of_lt_of_le (hwf.lt_top he) htop
        rw [decodeN_inj hok'.wf (decodeN_ext hext hd2) hd] at hlt3
        exact Nat.lt_irrefl _ hlt3
      refine ⟨z4, ?_⟩
      rw [hf0]
      exact z5
  · obtain ⟨h2, hd2⟩ := hfl.2 n hn
    exact ⟨h2, decodeN_ext hext hd2⟩

/-- **`FrKeep` for a one-`intern2` maker**, from its node and its cache words alone. -/
theorem frKeep_one {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} (v : MachineData → Node)
    (hmod : ∀ st t, model st t = st.intern2 (v t))
    (h2 : ∀ t, ((∃ e, v t = .e e) ∨ (∃ l, v t = .l l)) → 2 ∈ fw)
    (h3 : ∀ t, (∃ n us, v t = .e (.const n us)) → 3 ∈ fw)
    (hn : ∀ t, (∃ x, v t = .n x) → 2 ∈ fw) :
    FrKeep need model fw :=
  frKeep_intern hmod h2 h3 fun st _ _ _ t _ hm _ hso hso' hg hfr hf =>
    have hi := (hmod st t).symm.trans hm
    flagsOK_newAt (newAt_of_intern2 hi) (ext_intern2 hso.wf hi) hso hso' hg (fun hx => hfr 2 (hn t hx)) hf

/-- **`FrKeep` for a one-`internC2` maker** (a chunk maker: `mkNatLitC2`, `internLsC2`, `internSC2`). -/
theorem frKeep_oneC {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} (v : MachineData → Node)
    (hmod : ∀ st t, model st t = st.internC2 (v t))
    (h2 : ∀ t, ((∃ e, v t = .e e) ∨ (∃ l, v t = .l l)) → 2 ∈ fw)
    (h3 : ∀ t, (∃ n us, v t = .e (.const n us)) → 3 ∈ fw)
    (hn : ∀ t, (∃ x, v t = .n x) → 2 ∈ fw) :
    FrKeep need model fw := by
  intro st st' img img' t h hm _ hso hso' hg hfr ⟨hf, he2, hc3, hdz⟩
  rw [hmod] at hm
  exact ⟨flagsOK_newAt (newAt_of_internC2 hm) (ext_internC2 hso.wf hm) hso hso' hg (fun hx => hfr 2 (hn t hx)) hf,
    e2_internC2 hm hso hg (fun hv _ => hfr 2 (h2 t hv)) he2,
    c3_internC2 hm hso hg (fun hv => hfr 3 (h3 t hv)) hc3,
    fun n => (intern_declOfC2 hm n).trans (hdz n)⟩

/-! ## The makers at `frV T` -/

variable [XHost] {T : BiTabs} {d : Nat} {e : Int64}

theorem mkBVarVC_frV (hm : (ConLecheX86.F2.Prove.Store.mkBVarVC T.V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkBVarVC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkBVarVC at hm ⊢
  exact mkVC_frV hm (frKeep_one (fun t => .e (.bvar t.regs.rdi.toBitVec.toNat)) (fun _ _ => rfl)
    (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkLetVC_frV (hm : (ConLecheX86.F2.Prove.Store.mkLetVC T.V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkLetVC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkLetVC at hm ⊢
  exact mkVC_frV hm (frKeep_one
    (fun t => .e (.letE t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat))
    (fun _ _ => rfl) (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkProjVC_frV (hm : (ConLecheX86.F2.Prove.Store.mkProjVC T.V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkProjVC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkProjVC at hm ⊢
  exact mkVC_frV hm (frKeep_one
    (fun t => .e (.proj t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat))
    (fun _ _ => rfl) (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkLSuccVC_frV (hm : (ConLecheX86.F2.Prove.Store.mkLSuccVC T.V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkLSuccVC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkLSuccVC at hm ⊢
  exact mkVC_frV hm (frKeep_one (fun t => .l (.succ t.regs.rdi.toBitVec.toNat)) (fun _ _ => rfl)
    (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkLMaxVC_frV (hm : (ConLecheX86.F2.Prove.Store.mkLMaxVC T.V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkLMaxVC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkLMaxVC at hm ⊢
  exact mkVC_frV hm (frKeep_one (fun t => .l (.max t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun _ _ => rfl) (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkLIMaxVC_frV (hm : (ConLecheX86.F2.Prove.Store.mkLIMaxVC T.V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkLIMaxVC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkLIMaxVC at hm ⊢
  exact mkVC_frV hm (frKeep_one (fun t => .l (.imax t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun _ _ => rfl) (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkLParamVC_frV (hm : (ConLecheX86.F2.Prove.Store.mkLParamVC T.V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkLParamVC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkLParamVC at hm ⊢
  exact mkVC_frV hm (frKeep_one (fun t => .l (.param t.regs.rdi.toBitVec.toNat)) (fun _ _ => rfl)
    (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkNStrVC_frV (hm : (ConLecheX86.F2.Prove.Store.mkNStrVC T.V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkNStrVC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkNStrVC at hm ⊢
  exact mkVC_frV hm (frKeep_one (fun t => .n (.str t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun _ _ => rfl) (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkNNumVC_frV (hm : (ConLecheX86.F2.Prove.Store.mkNNumVC T.V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkNNumVC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkNNumVC at hm ⊢
  exact mkVC_frV hm (frKeep_one (fun t => .n (.num t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun _ _ => rfl) (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkLListVC_frV {hs : List (BitVec 32)} (hm : (ConLecheX86.F2.Prove.Store.mkLListVC T.V hs).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkLListVC (frV T) hs).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkLListVC at hm ⊢
  exact mkVC_frV hm (frKeep_oneC (fun _ => .ls (hs.map (·.toNat))) (fun _ _ => rfl)
    (fun _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h) (fun _ ⟨_, _, h⟩ => nomatch h)
    (fun _ ⟨_, h⟩ => nomatch h))

theorem mkSortVC_frV (hm : (ConLecheX86.F2.Prove.Store.mkSortVC T.V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkSortVC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkSortVC at hm ⊢
  exact mkVC_frV hm (frKeep_one (fun t => .e (.sort t.regs.rdi.toBitVec.toNat)) (fun _ _ => rfl)
    (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkConstVC_frV (hm : (ConLecheX86.F2.Prove.Store.mkConstVC T.V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkConstVC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkConstVC at hm ⊢
  exact mkVC_frV hm (frKeep_one (fun t => .e (.const t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun _ _ => rfl) (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide))

theorem mkNatLitVC_frV {lr : BitVec 64} (hm : (ConLecheX86.F2.Prove.Store.mkNatLitVC T.V lr).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkNatLitVC (frV T) lr).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkNatLitVC at hm ⊢
  exact mkVC_frV hm (frKeep_oneC (fun t => .e (.natLit t.regs.rdi.toBitVec.toNat)) (fun _ _ => rfl)
    (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkStrLitVC_frV {lr : BitVec 64} (hm : (ConLecheX86.F2.Prove.Store.mkStrLitVC T.V lr).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkStrLitVC (frV T) lr).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkStrLitVC at hm ⊢
  exact mkVC_frV hm (frKeep_one (fun t => .e (.strLit t.regs.rdi.toBitVec.toNat)) (fun _ _ => rfl)
    (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem internStrVC_frV {x : String} (hm : (ConLecheX86.F2.Prove.Store.internStrVC T.V x).Meets d e) :
    (ConLecheX86.F2.Prove.Store.internStrVC (frV T) x).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.internStrVC at hm ⊢
  exact mkVC_frV hm (frKeep_oneC (fun _ => .s x) (fun _ _ => rfl)
    (fun _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h) (fun _ ⟨_, _, h⟩ => nomatch h)
    (fun _ ⟨_, h⟩ => nomatch h))

theorem mkByteLitVC_frV {lr : BitVec 64} (hm : (ConLecheX86.F2.Prove.Store.mkByteLitVC T.V lr).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkByteLitVC (frV T) lr).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkByteLitVC at hm ⊢
  exact mkVC_frV hm (frKeep_one (fun t => .e (.strLit (t.regs.rdi.toBitVec.toNat + byteMark))) (fun _ _ => rfl)
    (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

/-- The node of a byte string is no expression, level or name node. -/
theorem bytesNode_ne (b : ByteArray) :
    (∀ v, bytesNode b ≠ .e v) ∧ (∀ v, bytesNode b ≠ .l v) ∧ (∀ v, bytesNode b ≠ .n v) := by
  rcases bytesNode_cases b with ⟨s, -, h⟩ | ⟨-, h⟩ <;> rw [h] <;>
    exact ⟨fun _ e => (nomatch e), fun _ e => (nomatch e), fun _ e => (nomatch e)⟩

theorem internBytesVC_frV {b : ByteArray} (hm : (ConLecheX86.F2.Prove.Store.internBytesVC T.V b).Meets d e) :
    (ConLecheX86.F2.Prove.Store.internBytesVC (frV T) b).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.internBytesVC at hm ⊢
  exact mkVC_frV hm (frKeep_oneC (fun _ => bytesNode b) (fun _ _ => rfl)
    (fun _ h => by
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · exact ((bytesNode_ne b).1 _ h).elim
      · exact ((bytesNode_ne b).2.1 _ h).elim)
    (fun _ ⟨_, _, h⟩ => ((bytesNode_ne b).1 _ h).elim)
    (fun _ ⟨_, h⟩ => ((bytesNode_ne b).2.2 _ h).elim))

end ConLecheX86.F2.Compose.Supply.FrVMakers


namespace ConLecheX86.F2.Compose.Supply.FrVMakers

variable [XHost] {T : BiTabs} {d : Nat} {e : Int64}

/-- **`nat_from_dec` in `pa_natval`'s form at `frV T`**. The contract is not an `mkVC2`, but has its shape:
the view enters only through `ok`, and the model is one `internC2` of a literal node with word 2 `Fresh02`. -/
theorem fromDecVC_frV {lr : BitVec 64} {ds : List UInt8}
    (hm : (ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC T.V lr ds).Meets d e) :
    (ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC (frV T) lr ds).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hv, hfl, he2, hc3, hdz, hfp⟩, hrest⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi⟩, emp, ?_, ⟨hso, hv, hrest⟩, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · simp only [ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC, sepConj_emp]; exact entails_refl _
  · intro s
    simp only [ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC, sepConj_emp]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    refine pure_elim fun ⟨hmod, hso', hv', hva', hg, hfr, hpz⟩ => ?_
    have hi : y.st.internC2 (.e (.natLit (ConLecheX86.Prove.F1.PaNatVal.dv ds))) =
        some (s.regs.rax.toBitVec.toNat, st') := hmod
    have hk' : FlagsOK st' img'.us ∧ ConLecheX86.F2.Prove.F10.BiInit.ElW2 st' img'.us ∧
        ConLecheX86.F2.Prove.F10.BiInit.ConstW3 st' img'.us ∧ (∀ n, st'.declOf n = 0) ∧ FrontPads2 st' img'.us :=
      ⟨flagsOK_newAt (newAt_of_internC2 hi) (ext_internC2 hso.wf hi) hso hso' hg (fun _ => hfr) hfl,
        e2_internC2 hi hso hg (fun _ _ => hfr) he2,
        c3_internC2 hi hso hg (fun ⟨_, _, h⟩ => nomatch h) hc3,
        fun n => (intern_declOfC2 hi n).trans (hdz n),
        hpz hfp⟩
    intro hp hh
    exact sepExists_intro st' hp (sepExists_intro img' hp (sepExists_intro vi' hp
      (pure_intro ⟨hmod, hso', ⟨hv', hk'⟩, hva', hg, hfr, hpz⟩ hp hh)))

end ConLecheX86.F2.Compose.Supply.FrVMakers
