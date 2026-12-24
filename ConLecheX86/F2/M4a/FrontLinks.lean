import ConLecheX86.F2.Model2.Repair3
import ConLecheX86.F2.Model2.CopyRenum
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Hand.Own.FrontF2

set_option autoImplicit false

namespace ConLecheX86.Link
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Builtin ConLecheX86.Model.Pins

section
variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

/-- **LINK of the front, at a reader that has the parser's link**: `frontH_okF2` with `ReaderLinks rd` in the place of
`ReaderSound rd`. -/
theorem frontH_okF2_links (K : ColdI C) (indArm : List CInfoH → Nat → AM C Unit) {rd : Parse.LineReader}
    {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) (hrd : Renum.ReaderLinks rd)
    (hPG : ∀ {st st' : Store} {b : ByteArray} {ds : Array DeclH}, st.WF →
      Parse.parseStreamF2 rd room st b = .ok (st', ds) → Kept.Grows st st')
    (hPrep : PrepOK prep) (hInitS : ∀ n st, C.store (init n st) = st) (hInit : InitOK C KOK init) :
    FrontOKF2 C K indArm (frontHF2 C rd room cap preB prep init) KOK := by
  intro b pb σ₀ rs h
  unfold frontHF2 at h
  split at h
  · exact nomatch h
  next o st1 hb =>
  have hcap2' : 2 ≤ cap := by
    rcases Nat.lt_or_ge cap 2 with hc | hc
    · have h1 : cap = 1 := by omega
      subst h1
      rw [ConLecheX86.Hand.Own.FrontF2.biInitTF2_empty2_one] at hb
      exact nomatch hb
    · exact hc
  split at h
  · exact nomatch h
  next st2 pre hp1 =>
  split at h
  · exact nomatch h
  next st3 ds hp2 =>
  split at h
  · exact nomatch h
  next ds' hpr =>
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  have hwf0 := empty2_WF hcap2' hcap2
  obtain ⟨hwf1, g1, hW1, -⟩ := biInitT_specF2 rfl hwf0 hb
  obtain ⟨hwf2, hx2, r1, -, hpre2⟩ := Renum.parseStream_link_recsF2 hrd hwf1 hp1
  have g2 := hPG hwf1 hp1
  obtain ⟨hwf3, hx3, r, hr, hds3⟩ := Renum.parseStream_link_recsF2 hrd hwf2 hp2
  have g3 := hPG hwf2 hp2
  have g := g1.trans (g2.trans g3)
  have hpre3 : pre.toList.mapM st3.decD = some r1.decls.toList :=
    EnvGrow.mapM_some_mono (fun _ _ hx => Kept.decD_ext hx3 hx) hpre2
  have hprep := hPrep hwf3 hpr hpre3 hds3
  simp only [Array.toArray_toList] at hprep
  have hd3 : st3.decl = ∅ := by rw [g.decl]; rfl
  have hn3 : st3.natRes = false := by rw [g.natRes]; rfl
  have hs3 : st3.strRes = (false, false) := by rw [g.strRes]; rfl
  have hok := envOK_empty hd3 hn3 hs3
  have hW3 := WKOK.ext (hx2.trans hx3) hW1
  have hV : EnvOKV st3 (EnvV.ofT EnvT.empty o.wk.names) Env.empty :=
    ⟨rfl, fun n N hN => by simpa [EnvV.findV, EnvV.ofT] using hok.find n N hN, hW3.names⟩
  have hok0 : EnvOK (Store.empty2 cap) EnvT.empty Env.empty := envOK_empty rfl rfl rfl
  have hres : st3.ResOK Env.empty :=
    g.res Env.empty (Kept.ResOK.emptyF2 Env.empty cap) (Kept.EnvOK.declRes hok0) (Kept.EnvOK.litRes hok0)
  have hk := hInit (n := b.size) (g.ext.ctx.trans rfl) hwf3 hok hV hres
  have hinl : InlineOK (C.store (init b.size st3)) o.wk.nAnon o.wk.lZero := by
    rw [hInitS]; exact hW3.inline
  refine ⟨⟨Env.empty, ⟨hk, rfl, Kept.Facts.empty, envWF_empty, hinl⟩⟩, rfl, ?_, ?_⟩
  · intro x hx
    show ((C.store (init b.size st3)).decD x).isSome = true
    rw [hInitS]
    exact EnvGrow.mapM_some_isSome hprep hx
  · refine ⟨r, ⟨r1.decls⟩, hr, ?_⟩
    show ds'.toList.map (fun x => ((C.store (init b.size st3)).decD x).getD dummyDecl) = _
    rw [hInitS]
    exact map_getD_of_mapM dummyDecl hprep

/-- The same at the views with the marking resolve step. -/
theorem frontH_okRF2_links (K : ColdI C) (indArm : List CInfoH → Nat → AM C Unit) {rd : Parse.LineReader}
    {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) (hrd : Renum.ReaderLinks rd)
    (hPG : ∀ {st st' : Store} {b : ByteArray} {ds : Array DeclH}, st.WF →
      Parse.parseStreamF2 rd room st b = .ok (st', ds) → Kept.Grows st st')
    (hPrep : PrepOK prep) (hInitS : ∀ n st, C.store (init n st) = st) (hInit : InitOK C KOK init) :
    FrontOKRF2 C K indArm (frontHF2 C rd room cap preB prep init) KOK :=
  frontH_okF2_links K indArm hcap1 hcap2 hrd hPG hPrep hInitS hInit

end

end ConLecheX86.Link
