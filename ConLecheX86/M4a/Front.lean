-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.ModelLink
public import ConLecheX86.M5.Final
public import ConLecheX86.M6.BuiltinLink
public import ConLecheX86.M6.BiRunLink
public import ConLecheX86.M6.Pins
public import ConLecheX86.M2.Meta

@[expose] public section

namespace ConLecheX86.Model

open ConLeche ConLecheX86.Model.Arms ConLecheX86.Model.Builtin ConLecheX86.Model.Pins

/-- **The front on handles.** -/
def frontH (C : CoreI) (rd : Parse.LineReader) (room : Parse.Room) (cap : Nat) (preB : ByteArray)
    (prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)) (init : Nat → Store → C.CS)
    (b pb : ByteArray) : Except Exit (DS C × List DeclH) :=
  match biInitT (Store.empty cap) with
  | none => .error .exhausted
  | some (o, st1) =>
  match Parse.parseStream rd room st1 preB with
  | .error e => .error e
  | .ok (st2, pre) =>
  match Parse.parseStream rd room st2 b with
  | .error e => .error e
  | .ok (st3, ds) =>
  match prep st3 pre ds with
  | .error e => .error e
  | .ok ds' =>
    .ok ({ core := init b.size st3, env := EnvT.empty, wk := o.wk.names, pins := pinsOfBuf pb,
           pst := pnInit pb, inl := (o.wk.nAnon, o.wk.lZero) }, ds'.toList)

end ConLecheX86.Model

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Builtin ConLecheX86.Model.Pins

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

/-- L-PREP's form. -/
def PrepOK (prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)) : Prop :=
  ∀ {st : Store} {pre ds ds' : Array DeclH} {P D : List Declaration}, st.WF → prep st pre ds = .ok ds' →
    pre.toList.mapM st.decD = some P → ds.toList.mapM st.decD = some D →
    ds'.toList.mapM st.decD = some (Frontend.preparePrelude ⟨P.toArray⟩ D.toArray).toList

def InitOK (C : CoreI) (KOK : Env → Env → EnvV → C.CS → Prop) (init : Nat → Store → C.CS) : Prop :=
  ∀ {n : Nat} {st : Store} {wk : Wk}, st.ctx = [] → st.WF → EnvOK st EnvT.empty Env.empty →
    EnvOKV st (EnvV.ofT EnvT.empty wk) Env.empty → st.ResOK Env.empty →
    KOK Env.empty Env.empty (EnvV.ofT EnvT.empty wk) (init n st)

/-- con-leche's `EnvWF.empty`, here so as not to import the semantics. -/
theorem envWF_empty : EnvWF Env.empty :=
  ⟨fun _ hc => (nomatch hc), fun _ hc => (nomatch hc), fun _ ht => (nomatch ht),
    fun _ hc => (nomatch hc), fun _ hc => (nomatch hc), fun _ hc => (nomatch hc)⟩

/-- A list's decodes, read back with a default, are the decoded list. -/
theorem map_getD_of_mapM {α β : Type} {f : α → Option β} (d : β) :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → l.map (fun x => (f x).getD d) = r
  | [], r, h => by simp at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    simp [hb, map_getD_of_mapM d hbs]

/-- The empty table at a store with no name word and no literal bit. -/
theorem envOK_empty {st : Store} (hd : st.decl = ∅) (hn : st.natRes = false) (hs : st.strRes = (false, false)) :
    EnvOK st EnvT.empty Env.empty where
  decode := rfl
  find := fun n N _ => by
    simp only [EnvT.findH, EnvT.empty]
    split <;> simp [Env.find?, Env.empty]
  word := fun n hn' => by
    exfalso; apply hn'; simp [Store.declOf, hd]
  natRes := fun h => by rw [hn] at h; cases h
  strRes := by rw [hs]; exact And.intro (fun h => nomatch h) (fun h => nomatch h)

/-- **LINK of the front.** -/
theorem frontH_ok (K : ColdI C) (indArm : List CInfoH → Nat → AM C Unit) {rd : Parse.LineReader}
    {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) (hrd : Parse.ReaderSound rd)
    (hPG : ∀ {st st' : Store} {b : ByteArray} {ds : Array DeclH}, st.WF →
      Parse.parseStream rd room st b = .ok (st', ds) → Kept.Grows st st')
    (hPrep : PrepOK prep) (hInitS : ∀ n st, C.store (init n st) = st) (hInit : InitOK C KOK init) :
    FrontOK C K indArm (frontH C rd room cap preB prep init) KOK := by
  intro b pb σ₀ rs h
  unfold frontH at h
  split at h
  · exact nomatch h
  next o st1 hb =>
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
  have hwf0 := empty_WF hcap1 hcap2
  obtain ⟨hwf1, g1, hW1, -⟩ := biInitT_spec rfl hwf0 hb
  obtain ⟨hwf2, hx2, r1, -, hpre2⟩ := Parse.parseStream_link hrd hwf1 hp1
  have g2 := hPG hwf1 hp1
  obtain ⟨hwf3, hx3, r, hr, hds3⟩ := Parse.parseStream_link hrd hwf2 hp2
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
  have hok0 : EnvOK (Store.empty cap) EnvT.empty Env.empty := envOK_empty rfl rfl rfl
  have hres : st3.ResOK Env.empty :=
    g.res Env.empty (Kept.ResOK.empty Env.empty cap) (Kept.EnvOK.declRes hok0) (Kept.EnvOK.litRes hok0)
  have hk := hInit (n := b.size) g.ext.ctx hwf3 hok hV hres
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

end ConLecheX86.Link
