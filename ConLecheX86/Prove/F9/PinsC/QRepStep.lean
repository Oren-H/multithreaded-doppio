import ConLecheX86.Prove.F9.PinsC.Iface
import ConLecheX86.Prove.View.RBitsCtx
import ConLecheX86.Prove.Env.Step
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M3k.EnvGrow
import ConLecheX86.Prove.Store.AccGrow

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.Prove.F9.PinsC

/-! ## The environment's view along a growth with the declaration words kept -/

theorem findH_mem {st : Store} {E : EnvT} {n : Handle} {c : CInfoH} (h : E.findH st n = some c) :
    c ∈ E.consts.toList := by
  unfold EnvT.findH at h
  split at h
  · exact Array.mem_toList_iff.2 (Array.mem_of_getElem? h)
  · cases h

theorem findH_decCI {st : Store} {E : EnvT} {env : Env} (hd : E.decode st = some env) {n : Handle}
    {c : CInfoH} (h : E.findH st n = some c) : ∃ ci, st.decCI c = some ci := by
  simp only [EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hd
  obtain ⟨cs, hcs, -⟩ := hd
  exact Option.isSome_iff_exists.mp (EnvGrow.mapM_some_isSome hcs (findH_mem h))

theorem EnvOKV.grow' {st st' : Store} {V : EnvV} {env : Env}
    (hdn : ∀ h, st.declOf h ≠ 0 → ∃ v, st.node? h = some (.n v)) (hwf0 : st.WF)
    (h : EnvOKV st V env) (hwf : st'.WF) (hx : Store.Ext st st') (hdecl : st'.decl = st.decl) :
    EnvOKV st' V env where
  decode := EnvV.decode_ext hx h.decode
  wk := fun k => decodeN_ext hx (h.wk k)
  find := by
    intro n N hN
    rw [EnvV.findV_eq hdecl]
    have hd := h.decode
    simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd
    obtain ⟨envb, henvb, os, hos, rfl⟩ := hd
    have hfound : ∀ c, V.findV st n = some c → ∃ ci, st.decCI c = some ci := by
      intro c hc
      unfold EnvV.findV at hc
      split at hc
      · rename_i c' hc'
        cases hc
        exact Option.isSome_iff_exists.mp (EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hc'))
      · exact findH_decCI henvb hc
    by_cases hA : st.decodeN n = some N
    · have hf := h.find n N hA
      cases hc : V.findV st n with
      | none => rw [hc] at hf; exact hf
      | some c =>
        rw [hc] at hf
        obtain ⟨ci, hci⟩ := hfound c hc
        simp only [Option.bind_some] at hf ⊢
        rw [decCI_ext hx hci, ← hf, hci]
    · have hnone : ∀ N', st.decodeN n ≠ some N' := by
        intro N' hN'
        have := decodeN_ext hx hN'
        rw [hN] at this; cases this; exact hA hN'
      have hl : V.findV st n = none := by
        unfold EnvV.findV
        split
        · rename_i c hc
          exfalso
          have hp := List.find?_some hc
          simp only [beq_iff_eq] at hp
          obtain ⟨ci, hci⟩ :=
            Option.isSome_iff_exists.mp (EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hc))
          have h1 := EnvGrow.decCI_name hci
          rw [hp] at h1
          exact hnone _ h1
        · cases hc : V.base.findH st n with
          | none => rfl
          | some c =>
            obtain ⟨v, hv⟩ := hdn n (EnvGrow.findH_declOf hc)
            have hdv : (st.decodeN n).isSome := hwf0.decodes_of_node hv
            obtain ⟨N', hN'⟩ := Option.isSome_iff_exists.mp hdv
            exact absurd hN' (hnone N')
      have hr : Env.find? ⟨os ++ envb.consts, envb.tables⟩ N = none := by
        cases hf : Env.find? ⟨os ++ envb.consts, envb.tables⟩ N with
        | none => rfl
        | some ci =>
          obtain ⟨hm, hname⟩ := EnvGrow.find?_name hf
          have hc : ∃ c, st.decCI c = some ci := by
            rcases List.mem_append.1 hm with hm | hm
            · obtain ⟨c, -, hci⟩ := EnvGrow.mapM_some_mem hos hm
              exact ⟨c, hci⟩
            · obtain ⟨c, -, hci⟩ := EnvT.decode_mem henvb hm
              exact ⟨c, hci⟩
          obtain ⟨c, hci⟩ := hc
          have h1 := EnvGrow.decCI_name hci
          rw [hname] at h1
          have heq : n = c.cv.name := decodeN_inj hwf hN (decodeN_ext hx h1)
          subst heq
          exact absurd h1 (hnone N)
      rw [hl, hr]; rfl

theorem hdn_of_declResQ {st : Store} {env : ConLeche.Env} (hd : ConLecheX86.Link.Kept.DeclRes st env) :
    ∀ h, st.declOf h ≠ 0 → ∃ v, st.node? h = some (.n v) := by
  intro h hn
  obtain ⟨N, hN, -⟩ := hd h hn
  obtain ⟨v, hv, -⟩ := decodeN_view hN
  refine ⟨v, ?_⟩
  unfold Store.viewN? at hv
  split at hv
  · rename_i v' hv'
    cases hv
    exact hv'
  · exact nomatch hv

/-- **The R clause of one `intern`** whose node's kids decode when its R bit is set. -/
theorem storeStepR_intern_of {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hwf' : st'.WF)
    (hx : Store.Ext st st') (hi : st.intern v = some (h, st'))
    (hk : ∀ env, Store.ResOK env st → ConLecheX86.Link.Kept.DeclRes st env → st.resOf v = true → st.KidsOK v) :
    ConLecheX86.Prove.View.StoreStepR st st' := by
  intro E wk env hv hr₀ hd₀ hl₀
  have hr : Store.ResOK env st := ConLecheX86.Prove.View.resOK_withCtx (st := st.withCtx []) (wf_withCtx hwf []) hr₀ st.ctx
  have hd : ConLecheX86.Link.Kept.DeclRes st env := ConLecheX86.Prove.View.declRes_withCtx (st := st.withCtx []) hd₀ st.ctx
  have hl : ConLecheX86.Link.Kept.LitRes st env := ConLecheX86.Prove.View.litRes_withCtx (st := st.withCtx []) hl₀ st.ctx
  refine ⟨EnvOKV.grow' (hdn_of_declResQ hd₀) (wf_withCtx hwf []) hv (wf_withCtx hwf' []) (hx.withCtx [])
    (ConLecheX86.Link.Kept.intern_fields hi).1, ConLecheX86.Prove.View.resOK_withCtx hwf' ?_ []⟩
  rcases intern_res hwf hi with rfl | ⟨rfl, hbits⟩
  · exact hr
  · intro g hg
    rw [hbits g] at hg
    by_cases hgt : g = st.top
    · subst hgt
      simp only [↓reduceIte] at hg
      have hkk := hk env hr hd hg
      exact ConLecheX86.Link.Kept.resOf_sound hwf' hx hr hd hl hkk (intern_spec hwf hkk hi).2.2.1 hg
    · simp only [hgt, ↓reduceIte] at hg
      obtain ⟨e, hde, hre⟩ := hr g hg
      exact ⟨e, decodeE_ext hx hde, hre⟩

/-- Such a node's set R bit gives its kids' decodes. -/
theorem kidsOK_of_resOf {st : Store} {env : ConLeche.Env} {v : NodeE} (hr : Store.ResOK env st)
    (hd : ConLecheX86.Link.Kept.DeclRes st env) (hv : rKids v = true) (hb : st.resOf (.e v) = true) :
    st.KidsOK (.e v) := by
  have hE : ∀ g, st.resBit g = true → (st.decodeE g).isSome := fun g hg => by
    obtain ⟨e, he, -⟩ := hr g hg
    rw [he]; rfl
  cases v with
  | bvar _ => trivial
  | fvar _ ty => exact hE ty hb
  | sort _ => cases hv
  | const _ _ => cases hv
  | app f a =>
    simp only [Store.resOf, Bool.and_eq_true] at hb
    exact ⟨hE f hb.1, hE a hb.2⟩
  | lam ty b =>
    simp only [Store.resOf, Bool.and_eq_true] at hb
    exact ⟨hE ty hb.1, hE b hb.2⟩
  | forallE ty b =>
    simp only [Store.resOf, Bool.and_eq_true] at hb
    exact ⟨hE ty hb.1, hE b hb.2⟩
  | letE ty w b =>
    simp only [Store.resOf, Bool.and_eq_true] at hb
    exact ⟨hE ty hb.1.1, hE w hb.1.2, hE b hb.2⟩
  | natLit _ => trivial
  | strLit _ => cases hv
  | proj sn _ e =>
    simp only [Store.resOf, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
    obtain ⟨N, hN, -⟩ := hd sn hb.1
    refine ⟨?_, hE e hb.2⟩
    rw [hN]; rfl

/-- What `intern` does to the store without `KidsOK`: nothing, or the node added at the old top. -/
theorem intern_extQ {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hi : st.intern v = some (h, st')) :
    Store.Ext st st' := by
  rcases intern_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact addNode_ext hwf _

theorem storeStepR_internE {st st' : Store} {v : NodeE} {h : Handle} (hwf : st.WF) (hwf' : st'.WF)
    (hi : st.internE v = some (h, st')) (hv : rKids v = true) :
    st'.natRes = st.natRes ∧ st'.strRes = st.strRes ∧ ConLecheX86.Prove.View.StoreStepR st st' :=
  ⟨(ConLecheX86.Link.Kept.intern_fields hi).2.1, (ConLecheX86.Link.Kept.intern_fields hi).2.2,
    storeStepR_intern_of hwf hwf' (intern_extQ hwf hi) hi (fun _ hr hd hb => kidsOK_of_resOf hr hd hv hb)⟩

/-! ## One `st_mk_app` step -/

/-- What `mkApp` does to the store: nothing, or one application node added at the old top. -/
theorem mkApp_cases {st st' : Store} {f a h : Handle} (hmk : st.mkApp f a = some (h, st')) :
    st' = st ∨ (h = st.top ∧ st' = addNode st (.e (.app f a))) := by
  rcases intern_cases hmk with ⟨-, rfl⟩ | ⟨-, -, -, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h1, h2⟩

theorem mkApp_ext {st st' : Store} (hwf : st.WF) {f a h : Handle} (hmk : st.mkApp f a = some (h, st')) :
    Store.Ext st st' := by
  rcases mkApp_cases hmk with rfl | ⟨-, rfl⟩
  · exact Store.Ext.refl _
  · exact addNode_ext hwf _

theorem mkApp_decl {st st' : Store} {f a h : Handle} (hmk : st.mkApp f a = some (h, st')) :
    st'.decl = st.decl := by
  rcases mkApp_cases hmk with rfl | ⟨-, rfl⟩
  · rfl
  · rfl

theorem mkApp_new {st st' : Store} {f a h : Handle} (hmk : st.mkApp f a = some (h, st')) {g : Handle}
    {ent : Entry} (h1 : st'.nodes[g]? = some ent) (h2 : st.nodes[g]? = none) :
    g = h ∧ ent.node = .e (.app f a) := by
  rcases mkApp_cases hmk with rfl | ⟨rfl, rfl⟩
  · rw [h1] at h2; cases h2
  · rw [addNode_nodes] at h1
    split at h1
    · rename_i hg
      cases h1
      exact ⟨hg.symm, rfl⟩
    · rw [h1] at h2; cases h2

theorem QRep.of_mkApp {T : Tables} (hT : TablesKeep T) {x : QX T} (hq : QRep x) {f a h : Handle}
    {st' : Store} {img' : StoreImg} (hmk : x.st.mkApp f a = some (h, st')) (hok : StoreImgOK st' img')
    (hg : Grow x.img img') (hf : Fresh0 x.img img' h 2) : QRep { x with st := st', img := img' } where
  img := hok
  tab := hT.app hmk hq.img hok hg hf hq.tab
  env := by
    refine EnvRep.of_step hq.img hq.env (mkApp_ext hq.img.wf hmk) (mkApp_decl hmk) hg ?_
    intro g v hn ho
    exfalso
    obtain ⟨ent, hent, he⟩ := node?_eq_some hn
    have ho' : x.st.nodes[g]? = none := by
      unfold Store.node? at ho
      cases hc : x.st.nodes[g]? with
      | none => rfl
      | some e => rw [hc] at ho; cases ho
    have := (mkApp_new hmk hent ho').2
    rw [he] at this; cases this
  okv := EnvOKV.grow' hq.env.decl_name hq.img.wf hq.okv hok.wf (mkApp_ext hq.img.wf hmk) (mkApp_decl hmk)
  pins := PinsOK.ext (mkApp_ext hq.img.wf hmk) hq.pins
  fuel := hq.fuel
  slack := hq.slack
  wlen := hq.wlen
  wfit := hq.wfit
  stamps := hq.stamps
  closed := (mkApp_ext hq.img.wf hmk).ctx.trans hq.closed

/-- **One `st_mk_app` step is a `MakeStep`** (its node's cache word, word 2, zero: `Fresh0`). -/
theorem MakeStep.of_mkApp {T : Tables} {x : QX T} (hq : QRep x) {f a h : Handle} {st' : Store}
    {img' : StoreImg} (hmk : x.st.mkApp f a = some (h, st')) (hwf' : st'.WF) (hg : Grow x.img img')
    (hf : Fresh0 x.img img' h 2) : MakeStep x { x with st := st', img := img' } := by
  refine ⟨rfl, rfl, ⟨mkApp_ext hq.img.wf hmk, hg, ?_, mkApp_decl hmk,
    storeStepR_internE (v := .app f a) hq.img.wf hwf' hmk rfl⟩, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl,
    rfl, rfl, id⟩
  intro g ent h1 h2 w hw
  obtain ⟨rfl, he⟩ := mkApp_new hmk h1 h2
  rw [he] at hw
  simp only [cacheWordsQ, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw
  apply hf
  rcases mkApp_cases hmk with rfl | ⟨rfl, -⟩
  · rw [h1] at h2; cases h2
  · rw [hq.img.top]; exact Nat.le_refl _

/-! ## Chaining steps -/

theorem cacheWordsQ_lt {v : Node} {w : Nat} (hw : w ∈ cacheWordsQ v) : w < v.words := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    simp only [cacheWordsQ, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    (try subst hw) <;> (try (rcases hw with rfl | rfl)) <;> simp [Node.words] <;> (try split) <;> omega

theorem Grow.trans' {a b c : StoreImg} (h1 : Grow a b) (h2 : Grow b c) : Grow a c where
  len := h2.len.trans h1.len
  old j hj := (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj)
  top := Nat.le_trans h1.top h2.top
  tabs := ⟨h2.tabs.1.trans h1.tabs.1, h2.tabs.2.1.trans h1.tabs.2.1, h2.tabs.2.2.1.trans h1.tabs.2.2.1,
    h2.tabs.2.2.2.1.trans h1.tabs.2.2.2.1, h2.tabs.2.2.2.2.1.trans h1.tabs.2.2.2.2.1,
    h2.tabs.2.2.2.2.2.trans h1.tabs.2.2.2.2.2⟩

theorem lt_of_span {h w W t : Nat} (h1 : h + W ≤ t) (h2 : w < W) : h + w < t := by omega

theorem StoreStepQ.trans {st1 st2 st3 : Store} {img1 img2 img3 : StoreImg} (h1 : StoreStepQ st1 st2 img1 img2)
    (h2 : StoreStepQ st2 st3 img2 img3) (hok : StoreImgOK st2 img2) : StoreStepQ st1 st3 img1 img3 := by
  obtain ⟨x1, g1, c1, d1, n1, s1, r1⟩ := h1
  obtain ⟨x2, g2, c2, d2, n2, s2, r2⟩ := h2
  refine ⟨Store.Ext.trans x1 x2, Grow.trans' g1 g2, ?_, d2.trans d1, n2.trans n1, s2.trans s1,
    ConLecheX86.Prove.View.StoreStepR.trans x1 d1 n1 s1 r1 r2⟩
  intro h ent h3 hn1 w hw
  cases hn2 : st2.nodes[h]? with
  | none => exact c2 h ent h3 hn2 w hw
  | some ent2 =>
    have he : ent2 = ent := by
      have := x2.nodes h ent2 hn2
      rw [h3] at this; cases this; rfl
    subst he
    have hz := c1 h ent2 hn2 hn1 w hw
    have hsp : (h : Nat) + ent2.node.words ≤ st2.top := (hok.wf.span h ent2 hn2).2
    have hlt := cacheWordsQ_lt hw
    have hlt2 : (h : Nat) + w < img2.top := by rw [hok.top]; exact lt_of_span hsp hlt
    exact (g2.old (h + w) hlt2).trans hz

theorem MakeStep.trans {T : Tables} {x y z : QX T} (h1 : MakeStep x y) (h2 : MakeStep y z) (hq : QRep y) :
    MakeStep x z := by
  obtain ⟨a1, b1, s1, v1, e1, i1, hs1, f1, l1, w1, o1, t1⟩ := h1
  obtain ⟨a2, b2, s2, v2, e2, i2, hs2, f2, l2, w2, o2, t2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, StoreStepQ.trans s1 s2 hq.img, v2.trans v1, e2.trans e1, i2.trans i1,
    hs2.trans hs1, Nat.le_trans f2 f1, l2.trans l1, w2.trans w1, o2.trans o1, fun h => t2 (t1 h)⟩

theorem MakeStep.S' {T : Tables} {x y : QX T} (h : MakeStep x y) : y.S = x.S := h.1
theorem MakeStep.B' {T : Tables} {x y : QX T} (h : MakeStep x y) : y.B = x.B := h.2.1
theorem MakeStep.ext' {T : Tables} {x y : QX T} (h : MakeStep x y) : x.st.Ext y.st := h.2.2.1.1
theorem MakeStep.lo' {T : Tables} {x y : QX T} (h : MakeStep x y) : y.lo = x.lo := h.2.2.2.2.2.2.2.2.2.2.1

theorem QAcc.of_step [X86WP.XHost] {T : Tables} {x x' : QX T} (hs : MakeStep x x') (h : QAcc x) : QAcc x' := by
  obtain ⟨hS, hB, ⟨-, hg, -, -⟩, -, -, he, hhs, -, -, hwb, -, hta⟩ := hs
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨?_, hta a2, ?_, ?_, ?_⟩
  · rw [hS, hB]; exact StoreAcc.of_grow a1 hg
  · rw [he]; exact a3
  · rw [hS, hhs]; exact a4
  · rw [hwb]; exact a5

end ConLecheX86.Prove.F9.PinsC
