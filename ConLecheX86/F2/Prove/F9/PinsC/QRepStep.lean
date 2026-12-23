import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M3k.EnvGrow
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.PadKeep2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Roots.Prove.F9.PinsC.QRepStep
import ConLecheX86.Prove.F9.PinsC.QRepStep

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.F2.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC
export ConLecheX86.Prove.F9.PinsC (findH_mem findH_decCI EnvOKV.grow' hdn_of_declResQ kidsOK_of_resOf lt_of_span cacheWordsQ_lt)

/-! ## The environment's view along a growth with the declaration words kept -/

theorem storeStepR_internE {st st' : Store} {v : NodeE} {h : Handle} (hwf : st.WF) (hwf' : st'.WF)
    (hi : st.internE2 v = some (h, st')) (hv : rKids v = true) :
    st'.natRes = st.natRes ∧ st'.strRes = st.strRes ∧ ConLecheX86.Prove.View.StoreStepR st st' := by
  have hf : st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
    rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
  exact ⟨hf.1, hf.2,
    storeStepR_intern_of hwf hwf' (intern_extQ hwf hi) hi (fun _ hr hd hb => kidsOK_of_resOf hr hd hv hb)⟩

/-! ## One `st_mk_app` step -/

/-- What `mkApp` does to the store: nothing, or one application node added at the old top. -/
theorem mkApp_cases {st st' : Store} {f a h : Handle} (hmk : st.mkApp2 f a = some (h, st')) :
    st' = st ∨ (h = st.top ∧ st' = addNode2 st (.e (.app f a))) := by
  rcases intern2_cases hmk with ⟨-, rfl⟩ | ⟨-, -, -, h1, h2⟩
  · exact Or.inl rfl
  ·
    exact Or.inr ⟨by rw [h1]; simp [placeU, Node.small], h2⟩

theorem mkApp_ext {st st' : Store} (hwf : st.WF) {f a h : Handle} (hmk : st.mkApp2 f a = some (h, st')) :
    Store.Ext st st' := by
  rcases mkApp_cases hmk with rfl | ⟨-, rfl⟩
  · exact Store.Ext.refl _
  · exact addNode2_ext hwf _

theorem mkApp_decl {st st' : Store} {f a h : Handle} (hmk : st.mkApp2 f a = some (h, st')) :
    st'.decl = st.decl := by
  rcases mkApp_cases hmk with rfl | ⟨-, rfl⟩
  · rfl
  · rfl

theorem mkApp_new {st st' : Store} {f a h : Handle} (hmk : st.mkApp2 f a = some (h, st')) {g : Handle}
    {ent : Entry} (h1 : st'.nodes[g]? = some ent) (h2 : st.nodes[g]? = none) :
    g = h ∧ ent.node = .e (.app f a) := by
  rcases mkApp_cases hmk with rfl | ⟨rfl, rfl⟩
  · rw [h1] at h2; cases h2
  · rw [addNode2_nodes] at h1
    split at h1
    · rename_i hg
      cases h1
      exact ⟨by rw [← hg]; simp [placeU, Node.small], rfl⟩
    · rw [h1] at h2; cases h2

theorem QRep.of_mkApp {T : Tables2} (hT : TablesKeep2 T) {x : QX T} (hq : QRep x) {f a h : Handle}
    {st' : Store} {img' : StoreImg2} (hmk : x.st.mkApp2 f a = some (h, st')) (hok : StoreImgOK2 st' img')
    (hg : Grow2 x.img img') : QRep { x with st := st', img := img' } where
  img := hok
  tab := hT.app hmk hq.img hok hg hq.tab
  env := by
    refine ConLecheX86.F2.Prove.Env.EnvRep.of_step hq.img hq.env (mkApp_ext hq.img.wf hmk) (mkApp_decl hmk) hg ?_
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
  lit := litBasis_of_decl (mkApp_decl hmk) hq.lit

theorem MakeStep.of_mkApp {T : Tables2} {x : QX T} (hq : QRep x) {f a h : Handle} {st' : Store}
    {img' : StoreImg2} (hmk : x.st.mkApp2 f a = some (h, st')) (hwf' : st'.WF) (hg : Grow2 x.img img') :
    MakeStep x { x with st := st', img := img' } := by
  have hR := storeStepR_internE (v := .app f a) hq.img.wf hwf' hmk rfl
  have hP : ConLecheX86.Model.Store.PadsOK2 x.st x.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us :=
    ConLecheX86.Model.Store.PadsOK2.hot_ok hq.img (by rfl) (fun _ h => by cases h) hmk hg
  refine ⟨rfl, rfl, ⟨mkApp_ext hq.img.wf hmk, hg, ?_, mkApp_decl hmk, hR.1, hR.2.1, hR.2.2, hP⟩, rfl, rfl, rfl,
    rfl, Nat.le_refl _, rfl, rfl, rfl, id, rfl⟩
  intro g ent h1 h2 w hw
  obtain ⟨rfl, he⟩ := mkApp_new hmk h1 h2
  rw [he] at hw
  simp [cacheWordsQ2, Node.small] at hw

/-! ## Chaining steps -/

theorem cacheWordsQ2_units {v : Node} {w : Nat} (hw : w ∈ cacheWordsQ2 v) : 2 * w + 2 ≤ v.units := by
  unfold cacheWordsQ2 at hw
  split at hw
  · simp at hw
  · rename_i hs
    have := ConLecheX86.Prove.F9.PinsC.cacheWordsQ_lt hw
    simp only [Node.units]
    rw [if_neg hs]
    omega

theorem Grow2.trans' {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c where
  len := h2.len.trans h1.len
  old j hj := (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj)
  top := Nat.le_trans h1.top h2.top
  tabs := ⟨h2.tabs.1.trans h1.tabs.1, h2.tabs.2.1.trans h1.tabs.2.1, h2.tabs.2.2.1.trans h1.tabs.2.2.1,
    h2.tabs.2.2.2.1.trans h1.tabs.2.2.2.1, h2.tabs.2.2.2.2.1.trans h1.tabs.2.2.2.2.1,
    h2.tabs.2.2.2.2.2.trans h1.tabs.2.2.2.2.2⟩

theorem StoreStepQ.trans {st1 st2 st3 : Store} {img1 img2 img3 : StoreImg2} (h1 : StoreStepQ st1 st2 img1 img2)
    (h2 : StoreStepQ st2 st3 img2 img3) (hok : StoreImgOK2 st2 img2) : StoreStepQ st1 st3 img1 img3 := by
  obtain ⟨x1, g1, c1, d1, n1, s1, r1, p1⟩ := h1
  obtain ⟨x2, g2, c2, d2, n2, s2, r2, p2⟩ := h2
  refine ⟨Store.Ext.trans x1 x2, Grow2.trans' g1 g2, ?_, d2.trans d1, n2.trans n1, s2.trans s1,
    ConLecheX86.Prove.View.StoreStepR.trans x1 d1 n1 s1 r1 r2, fun hz => p2 (p1 hz)⟩
  intro h ent h3 hn1 w hw
  cases hn2 : st2.nodes[h]? with
  | none => exact c2 h ent h3 hn2 w hw
  | some ent2 =>
    have he : ent2 = ent := by
      have := x2.nodes h ent2 hn2
      rw [h3] at this; cases this; rfl
    subst he
    have hz := c1 h ent2 hn2 hn1 w hw
    have hsp : (h : Nat) + ent2.node.units ≤ st2.top := (hok.wf2.span h ent2 hn2).2
    have hlt := cacheWordsQ2_units hw
    have hlt1 : (h : Nat) + 2 * w < img2.top := by rw [hok.top]; exact lt_of_span hsp (by omega)
    have hlt2 : (h : Nat) + 2 * w + 1 < img2.top := by rw [hok.top, Nat.add_assoc]; exact lt_of_span hsp (by omega)
    unfold u64At at hz ⊢
    rw [g2.old (h + 2 * w + 1) hlt2, g2.old (h + 2 * w) hlt1]
    exact hz

theorem MakeStep.trans {T : Tables2} {x y z : QX T} (h1 : MakeStep x y) (h2 : MakeStep y z) (hq : QRep y) :
    MakeStep x z := by
  obtain ⟨a1, b1, s1, v1, e1, i1, hs1, f1, l1, w1, o1, t1, r1⟩ := h1
  obtain ⟨a2, b2, s2, v2, e2, i2, hs2, f2, l2, w2, o2, t2, r2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, StoreStepQ.trans s1 s2 hq.img, v2.trans v1, e2.trans e1, i2.trans i1,
    hs2.trans hs1, Nat.le_trans f2 f1, l2.trans l1, w2.trans w1, o2.trans o1, fun h => t2 (t1 h), r2.trans r1⟩

theorem MakeStep.S' {T : Tables2} {x y : QX T} (h : MakeStep x y) : y.S = x.S := h.1
theorem MakeStep.B' {T : Tables2} {x y : QX T} (h : MakeStep x y) : y.B = x.B := h.2.1
theorem MakeStep.ext' {T : Tables2} {x y : QX T} (h : MakeStep x y) : x.st.Ext y.st := h.2.2.1.1
theorem MakeStep.lo' {T : Tables2} {x y : QX T} (h : MakeStep x y) : y.lo = x.lo := h.2.2.2.2.2.2.2.2.2.2.1

theorem QAcc.of_step [X86WP.XHost] {T : Tables2} {x x' : QX T} (hs : MakeStep x x') (h : QAcc x) : QAcc x' := by
  obtain ⟨hS, hB, ⟨-, hg, -, -⟩, -, -, he, hhs, -, -, hwb, -, hta, -⟩ := hs
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨?_, hta a2, ?_, ?_, ?_⟩
  · rw [hS, hB]; exact StoreAcc2.of_grow a1 hg
  · rw [he]; exact a3
  · rw [hS, hhs]; exact a4
  · rw [hwb]; exact a5

end ConLecheX86.F2.Prove.F9.PinsC
