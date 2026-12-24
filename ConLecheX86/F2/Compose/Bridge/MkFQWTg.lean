import ConLecheX86.F2.Compose.Bridge.MkFQStore
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.F2.Prove.F9.PinsC
open ConLecheX86.F2.Compose.Bridge.MkFQStore

namespace ConLecheX86.F2.Compose.Bridge.MkFQWTg

variable [XHost]

/-! ## The same at `dwT (wTg i0)` (the view with the names' declaration words: the pins' one `T`) -/

/-- **`QRep` after one `st_mk_fvar` step at `dwT (wTg i0)`**: an fvar node is no name, so `DeclWordOK2` is kept. -/
theorem qrep_of_mkFVarDG {i0 : StoreTImg}
    {x : QX (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))} (hq : QRep x)
    {i ty h : Handle} {st' : Store} {img' : StoreImg2} {g' : GenImg} (hmk : x.st.mkFVar2 i ty = some (h, st'))
    (hok : StoreImgOK2 st' img') (hgo : GenOKx st' g') (hpo : PayloadOK2 st' img'.us) (hg : Grow2 x.img img')
    (hgb : g'.base = x.tv.gen.base) (hgl : g'.lg = x.tv.gen.lg) :
    QRep ({ x with st := st', img := img', tv := ({ x.tv with gen := g' } : StoreTImg) } :
      QX (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))) where
  img := hok
  tab := ⟨⟨⟨hq.tab.1.1.1.of_intern2 hq.img.wf (fun j hj => by cases hj) (mkFVar2_ok hmk).2, hgo, hpo⟩,
    hq.tab.1.2.1, hgb.trans hq.tab.1.2.2.1, hgl.trans hq.tab.1.2.2.2⟩,
    ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_intern (v := .e (.fvar i ty)) hq.tab.2 hq.img (mkFVar2_ok hmk).2 hg
      (Or.inl fun _ h => by cases h)⟩
  env := by
    refine ConLecheX86.F2.Prove.Env.EnvRep.of_step hq.img hq.env (mkFVar_ext hq.img.wf hmk) (mkFVar_decl hmk) hg ?_
    intro g v hn ho
    exfalso
    obtain ⟨ent, hent, he⟩ := node?_eq_some hn
    have ho' : x.st.nodes[g]? = none := by
      unfold Store.node? at ho
      cases hc : x.st.nodes[g]? with
      | none => rfl
      | some e => rw [hc] at ho; cases ho
    have := (mkFVar_new hmk hent ho').2
    rw [he] at this; cases this
  okv := EnvOKV.grow' hq.env.decl_name hq.img.wf hq.okv hok.wf (mkFVar_ext hq.img.wf hmk) (mkFVar_decl hmk)
  pins := PinsOK.ext (mkFVar_ext hq.img.wf hmk) hq.pins
  fuel := hq.fuel
  slack := hq.slack
  wlen := hq.wlen
  wfit := hq.wfit
  stamps := hq.stamps
  lit := litBasis_of_decl (mkFVar_decl hmk) hq.lit
  closed := (mkFVar_ext hq.img.wf hmk).ctx.trans hq.closed
  res := by
    have hR := storeStepR_internE (v := .fvar i ty) hq.img.wf hok.wf (mkFVar2_ok hmk).2 rfl
    exact hq.res.step (mkFVar_ext hq.img.wf hmk) (mkFVar_decl hmk) hR.1 hR.2.1 hR.2.2

/-- **One `st_mk_fvar` step at `dwT (wTg i0)` is a `MakeStep`.** -/
theorem makeStep_of_mkFVarDG {i0 : StoreTImg}
    {x : QX (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))} (hq : QRep x)
    {i ty h : Handle} {st' : Store} {img' : StoreImg2} {g' : GenImg} (hmk : x.st.mkFVar2 i ty = some (h, st'))
    (hwf' : st'.WF) (hg : Grow2 x.img img') (hf : Fresh02 x.img img' h 2) (hpad : Pad02 x.img img' h)
    (hgb : g'.base = x.tv.gen.base)
    (hgl : g'.lg = x.tv.gen.lg) :
    MakeStep x ({ x with st := st', img := img', tv := ({ x.tv with gen := g' } : StoreTImg) } :
      QX (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))) := by
  have hR := storeStepR_internE (v := .fvar i ty) hq.img.wf hwf' (mkFVar2_ok hmk).2 rfl
  have hP : ConLecheX86.Model.Store.PadsOK2 x.st x.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us :=
    ConLecheX86.Model.Store.PadsOK2.intern2_ok (v := .e (.fvar i ty)) hq.img (mkFVar2_ok hmk).2 hg hpad
  refine ⟨rfl, rfl, ⟨mkFVar_ext hq.img.wf hmk, hg, ?_, mkFVar_decl hmk, hR.1, hR.2.1, hR.2.2, hP⟩,
    rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl,
    fun hacc => ConLecheX86.F2.Compose.Bridge.B11.genPartT.upd_acc (S := x.S) (i := x.tv) hacc hgb hgl, rfl⟩
  intro g ent h1 h2 w hw
  obtain ⟨rfl, he⟩ := mkFVar_new hmk h1 h2
  rw [he] at hw
  have hw2 : w = 2 := by
    simpa [cacheWordsQ2, Node.small, ConLecheX86.Prove.F9.PinsC.cacheWordsQ] using hw
  subst hw2
  apply hf
  rcases mkFVar_cases hmk with rfl | ⟨rfl, -⟩
  · rw [h1] at h2; cases h2
  · rw [hq.img.top]; exact top_le_place _ _

/-- **`MkFQ` at `dwT (wTg i0)`**: `dm_cert_check`'s `hMF` at the pins' one `T`. -/
theorem mkFQ_dwg (i0 : StoreTImg) :
    ConLecheX86.F2.Prove.F9.PinsC.DmCertCheck.MkFQ
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) := by
  intro x hq
  refine ⟨x.tv.gen, BvarCells x.S x.tv.bv, sepConj_comm _ _, hq.tab.1.1.2.1, hq.tab.1.1.2.2, fun hacc => hacc.2, ?_⟩
  intro i ty h st' img' g' hmk hok hgo hpo hg hgb hgl hf hpad
  exact ⟨({ x.tv with gen := g' } : StoreTImg), sepConj_comm _ _, qrep_of_mkFVarDG hq hmk hok hgo hpo hg hgb hgl,
    makeStep_of_mkFVarDG hq hmk hok.wf hg hf hpad hgb hgl⟩

end ConLecheX86.F2.Compose.Bridge.MkFQWTg
