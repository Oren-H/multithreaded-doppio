import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16

open ConLecheX86.Model

theorem limit_eq {st st' : Store} {img img' : ConLecheX86.Prove.Store.StoreImg2}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img)
    (hok' : ConLecheX86.Prove.Store.StoreImgOK2 st' img') (hext : ConLecheX86.Model.Store.Ext st st') :
    img'.limit = img.limit := by
  rw [hok'.limit, hok.limit, hext.cap]

/-- **A name node's declaration word is below the arena top**, at the units: `h + 5 < img.top`. -/
theorem name_word_lt_top {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2} {h : Handle} {v : NodeN}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img) (hn : st.node? h = some (.n v)) :
    h + 5 < img.top := by
  rw [hok.top]
  exact ConLecheX86.F2.Prove.Env.name_word_lt_top2 hok.wf2 hn

/-- **The fresh-name clause composes**. -/
theorem freshTrans {st st1 st2 : Store} {img1 img2 : ConLecheX86.Prove.Store.StoreImg2}
    (hok1 : ConLecheX86.Prove.Store.StoreImgOK2 st1 img1)
    (hext : ConLecheX86.Model.Store.Ext st1 st2) (hgr : ConLecheX86.Prove.Store.Grow2 img1 img2)
    (h1 : ∀ (hh : Handle) (v : NodeN), st1.node? hh = some (.n v) → st.node? hh = none →
      ConLecheX86.F2.Prove.Env.nw img1.us hh = 0)
    (h2 : ∀ (hh : Handle) (v : NodeN), st2.node? hh = some (.n v) → st1.node? hh = none →
      ConLecheX86.F2.Prove.Env.nw img2.us hh = 0) :
    ∀ (hh : Handle) (v : NodeN), st2.node? hh = some (.n v) → st.node? hh = none →
      ConLecheX86.F2.Prove.Env.nw img2.us hh = 0 := by
  intro hh v hn2 hn0
  cases hw : st1.node? hh with
  | none => exact h2 hh v hn2 hw
  | some w =>
    have hw2 : st2.node? hh = some w := hext.node? hw
    have hwv : w = .n v := by
      rw [hn2] at hw2; exact (Option.some.injEq _ _ ▸ hw2).symm
    subst hwv
    have h0 := h1 hh v hw hn0
    have hlt := name_word_lt_top hok1 hw
    unfold ConLecheX86.F2.Prove.Env.nw ConLecheX86.Prove.Store.u64At
    unfold ConLecheX86.F2.Prove.Env.nw ConLecheX86.Prove.Store.u64At at h0
    rw [hgr.old (hh + 4 + 1) (by ((try simp only [Handle] at *); omega)), hgr.old (hh + 4) (by ((try simp only [Handle] at *); omega))]
    exact h0

end ConLecheX86.F2.Prove.Cap16
