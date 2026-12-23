import ConLecheX86.FlushCone.Cap16.FlushZero
import ConLecheX86.Prove.F9.ClCheckCapRetopGaps

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.Env (EnvImg)
open ConLecheX86.Prove.F7 (EnvOKW)
open ConLecheX86.Prove.F9.IfaceWhole (St fvW)
open ConLecheX86.Prove.Cap16.PartZero (zeroSt)

namespace ConLecheX86.Prove.Cap16.EnvRetop207

variable [XHost]

/-- **The store after the zero step is the retop of the store before it**, at the top `Z` and the capacity
`A`: `zeroSt` restricts the store to the handles below its own top and sets the two numbers, and changes
nothing else of the store. -/
theorem store_zeroSt (Z A : Nat) (σ : St) :
    (zeroSt Z A σ).core.store
      = σ.core.store.restrict (fun h => decide (h < σ.core.store.top)) Z A := rfl

theorem fvW_zeroSt (Z A : Nat) (σ : St) : fvW (zeroSt Z A σ) = fvW σ := rfl

theorem envOKW_zeroSt {σ : St} {img img' : ConLecheX86.Prove.Store.StoreImg} {e : EnvImg}
    (h : EnvOKW (fvW σ) σ.core.store img e) (hwf : σ.core.store.WF) (Z A : Nat)
    (hag : ∀ (j : Nat) (d : BitVec 64), j < σ.core.store.top → img'.ws.getD j d = img.ws.getD j d) :
    EnvOKW (fvW (zeroSt Z A σ)) (zeroSt Z A σ).core.store img' e := by
  rw [fvW_zeroSt, store_zeroSt]
  exact ConLecheX86.Prove.F9.ClCheckCap.envOKW_retop h hwf Z A hag

/-- **The well-known names still decode after the retop.** -/
theorem wkOK_retop {st : Store} {wk : Wk} (h : WkOK st wk) (hwf : st.WF) (t c : Nat) :
    WkOK (st.restrict (fun h => decide (h < st.top)) t c) wk :=
  fun k => (ConLecheX86.Link.retop_decodeN hwf t c (wk.get k)).trans (h k)

/-- **A handle and a ghost value still agree after the retop**, in each of the six arms of `Dec`. -/
theorem dec_retop {st : Store} (hwf : st.WF) (t c : Nat) {h : Handle} {v : ConLecheX86.Link.BV}
    (hd : ConLecheX86.Link.Dec st h v) :
    ConLecheX86.Link.Dec (st.restrict (fun h => decide (h < st.top)) t c) h v := by
  cases v with
  | s x =>
    exact (ConLecheX86.Link.decodeS_congr (K := fun _ => true)
      (fun g _ => ConLecheX86.Link.retop_node? hwf t c g) rfl).trans hd
  | n x => exact (ConLecheX86.Link.retop_decodeN hwf t c h).trans hd
  | l x => exact (ConLecheX86.Link.retop_decodeL hwf t c h).trans hd
  | ls x => exact (ConLecheX86.Link.retop_decodeLs hwf t c h).trans hd
  | e x => exact (ConLecheX86.Link.retop_decodeE hwf t c h).trans hd
  | r x => exact hd

/-- **The pinned slots still stand for their values after the retop.** -/
theorem pinsOK_retop {st : Store} {hs : List (BitVec 32)}
    (h : ConLecheX86.Prove.F9.Pin.PinsOK st hs) (hwf : st.WF) (t c : Nat) :
    ConLecheX86.Prove.F9.Pin.PinsOK (st.restrict (fun h => decide (h < st.top)) t c) hs :=
  ⟨h.1, fun i v hv => dec_retop hwf t c (h.2 i v hv)⟩

/-- **The H area at the state after the zero step.** -/
theorem hOKW_zeroSt {σ : St} {hs : List (BitVec 32)}
    (h : ConLecheX86.Prove.View.hOKW (fvW σ) σ.core.store hs) (hwf : σ.core.store.WF) (Z A : Nat) :
    ConLecheX86.Prove.View.hOKW (fvW (zeroSt Z A σ)) (zeroSt Z A σ).core.store hs := by
  rw [fvW_zeroSt, store_zeroSt]
  exact ⟨h.wk, wkOK_retop h.wkOK hwf Z A, pinsOK_retop h.bi hwf Z A⟩

end ConLecheX86.Prove.Cap16.EnvRetop207
