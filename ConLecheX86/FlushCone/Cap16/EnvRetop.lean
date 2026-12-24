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

/-- The same for a pinned slot, whose variables are read where nothing is open. -/
theorem decAt_retop {st : Store} (hwf : st.WF) (t c : Nat) {h : Handle} {v : ConLecheX86.Link.BV}
    (hd : ConLecheX86.Prove.F9.Pin.DecAt st h v) :
    ConLecheX86.Prove.F9.Pin.DecAt (st.restrict (fun h => decide (h < st.top)) t c) h v := by
  unfold ConLecheX86.Prove.F9.Pin.DecAt at hd ⊢
  split at hd
  · exact dec_retop hwf t c hd
  · exact dec_retop (st := st.withCtx []) (ConLecheX86.Link.wf_withCtx hwf []) t c hd

/-- **The pinned slots still stand for their values after the retop.** -/
theorem pinsOK_retop {st : Store} {hs : List (BitVec 32)}
    (h : ConLecheX86.Prove.F9.Pin.PinsOK st hs) (hwf : st.WF) (t c : Nat) :
    ConLecheX86.Prove.F9.Pin.PinsOK (st.restrict (fun h => decide (h < st.top)) t c) hs :=
  ⟨h.1, fun i v hv => decAt_retop hwf t c (h.2 i v hv)⟩

end ConLecheX86.Prove.Cap16.EnvRetop207
