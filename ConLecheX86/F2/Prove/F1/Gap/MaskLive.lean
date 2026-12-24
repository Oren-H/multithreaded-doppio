import ConLecheX86.F2.Prove.F1.Gap.Law
import ConLecheX86.F2.Prove.F1.MaskLive

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Link.Parse (AllDec)
open ConLecheX86.Prove.F1.Apply (IdImg)
open ConLecheX86.F2.Prove.F1.Masks (Live)

namespace ConLecheX86.F2.Prove.F1.Gap

variable {a : Array Handle} {r : IdRen} {cells : List (BitVec 32)} {n cap : Nat} {g : Bool} {st : Store}

theorem KindOK.live_cellsE (h : KindOK a r cells n cap g) (hd : AllDec st.decodeE a) : Live st cells := .ofE (fun _ hne => h.look_mem hne) hd

theorem KindOK.live_cellsL (h : KindOK a r cells n cap g) (hd : AllDec st.decodeL a) : Live st cells := .ofL (fun _ hne => h.look_mem hne) hd

variable {p : PState} {m : RenMap} {img : StoreImg2} {ids : IdImg}

/-- **Every bound expression id is a node.** -/
theorem GapOK.live_ex (h : GapOK p m img ids g) : Live p.st ids.ex.cells := h.ex.live_cellsE h.exDec

/-- **Every bound level id is a node.** -/
theorem GapOK.live_lv (h : GapOK p m img ids g) : Live p.st ids.lv.cells := h.lv.live_cellsL h.lvDec

end ConLecheX86.F2.Prove.F1.Gap
