import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.RfvBC
import ConLecheX86.F2.Roots.Prove.F11.HoleMStable
import ConLecheX86.Prove.F11.HoleMStable
import ConLecheX86.F2.Prove.F11.FvAtMStable
import ConLecheX86.F2.Prove.F11.HoleMStable

open Kraken.X64

open Kraken.X64
namespace ConLecheX86.F2.Prove.F11.RfvB.HoleM

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Replace.RfvAux
open ConLecheX86.Prove.F11.Rfv.HoleM (Gr Gr.refl Gr.le Gr.trans Gr.antisymm bind_gr map_gr bind_split map_split)
section Guards

variable {f : FvMap} {h : Handle} {s : Store} {p : Handle × Store}

end Guards

/-- **The memo invariant of kind 10 moves along `Ext`** (every level of the top map). -/
theorem rfvP_mono {F : FvMap} {st st2 : Store} (hw : st.WF2) (hx : Ext st st2) (hw2 : st2.WF2) :
    ∀ key res, RfvP F st key res → RfvP F st2 key res :=
  fun _ _ hp h n hh hn hk => ConLecheX86.F2.Prove.F11.Rfv.HoleM.stable_mono (hp h n hh hn hk) hw hx hw2

end ConLecheX86.F2.Prove.F11.RfvB.HoleM
