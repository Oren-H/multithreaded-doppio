import ConLecheX86.Prove.F11.Iota.LvlEqCuts
import ConLecheX86.Prove.Lvl.EquivC
import ConLecheX86.Prove.F11.Iota.LvlEqSort

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F7.Arm

namespace ConLecheX86.Prove.F11.Iota.LvlEq

variable [XHost] (V : KView)

omit [XHost] in
theorem const_dls {st : Store} (hwf : st.WF) {h n us : Handle} (hv : st.viewE? h = some (.const n us)) :
    (st.decodeLs us).isSome := by
  have hn := ConLecheX86.Prove.F11.WalkPureAux.node_of_viewE hv
  have hk := hwf.kids_lt hn
  have hd : (st.decodeE h).isSome := hwf.decodes_of_node hn
  rw [ConLecheX86.Link.decodeE_view_lt hv hk] at hd
  simp only [ConLecheX86.Link.opt2_isSome, Bool.and_eq_true] at hd
  exact hd.2

end ConLecheX86.Prove.F11.Iota.LvlEq
