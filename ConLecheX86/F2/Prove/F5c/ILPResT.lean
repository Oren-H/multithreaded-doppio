import ConLecheX86.F2.Prove.F5c.LPModelG
import ConLecheX86.F2.Prove.F5c.ILPLitsT

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F5c

open ConLecheX86.Prove.F5c (LvOK)
open ConLecheX86.Prove.F5c.CtAt.Facts (LitEq)

theorem ilpResT {st st1 : Store} {ks us : List Handle} {e r : Handle} (hwf : st.WF2) (hl : LvOK ks us st = true)
    (hd : (st.decodeE e).isSome) (h : instLPWTF2 memoAlways st ks us e = some (r, st1)) :
    st1.WF2 ∧ Ext st st1 ∧ LitEq st st1 ∧ (st1.decodeE r).isSome ∧ 0 < r ∧ r < 2 ^ 32 := by
  obtain ⟨w1, x1, d1⟩ := instLPWTF2_grows hwf hl hd h
  obtain ⟨v, hv⟩ := live_of_decodeE d1
  have hb := handle_bounds w1.toWF hv
  exact ⟨w1, x1, instLPWTF2_lits h, d1, hb.1, hb.2⟩

end ConLecheX86.F2.Prove.F5c
namespace ConLecheX86.F2.Compose.Bridge.L57

theorem ilp_grows {st st1 : Store} {ks us : List Handle} {e r : Handle} (hwf : st.WF2)
    (hl : ConLecheX86.Prove.F5c.LvOK ks us st = true) (hd : (st.decodeE e).isSome)
    (h : instLPWTF2 memoAlways st ks us e = some (r, st1)) :
    st1.WF2 ∧ Ext st st1 ∧ (st1.decodeE r).isSome :=
  ConLecheX86.F2.Prove.F5c.instLPWTF2_grows hwf hl hd h

end ConLecheX86.F2.Compose.Bridge.L57

namespace ConLecheX86.F2.Prove.F5c.Lift.Ilp

open ConLecheX86.Prove.F5c (LvOK)

theorem walk_facts {st st' : Store} {ksL vsL : List Handle} {h r : Handle} (hwf : st.WF2)
    (hl : LvOK ksL vsL st = true) (hd : (st.decodeE h).isSome)
    (hrun : instLPWTF2 memoAlways st ksL vsL h = some (r, st')) : st.Ext st' ∧ (st'.decodeE r).isSome :=
  ⟨(ConLecheX86.F2.Prove.F5c.instLPWTF2_grows hwf hl hd hrun).2.1,
    (ConLecheX86.F2.Prove.F5c.instLPWTF2_grows hwf hl hd hrun).2.2⟩

end ConLecheX86.F2.Prove.F5c.Lift.Ilp
