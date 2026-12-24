import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.GoMCuts

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.Walk.GoM (binNode)

variable {args : Array Handle} {n k : Nat}

structure Left (args : Array Handle) (n k : Nat) (c : Handle) (d : Nat) (st stp : Store) : Prop where
  wf : stp.WF
  ext : Ext st stp
  run : instRevGoF2 memoNever args n k c d { st := stp } = instRevGoF2 memoNever args n k c d { st := st }

theorem Left.refl {c : Handle} {d : Nat} {st : Store} (h : st.WF) : Left args n k c d st st := ⟨h, Ext.refl _, rfl⟩

theorem Left.enter {c : Handle} {d : Nat} {st stp : Store} {E : Expr} (h : Left args n k c d st stp) (hc : lbrCut st c d = false) (hd : st.decodeE c = some E) :
    instRevEnterF2 memoNever args n k c d { st := stp } = instRevEnterF2 memoNever args n k c d { st := st } := by
  rw [enter_go (by rw [lbrCut_ext h.ext hd]; exact hc), enter_go hc]; exact h.run

theorem enter_left {As : Array Expr} (hn : n ≤ args.size) (hkn : k ≤ n) {c : Handle} {d : Nat} {st st1 stp : Store} {E : Expr} {r : Handle} (hwf : st.WF) (ha : ArgsDec st args As)
    (hd : st.decodeE c = some E) (hrun : instRevEnterF2 memoNever args n k c d { st := st } = some (r, { st := st1 })) (hwt : stp.WF) (hx : Ext st1 stp) :
    instRevEnterF2 memoNever args n k c d { st := stp } = some (r, { st := stp }) :=
  (enter_stable (instRevGo_stable hn k hkn c) (instRevGo_specF2 (useMemo := memoNever) hn k hkn c) (s := { st := st }) ⟨hwf, ha, MemoOK.empty _ _⟩ hd hrun).2 { st := stp } hwt hx

section
variable {As : Array Expr} {st st1 st2 stp : Store} {h ty v b e ty' v' : Handle} {d : Nat} {T W B : Expr}

theorem left_bin1 {lam : Bool} (hv : st.viewE? h = some (binNode lam ty b)) (ht : ty < h) (hb : b < h) (hdl : d < satLbr) (hc : lbrCut st ty d = false) (hd : st.decodeE ty = some T)
    (hl : Left args n k ty d st stp) : Left args n k h d st stp := by
  refine ⟨hl.wf, hl.ext, ?_⟩
  have hv' := hl.ext.viewE? hv
  have e := hl.enter hc hd
  cases lam <;>
  · simp only [binNode, Bool.false_eq_true, ite_false, ite_true] at hv hv'
    conv => lhs; rw [instRevGoF2]
    conv => rhs; rw [instRevGoF2]
    simp only [hv, hv', dif_pos ht, dif_pos hb, ite_eq_left hdl, withMemo_never, e]

theorem left_bin2 {lam : Bool} (hn : n ≤ args.size) (hkn : k ≤ n) (hwf : st.WF) (ha : ArgsDec st args As) (hv : st.viewE? h = some (binNode lam ty b)) (ht : ty < h) (hb : b < h) (hdl : d < satLbr)
    (hd : st.decodeE ty = some T) (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 })) (hc : lbrCut st1 b (d + 1) = false) (hdb : st1.decodeE b = some B)
    (hl : Left args n k b (d + 1) st1 stp) : Left args n k h d st stp := by
  have hx1 := (enter_specE hn hkn hwf ha hd h1).2.1
  refine ⟨hl.wf, Ext.trans hx1 hl.ext, ?_⟩
  have hv' := (Ext.trans hx1 hl.ext).viewE? hv
  have e1 := enter_left hn hkn hwf ha hd h1 hl.wf hl.ext
  have e2 := hl.enter hc hdb
  cases lam <;>
  · simp only [binNode, Bool.false_eq_true, ite_false, ite_true] at hv hv'
    conv => lhs; rw [instRevGoF2]
    conv => rhs; rw [instRevGoF2]
    simp only [hv, hv', dif_pos ht, dif_pos hb, ite_eq_left hdl, withMemo_never, e1, h1, e2]

theorem left_let1 (hv : st.viewE? h = some (.letE ty v b)) (ht : ty < h) (hw : v < h) (hb : b < h) (hdl : d < satLbr) (hc : lbrCut st ty d = false) (hd : st.decodeE ty = some T)
    (hl : Left args n k ty d st stp) : Left args n k h d st stp := by
  refine ⟨hl.wf, hl.ext, ?_⟩
  have hv' := hl.ext.viewE? hv
  have e := hl.enter hc hd
  conv => lhs; rw [instRevGoF2]
  conv => rhs; rw [instRevGoF2]
  simp only [hv, hv', dif_pos ht, dif_pos hw, dif_pos hb, ite_eq_left hdl, withMemo_never, e]

theorem left_let2 (hn : n ≤ args.size) (hkn : k ≤ n) (hwf : st.WF) (ha : ArgsDec st args As) (hv : st.viewE? h = some (.letE ty v b)) (ht : ty < h) (hw : v < h) (hb : b < h) (hdl : d < satLbr)
    (hd : st.decodeE ty = some T) (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 })) (hc : lbrCut st1 v d = false) (hdv : st1.decodeE v = some W)
    (hl : Left args n k v d st1 stp) : Left args n k h d st stp := by
  have hx1 := (enter_specE hn hkn hwf ha hd h1).2.1
  refine ⟨hl.wf, Ext.trans hx1 hl.ext, ?_⟩
  have hv' := (Ext.trans hx1 hl.ext).viewE? hv
  have e1 := enter_left hn hkn hwf ha hd h1 hl.wf hl.ext
  have e2 := hl.enter hc hdv
  conv => lhs; rw [instRevGoF2]
  conv => rhs; rw [instRevGoF2]
  simp only [hv, hv', dif_pos ht, dif_pos hw, dif_pos hb, ite_eq_left hdl, withMemo_never, e1, h1, e2]

theorem left_let3 (hn : n ≤ args.size) (hkn : k ≤ n) (hwf : st.WF) (ha : ArgsDec st args As) (hv : st.viewE? h = some (.letE ty v b)) (ht : ty < h) (hw : v < h) (hb : b < h) (hdl : d < satLbr)
    (hd : st.decodeE ty = some T) (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 })) (hdv : st1.decodeE v = some W)
    (h2 : instRevEnterF2 memoNever args n k v d { st := st1 } = some (v', { st := st2 })) (hc : lbrCut st2 b (d + 1) = false) (hdb : st2.decodeE b = some B)
    (hl : Left args n k b (d + 1) st2 stp) : Left args n k h d st stp := by
  obtain ⟨hwf1, hx1, ha1, -⟩ := enter_specE hn hkn hwf ha hd h1
  have hx2 := (enter_specE hn hkn hwf1 ha1 hdv h2).2.1
  refine ⟨hl.wf, Ext.trans hx1 (Ext.trans hx2 hl.ext), ?_⟩
  have hv' := (Ext.trans hx1 (Ext.trans hx2 hl.ext)).viewE? hv
  have e1 := enter_left hn hkn hwf ha hd h1 hl.wf (Ext.trans hx2 hl.ext)
  have e2 := enter_left hn hkn hwf1 ha1 hdv h2 hl.wf hl.ext
  have e3 := hl.enter hc hdb
  conv => lhs; rw [instRevGoF2]
  conv => rhs; rw [instRevGoF2]
  simp only [hv, hv', dif_pos ht, dif_pos hw, dif_pos hb, ite_eq_left hdl, withMemo_never, e1, h1, e2, h2, e3]

theorem left_app1 {f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h) (hc : lbrCut st f d = false) (hd : st.decodeE f = some T) (hl : Left args n k f d st stp) :
    Left args n k h d st stp := by
  refine ⟨hl.wf, hl.ext, ?_⟩
  have hv' := hl.ext.viewE? hv
  have e1 := hl.enter hc hd
  conv => lhs; rw [instRevGoF2]
  conv => rhs; rw [instRevGoF2]
  simp only [hv, hv', dif_pos hf, dif_pos ha, withMemo_never, e1]

theorem left_app2 {f a f' : Handle} (hn : n ≤ args.size) (hkn : k ≤ n) (hwf : st.WF) (ha : ArgsDec st args As) (hv : st.viewE? h = some (.app f a)) (hf : f < h) (hb : a < h)
    (hd : st.decodeE f = some T) (h1 : instRevEnterF2 memoNever args n k f d { st := st } = some (f', { st := st1 })) (hc : lbrCut st1 a d = false) (hda : st1.decodeE a = some B)
    (hl : Left args n k a d st1 stp) : Left args n k h d st stp := by
  have hx1 := (enter_specE hn hkn hwf ha hd h1).2.1
  refine ⟨hl.wf, Ext.trans hx1 hl.ext, ?_⟩
  have hv' := (Ext.trans hx1 hl.ext).viewE? hv
  have e1 := enter_left hn hkn hwf ha hd h1 hl.wf hl.ext
  have e2 := hl.enter hc hda
  conv => lhs; rw [instRevGoF2]
  conv => rhs; rw [instRevGoF2]
  simp only [hv, hv', dif_pos hf, dif_pos hb, withMemo_never, e1, h1, e2]

theorem left_proj {sn : Handle} {i : Nat} (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) (hc : lbrCut st e d = false) (hd : st.decodeE e = some T) (hl : Left args n k e d st stp) :
    Left args n k h d st stp := by
  refine ⟨hl.wf, hl.ext, ?_⟩
  have hv' := hl.ext.viewE? hv
  have e1 := hl.enter hc hd
  conv => lhs; rw [instRevGoF2]
  conv => rhs; rw [instRevGoF2]
  simp only [hv, hv', dif_pos he, withMemo_never, e1]

end

end ConLecheX86.F2.Prove.Walk
