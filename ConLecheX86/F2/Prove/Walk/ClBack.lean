import ConLecheX86.F2.Prove.Walk.ClModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

def OldT (d : Nat) (vs : List Handle) (e : Handle) : Prop := d + vs.length ≤ 65536 ∧ ∀ w ∈ vs, e < w

structure BackW (W : Store → Option (Handle × Store)) (d : Nat) (vs : List Handle) (e : Handle) (st st' : Store) : Prop where
  ext : Ext st st'
  wf : st'.WF
  run : W st' = W st
  old : OldT d vs e → st' = st

abbrev ClBack (d : Nat) (vs : List Handle) (e c : Nat) (st st' : Store) : Prop := BackW (clGoF2 d vs e c) d vs e st st'

abbrev ClBackE (d : Nat) (vs : List Handle) (e c : Nat) (st st' : Store) : Prop := BackW (clEnterF2 d vs e c) d vs e st st'

variable {d : Nat} {vs : List Handle} {st st1 st2 st' : Store} {h : Handle} {c : Nat}

theorem ClBack.refl (hwf : st.WF) : ClBack d vs h c st st := ⟨Ext.refl _, hwf, rfl, fun _ => rfl⟩

theorem ClBack.done (hb : ClBack d vs h c st st') {p : Handle × Store} (hrun : clGoF2 d vs h c st' = some p) : clGoF2 d vs h c st = some p := hb.run ▸ hrun

theorem ClBack.enter (hb : ClBack d vs h c st st') (hd : (st.decodeE h).isSome) (hc : fvCut st h = false) : ClBackE d vs h c st st' := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  refine ⟨hb.ext, hb.wf, ?_, hb.old⟩
  show clEnterF2 d vs h c st' = clEnterF2 d vs h c st
  rw [clEnterF2, clEnterF2, clCut_ext hb.ext hv]
  split
  · rename_i hcut
    unfold clCut at hcut
    rw [hc, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hcut
    rw [hb.old ⟨of_decide_eq_true hcut.1, fun w hw => of_decide_eq_true (hcut.2 w hw)⟩]
  · exact hb.run

theorem clE_rewalk {r : Handle} (hwf : st.WF) (hd : (st.decodeE h).isSome) (hrun : clEnterF2 d vs h c st = some (r, st1)) (hx : Ext st1 st') (hwf' : st'.WF) :
    clEnterF2 d vs h c st' = some (r, st') := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have hg := clE_grows d vs hwf hd hrun
  rw [clEnterF2] at hrun ⊢
  rw [clCut_ext (hg.2.1.trans hx) hv]
  split at hrun
  · rename_i hcut
    rw [ite_eq_left hcut]
    cases hrun; rfl
  · rename_i hcut
    rw [ite_eq_right hcut]
    exact cl_rewalk d vs h c st r st1 hwf hd hrun st' hx hwf'

theorem clE_oldT {r : Handle} (ho : OldT d vs h) (hrun : clEnterF2 d vs h c st = some (r, st1)) : st1 = st := by
  rw [clEnterF2, ite_eq_left (by unfold clCut; rw [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]; exact Or.inr ⟨decide_eq_true ho.1, fun w hw => decide_eq_true (ho.2 w hw)⟩)] at hrun
  cases hrun; rfl

theorem OldT.part {x : Handle} (ho : OldT d vs h) (hx : x < h) : OldT d vs x := ⟨ho.1, fun w hw => Nat.lt_trans hx (ho.2 w hw)⟩

/-! ## The parts -/

namespace ClBack

theorem app1 {f a : Handle} (hv : st.viewE? h = some (.app f a)) (hl : f < h) (hb : ClBackE d vs f c st st') : ClBack d vs h c st st' := by
  refine ⟨hb.ext, hb.wf, ?_, fun ho => hb.old (ho.part hl)⟩
  show clGoF2 d vs h c st' = clGoF2 d vs h c st
  rw [clGoF2, clGoF2, hb.ext.viewE? hv, hv]
  simp only [hb.run]

theorem app2 {f a r1 : Handle} (hv : st.viewE? h = some (.app f a)) (hwf : st.WF) (hd : (st.decodeE f).isSome) (hl1 : f < h) (hl2 : a < h)
    (h1 : clEnterF2 d vs f c st = some (r1, st1)) (hb : ClBackE d vs a c st1 st') : ClBack d vs h c st st' := by
  have g1 := clE_grows d vs hwf hd h1
  refine ⟨g1.2.1.trans hb.ext, hb.wf, ?_, fun ho => (hb.old (ho.part hl2)).trans (clE_oldT (ho.part hl1) h1)⟩
  show clGoF2 d vs h c st' = clGoF2 d vs h c st
  rw [clGoF2, clGoF2, (g1.2.1.trans hb.ext).viewE? hv, hv]
  simp only [h1, clE_rewalk hwf hd h1 hb.ext hb.wf, hb.run]

theorem lam1 {ty b : Handle} (hv : st.viewE? h = some (.lam ty b)) (hl : ty < h) (hb : ClBackE d vs ty c st st') : ClBack d vs h c st st' := by
  refine ⟨hb.ext, hb.wf, ?_, fun ho => hb.old (ho.part hl)⟩
  show clGoF2 d vs h c st' = clGoF2 d vs h c st
  rw [clGoF2, clGoF2, hb.ext.viewE? hv, hv]
  simp only [hb.run]

theorem lam2 {ty b r1 : Handle} (hv : st.viewE? h = some (.lam ty b)) (hwf : st.WF) (hd : (st.decodeE ty).isSome) (hl1 : ty < h) (hl2 : b < h)
    (h1 : clEnterF2 d vs ty c st = some (r1, st1)) (hb : ClBackE d vs b (c + 1) st1 st') : ClBack d vs h c st st' := by
  have g1 := clE_grows d vs hwf hd h1
  refine ⟨g1.2.1.trans hb.ext, hb.wf, ?_, fun ho => (hb.old (ho.part hl2)).trans (clE_oldT (ho.part hl1) h1)⟩
  show clGoF2 d vs h c st' = clGoF2 d vs h c st
  rw [clGoF2, clGoF2, (g1.2.1.trans hb.ext).viewE? hv, hv]
  simp only [h1, clE_rewalk hwf hd h1 hb.ext hb.wf, hb.run]

theorem pi1 {ty b : Handle} (hv : st.viewE? h = some (.forallE ty b)) (hl : ty < h) (hb : ClBackE d vs ty c st st') : ClBack d vs h c st st' := by
  refine ⟨hb.ext, hb.wf, ?_, fun ho => hb.old (ho.part hl)⟩
  show clGoF2 d vs h c st' = clGoF2 d vs h c st
  rw [clGoF2, clGoF2, hb.ext.viewE? hv, hv]
  simp only [hb.run]

theorem pi2 {ty b r1 : Handle} (hv : st.viewE? h = some (.forallE ty b)) (hwf : st.WF) (hd : (st.decodeE ty).isSome) (hl1 : ty < h) (hl2 : b < h)
    (h1 : clEnterF2 d vs ty c st = some (r1, st1)) (hb : ClBackE d vs b (c + 1) st1 st') : ClBack d vs h c st st' := by
  have g1 := clE_grows d vs hwf hd h1
  refine ⟨g1.2.1.trans hb.ext, hb.wf, ?_, fun ho => (hb.old (ho.part hl2)).trans (clE_oldT (ho.part hl1) h1)⟩
  show clGoF2 d vs h c st' = clGoF2 d vs h c st
  rw [clGoF2, clGoF2, (g1.2.1.trans hb.ext).viewE? hv, hv]
  simp only [h1, clE_rewalk hwf hd h1 hb.ext hb.wf, hb.run]

theorem let1 {ty x b : Handle} (hv : st.viewE? h = some (.letE ty x b)) (hl : ty < h) (hb : ClBackE d vs ty c st st') : ClBack d vs h c st st' := by
  refine ⟨hb.ext, hb.wf, ?_, fun ho => hb.old (ho.part hl)⟩
  show clGoF2 d vs h c st' = clGoF2 d vs h c st
  rw [clGoF2, clGoF2, hb.ext.viewE? hv, hv]
  simp only [hb.run]

theorem let2 {ty x b r1 : Handle} (hv : st.viewE? h = some (.letE ty x b)) (hwf : st.WF) (hd : (st.decodeE ty).isSome) (hl1 : ty < h) (hl2 : x < h)
    (h1 : clEnterF2 d vs ty c st = some (r1, st1)) (hb : ClBackE d vs x c st1 st') : ClBack d vs h c st st' := by
  have g1 := clE_grows d vs hwf hd h1
  refine ⟨g1.2.1.trans hb.ext, hb.wf, ?_, fun ho => (hb.old (ho.part hl2)).trans (clE_oldT (ho.part hl1) h1)⟩
  show clGoF2 d vs h c st' = clGoF2 d vs h c st
  rw [clGoF2, clGoF2, (g1.2.1.trans hb.ext).viewE? hv, hv]
  simp only [h1, clE_rewalk hwf hd h1 hb.ext hb.wf, hb.run]

theorem let3 {ty x b r1 r2 : Handle} (hv : st.viewE? h = some (.letE ty x b)) (hwf : st.WF) (hd1 : (st.decodeE ty).isSome) (hd2 : (st.decodeE x).isSome) (hl1 : ty < h) (hl2 : x < h) (hl3 : b < h)
    (h1 : clEnterF2 d vs ty c st = some (r1, st1)) (h2 : clEnterF2 d vs x c st1 = some (r2, st2)) (hb : ClBackE d vs b (c + 1) st2 st') : ClBack d vs h c st st' := by
  have g1 := clE_grows d vs hwf hd1 h1
  have hd2' := isSome_ext g1.2.1 hd2
  have g2 := clE_grows d vs g1.1 hd2' h2
  have hx := (g1.2.1.trans g2.2.1).trans hb.ext
  refine ⟨hx, hb.wf, ?_, fun ho => ((hb.old (ho.part hl3)).trans (clE_oldT (ho.part hl2) h2)).trans (clE_oldT (ho.part hl1) h1)⟩
  show clGoF2 d vs h c st' = clGoF2 d vs h c st
  rw [clGoF2, clGoF2, hx.viewE? hv, hv]
  simp only [h1, h2, clE_rewalk hwf hd1 h1 (g2.2.1.trans hb.ext) hb.wf, clE_rewalk g1.1 hd2' h2 hb.ext hb.wf, hb.run]

theorem proj1 {sn i e : Handle} (hv : st.viewE? h = some (.proj sn i e)) (hl : e < h) (hb : ClBackE d vs e c st st') : ClBack d vs h c st st' := by
  refine ⟨hb.ext, hb.wf, ?_, fun ho => hb.old (ho.part hl)⟩
  show clGoF2 d vs h c st' = clGoF2 d vs h c st
  rw [clGoF2, clGoF2, hb.ext.viewE? hv, hv]
  simp only [hb.run]

end ClBack

end ConLecheX86.F2.Prove.Walk
