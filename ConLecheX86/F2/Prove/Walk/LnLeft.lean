import ConLecheX86.F2.Prove.Walk.LiftGoModel
import ConLecheX86.F2.Prove.Walk.LiftGoStep
import ConLecheX86.F2.Prove.Walk.InstRevStable

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Ln
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LiftGo (lwE_cut lwE_go lwE_grows')

structure LnLeft (amount : Nat) (h : Handle) (c : Nat) (st stp : Store) : Prop where
  wf : stp.WF
  ext : Ext st stp
  run : lw amount h c stp = lw amount h c st

theorem LnLeft.refl {amount : Nat} {h : Handle} {c : Nat} {st : Store} (hw : st.WF) : LnLeft amount h c st st := ⟨hw, Ext.refl _, rfl⟩

variable {amount : Nat}

theorem LnLeft.enter {x : Handle} {c : Nat} {st stp : Store} (h : LnLeft amount x c st stp) (hc : lbrCut st x c = false) (hd : (st.decodeE x).isSome) :
    lwE amount x c stp = lwE amount x c st := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [lwE_go (by rw [ConLecheX86.F2.Prove.Walk.lbrCut_ext h.ext hE]; exact hc), lwE_go hc]; exact h.run

theorem lwE_again {x : Handle} {c : Nat} {st st1 stp : Store} {r : Handle} (hwf : st.WF) (hd : (st.decodeE x).isSome) (hrun : lwE amount x c st = some (r, st1)) (hwt : stp.WF) (hx : Ext st1 stp) :
    lwE amount x c stp = some (r, stp) := by
  obtain ⟨-, hx1, -⟩ := lwE_grows' hwf hd hrun
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  have hcut := ConLecheX86.F2.Prove.Walk.lbrCut_ext (Ext.trans hx1 hx) hE c
  cases hc : lbrCut st x c with
  | true =>
    rw [lwE_cut hc] at hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrun)
    exact lwE_cut (hcut.trans hc)
  | false =>
    rw [lwE_go hc] at hrun
    rw [lwE_go (hcut.trans hc)]
    exact lw_rewalk amount x c st r st1 hwf hd hrun stp hx hwt

section
variable {st st1 st2 stp : Store} {h f a ty v b e f' ty' v' : Handle} {c : Nat}

theorem left_app1 (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h) (hc : lbrCut st f c = false) (hd : (st.decodeE f).isSome) (hl : LnLeft amount f c st stp) : LnLeft amount h c st stp := by
  refine ⟨hl.wf, hl.ext, ?_⟩
  have hv' := hl.ext.viewE? hv
  have e := hl.enter hc hd
  conv => lhs; rw [lw]
  conv => rhs; rw [lw]
  simp only [hv, hv', dif_pos hf, dif_pos ha, e]

theorem left_app2 (hwf : st.WF) (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h) (hd : (st.decodeE f).isSome) (h1 : lwE amount f c st = some (f', st1)) (hc : lbrCut st1 a c = false)
    (hda : (st1.decodeE a).isSome) (hl : LnLeft amount a c st1 stp) : LnLeft amount h c st stp := by
  have hx1 := (lwE_grows' hwf hd h1).2.1
  refine ⟨hl.wf, Ext.trans hx1 hl.ext, ?_⟩
  have hv' := (Ext.trans hx1 hl.ext).viewE? hv
  have e1 := lwE_again hwf hd h1 hl.wf hl.ext
  have e2 := hl.enter hc hda
  conv => lhs; rw [lw]
  conv => rhs; rw [lw]
  simp only [hv, hv', dif_pos hf, dif_pos ha, e1, h1, e2]

theorem left_bin1 (hv : st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hc : lbrCut st ty c = false) (hd : (st.decodeE ty).isSome)
    (hl : LnLeft amount ty c st stp) : LnLeft amount h c st stp := by
  refine ⟨hl.wf, hl.ext, ?_⟩
  have e := hl.enter hc hd
  rcases hv with hv | hv <;>
  · have hv' := hl.ext.viewE? hv
    conv => lhs; rw [lw]
    conv => rhs; rw [lw]
    simp only [hv, hv', dif_pos ht, dif_pos hb, e]

theorem left_bin2 (hwf : st.WF) (hv : st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hcl : c < satLbr) (hd : (st.decodeE ty).isSome)
    (h1 : lwE amount ty c st = some (ty', st1)) (hc : lbrCut st1 b (c + 1) = false) (hdb : (st1.decodeE b).isSome) (hl : LnLeft amount b (c + 1) st1 stp) : LnLeft amount h c st stp := by
  have hx1 := (lwE_grows' hwf hd h1).2.1
  refine ⟨hl.wf, Ext.trans hx1 hl.ext, ?_⟩
  have e1 := lwE_again hwf hd h1 hl.wf hl.ext
  have e2 := hl.enter hc hdb
  rcases hv with hv | hv <;>
  · have hv' := (Ext.trans hx1 hl.ext).viewE? hv
    conv => lhs; rw [lw]
    conv => rhs; rw [lw]
    simp only [hv, hv', dif_pos ht, dif_pos hb, if_pos hcl, e1, h1, e2]

theorem left_bin_at (hwf : st.WF) (hv : st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hd : (st.decodeE ty).isSome)
    (h1 : lwE amount ty c st = some (ty', st1)) : LnLeft amount h c st st1 := by
  obtain ⟨hwf1, hx1, -⟩ := lwE_grows' hwf hd h1
  refine ⟨hwf1, hx1, ?_⟩
  have e1 := lwE_again hwf hd h1 hwf1 (Ext.refl _)
  rcases hv with hv | hv <;>
  · have hv' := hx1.viewE? hv
    conv => lhs; rw [lw]
    conv => rhs; rw [lw]
    simp only [hv, hv', dif_pos ht, dif_pos hb, e1, h1]

theorem bin_kids (hwf : st.WF) (hv : st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)) : ty < h ∧ b < h ∧ (st.decodeE ty).isSome ∧ (st.decodeE b).isSome := by
  rcases hv with hv | hv
  · have hk := ConLecheX86.Prove.Walk.LiftGo.kids_lt hwf hv
    exact ⟨hk ty (by simp [Node.kids]), hk b (by simp [Node.kids]), ConLecheX86.Prove.Walk.kids_lam hwf hv⟩
  · have hk := ConLecheX86.Prove.Walk.LiftGo.kids_lt hwf hv
    exact ⟨hk ty (by simp [Node.kids]), hk b (by simp [Node.kids]), ConLecheX86.Prove.Walk.kids_forallE hwf hv⟩

theorem left_let1 (hv : st.viewE? h = some (.letE ty v b)) (ht : ty < h) (hw : v < h) (hb : b < h) (hc : lbrCut st ty c = false) (hd : (st.decodeE ty).isSome) (hl : LnLeft amount ty c st stp) :
    LnLeft amount h c st stp := by
  refine ⟨hl.wf, hl.ext, ?_⟩
  have hv' := hl.ext.viewE? hv
  have e := hl.enter hc hd
  conv => lhs; rw [lw]
  conv => rhs; rw [lw]
  simp only [hv, hv', dif_pos ht, dif_pos hw, dif_pos hb, e]

theorem left_let2 (hwf : st.WF) (hv : st.viewE? h = some (.letE ty v b)) (ht : ty < h) (hw : v < h) (hb : b < h) (hd : (st.decodeE ty).isSome) (h1 : lwE amount ty c st = some (ty', st1))
    (hc : lbrCut st1 v c = false) (hdv : (st1.decodeE v).isSome) (hl : LnLeft amount v c st1 stp) : LnLeft amount h c st stp := by
  have hx1 := (lwE_grows' hwf hd h1).2.1
  refine ⟨hl.wf, Ext.trans hx1 hl.ext, ?_⟩
  have hv' := (Ext.trans hx1 hl.ext).viewE? hv
  have e1 := lwE_again hwf hd h1 hl.wf hl.ext
  have e2 := hl.enter hc hdv
  conv => lhs; rw [lw]
  conv => rhs; rw [lw]
  simp only [hv, hv', dif_pos ht, dif_pos hw, dif_pos hb, e1, h1, e2]

theorem left_let3 (hwf : st.WF) (hv : st.viewE? h = some (.letE ty v b)) (ht : ty < h) (hw : v < h) (hb : b < h) (hcl : c < satLbr) (hd : (st.decodeE ty).isSome)
    (h1 : lwE amount ty c st = some (ty', st1)) (hdv : (st1.decodeE v).isSome) (h2 : lwE amount v c st1 = some (v', st2)) (hc : lbrCut st2 b (c + 1) = false) (hdb : (st2.decodeE b).isSome)
    (hl : LnLeft amount b (c + 1) st2 stp) : LnLeft amount h c st stp := by
  obtain ⟨hwf1, hx1, -⟩ := lwE_grows' hwf hd h1
  have hx2 := (lwE_grows' hwf1 hdv h2).2.1
  refine ⟨hl.wf, Ext.trans hx1 (Ext.trans hx2 hl.ext), ?_⟩
  have hv' := (Ext.trans hx1 (Ext.trans hx2 hl.ext)).viewE? hv
  have e1 := lwE_again hwf hd h1 hl.wf (Ext.trans hx2 hl.ext)
  have e2 := lwE_again hwf1 hdv h2 hl.wf hl.ext
  have e3 := hl.enter hc hdb
  conv => lhs; rw [lw]
  conv => rhs; rw [lw]
  simp only [hv, hv', dif_pos ht, dif_pos hw, dif_pos hb, if_pos hcl, e1, h1, e2, h2, e3]

theorem left_let_at (hwf : st.WF) (hv : st.viewE? h = some (.letE ty v b)) (ht : ty < h) (hw : v < h) (hb : b < h) (hd : (st.decodeE ty).isSome)
    (h1 : lwE amount ty c st = some (ty', st1)) (hdv : (st1.decodeE v).isSome) (h2 : lwE amount v c st1 = some (v', st2)) : LnLeft amount h c st st2 := by
  obtain ⟨hwf1, hx1, -⟩ := lwE_grows' hwf hd h1
  obtain ⟨hwf2, hx2, -⟩ := lwE_grows' hwf1 hdv h2
  refine ⟨hwf2, Ext.trans hx1 hx2, ?_⟩
  have hv' := (Ext.trans hx1 hx2).viewE? hv
  have e1 := lwE_again hwf hd h1 hwf2 hx2
  have e2 := lwE_again hwf1 hdv h2 hwf2 (Ext.refl _)
  conv => lhs; rw [lw]
  conv => rhs; rw [lw]
  simp only [hv, hv', dif_pos ht, dif_pos hw, dif_pos hb, e1, h1, e2, h2]

theorem left_proj {sn : Handle} {i : Nat} (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) (hc : lbrCut st e c = false) (hd : (st.decodeE e).isSome) (hl : LnLeft amount e c st stp) :
    LnLeft amount h c st stp := by
  refine ⟨hl.wf, hl.ext, ?_⟩
  have hv' := hl.ext.viewE? hv
  have e1 := hl.enter hc hd
  conv => lhs; rw [lw]
  conv => rhs; rw [lw]
  simp only [hv, hv', dif_pos he, e1]

end

end ConLecheX86.F2.Prove.Walk.Ln
