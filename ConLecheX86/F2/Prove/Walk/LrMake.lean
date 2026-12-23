import ConLecheX86.F2.Prove.Walk.LrKid
import ConLecheX86.F2.Prove.Walk.GoMAppT

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (binNode mkB)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

/-- The walk's answer on the visited node, which stands. -/
def GoDone (x : LrArgs V Λ) (t : MachineData) (r : Handle) (st' : Store) : Prop :=
  go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t) x.st = some (r, st') ∧
    Fix (go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t)) st' r

/-- The children of the visited node are older. -/
theorem kids_lt {x : LrArgs V Λ} {t : MachineData} (hdec : x.st.decodeE (hOf t) = some x.E) :
    (∀ {f a}, x.st.viewE? (hOf t) = some (.app f a) → f < hOf t ∧ a < hOf t) ∧
    (∀ {lam ty b}, x.st.viewE? (hOf t) = some (binNode lam ty b) → ty < hOf t ∧ b < hOf t) ∧
    (∀ {u v b}, x.st.viewE? (hOf t) = some (.letE u v b) → u < hOf t ∧ v < hOf t ∧ b < hOf t) ∧
    (∀ {sn i e}, x.st.viewE? (hOf t) = some (.proj sn i e) → e < hOf t) := by
  refine ⟨fun h => ?_, fun {lam ty b} h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2, -⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_app hdec h; exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_bin hdec h; exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, h3, -⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_letE hdec h; exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, -⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_proj hdec h; exact h1

variable {x : LrArgs V Λ} {t : MachineData} {B S : BitVec 64}

theorem grown_of {st st' : Store} (h : st.WF2) (h' : st'.WF2) (hx : Ext st st') : ConLecheX86.Hand.Lx.Grown st st' :=
  ⟨h, h', hx⟩

/-- **An application**, from the join behind its argument. -/
theorem app_done {κ : Kd} {st : Store} {c : LSt V Λ} {r : Handle} (hdec : x.st.decodeE (hOf t) = some x.E)
    (hd : Done x t st κ .a) (hA : Ans x B S κ st c r) {r3 : Handle} {st3 : Store}
    (hm : c.st.mkApp2 κ.rb.toNat r = some (r3, st3)) (hw : st3.WF2) (hx : Ext c.st st3) : GoDone x t r3 st3 := by
  obtain ⟨f, f', hv, rfl, hκd, hf1, hf2, -⟩ := hd
  obtain ⟨hfl, hal⟩ := (kids_lt hdec).1 hv
  have hrun := hA.run
  have hfix := hA.fix
  rw [hκd] at hrun hfix
  have g1 := grown_of hA.wf hA.ok.ok.wf2 hA.ext
  have g2 := grown_of hA.ok.ok.wf2 hw hx
  refine ⟨by rw [go_app hv hfl hal hf1 hrun]; exact hm, ?_⟩
  exact fix_app hA.ok.ok.wf hv hfl hal (Ext.trans hA.ok.ext hx) ((hf2.grow g1).grow g2) (hfix.grow g2) hm

/-- **A binder**, from the join behind its body. -/
theorem bin_done {κ : Kd} {st : Store} {c : LSt V Λ} {r : Handle} (hdec : x.st.decodeE (hOf t) = some x.E)
    (hd : Done x t st κ .b) (hA : Ans x B S κ st c r) :
    ∃ lam ty, x.st.viewE? (hOf t) = some (binNode lam ty κ.c) ∧ (c.st.decodeE (κ.w0.setWidth 32).toNat).isSome ∧
      ∀ {r3 st3}, mkB lam c.st (κ.w0.setWidth 32).toNat r = some (r3, st3) → st3.WF2 → Ext c.st st3 → GoDone x t r3 st3 := by
  obtain ⟨lam, ty, ty', hv, -, hκd, -, rfl, hf1, hf2, hf3⟩ := hd
  obtain ⟨htl, hbl⟩ := (kids_lt hdec).2.1 hv
  have hrun := hA.run
  have hfix := hA.fix
  rw [hκd] at hrun hfix
  have g1 := grown_of hA.wf hA.ok.ok.wf2 hA.ext
  refine ⟨lam, ty, hv, ConLecheX86.Link.isSome_decodeE_ext hA.ext hf3, fun {r3 st3} hm hw hx => ?_⟩
  have g2 := grown_of hA.ok.ok.wf2 hw hx
  cases lam
  · refine ⟨by rw [go_pi hv htl hbl hf1 hrun]; exact hm, ?_⟩
    exact fix_pi hA.ok.ok.wf hv htl hbl (Ext.trans hA.ok.ext hx) ((hf2.grow g1).grow g2) (hfix.grow g2) hm
  · refine ⟨by rw [go_lam hv htl hbl hf1 hrun]; exact hm, ?_⟩
    exact fix_lam hA.ok.ok.wf hv htl hbl (Ext.trans hA.ok.ext hx) ((hf2.grow g1).grow g2) (hfix.grow g2) hm

/-- **A `let`**, from the join behind its body. -/
theorem let_done {κ : Kd} {st : Store} {c : LSt V Λ} {r : Handle} (hdec : x.st.decodeE (hOf t) = some x.E)
    (hd : Done x t st κ .w) (hA : Ans x B S κ st c r) :
    (c.st.decodeE (κ.w0.setWidth 32).toNat).isSome ∧ (c.st.decodeE ((κ.w0 >>> 32).setWidth 32).toNat).isSome ∧
      ∀ {r3 st3}, c.st.mkLetE2 (κ.w0.setWidth 32).toNat ((κ.w0 >>> 32).setWidth 32).toNat r = some (r3, st3) → st3.WF2 →
        Ext c.st st3 → GoDone x t r3 st3 := by
  obtain ⟨u, v, u', v', st1, hv, -, hκd, -, rfl, rfl, ⟨hu1, hu2, hu3⟩, hv1, hv2, hv3⟩ := hd
  obtain ⟨hul, hvl, hbl⟩ := (kids_lt hdec).2.2.1 hv
  have hrun := hA.run
  have hfix := hA.fix
  rw [hκd] at hrun hfix
  have g1 := grown_of hA.wf hA.ok.ok.wf2 hA.ext
  refine ⟨ConLecheX86.Link.isSome_decodeE_ext hA.ext hu3, ConLecheX86.Link.isSome_decodeE_ext hA.ext hv3,
    fun {r3 st3} hm hw hx => ?_⟩
  have g2 := grown_of hA.ok.ok.wf2 hw hx
  refine ⟨by rw [go_letE hv hul hvl hbl hu1 hv1 hrun]; exact hm, ?_⟩
  exact fix_letE hA.ok.ok.wf hv hul hvl hbl (Ext.trans hA.ok.ext hx) ((hu2.grow g1).grow g2) ((hv2.grow g1).grow g2)
    (hfix.grow g2) hm

/-- **A projection**, from the join behind its structure. -/
theorem proj_done {κ : Kd} {st : Store} {c : LSt V Λ} {r : Handle} (hdec : x.st.decodeE (hOf t) = some x.E)
    (hd : Done x t st κ .x) (hA : Ans x B S κ st c r) :
    ∃ sn i, x.st.viewE? (hOf t) = some (.proj sn i κ.c) ∧
      ∀ {r3 st3}, c.st.mkProj2 sn i r = some (r3, st3) → st3.WF2 → Ext c.st st3 → GoDone x t r3 st3 := by
  obtain ⟨sn, i, hv, -, hκd, rfl⟩ := hd
  have hel := (kids_lt hdec).2.2.2 hv
  have hrun := hA.run
  have hfix := hA.fix
  rw [hκd] at hrun hfix
  refine ⟨sn, i, hv, fun {r3 st3} hm hw hx => ?_⟩
  have g2 := grown_of hA.ok.ok.wf2 hw hx
  refine ⟨by rw [go_proj hv hel hrun]; exact hm, ?_⟩
  exact fix_proj hA.ok.ok.wf hv hel (Ext.trans hA.ok.ext hx) (hfix.grow g2) hm

/-- The frame below a compound arm: the first word of locals, and the rest. -/
theorem frameL_w0 (x : LrArgs V Λ) (t : MachineData) (ra : Int64) (dd : Nat) (w1 : BitVec 64) :
    ∃ W : SepProp, ∀ κ : Kd, κ.w1 = w1 → frameL x t ra dd κ 40 = ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ κ.w0) ∗ W :=
  ⟨(t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyL x t) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotL x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w1) ∗
      memRegion (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (dd - 40)) (dd - 40), fun κ h => by
    simp only [frameL, show ¬ (40 = 24) by decide, ite_false, ConLecheX86.F2.Prove.Walk.GoM.frame5, h]; ac_rfl⟩

/-- The low half written. -/
theorem lo_put (w : BitVec 64) (v : BitVec 32) : (putW w 0 .W32 v).setWidth 32 = v := ConLecheX86.Prove.Walk.lo_putW0 w v

/-- The high half written keeps the low one. -/
theorem lo_put4 (w : BitVec 64) (v : BitVec 32) : (putW w 4 .W32 v).setWidth 32 = w.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, toNat_putW w 4 .W32 v (by decide)]
  have h1 := w.isLt
  have h2 := v.isLt
  simp only [show Width.bytes .W32 = 4 from rfl, show Width.bits .W32 = 32 from rfl] at h2 ⊢
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h1 h2 ⊢
  omega

theorem hi_put4 (w : BitVec 64) (v : BitVec 32) : ((putW w 4 .W32 v) >>> 32).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, toNat_putW w 4 .W32 v (by decide), Nat.shiftRight_eq_div_pow]
  have h1 := w.isLt
  have h2 := v.isLt
  simp only [show Width.bytes .W32 = 4 from rfl, show Width.bits .W32 = 32 from rfl] at h2 ⊢
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h1 h2 ⊢
  omega

end ConLecheX86.F2.Prove.Walk.Lr
