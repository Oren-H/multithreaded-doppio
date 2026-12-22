import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Prove.F5c.LiftFacts

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.Hand.Prove.F7.CvHit

open ConLecheX86.F2.Prove.F7

/-- **The view's T9 law**: at every kept image, the value memo of a const node `k` is the arena's unit `k + 7`
(`0` = none), and the memo's answers are live expression nodes. -/
def CvT9 (W : KView) : Prop :=
  ∀ {fe : EnvV} {img : StoreImg2} {kp : W.Kept} {σ : RState}, W.keptOK fe img kp σ →
    ∀ k, ConLecheX86.Prove.View.IsConstN σ.store k →
      σ.constVal.get? k = ConLecheX86.Prove.Kept.dec32 (ConLecheX86.F2.Prove.Kept.cvalRead img.us k) ∧
      ∀ v, σ.constVal.get? k = some v → ConLecheX86.Prove.F7.LiveE σ.store v

/-- The law does not see the environment's image. -/
theorem cvT9_withEnv [XHost] {W : KView} (h : CvT9 W) : CvT9 (KView.withEnv W) := h

/-- The law at the whole view over a layout map. -/
theorem cvT9_wholeM [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) : CvT9 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) := by
  intro fe img kp σ hk k hC
  exact ⟨hk.1.t89.val k hC, fun v hv => hk.2.liveT89 _ _ (Or.inr hv)⟩

/-- **The hit, model side**: at a nonzero word, the model's run of `const_val_at` answers the word and keeps the
state, the word is a live node, and the call's other post facts hold with the image and the state unchanged. -/
theorem cvHit_model [XHost] {W : KView} (hW : CvT9 W) (y : KArgs W ConLecheX86.Prove.F5c.CK)
    (hrep : KRep W y.fe y.x y.σ) {n us : Handle} (hv : y.σ.store.viewE? y.a.k = some (.const n us))
    (h0 : ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k ≠ 0) :
    constValAtFH y.fe (M3c.constValMissHF2 y.fe) y.a.k y.σ =
        .ok (ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k, y.σ) ∧
      ConLecheX86.Prove.F7.LiveE y.σ.store (ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k) ∧
      KRep W y.fe y.x y.σ ∧ KGeom W y.x y.x ∧ y.σ.store.Ext y.σ.store ∧
      KPadsKept y.σ.store y.σ.store y.x.img y.x.img := by
  have hC : ConLecheX86.Prove.View.IsConstN y.σ.store y.a.k := ⟨n, us, ConLecheX86.Link.node?_of_viewE hv⟩
  obtain ⟨hget, hlive⟩ := hW hrep.2.2.2.2 y.a.k hC
  have hget' : y.σ.constVal.get? y.a.k = some (ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k) := by
    rw [hget, ConLecheX86.Prove.Kept.dec32_def]; simp [h0]
  exact ⟨ConLecheX86.Prove.F5c.Lift.Facts.constValAtFH_hit hget', hlive _ hget', hrep, KGeom.refl _,
    Store.Ext.refl _, KPadsKept.of_eq _ _ _⟩

/-- **The hit**: at a nonzero word, the model's run of `const_val_at` answers the word and keeps the state, and
the call's post facts hold with the image, the state and the fuel unchanged. -/
theorem cvHit_post [XHost] {W : KView} (hW : CvT9 W) (y : KArgs W ConLecheX86.Prove.F5c.CK)
    (hrep : KRep W y.fe y.x y.σ) {n us : Handle} (hv : y.σ.store.viewE? y.a.k = some (.const n us))
    (h0 : ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k ≠ 0) {t : MachineData}
    (hrax : t.regs.rax.toBitVec.toNat = ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k) :
    constValAtFH y.fe (M3c.constValMissHF2 y.fe) y.a.k y.σ =
        .ok (ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k, y.σ) ∧
      ConLecheX86.Prove.F7.resH (ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k) y.σ t ∧
      KRep W y.fe y.x y.σ ∧ KGeom W y.x y.x ∧ y.σ.store.Ext y.σ.store ∧
      KPadsKept y.σ.store y.σ.store y.x.img y.x.img := by
  obtain ⟨hm, hl, hr, hg, he, hp⟩ := cvHit_model hW y hrep hv h0
  exact ⟨hm, ⟨hrax, hl⟩, hr, hg, he, hp⟩

/-- A state that kept the callee-saved registers and has `df` clear is its own `afterCall`. -/
theorem afterCall_hit {s t : MachineData} (hbx : t.regs.rbx = s.regs.rbx) (hsp : t.regs.rsp = s.regs.rsp)
    (hbp : t.regs.rbp = s.regs.rbp) (h12 : t.regs.r12 = s.regs.r12) (h13 : t.regs.r13 = s.regs.r13)
    (h14 : t.regs.r14 = s.regs.r14) (h15 : t.regs.r15 = s.regs.r15) (hdf : t.df = false) :
    afterCall s t = t := by
  rcases t with ⟨⟨⟩⟩ <;> simp_all [afterCall]

end ConLecheX86.Hand.Prove.F7.CvHit
