import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.FlushInstComp0
import ConLecheX86.F2.Prove.F9.FlushInstCapM
import ConLecheX86.F2.Prove.F9.RetopLink
import ConLecheX86.FlushCone.Cap16.FlushZero
import ConLecheX86.F2.FlushCone.Cap16.FlushZeroLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (KeepW TiledW TiledW4 capViewCM tiles_of_node_below)
open ConLecheX86.F2.Prove.F9.ClCheckCap (FlSemW InvW envW)

namespace ConLecheX86.F2.Prove.Cap16.PartZero

/-! ## 1. The pure step at `theFlushCM` -/

noncomputable abbrev zeroSt {L2 : Lim2} (Z A : Nat) (σ : St L2) : St L2 :=
  { ConLecheX86.F2.Link.Kept.retopDS Z A σ with
    core := { (ConLecheX86.F2.Link.Kept.retopDS Z A σ).core with loc := {} }
    pst := { σ.pst with parsed := #[], next := 0 } }

theorem binv_emptyLoc {L2 : Lim2} {mkB : ConLecheX86.Model.EnvV → ConLecheX86.Model.Bodies}
    {σ : ConLecheX86.Model.DS (ConLecheX86.Model.knotCoreF2 L2 mkB)} {P}
    (h : ConLecheX86.Link.BInv (ConLecheX86.Model.knotCoreF2 L2 mkB) (ConLecheX86.Link.KOKB false) σ P) :
    ConLecheX86.Link.BInv (ConLecheX86.Model.knotCoreF2 L2 mkB) (ConLecheX86.Link.KOKB false)
      { σ with core := { σ.core with loc := {} } } P :=
  have hl : ConLecheX86.Link.LOK P P (ConLecheX86.Model.Arms.view σ) ({ σ.core with loc := {} } : ConLecheX86.Model.RState).up :=
    ConLecheX86.Link.LOK.of_stale h.kok.up.view (fun i w hget => by simp [ConLecheX86.Model.RState.up] at hget)
      (h.kok.up.lok.pairs_stale rfl) h.kok.up.lok.at2 (h.kok.up.lok.pairs2_none rfl)
  ⟨⟨h.kok.flag, h.kok.closed, ⟨{ h.kok.up.toKOK with }, hl⟩⟩,
    h.dec, h.facts, h.envWF, h.inl⟩

section
variable [XHost] {L2 : Lim2} {F11 Front : Outer L2} {M : LMap} {Lw : Nat}

def ZeroStepCM (σ : St L2) (g : DG (theOuterCM F11 Front M Lw)) (σ' : St L2)
    (g' : DG (theOuterCM F11 Front M Lw)) : Prop :=
  σ' = zeroSt g.o.2.scrBase.toNat g.o.2.arenaEnd.toNat σ ∧
    g'.o.2.promoTop = g.o.2.promoTop ∧ g'.o.2.scrBase = g.o.2.scrBase ∧
    g'.o.2.promoLimit = g.o.2.promoLimit ∧ g'.o.2.envScan = g.o.2.envScan ∧
    g'.o.2.arenaEnd = g.o.2.arenaEnd ∧ g'.w.env = g.w.env ∧
    σ.rs.store.WF2 ∧ σ.rs.store.top ≤ g.o.2.scrBase.toNat ∧
    g.o.2.scrBase.toNat ≤ g.o.2.arenaEnd.toNat ∧ g.o.2.arenaEnd.toNat ≤ 2 ^ 32 ∧ g'.w.hs = g.w.hs ∧
    (∀ u, u < g.o.2.promoTop.toNat → g'.w.img.us.getD u 0 = g.w.img.us.getD u 0) ∧ g'.w.img.fl = g.w.img.fl

/-- **THE ZERO STEP AT `theFlushCM`**: a keep step that takes
`TiledW4` to `TiledW`. -/
theorem zero_step_cm {σ σ' : St L2} {g g' : DG (theOuterCM F11 Front M Lw)} (h : ZeroStepCM σ g σ' g') :
    KeepW (capViewCM F11 Front M Lw) σ g σ' g' ∧
      (TiledW4 (capViewCM F11 Front M Lw) σ g → TiledW (capViewCM F11 Front M Lw) σ' g') := by
  obtain ⟨rfl, hpt, hsb, hpl, hes, hae, henv, hwf2, htop, hsbA, hA, hhs, hu, hfl⟩ := h
  have hwf : σ.rs.store.WF := hwf2.toWF
  have hpt' : (capViewCM F11 Front M Lw).pt g'.o = (capViewCM F11 Front M Lw).pt g.o := by
    show g'.o.2.promoTop.toNat = g.o.2.promoTop.toNat
    rw [hpt]
  have hsb' : (capViewCM F11 Front M Lw).sb g'.o = (capViewCM F11 Front M Lw).sb g.o := by
    show g'.o.2.scrBase.toNat = g.o.2.scrBase.toNat
    rw [hsb]
  have hpl' : (capViewCM F11 Front M Lw).pl g'.o = (capViewCM F11 Front M Lw).pl g.o := by
    show g'.o.2.promoLimit.toNat = g.o.2.promoLimit.toNat
    rw [hpl]
  have hes' : (capViewCM F11 Front M Lw).es g'.o = (capViewCM F11 Front M Lw).es g.o := by
    show g'.o.2.envScan = g.o.2.envScan
    rw [hes]
  have hnode : ∀ h, (zeroSt g.o.2.scrBase.toNat g.o.2.arenaEnd.toNat σ).rs.store.node? h =
      σ.rs.store.node? h :=
    fun h => ConLecheX86.Link.retop_node? hwf g.o.2.scrBase.toNat g.o.2.arenaEnd.toNat h
  refine ⟨⟨Nat.le_of_eq hpt'.symm,
      ⟨rfl, fun G h x _ hd =>
          (ConLecheX86.Link.retop_decodeE (ConLecheX86.Link.wf_withCtx hwf G) g.o.2.scrBase.toNat g.o.2.arenaEnd.toNat h).trans hd,
        fun h x _ hd => (ConLecheX86.Link.retop_decodeN hwf g.o.2.scrBase.toNat g.o.2.arenaEnd.toNat h).trans hd,
        fun h x _ hd => (ConLecheX86.Link.retop_decodeL hwf g.o.2.scrBase.toNat g.o.2.arenaEnd.toNat h).trans hd,
        fun h x _ hd =>
          (ConLecheX86.Link.retop_decodeLs hwf g.o.2.scrBase.toNat g.o.2.arenaEnd.toNat h).trans hd⟩,
      fun h _ => hnode h, rfl, ?_⟩, fun hT => ?_⟩
  · intro hI
    obtain ⟨P, hB⟩ := hI
    have hB' := (binv_emptyLoc (ConLecheX86.F2.Link.Kept.BInv.retop hB htop hsbA hA)).withPst
      (p := { σ.pst with parsed := #[], next := 0 })
    refine ⟨⟨P, hB'⟩, ?_, rfl⟩
    have e1 : (zeroSt g.o.2.scrBase.toNat g.o.2.arenaEnd.toNat σ).env.decode
        (zeroSt g.o.2.scrBase.toNat g.o.2.arenaEnd.toNat σ).core.store = some P := hB'.dec
    have e2 : σ.env.decode σ.core.store = some P := hB.dec
    unfold envW
    rw [e1, e2]
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h22, h21⟩ := hT
    have hss : ConLecheX86.F2.Prove.F9.FlushInst.scanW (capViewCM F11 Front M Lw) g' =
        ConLecheX86.F2.Prove.F9.FlushInst.scanW (capViewCM F11 Front M Lw) g := by
      unfold ConLecheX86.F2.Prove.F9.FlushInst.scanW; rw [hes', henv]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hpt']; exact tiles_of_node_below (fun h _ => hnode h) h1
    · rw [hpt']; exact h2
    · rw [hpt', hsb']; exact h3
    · rw [hsb']; exact h4
    · rw [hsb']; exact hsbA
    · rw [hpt']; exact h5
    · rw [hpl', hsb']; exact h6
    · rw [hes', henv]; exact h7
    · rw [hes', henv]; exact h8
    · rw [henv]; exact h9
    · rw [hss, hsb', henv]; exact h10
    ·
      rw [hpt', hsb']
      intro h ha hb
      show (σ.core.store.restrict (fun h => decide (h < σ.core.store.top)) g.o.2.scrBase.toNat
        g.o.2.arenaEnd.toNat).nodes[h]? = none
      rw [ConLecheX86.Link.restrict_nodes]
      split
      · exact h11 h ha hb
      · rfl
    ·
      rw [hsb']; exact Nat.le_refl _
    · exact ConLecheX86.Prove.F11.BelowKeep.StOK.of_WF
        (ConLecheX86.Link.retop_WF hwf htop hsbA hA)
    ·
      rw [hpt']; exact h12
    ·
      intro k o ho hle
      rw [hss] at hle
      rw [henv] at ho
      exact absurd hle (Nat.not_le.mpr (h13 k o ho))
    ·
      show (zeroSt g.o.2.scrBase.toNat g.o.2.arenaEnd.toNat σ).rs.store.cap = g'.o.2.arenaEnd.toNat
      rw [hae]
      rfl
    ·
      exact ConLecheX86.Prove.Cap16.ZeroAfter.BoolsLow.mono (fun h _ _ e => (hnode h).trans e) rfl
        (Nat.le_of_eq hpt'.symm) h14
    ·
      exact ⟨(ConLecheX86.Link.retop_decodeN hwf g.o.2.scrBase.toNat g.o.2.arenaEnd.toNat _).trans h15.anon,
        (ConLecheX86.Link.retop_decodeL hwf g.o.2.scrBase.toNat g.o.2.arenaEnd.toNat _).trans h15.lzero, h15.ctx⟩
    ·
      rw [hpt', hhs]; exact h16
    ·
      rw [hpt']
      exact ConLecheX86.F2.Prove.F9.FlushInst.edgeZAt_of_below h17 (fun h _ => hnode h)
        (hu _ (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one h2) Nat.zero_lt_one))
    ·
      rw [hpt']
      exact ConLecheX86.Model.Store.PadsBelow.of_below h18 h17 (fun h _ => hnode h) hu
    ·
      rw [hpt', hsb']
      exact h19.of_below (fun h _ => hnode h)
    ·
      rw [hsb']
      show g.o.2.scrBase.toNat + 2 ≤ g'.o.2.arenaEnd.toNat
      rw [hae]
      exact h20
    ·
      rw [hpt', hfl]
      exact h22
    ·
      exact h21

end

section
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F9.Decl (Iface Cells AccD StackCells)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs partC)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.F2.Prove.Cap16.Part119 (PromoData)

variable [XHost] {I : Iface} {F : FlushI I} {W : BvarView I} {RV : RehashView2 I F W} {D : PromoData I}
  {promote zero : I.P.St → I.G → I.P.St → I.G → Prop}

/-- `M3` at a witness. -/
def P3 (F : FlushI I) (W : BvarView I) (RV : RehashView2 I F W) (D : PromoData I)
    (promote : I.P.St → I.G → I.P.St → I.G → Prop) (S B : BitVec 64) (d : DeclImg) (s' : I.P.St) (g' : I.G)
    (w : M3W I) : SepProp :=
  ⌜M3Pure F W RV D promote S B s' g' w⌝ ∗ M3Cells W RV D S B d w

/-- `M3` is the existential over its ten witnesses. -/
theorem m3_exists (S B : BitVec 64) (d : DeclImg) (s' : I.P.St) (g' : I.G) :
    ConLecheX86.F2.Prove.Cap16.Part119.M3 W RV D promote S B d s' g' ⊢ ∃∗ w, P3 F W RV D promote S B d s' g' w := by
  intro h hm
  obtain ⟨s, g, img', gg, lo, img2, vi2, e2, st2, rho, hh⟩ := hm
  exact ⟨⟨s, g, img', gg, lo, img2, vi2, e2, st2, rho⟩, hh⟩

/-- **`Callees.zero` from `cap_zero_side`'s contract and the laws.** -/
theorem callees_zero (L : ZeroLaws F W RV D promote zero)
    (h : ConLecheX86.Hand.Flush.ZeroSideX2.zsCX2.Meets ConLecheX86.Hand.Flush.ZeroSideX2.zsReserveX2
      (Kraken.Labels.label! "cap_zero_side")) :
    (partC I (ConLecheX86.F2.Prove.Cap16.Part119.M3 W RV D promote) (Cells I) zero).Meets 0
      (Kraken.Labels.label! "cap_zero_side") := by
  have hA := ConLecheX86.Compose.Bridge.meets_area h
  have hc : ({ partC I (ConLecheX86.F2.Prove.Cap16.Part119.M3 W RV D promote) (Cells I) zero with
      pre := fun y t => ∃∗ w, P3 F W RV D promote y.S y.B y.d y.s y.g w ∗ StackCells y.lo t } :
        Contract (LArgs I)).Meets 0 (Kraken.Labels.label! "cap_zero_side") := by
    refine ConLecheX86.F2.Prove.Cap16.Part119.meets_of_pre_sepExists'
      (fun w y t => P3 F W RV D promote y.S y.B y.d y.s y.g w ∗ StackCells y.lo t)
      (fun _ _ => rfl) (fun w => ?_)
    refine Contract.Meets.refine hA (fun y t m R hargs hacc hsat => ?_)
    have hs : m ⊨ (⌜M3Pure F W RV D promote y.S y.B y.s y.g w⌝ ∗ M3Cells W RV D y.S y.B y.d w) ∗
        (StackCells y.lo t.noMem ∗ R) := by
      rw [← sepConj_assoc]; exact hsat
    have hφ : M3Pure F W RV D promote y.S y.B y.s y.g w :=
      ConLecheX86.Prove.F9.IfaceWhole.sat_pure_ofW hs
    have hcells : m ⊨ M3Cells W RV D y.S y.B y.d w ∗ (StackCells y.lo t.noMem ∗ R) := by
      rw [pure_sepConj_of_true hφ] at hs; exact hs
    obtain ⟨hS, _hB, hlo, hroom⟩ := hargs
    have hzargs : ConLecheX86.Hand.Flush.ZeroSideX2.ZsArgsOKX2 (L.zx y.S y.B y.d y.s y.g w)
        t.noMem.regs.r14.toBitVec := by
      have h := L.args y.S y.B y.d y.s y.g w m _ hφ hcells hacc.1
      rw [hS]; exact h
    refine ⟨(L.zx y.S y.B y.d y.s y.g w, y.lo), L.fr y.S y.B y.d y.s y.g w, ?_, ⟨hzargs, ?_⟩,
      ⟨L.acc _ _ _ _ _ _ t.noMem hφ hacc.1 hS, hacc.2⟩, fun s => ?_, fun _ _ => trivial,
      fun _ _ he => False.elim he⟩
    · show P3 F W RV D promote y.S y.B y.d y.s y.g w ∗ StackCells y.lo t.noMem ⊢
        (ConLecheX86.Hand.Flush.ZeroSideX2.ZsCellsX2 (L.zx y.S y.B y.d y.s y.g w) t.noMem.regs.r14.toBitVec ∗
            StackCells y.lo t.noMem) ∗
          L.fr y.S y.B y.d y.s y.g w
      rw [hS, sepConj_right_comm]
      refine sepConj_mono_left (Entails.pure_left fun hp => ?_)
      exact L.split _ _ _ _ _ _ hp
    · show y.lo.toNat + 48 ≤ t.noMem.regs.rsp.toBitVec.toNat
      have hr : 32 ≤ ConLecheX86.Prove.F9.Decl.room := by decide
      lia
    · show (((ConLecheX86.Hand.Flush.ZeroSideX2.X2Clear (L.zx y.S y.B y.d y.s y.g w) t.noMem.regs.r14.toBitVec ∗ ((((t.noMem.regs.r14.toBitVec + ConLecheX86.Hand.Flush.ZeroSidePW.oPwmBase) ↦₆₄
                (L.zx y.S y.B y.d y.s y.g w).pwmP) ∗
              ((t.noMem.regs.r14.toBitVec + ConLecheX86.Hand.Flush.ZeroSidePW.oPwmCount) ↦₆₄ 0#64) ∗
              (L.zx y.S y.B y.d y.s y.g w).pwm.zeroed ∗
              ((L.zx y.S y.B y.d y.s y.g w).tbl3 t.noMem.regs.r14.toBitVec).zeroed ∗
              ((L.zx y.S y.B y.d y.s y.g w).mask t.noMem.regs.r14.toBitVec).zeroed ∗
              ((t.noMem.regs.r14.toBitVec + ConLecheX86.Hand.Flush.ZeroSidePW.oCtxTop) ↦₆₄ 0#64) ∗
              ((t.noMem.regs.r14.toBitVec + ConLecheX86.Hand.Flush.ZeroSidePW.oAskBase) ↦₆₄ (L.zx y.S y.B y.d y.s y.g w).askP) ∗ (L.zx y.S y.B y.d y.s y.g w).ask.zeroed ∗
              ((L.zx y.S y.B y.d y.s y.g w).rk t.noMem.regs.r14.toBitVec).zeroed ∗
              ((t.noMem.regs.r14.toBitVec + ConLecheX86.Hand.Flush.ZeroSidePW.oNq) ↦₆₄ 0#64) ∗ ((t.noMem.regs.r14.toBitVec + ConLecheX86.Hand.Flush.ZeroSidePW.oNqA) ↦₆₄ 0#64)) ∗
            ((((L.zx y.S y.B y.d y.s y.g w).lpu2 t.noMem.regs.r14.toBitVec).zeroed ∗
              ((t.noMem.regs.r14.toBitVec + ConLecheX86.Hand.Flush.ZeroSideLX8.oLpud2N) ↦₆₄ 0#64)) ∗
            ((((L.zx y.S y.B y.d y.s y.g w).wsc t.noMem.regs.r14.toBitVec).zeroed ∗
              ((L.zx y.S y.B y.d y.s y.g w).llq t.noMem.regs.r14.toBitVec).zeroed ∗
              ((t.noMem.regs.r14.toBitVec + ConLecheX86.Hand.Flush.ZeroSideLX8.oArenaLimitApp) ↦₆₄
                ((L.zx y.S y.B y.d y.s y.g w).arenaEnd - 3#64))) ∗
            (((t.noMem.regs.r14.toBitVec + ConLecheX86.Hand.Flush.ZeroSideLX.oLxBase) ↦₆₄
                (L.zx y.S y.B y.d y.s y.g w).lxP) ∗ (L.zx y.S y.B y.d y.s y.g w).lx.zeroed) ∗
            ((((L.zx y.S y.B y.d y.s y.g w).lpu t.noMem.regs.r14.toBitVec).zeroed ∗
              ((t.noMem.regs.r14.toBitVec + ConLecheX86.Hand.Flush.ZeroSideE7.oLpudN) ↦₆₄ 0#64)) ∗
            (((L.zx y.S y.B y.d y.s y.g w).t2m.zeroed ∗ (L.zx y.S y.B y.d y.s y.g w).t1m.zeroed ∗
                (L.zx y.S y.B y.d y.s y.g w).roWordsF2 t.noMem.regs.r14.toBitVec ∗
                (L.zx y.S y.B y.d y.s y.g w).wrWordsF2' t.noMem.regs.r14.toBitVec) ∗
              (((L.zx y.S y.B y.d y.s y.g w).t15.zeroed ∗ (L.zx y.S y.B y.d y.s y.g w).lbv.zeroed ∗
                  (L.zx y.S y.B y.d y.s y.g w).roWordsJ t.noMem.regs.r14.toBitVec) ∗
                ZsPost (L.zx y.S y.B y.d y.s y.g w).toZsArgs t.noMem.regs.r14.toBitVec)))))))) ∗
            StackCells y.lo t.noMem) ∗
          L.fr y.S y.B y.d y.s y.g w ⊢
        ∃∗ p : I.P.St × I.G, ⌜zero y.s y.g p.1 p.2 ∧ I.LoOK p.2 y.lo⌝ ∗
          (Cells I y.S y.B y.d p.1 p.2 ∗ StackCells y.lo t.noMem)
      rw [hS, sepConj_right_comm]
      refine Entails.trans (sepConj_mono_left (Entails.trans (Entails.of_eq (by
          simp only [sepConj_assoc]))
        (L.post y.S y.B y.d y.s y.g w y.lo hφ hlo))) ?_
      rw [sepExists_sepConj]
      intro hh ⟨p, hp⟩
      refine ⟨p, ?_⟩
      simp only [sepConj_assoc] at hp ⊢
      exact hp
  refine Contract.Meets.refine hc (fun y t _m _R hargs hacc _hsat =>
    ⟨y, emp, ?_, hargs, hacc, fun s => ?_, fun _ _ => trivial, fun _ _ he => he⟩)
  · show ConLecheX86.F2.Prove.Cap16.Part119.M3 W RV D promote y.S y.B y.d y.s y.g ∗ StackCells y.lo t.noMem ⊢
      (∃∗ w, P3 F W RV D promote y.S y.B y.d y.s y.g w ∗ StackCells y.lo t.noMem) ∗ emp
    rw [sepConj_emp, ← sepExists_sepConj]
    exact sepConj_mono_left (m3_exists _ _ _ _ _)
  · rw [sepConj_emp]
    exact Entails.refl _

end

end ConLecheX86.F2.Prove.Cap16.PartZero
