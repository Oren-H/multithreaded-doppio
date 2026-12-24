import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterView
import ConLecheX86.M6.PinsLinkNode
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.Cap16.ZeroInl

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf zsOf)
open ConLecheX86.F2.Prove.Cap16.StepZero (WalkCond)
open ConLecheX86.F2.Prove.Cap16.ZeroAfter (ZavPre)

theorem inlineOK_of_node? {st st' : Store} {a l : Handle}
    (ha : st'.node? a = st.node? a) (hl : st'.node? l = st.node? l) (hc : st'.ctx = st.ctx)
    (h : ConLecheX86.Link.InlineOK st a l) : ConLecheX86.Link.InlineOK st' a l :=
  ConLecheX86.Link.InlineOK.of_node? ha hl hc h

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)

theorem zavInl_of (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64))
    (hpt : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      RV.pt S B s g = g.o.2.promoTop.toNat)
    (hp : ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw)
    (hinl : ConLecheX86.Link.InlineOK w.s.core.store w.s.inl.1 w.s.inl.2) :
    ConLecheX86.Link.InlineOK (szOf M F11 Front Lw L S B d s' g' w).rs.store
      (szOf M F11 Front Lw L S B d s' g' w).inl.1 (szOf M F11 Front Lw L S B d s' g' w).inl.2 := by
  obtain ⟨-, hWst, hM3, -⟩ := hp
  have hs : s' = ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho :=
    congrArg Prod.fst hM3.2.1
  have hwk := hM3.2.2.1.wkinl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPtop, hNode, -⟩ :=
    hM3.2.2.2.2.2.1
  have hWst' : W.store w.s = w.s.core.store := hWst w.s
  have hbelow : ∀ h : Handle, h < w.g.o.2.promoTop.toNat → h < RV.pt S B w.s w.g := by
    intro h hh
    rw [hpt S B w.s w.g]
    exact hh
  have htop : w.g.o.2.promoTop.toNat ≤ w.st2.top := by
    rw [← hpt S B w.s w.g]; exact hPtop
  have hNode' : ∀ h : Handle, h < w.g.o.2.promoTop.toNat →
      w.st2.node? h = w.s.core.store.node? h := by
    intro h hh
    rw [← hWst']
    exact hNode h (hbelow h hh)
  have hctx : w.st2.ctx = w.s.core.store.ctx := by
    rw [← hWst']; exact hM3.2.2.2.2.2.1.2.1.low.2
  subst hs
  have hstore : (szOf M F11 Front Lw L S B d
        (ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho) g' w).rs.store
      = w.st2.restrict (fun k => decide (k < w.st2.top))
        g'.o.2.scrBase.toNat g'.o.2.arenaEnd.toNat := rfl
  have hinl2 : (szOf M F11 Front Lw L S B d
      (ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho) g' w).inl
      = w.s.inl := rfl
  have key : ∀ h : Handle, h < w.g.o.2.promoTop.toNat →
      (w.st2.restrict (fun k => decide (k < w.st2.top))
        g'.o.2.scrBase.toNat g'.o.2.arenaEnd.toNat).node? h = w.s.core.store.node? h := by
    intro h hh
    have hk : decide (h < w.st2.top) = true :=
      decide_eq_true (Nat.lt_of_lt_of_le hh htop)
    have hr := ConLecheX86.Link.restrict_node?_on (st := w.st2)
      (K := fun k => decide (k < w.st2.top)) (t := g'.o.2.scrBase.toNat)
      (c := g'.o.2.arenaEnd.toNat) (h := h) hk
    rw [hr]
    exact hNode' h hh
  rw [hstore, hinl2]
  exact inlineOK_of_node? (key _ hwk.2.1) (key _ hwk.2.2) hctx hinl

end

end ConLecheX86.F2.Prove.Cap16.ZeroInl
