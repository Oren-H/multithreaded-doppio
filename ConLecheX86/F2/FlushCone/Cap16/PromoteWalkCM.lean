import ConLecheX86.F2.FlushCone.Cap16.PartPromoteWalk
import ConLecheX86.F2.FlushCone.Cap16.PromoLawsCMT

open Kraken.X64

open X86WP (XHost WrOK)
open X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Prove.F5c (WalkCells)
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM CapPureM)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.Part119 (WalkPart)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM promoteCM)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM VPCM capRest keptRestW)
open ConLecheX86.F2.Prove.Cap16.PartLaws (PadsCM rvC)

namespace ConLecheX86.F2.Prove.Cap16.PartWalk

/-- The kept tables' image with another generation and other words in the walk area. -/
def bumpK (k : KeptW) (gen' : BitVec 32) (aws' : List (BitVec 64)) : KeptW := { k with gen := gen', walk := aws' }

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (DF : DeclFacts2 L2)

/-- The kept part's invariants do not read the area beyond its length and its stamps. -/
theorem keptOK_bump {fe : EnvV} {img : StoreImg2} {k : KeptW} {σ : RState} {gen' : BitVec 32}
    {aws' : List (BitVec 64)} (hl : aws'.length = aWords) (hs : StampsLe gen' aws')
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (bumpK k gen' aws') σ :=
  ⟨⟨h.1.krel, h.1.t89, h.1.t11, h.1.side, h.1.leqvVals, h.1.inst, hl, hs, h.1.lrel, h.1.lbound, h.1.hbound, h.1.lbvLen,
    h.1.lbvFit, h.1.lbvOK, h.1.geom⟩, { h.2 with }⟩

/-- The layout with another generation and other words in the area. -/
def bumpG (g : DG (theOuterCM F11 Front M Lw)) (gen' : BitVec 32) (aws' : List (BitVec 64)) :
    DG (theOuterCM F11 Front M Lw) := { g with w := { g.w with kept := bumpK g.w.kept gen' aws' } }

theorem rep_bump {fe : EnvV} {x : ConLecheX86.F2.Prove.View.WholeImg} {σ : RState} {gen' : BitVec 32}
    {aws' : List (BitVec 64)} (hl : aws'.length = aWords) (hs : StampsLe gen' aws')
    (h : ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 fe x σ) :
    ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 fe { x with kept := bumpK x.kept gen' aws' } σ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, keptOK_bump M hl hs h.2.2.2.2⟩

theorem acc_bump {S B : BitVec 64} {x : ConLecheX86.F2.Prove.View.WholeImg} {gen' : BitVec 32}
    {aws' : List (BitVec 64)} (hl : aws'.length = x.kept.walk.length)
    (h : ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B x) :
    ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B { x with kept := bumpK x.kept gen' aws' } := by
  obtain ⟨a1, a2, a3, k1, k2, k3, k4, k5, k6, k7, k8⟩ := h
  refine ⟨a1, a2, a3, k1, k2, k3, k4, k5, ?_, ?_, k8⟩
  · show WrOK x.kept.wb (8 * aws'.length)
    rw [hl]; exact k6
  · show x.kept.wb.toNat + 8 * aws'.length ≤ 2 ^ 64
    rw [hl]; exact k7

/-- The kept tables' part of the rest (`keptRestW`) without the area's three cell groups. -/
def keptRest0 (S : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗
    DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗
    ConLecheX86.F2.Prove.View.irTailW S k

theorem keptRest_split (S B : BitVec 64) (k : KeptW) :
    keptRestW M S B k = WalkCells S k.gen k.wb k.walk ∗ keptRest0 M S k := by
  unfold keptRestW keptRest0 WalkCells
  ac_rfl

/-- The promotion's rest without the area: the view's pure facts first. -/
def VPr (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) : SepProp :=
  ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g⌝ ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ keptRest0 M S g.w.kept ∗
      ConLecheX86.Prove.F7.FuelCell S g.phi ∗ ConLecheX86.Prove.F7.TowerCell S false ∗
      (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B s g.o.1 ∗
      ⌜CapPureM M Lw s g.o.2⌝ ∗ capRest S g.o.2)

theorem vp_split (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) :
    VPCM M F11 Front Lw S B s g = WalkCells S g.w.kept.gen g.w.kept.wb g.w.kept.walk ∗ VPr M F11 Front Lw S B s g := by
  unfold VPCM VPr
  rw [keptRest_split]
  ac_rfl

theorem pureW_bump {S B : BitVec 64} {s : St L2} {g : DG (theOuterCM F11 Front M Lw)} {gen' : BitVec 32}
    {aws' : List (BitVec 64)} (hl : aws'.length = aWords) (hs : StampsLe gen' aws')
    (h : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s
      (bumpG M F11 Front Lw g gen' aws') :=
  ⟨rep_bump M hl hs h.1, fun hA => acc_bump M (hl.trans h.1.2.2.2.2.1.walkLen.symm) (h.2.1 hA), h.2.2.1, h.2.2.2.1,
    h.2.2.2.2⟩

/-- **Where the walk area stands in the promotion's rest at `theFlushCM`.** -/
def walkPartCM (hpads : PadsCM M F11 Front Lw L DF)
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (hscan : ∀ S B s g gen' aws', scan S B s (bumpG M F11 Front Lw g gen' aws') = scan S B s g) :
    WalkPart (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads)
      (dataCM M F11 Front Lw L scan) (promoteCM M F11 Front Lw) where
  gen g := g.w.kept.gen
  wb g := g.w.kept.wb
  aws g := g.w.kept.walk
  bump := bumpG M F11 Front Lw
  VPr := VPr M F11 Front Lw
  vp := vp_split M F11 Front Lw
  vp_bump S B s g gen' aws' hq hl hs := by
    refine Entails.trans ?_ (Entails.of_eq (vp_split M F11 Front Lw S B s (bumpG M F11 Front Lw g gen' aws')).symm)
    refine sepConj_mono_right ?_
    unfold VPr
    refine Entails.pure_left fun hP => ?_
    rw [pure_sepConj_of_true (pureW_bump M F11 Front Lw hl hs hP)]
    exact Entails.refl _
  ok s g hI := ⟨hI.1.2.2.2.2.1.walkLen, hI.1.2.2.2.2.1.stamps⟩
  acc S B d s g hI hA hq := by
    have hk := (hq.1.2.1 hA.1).2.2.2
    have hl : g.w.kept.walk.length = aWords := hI.1.2.2.2.2.1.walkLen
    refine ⟨?_, hI.1.2.2.2.2.2.wfit⟩
    have h6 := hk.2.2.2.2.2.1
    rwa [hl] at h6
  tiled s g gen' aws' h := by
    have h' : ConLecheX86.F2.Prove.F9.FlushInst.TiledW (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Lw) s g := h
    show ConLecheX86.F2.Prove.F9.FlushInst.TiledW (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Lw) s
      (bumpG M F11 Front Lw g gen' aws')
    exact { h' with }
  inv s g gen' aws' hl hs h := ⟨rep_bump M hl hs h.1, h.2⟩
  vq S B s g gen' aws' hl hs h := ⟨pureW_bump M F11 Front Lw hl hs h.1, h.2⟩
  lo _ _ _ _ h := h
  scr _ _ _ _ _ _ := rfl
  bv _ _ _ _ _ _ := rfl
  pure _ _ _ _ _ _ _ _ h := h
  ghost_eq S B s g gen' aws' img' g' lo :=
    congrArg (fun q => { ConLecheX86.F2.Prove.Cap16.Part119.ghost (bvarViewCM M F11 Front Lw L)
      (rvC M F11 Front Lw L DF hpads) (dataCM M F11 Front Lw L scan) S B s g img' g' lo with ss := q })
      (hscan S B s g gen' aws')
  step _ _ _ _ _ _ h := h

end

end ConLecheX86.F2.Prove.Cap16.PartWalk
