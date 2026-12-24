import ConLecheX86.Hand.Flush.ZeroSideX2
import ConLecheX86.F2.FlushCone.Cap16.PromoteInst
import ConLecheX86.F2.Flush.ZeroSideDefs
import ConLecheX86.Hand.Flush.ZeroSideE7Defs
import ConLecheX86.Hand.Flush.ZeroSideLXDefs
import ConLecheX86.Hand.Flush.ZeroSideLX8Defs
import ConLecheX86.Hand.Flush.ZeroSidePWDefs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg)
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F9.Decl (Iface Cells AccD)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.Prove.Cap16.ZeroSide (ZsArgs ZsCells ZsArgsOK ZsArgsAcc WalkOut ZsArgsJ ZsCellsJ ZsArgsOKJ
  ZsArgsAccJ)
open ConLecheX86.F2.Flush.ZeroSide (ZsArgsF2 ZsCellsF2 ZsArgsOKF2 ZsArgsAccF2)
open ConLecheX86.Hand.Flush.ZeroSideE7 (ZsArgsE7 ZsCellsE7 ZsArgsOKE7 ZsArgsAccE7 oLpudN)
open ConLecheX86.Hand.Flush.ZeroSideLX (ZsArgsLX ZsCellsLX ZsArgsOKLX ZsArgsAccLX)
open ConLecheX86.Hand.Flush.ZeroSideLX8 (ZsArgsLX8 ZsCellsLX8 ZsArgsOKLX8 ZsArgsAccLX8)
open ConLecheX86.Hand.Flush.ZeroSidePW (ZsArgsPW ZsCellsPW ZsArgsOKPW ZsArgsAccPW)
open ConLecheX86.Hand.Flush.ZeroSideX2 (ZsArgsX2 ZsCellsX2 ZsArgsAccX2 ZsArgsOKX2 X2Clear)
open ConLecheX86.F2.Flush.Rehash (RehashView2)

namespace ConLecheX86.F2.Prove.Cap16.PartZero

open ConLecheX86.Prove.Cap16
open ConLecheX86.F2.Prove.Cap16.Part119 (M2Pure PostPure PostCells PromoData ghost frame)

variable [XHost] {I : Iface} {F : FlushI I}

structure M3W (I : Iface) where
  s : I.P.St
  g : I.G
  img' : StoreImg2
  gg : GenImg
  lo : BitVec 64
  img2 : StoreImg2
  vi2 : StoreTImg
  e2 : EnvImg
  st2 : Store
  rho : Handle → Handle
  sus : List (BitVec 32)

/-- **`M3`'s pure part** at the state `(s', g')` and a witness. -/
def M3Pure (F : FlushI I) (W : BvarView I) (RV : RehashView2 I F W) (D : PromoData I)
    (promote : I.P.St → I.G → I.P.St → I.G → Prop) (S B : BitVec 64) (s' : I.P.St) (g' : I.G)
    (w : M3W I) : Prop :=
  promote w.s w.g s' g' ∧ (s', g') = D.after S B w.s w.g w.img2 w.vi2 w.e2 w.st2 w.rho ∧ F.Tiled w.s w.g ∧
    I.Inv w.s w.g ∧ M2Pure W RV S B w.s w.g w.img' w.gg ∧
    PostPure S (ghost W RV D S B w.s w.g w.img' w.gg w.lo) w.img2 w.vi2 w.e2 w.st2 w.rho ∧ D.VQ S B w.s w.g ∧
    w.sus.length = ((ghost W RV D S B w.s w.g w.img' w.gg w.lo).img.us.drop
      (ghost W RV D S B w.s w.g w.img' w.gg w.lo).pl).length

/-- **`M3`'s cells** at a witness. -/
def M3Cells (W : BvarView I) (RV : RehashView2 I F W) (D : PromoData I) (S B : BitVec 64) (d : DeclImg)
    (w : M3W I) : SepProp :=
  PostCells S B (ghost W RV D S B w.s w.g w.img' w.gg w.lo) w.img2 w.vi2 w.e2 w.st2 w.sus ∗ frame D S B d w.s w.g

/-- **`zsC`'s post** at the state block `S`. -/
abbrev ZsPost (x : ZsArgs) (S : BitVec 64) : SepProp :=
  (x.xmap.zeroed ∗ x.xrec.zeroed ∗ x.pair.zeroed ∗ x.rulet.zeroed ∗ x.leqv.zeroed ∗ x.inst.zeroed) ∗
    WalkOut x S ∗ x.wrWords' S ∗ x.roWords S

/-- **What an instantiation supplies** so that `zsCJ` gives `Callees.zero` at the stage view `M3` and the step
relation `zero`. Every law is at the state `(s', g')` the part is entered in and at a witness `w` of `M3` whose
pure part holds there. -/
structure ZeroLaws (F : FlushI I) (W : BvarView I) (RV : RehashView2 I F W) (D : PromoData I)
    (promote zero : I.P.St → I.G → I.P.St → I.G → Prop) where
  /-- The ghost of `cap_zero_side`. -/
  zx : BitVec 64 → BitVec 64 → DeclImg → I.P.St → I.G → M3W I → ZsArgsX2
  /-- What `M3`'s cells hold that `zsCJ`'s do not name. -/
  fr : BitVec 64 → BitVec 64 → DeclImg → I.P.St → I.G → M3W I → SepProp
  /-- `M3`'s cells are `zsCJ`'s cells and the frame. -/
  split : ∀ S B d s' g' w, M3Pure F W RV D promote S B s' g' w →
    M3Cells W RV D S B d w ⊢ ZsCellsX2 (zx S B d s' g' w) S ∗ fr S B d s' g' w
  args : ∀ S B d s' g' w (m : Mem 64) (Rf : SepProp), M3Pure F W RV D promote S B s' g' w →
    m ⊨ M3Cells W RV D S B d w ∗ Rf → AccD I S B d → ZsArgsOKX2 (zx S B d s' g' w) S
  /-- `zsCJ`'s access facts, from the part's (`AccD`), at an entry whose `r14` is `S`. -/
  acc : ∀ S B d s' g' w (t : MachineData), M3Pure F W RV D promote S B s' g' w → AccD I S B d →
    t.regs.r14.toBitVec = S → ZsArgsAccX2 (zx S B d s' g' w) t.regs.r14.toBitVec
  post : ∀ S B d s' g' w (lo : BitVec 64), M3Pure F W RV D promote S B s' g' w → I.LoOK g' lo →
    X2Clear (zx S B d s' g' w) S ∗
    (((S + ConLecheX86.Hand.Flush.ZeroSidePW.oPwmBase) ↦₆₄ (zx S B d s' g' w).pwmP) ∗
        ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oPwmCount) ↦₆₄ 0#64) ∗ (zx S B d s' g' w).pwm.zeroed ∗
        ((zx S B d s' g' w).tbl3 S).zeroed ∗ ((zx S B d s' g' w).mask S).zeroed ∗
        ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oCtxTop) ↦₆₄ 0#64) ∗ ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oAskBase) ↦₆₄ (zx S B d s' g' w).askP) ∗ (zx S B d s' g' w).ask.zeroed ∗ ((zx S B d s' g' w).rk S).zeroed ∗ ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oNq) ↦₆₄ 0#64) ∗ ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oNqA) ↦₆₄ 0#64)) ∗
    (((zx S B d s' g' w).lpu2 S).zeroed ∗ ((S + ConLecheX86.Hand.Flush.ZeroSideLX8.oLpud2N) ↦₆₄ 0#64)) ∗
    (((zx S B d s' g' w).wsc S).zeroed ∗ ((zx S B d s' g' w).llq S).zeroed ∗
        ((S + ConLecheX86.Hand.Flush.ZeroSideLX8.oArenaLimitApp) ↦₆₄ ((zx S B d s' g' w).arenaEnd - 3#64))) ∗
    (((S + ConLecheX86.Hand.Flush.ZeroSideLX.oLxBase) ↦₆₄ (zx S B d s' g' w).lxP) ∗
        (zx S B d s' g' w).lx.zeroed) ∗
    (((zx S B d s' g' w).lpu S).zeroed ∗ ((S + oLpudN) ↦₆₄ 0#64)) ∗
    ((zx S B d s' g' w).t2m.zeroed ∗ (zx S B d s' g' w).t1m.zeroed ∗ (zx S B d s' g' w).roWordsF2 S ∗
        (zx S B d s' g' w).wrWordsF2' S) ∗
      (((zx S B d s' g' w).t15.zeroed ∗ (zx S B d s' g' w).lbv.zeroed ∗ (zx S B d s' g' w).roWordsJ S) ∗
        ZsPost (zx S B d s' g' w).toZsArgs S) ∗ fr S B d s' g' w ⊢
      ∃∗ p : I.P.St × I.G, ⌜zero s' g' p.1 p.2 ∧ I.LoOK p.2 lo⌝ ∗ Cells I S B d p.1 p.2

end ConLecheX86.F2.Prove.Cap16.PartZero
