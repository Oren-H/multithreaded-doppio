import ConLecheX86.FlushCone.Cap16.PartZeroJoin
import ConLecheX86.FlushCone.Cap16.PromoteDataCM
import ConLecheX86.FlushCone.Cap16.FlushZero

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.Prove.Cap16 (RehashView)
open ConLecheX86.Prove.Cap16.ZeroSide (Area ZsArgsJ ZsArgsAccJ ZsArgsOKJ)

namespace ConLecheX86.Prove.Cap16.PartZeroCM

open ConLecheX86.Prove.Cap16
open ConLecheX86.Prove.Cap16.PartZero (M3W zeroSt M3Pure)
open ConLecheX86.Prove.Cap16.Part119 (PromoData ghost)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.Prove.F9.FlushInst (TiledW capViewCM theFlushCM)
open ConLecheX86.Prove.Cap16.PartStep (ICM)
open ConLecheX86.Prove.Cap16.DataCM (dataCM)

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L))

/-- **The zero side's ghost at `theFlushCM`**, read off the view the frame carries and the cap words. The table
above says where each value comes from. -/
def zsOf (S B : BitVec 64) (d : DeclImg) (s' : St) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) : ZsArgsJ :=
  let k := w.g.w.kept
  let c := w.g.o.2
  { xmap := ⟨k.x.mbase, k.x.slots⟩
    xrec := ⟨k.x.rbase, k.x.recs⟩
    pair := ⟨k.p.base, k.p.ws⟩
    rulet := ⟨k.rule.base, k.rule.ws⟩
    leqv := ⟨k.leqv.base, k.leqv.ws⟩
    inst := ⟨c.instBase, List.replicate c.instN 0#64⟩
    warea := k.walk
    wbase := k.wb
    gen := k.gen
    xrecTop := BitVec.ofNat 64 k.x.top
    xmapCount := BitVec.ofNat 64 k.x.count
    pnN := BitVec.ofNat 64 w.s.pst.parsed.size
    pnNext := BitVec.ofNat 64 w.s.pst.next
    arenaTop := BitVec.ofNat 64 w.img2.top
    arenaLimit := BitVec.ofNat 64 w.img2.limit
    flushN := c.flushN
    scrBase := BitVec.ofNat 64 (W.scr S B w.s w.g).toNat
    arenaEnd := c.arenaEnd
    xmapMask := BitVec.ofNat 64 ((k.x.n - 1) * 8)
    xrecLimit := BitVec.ofNat 64 k.x.rlim
    pairMask := BitVec.ofNat 64 ((k.p.n - 1) * 32)
    ruletMask := BitVec.ofNat 64 ((2 ^ k.rule.lg - 1) * 16)
    leqvMask := BitVec.ofNat 64 ((2 ^ k.leqv.lg - 1) * 16)
    instMask := c.instMask
    t15 := ⟨k.l.base, k.l.ws⟩
    lbv := ⟨k.lbvB, k.lbv⟩
    localMask := BitVec.ofNat 64 ((2 ^ k.l.lg - 1) * 32) }

/-- **`ZeroCMJ.sz` at this instance**: the state after the zero step is the retop to `S_SCR_BASE` with the
capacity `S_ARENA_END`, as `ZeroStepCM` asks. It does not depend on which
walk case the call took. -/
def szOf (S B : BitVec 64) (d : DeclImg) (s' : St) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) : St :=
  zeroSt g'.o.2.scrBase.toNat g'.o.2.arenaEnd.toNat s'

section
variable {RVt : RehashView (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L) W}
  {promoteT : St → DG (theOuterCM F11 Front M Lw) → St → DG (theOuterCM F11 Front M Lw) → Prop}

end

section
variable {F : FlushI (ICM M F11 Front Lw L)} {RV : RehashView (ICM M F11 Front Lw L) F W}
  {D : PromoData (ICM M F11 Front Lw L)}
  {promote : St → DG (theOuterCM F11 Front M Lw) → St → DG (theOuterCM F11 Front M Lw) → Prop}

end

def zeroKeptOf (k : ConLecheX86.Prove.View.KeptW) (gw : BitVec 32) (aw : List (BitVec 64)) :
    ConLecheX86.Prove.View.KeptW :=
  { k with
    x := { k.x with
      slots := List.replicate k.x.slots.length 0#64
      recs := List.replicate k.x.recs.length 0#64
      top := 1
      count := 0 }
    p := { k.p with ws := List.replicate k.p.ws.length 0#64 }
    rule := { k.rule with ws := List.replicate k.rule.ws.length 0#64 }
    leqv := { k.leqv with ws := List.replicate k.leqv.ws.length 0#64 }
    l := { k.l with ws := List.replicate k.l.ws.length 0#64 }
    lbv := List.replicate k.lbv.length 0#64
    gen := gw
    walk := aw }

def gzOf (S B : BitVec 64) (d : DeclImg) (s' : St) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)) :
    DG (theOuterCM F11 Front M Lw) :=
  { g' with
    o := (g'.o.1, { g'.o.2 with flushN := g'.o.2.flushN + 1#64 })
    w := { g'.w with
      img := ConLecheX86.Prove.Cap16.ZeroJoin.afterImg w.img2
        (w.img'.ws.drop g'.o.2.promoLimit.toNat)
        g'.o.2.scrBase.toNat g'.o.2.arenaEnd.toNat
      kept := zeroKeptOf g'.w.kept gw aw } }

section
variable {RV : RehashView (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L) W}
  {promote : St → DG (theOuterCM F11 Front M Lw) → St → DG (theOuterCM F11 Front M Lw) → Prop}

end

/-! ## The view at the state after the step -/

end

end ConLecheX86.Prove.Cap16.PartZeroCM
