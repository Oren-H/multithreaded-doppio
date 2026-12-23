import ConLecheX86.FlushCone.Cap16.ZeroCMInst

open Kraken.X64

namespace ConLecheX86.Prove.Cap16.ZeroAfter

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws fvW)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.Prove.Cap16 (RehashView)
open ConLecheX86.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.Prove.F9.FlushInst (theFlushCM)
open ConLecheX86.Prove.Cap16.PartStep (ICM)
open ConLecheX86.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.Prove.Cap16.PartZeroCM (szOf gzOf zsOf)

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L))
  {RV : RehashView (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L) W}
  {promote : St → DG (theOuterCM F11 Front M Lw) → St → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St → DG (theOuterCM F11 Front M Lw) → Nat)

def WStore : Prop := ∀ s : St, W.store s = s.core.store

/-! ## Conjuncts 5 and 6 of `AfterFacts`, and the statement of conjunct 4 -/

end

end ConLecheX86.Prove.Cap16.ZeroAfter
