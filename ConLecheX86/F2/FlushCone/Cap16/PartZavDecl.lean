import ConLecheX86.F2.FlushCone.Cap16.ZeroRecordJ
import ConLecheX86.F2.FlushCone.Cap16.PromoLawsCM
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.F2.Prove.Cap16.PartLaws (rvC PadsCM)

namespace ConLecheX86.F2.Prove.Cap16.PartZavDecl

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (DF : DeclFacts2 L2)

/-- **`hdecl` at the instance** (`theZeroLawsJ`'s binder with `W := bvarViewCM`, `RVx := rvC`): the declaration
rows below the promotion top after `cap_promote` are the entry store's. `PostPure`'s conjunct (4) read through
`M3Pure`; the three ties (`x.P`, `x.st`, `st2`) are `rfl`. -/
theorem hdecl_cm (hpads : PadsCM M F11 Front Lw L DF) (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop} :
    ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)),
      M3Pure (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads)
        (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      ∀ n : Handle, n < w.g.o.2.promoTop.toNat → w.st2.declOf n = w.s.core.store.declOf n := by
  intro S B s' g' w hp n hn
  obtain ⟨-, -, -, -, -, hpost, -⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdecl, -⟩ := hpost
  exact hdecl n hn

end

end ConLecheX86.F2.Prove.Cap16.PartZavDecl
