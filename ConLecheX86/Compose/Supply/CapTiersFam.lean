import ConLecheX86.Prove.F9.ClCheckCapAssemble
import ConLecheX86.Prove.F9.ClPartsELJ
import ConLecheX86.Prove.F9.ClCheckCapSmall
import ConLecheX86.M4a.FrontPacked
import ConLecheX86.Prove.F9.FlushInstTheM

open Kraken.X64

namespace ConLecheX86.Prove.F9.ClCheckJoin

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs PureAccepts)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.Prove.F9.IfaceWhole (St DG Outer IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (cellsAt nb)
open ConLecheX86.Prove.Cap (Args reads inWords)
open ConLecheX86.Compose.OuterCap (theOuterCM CapPureM smallBit smallBit_full)
open ConLecheX86.Prove.F9.ClCheckCap

section

variable {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room}
  {cap : Nat} {preB : ByteArray}

variable [XHost] (Of : CallArgs → Outer) (L : IfaceWholeLaws rd room cap preB)
  (mapOf : CallArgs → LMap) (hrd : ConLecheX86.Model.Parse.ReaderSound rd)
  (h1 : 1 ≤ cap) (h2 : cap ≤ 2 ^ 32)

end

section

variable {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room}
  {cap : Nat} {preB : ByteArray}

variable [XHost] (F11 Front : Outer) (L : IfaceWholeLaws rd room cap preB)
  (mapOf : CallArgs → LMap) (Lnof : CallArgs → Nat)
  (hrd : ConLecheX86.Model.Parse.ReaderSound rd) (h1 : 1 ≤ cap) (h2 : cap ≤ 2 ^ 32)

end

section

variable {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room}
  {cap : Nat} {preB : ByteArray}

variable [XHost] (F11 Front : Outer) (Mc : LMap) (Ln : Nat)

omit [XHost] in
/-- **Two assertions that differ only beside a factor nothing satisfies are the same assertion.** -/
theorem sep_eq_of_vacuous_right {A B VT : SepProp} (h : ∀ hh, ¬ VT.holds hh) : (A ∗ VT) = (B ∗ VT) := by
  ext hh
  simp only [SepProp.sepConj]
  constructor
  · rintro ⟨h₁, h₂, -, -, -, hv⟩
    exact absurd hv (h h₂)
  · rintro ⟨h₁, h₂, -, -, -, hv⟩
    exact absurd hv (h h₂)

end

section

variable {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room}
  {cap : Nat} {preB : ByteArray}

variable [XHost] (F11 Front : Outer) (L : IfaceWholeLaws rd room cap preB)
  (mapOf : CallArgs → LMap) (Lnof : CallArgs → Nat)
  (hrd : ConLecheX86.Model.Parse.ReaderSound rd) (h1 : 1 ≤ cap) (h2 : cap ≤ 2 ^ 32)

end

end ConLecheX86.Prove.F9.ClCheckJoin
