import ConLecheX86.Hand.F2.Prove.F9.CurLawsAt
import ConLecheX86.F2.Cap16.DrvFoldFR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2At theFlushCMAt capViewCM)
open ConLecheX86.F2.Prove.F9.IfaceWholeAt (ifaceWholeMapAtR initOf)

namespace ConLecheX86.F2.Prove.F9.Cur

variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) (DFA : DeclFacts2At M L2)

/-- The fold's fact about the cursor, at the interface's own types. -/
def CuAt (σ : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).P.St) (g : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).G) : Prop :=
  CurF (capViewCM F11 Front M Lw) σ g

theorem CuAt.ok {σ : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).P.St} {g : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).G}
    (h : CuAt M F11 Front Lw L σ g) : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).CurOK σ g := h.1

theorem CuAt.start {σ : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).P.St} {g : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).G}
    (h : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).cur σ = 2) (hc : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).CurOK σ g) : CuAt M F11 Front Lw L σ g :=
  CurF.start h hc

theorem CuAt.step {d : ConLecheX86.Prove.F1.Decl.DeclImg} {k : Nat} {r : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).P.Rec}
    {σ σ' : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).P.St} {g g' : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).G}
    (hd : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).DeclAt d k r) (hl : (theFlushCMAt M F11 Front Lw L DFA).LiveF σ g r)
    (hc : CuAt M F11 Front Lw L σ g) (hs : declStep (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).P r σ = .ok ((), σ'))
    (hg : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).Grows σ g σ' g') :
    (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).cur σ' =
        (if 2 ≤ (d.dw.getD (4 * k) 0#64).toNat % 256 ∧ (d.dw.getD (4 * k) 0#64).toNat % 256 ≤ 4 then
          max (max ((ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).cur σ) ((d.dw.getD (4 * k + 2) 0#64).toNat % 2 ^ 32)) ((d.dw.getD (4 * k + 2) 0#64).toNat / 2 ^ 32)
        else (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).cur σ) ∧
      CuAt M F11 Front Lw L σ' g' := by
  have hs1 : declStep (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB (initOf M)) r σ = .ok ((), σ') := hs
  have he := declStep_cur hs1
  exact ⟨he.trans (curNext_words hd _), CurF.step hl hc hg he⟩

/-- **Over a flush**: the cursor stays. -/
theorem CuAt.flush {σ σ' : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).P.St} {g g' : (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).G}
    (hc : CuAt M F11 Front Lw L σ g) (hF : (theFlushCMAt M F11 Front Lw L DFA).Fl σ g σ' g') :
    (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).cur σ' = (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L).cur σ ∧ CuAt M F11 Front Lw L σ' g' :=
  have hF' : ConLecheX86.F2.Prove.F9.FlushInst.FlTheCM M F11 Front Lw σ g σ' g' := hF
  ⟨hF'.2.1, CurF.move hc hF'.1 hF'.2.1⟩

/-- **The cursor's laws of the fold** at the flush interface of the twin. -/
theorem curLaws_at : ∃ Cu, ConLecheX86.F2.Cap16.DrvFoldR.CurLaws (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (theFlushCMAt M F11 Front Lw L DFA) Cu :=
  ⟨CuAt M F11 Front Lw L, ⟨fun h => CuAt.ok M F11 Front Lw L h, fun h hc => CuAt.start M F11 Front Lw L h hc,
    fun _ _ _ _ _ _ _ _ _ hd hl _ _ hc hs hg => CuAt.step M F11 Front Lw L DFA hd hl hc hs hg, fun _ _ _ _ hc hF => CuAt.flush M F11 Front Lw L DFA hc hF⟩⟩

end ConLecheX86.F2.Prove.F9.Cur
