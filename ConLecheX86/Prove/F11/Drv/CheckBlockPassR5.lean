import ConLecheX86.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.Prove.F11.Drv.PassMonoPL
import ConLecheX86.Prove.F11.ExtKeep.NestLiveC
import ConLecheX86.Prove.F11.ExtKeep.PosWalk
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.ExtKeep.NestAnchRead

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.Pass

open ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlockPassCode
open ConLecheX86.Prove.F11.Drv.PassShape (HdrCopy copy_getD copy_lo copy_hi)

variable [XHost]

namespace R5

omit [XHost] in
theorem roPlain_w32 (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.F9.pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem roPlain_hs (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_w32 _ _)

theorem roPlain_lps (L : BitVec 64) (l : List Handle) : ROPlain (LpsRO L l) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_w32 _ _)

theorem roAcc_mem {R : RO} {c : BitVec 64 × List (BitVec 64)} (hR : ROAcc R) (hc : c ∈ R) :
    RdOK c.1 (8 * c.2.length) := by
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    simp only [ROAcc] at hR
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hR.1
    · exact ih hR.2 hc

theorem roAcc_rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  exact (roAcc_mem hR hc).sub (8 * o) (8 * rec.length) (by omega)

omit [XHost] in
theorem numCtorsOf_eq : ∀ ms : List MemberShape, numCtorsOf ms = (ms.map (·.ctors)).flatten.length
  | [] => rfl
  | m :: ms => by
    rw [numCtorsOf, List.map_cons, List.flatten_cons, List.length_append, numCtorsOf_eq ms]

omit [XHost] in
/-- `G2.ShapeHdr` of the entry SHAPE gives it of the copy `hdr1` (the second bullet of `shapeRd_copy`). -/
theorem shapeHdr_copy {R R' : RO} {b : Blk} {p0 : BlockShape} {hdr0 hdr1 : List (BitVec 64)} {s : Handle}
    {ip : Bool} (hsub : ∀ c ∈ R, c ∈ R') (hG : G2.ShapeHdr R b p0 hdr0) (hc : HdrCopy hdr0 hdr1 s ip) :
    G2.ShapeHdr R' b { p0 with resSort := s, isProp := ip } hdr1 := by
  have e6 : hdr1.getD 6 0#64 = hdr0.getD 6 0#64 := copy_getD hc (by decide) (by decide)
  have e7 : hdr1.getD 7 0#64 = hdr0.getD 7 0#64 := copy_getD hc (by decide) (by decide)
  have e4 : hdr1.getD 4 0#64 = hdr0.getD 4 0#64 := copy_getD hc (by decide) (by decide)
  have b0 : (lo32 hdr1 3).getLsbD 0 = (lo32 hdr0 3).getLsbD 0 := hc.2.2.2.2.2.2 0 (by decide)
  obtain ⟨hl, hK0, hNP, hRS, hLg, hLps, hMs⟩ := hG
  refine ⟨hc.1, ?_, ?_, hc.2.2.2.1, ?_, ?_, ?_⟩
  · unfold ShK at hK0 ⊢; rw [copy_lo hc (by decide) (by decide)]; exact hK0
  · rw [copy_hi hc (by decide) (by decide)]; exact hNP
  · unfold ShLarge at hLg ⊢; rw [b0]; exact hLg
  · show LpsIn R' (hdr1.getD 4 0#64) _
    rw [e4]; exact PassShape.LpsIn.mono hsub hLps
  · intro i hi
    show G2.MsIn R' b (hdr1.getD 7 0#64) (hdr1.getD 6 0#64 + _) _
    rw [e6, e7]; exact PassShape.MsIn.mono hsub (hMs i hi)

/-- A CS record packed into its view. -/
theorem cs_pack {C : BitVec 64} {cs : List (CValH × Nat)} {Loc : BitVec 64 → List Handle → Prop}
    {cw : List (BitVec 64)} (h1 : CsRep cs cw) (h2 : CsLps Loc cs cw) (h3 : RdOK C (8 * cw.length)) :
    (C ↦₆₄ᵣ* cw) ⊢ CsRO C cs Loc :=
  SepProp.entails_trans (pure_intro ⟨h1, h2, h3⟩)
    (sepExists_intro (P := fun cw => ⌜CsRep cs cw ∧ CsLps Loc cs cw ∧ RdOK C (8 * cw.length)⌝ ∗ (C ↦₆₄ᵣ* cw)) cw)

end R5

variable (T : TierI)
variable {L : Leaf.EnvLink T.V}

end ConLecheX86.Prove.F11.Drv.Pass
