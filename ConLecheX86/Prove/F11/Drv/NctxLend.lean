import ConLecheX86.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.Prove.F11.G4.P3SpecSF

open Kraken.X64

set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
  ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.Pass

open ConLecheX86.Prove.F11.Drv

/-! ## Two helpers -/

/-- A word below the cut is the same word in the first `n` words. -/
theorem getD_take_lt (l : List (BitVec 64)) {n i : Nat} (hi : i < n) :
    (l.take n).getD i 0#64 = l.getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hi]

/-- The permutation of the NCTX's eight parts: the first words with the names and the parameters and the holes for
the callee, the rest kept. -/
theorem perm8 (W8 W8' H1 L2 H4 N5 H6 H9 : SepProp) :
    ((W8 ∗ W8') ∗ (H1 ∗ (L2 ∗ (H4 ∗ (N5 ∗ (H6 ∗ H9)))))) =
      (((W8 ∗ (H1 ∗ H4)) ∗ H9) ∗ (W8' ∗ (L2 ∗ (N5 ∗ H6)))) := by
  simp only [sepConj_assoc]
  rw [sepConj_left_comm W8' H1 (L2 ∗ (H4 ∗ (N5 ∗ (H6 ∗ H9)))),
    sepConj_left_comm L2 H4 (N5 ∗ (H6 ∗ H9)),
    sepConj_left_comm W8' H4 (L2 ∗ (N5 ∗ (H6 ∗ H9))),
    sepConj_comm H6 H9,
    sepConj_left_comm N5 H9 H6,
    sepConj_left_comm L2 H9 (N5 ∗ H6),
    sepConj_left_comm W8' H9 (L2 ∗ (N5 ∗ H6))]

variable [XHost]

/-! ## The two halves of the NCTX record -/

/-- **What `ib_class_seeds` does not read**: the words from word 8 on, the level parameters, the name indices and
the formers' types. -/
def NctxRest (C : BitVec 64) (ctx : NestCtx) (cw : List (BitVec 64)) : SepProp :=
  ((C + 64#64) ↦₆₄ᵣ* cw.drop 8) ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗
    Nest.NsRO (cw.getD 5 0#64) ctx.nIdxs ∗ HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type))

/-- **What `ib_class_seeds` reads** (its `xcells` minus the MS): the first 8 words with the names and the canonical
parameters, and the holes. -/
def NctxX (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : SepProp :=
  G4.P3.ClassSeeds.NctxRO C (cw.take 8) ctx ∗ HsRO (cw.getD 9 0#64) holes

/-! ## Take, give back, duplicate -/

/-- **The NCTX record splits into the part the callee reads and the rest.** -/
theorem nctx_take {C : BitVec 64} {ctx : NestCtx} {holes : List Handle} {cw : List (BitVec 64)}
    (hp : NctxP C ctx holes cw) :
    NctxBody C ctx holes cw ⊢ NctxX C ctx holes cw ∗ NctxRest C ctx cw := by
  obtain ⟨hlen, hk, hnp, hpar, hni, hfo, hho, hlps, hsort, hlvls, hb, h10, hrd⟩ := hp
  have h8 : (cw.take 8).length = 8 := by rw [List.length_take, hlen]; omega
  have hsplit : (C ↦₆₄ᵣ* cw) = ((C ↦₆₄ᵣ* cw.take 8) ∗ ((C + 64#64) ↦₆₄ᵣ* cw.drop 8)) := by
    rw [wordsRO_split C cw 8, h8]
  have hP8 : (cw.take 8).length = 8 ∧ (lo32 (cw.take 8) 0).toNat = ctx.names.length ∧
      (hi32 (cw.take 8) 0).toNat = ctx.nP ∧ (hi32 (cw.take 8) 7).toNat = ctx.lvls ∧
      ctx.params.length = ctx.nP ∧ RdOK C 64 := by
    refine ⟨h8, ?_, ?_, ?_, hpar, hrd.within (by simp)⟩
    · show (BitVec.setWidth 32 ((cw.take 8).getD 0 0#64)).toNat = ctx.names.length
      rw [getD_take_lt cw (show (0 : Nat) < 8 by omega)]
      exact hk
    · show (BitVec.setWidth 32 ((cw.take 8).getD 0 0#64 >>> 32)).toNat = ctx.nP
      rw [getD_take_lt cw (show (0 : Nat) < 8 by omega)]
      exact hnp
    · show (BitVec.setWidth 32 ((cw.take 8).getD 7 0#64 >>> 32)).toNat = ctx.lvls
      rw [getD_take_lt cw (show (7 : Nat) < 8 by omega)]
      exact hlvls
  simp only [NctxBody, NctxX, NctxRest, G4.P3.ClassSeeds.NctxRO]
  rw [hsplit, getD_take_lt cw (show (1 : Nat) < 8 by omega),
    getD_take_lt cw (show (4 : Nat) < 8 by omega),
    perm8 (C ↦₆₄ᵣ* cw.take 8) ((C + 64#64) ↦₆₄ᵣ* cw.drop 8)
      (HsRO (cw.getD 1 0#64) ctx.names) (LpsRO (cw.getD 2 0#64) ctx.lps)
      (HsRO (cw.getD 4 0#64) ctx.params) (Nest.NsRO (cw.getD 5 0#64) ctx.nIdxs)
      (HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type))) (HsRO (cw.getD 9 0#64) holes)]
  exact sepConj_mono_left (sepConj_mono_left (pure_intro hP8))

theorem nctx_give {C : BitVec 64} {ctx : NestCtx} {holes : List Handle} {cw : List (BitVec 64)}
    (hp : NctxP C ctx holes cw) :
    NctxX C ctx holes cw ∗ NctxRest C ctx cw ⊢ NctxBody C ctx holes cw := by
  obtain ⟨hlen, hk, hnp, hpar, hni, hfo, hho, hlps, hsort, hlvls, hb, h10, hrd⟩ := hp
  have h8 : (cw.take 8).length = 8 := by rw [List.length_take, hlen]; omega
  have hsplit : (C ↦₆₄ᵣ* cw) = ((C ↦₆₄ᵣ* cw.take 8) ∗ ((C + 64#64) ↦₆₄ᵣ* cw.drop 8)) := by
    rw [wordsRO_split C cw 8, h8]
  simp only [NctxBody, NctxX, NctxRest, G4.P3.ClassSeeds.NctxRO]
  rw [hsplit, getD_take_lt cw (show (1 : Nat) < 8 by omega),
    getD_take_lt cw (show (4 : Nat) < 8 by omega),
    perm8 (C ↦₆₄ᵣ* cw.take 8) ((C + 64#64) ↦₆₄ᵣ* cw.drop 8)
      (HsRO (cw.getD 1 0#64) ctx.names) (LpsRO (cw.getD 2 0#64) ctx.lps)
      (HsRO (cw.getD 4 0#64) ctx.params) (Nest.NsRO (cw.getD 5 0#64) ctx.nIdxs)
      (HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type))) (HsRO (cw.getD 9 0#64) holes)]
  exact sepConj_mono_left (sepConj_mono_left (pure_elim fun _ => entails_refl _))

/-- The part the callee reads is read-only. -/
theorem nctxX_ro (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) :
    ROPlain (NctxX C ctx holes cw) :=
  ((ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    ((NestSt.RO.hsRO _ _).sepConj (NestSt.RO.hsRO _ _)))).sepConj (NestSt.RO.hsRO _ _)

/-- **A second copy of the part costs nothing** (it is read-only). -/
theorem nctxX_dup (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) :
    NctxX C ctx holes cw ⊢ NctxX C ctx holes cw ∗ NctxX C ctx holes cw :=
  Lend.dup (nctxX_ro C ctx holes cw)

end ConLecheX86.Prove.F11.Drv.Pass
