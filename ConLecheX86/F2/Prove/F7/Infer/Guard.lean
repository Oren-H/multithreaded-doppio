import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.GuardModel
import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.Prove.Lvl.Zww
import ConLecheX86.F2.Prove.Lvl.Zww
import ConLecheX86.Prove.Env.FindLemmas
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Infer.Guard
open_if_ns ConLecheX86.Prove.F7.Infer.Guard ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.Infer

export ConLecheX86.F2.Prove.F7.Infer.GuardSig (RdArgs RdCells readC hasLooseBVarInC hasLooseBVarC IL instListI
  GuardC1 GuardTypes GuardC3 guardC2 guardC2_outcome)

section Corrected

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end Corrected

/-! ## The statement -/

theorem struct_found {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {tb : ProjTableH} {A C : BitVec 64}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) (hT : TableAt e tb A C e.eb)
    (h1 : ∃ (o : Nat) (c : CInfoH), C = e.eb + BitVec.ofNat 64 (8 * o) ∧ CRecOK e.ews e.et o c ∧
      fe.findV st tb.structName = some c) :
    ∃ (o : Nat) (cvT : CValH) (caps : IndCapsH), C = e.eb + BitVec.ofNat 64 (8 * o) ∧
      fe.findV st tb.structName = some (.indInfo cvT caps) ∧ CRecOK e.ews e.et o (.indInfo cvT caps) := by
  obtain ⟨o, c', hC, hc', hf⟩ := h1
  obtain ⟨o', p, c, -, hC', -, hok', -, hkind, -, -, -, -⟩ := hT
  have ho6 : o + 6 ≤ e.et := hc'.1
  have ho6' : o' + 6 ≤ e.et := hok'.1
  have hlen := hr.et_le
  have hg := hr.eb_geom
  have hoo : o = o' := by
    have h2 := congrArg BitVec.toNat (hC.symm.trans hC')
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
    rw [Nat.mod_eq_of_lt (a := 8 * o) (by omega), Nat.mod_eq_of_lt (a := 8 * o') (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (a := e.eb.toNat + 8 * o') (by omega)] at h2
    omega
  subst hoo
  have hK : fld (e.ews.getD o 0) 0 8 = 4 := hkind
  have hKA := hc'.2.2.2.2
  cases c' with
  | indInfo cvT caps => exact ⟨o, cvT, caps, hC, hf, hc'⟩
  | axiomInfo cv => exact absurd ((hKA : fld (e.ews.getD o 0) 0 8 = 1).symm.trans hK) (by decide)
  | defnInfo cv _ _ => exact absurd (hKA.1.symm.trans hK) (by decide)
  | thmInfo cv => exact absurd ((hKA : fld (e.ews.getD o 0) 0 8 = 3).symm.trans hK) (by decide)
  | ctorInfo cv _ _ _ => exact absurd (hKA.1.symm.trans hK) (by decide)
  | recInfo cv _ _ _ _ => exact absurd (hKA.1.symm.trans hK) (by decide)

theorem found_type_live {fe : EnvV} {st : Store} (h : GuardTypes fe st) {n : Handle} {c : CInfoH}
    (hf : fe.findV st n = some c) : LiveE st c.cv.type := h n c hf

end ConLecheX86.F2.Prove.F7.Infer.Guard
