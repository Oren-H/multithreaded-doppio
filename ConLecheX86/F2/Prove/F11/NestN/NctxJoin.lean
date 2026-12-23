import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.NestN.NctxLemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix NctxPre NsRO)

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

variable [XHost]

/-- **A read-only word list cut in two**: the words of `l₁` from `a`, the words of `l₂` from `a + 8 |l₁|`. -/
theorem words64RO_append :
    ∀ (l₁ l₂ : List (BitVec 64)) (a : BitVec 64),
      (a ↦₆₄ᵣ* (l₁ ++ l₂)) = (a ↦₆₄ᵣ* l₁) ∗ ((a + BitVec.ofNat 64 (8 * l₁.length)) ↦₆₄ᵣ* l₂)
  | [], l₂, a => by
    have h0 : a + BitVec.ofNat 64 (8 * ([] : List (BitVec 64)).length) = a := by
      apply BitVec.eq_of_toNat_eq
      simp only [List.length_nil, Nat.mul_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := a.isLt; omega
    rw [List.nil_append, h0, pointsToWords64RO_nil, emp_sepConj]
  | w :: ws, l₂, a => by
    have h8 : a + 8#64 + BitVec.ofNat 64 (8 * ws.length) =
        a + BitVec.ofNat 64 (8 * (w :: ws).length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [List.cons_append, pointsToWords64RO_cons, pointsToWords64RO_cons,
      words64RO_append ws l₂ (a + 8#64), sepConj_assoc, h8]

/-- **The NCTX record closed**: the nine words, the frozen `NC_HOLES` cell with the hole list and the word 10
make `NctxFix`. -/
theorem nctxFix_of_pre (C H : BitVec 64) (ctx : NestCtx) (hs : List Handle)
    (hlen : hs.length = ctx.names.length) :
    NctxPre C ctx ∗ ((C + 72#64) ↦₆₄ᵣ H) ∗ HsRO H hs ⊢ NctxFix C ctx hs := by
  rw [NctxPre, sepExists_sepConj]
  refine sepExists_elim (fun cw => ?_)
  rw [sepConj_assoc]
  refine Entails.pure_left (fun hp => ?_)
  obtain ⟨h9, hk, hnp, hpar, hnid, hform, hlps, hsort, hlvls, hbd, hrd⟩ := hp
  refine Entails.sepExists_right (cw ++ [H, 0#64]) ?_
  have hget : ∀ i, i < 9 → (cw ++ [H, 0#64]).getD i 0#64 = cw.getD i 0#64 := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  have hget9 : (cw ++ [H, 0#64]).getD 9 0#64 = H := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h9]
    rfl
  have hget10 : (cw ++ [H, 0#64]).getD 10 0#64 = 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h9]
    rfl
  have hlo : ∀ i, i < 9 → lo32 (cw ++ [H, 0#64]) i = lo32 cw i := by
    intro i hi; unfold lo32; rw [hget i hi]
  have hhi : ∀ i, i < 9 → hi32 (cw ++ [H, 0#64]) i = hi32 cw i := by
    intro i hi; unfold hi32; rw [hget i hi]
  refine Entails.pure_right ⟨by simp only [List.length_append, h9]; rfl,
    by rw [hlo 0 (by omega)]; exact hk, by rw [hhi 0 (by omega)]; exact hnp, hpar, hnid, hform,
    hlen, by rw [hget 3 (by omega)]; exact hlps, by rw [hlo 7 (by omega)]; exact hsort,
    by rw [hhi 7 (by omega)]; exact hlvls, by rw [hget 8 (by omega)]; exact hbd, hget10, hrd⟩ ?_
  rw [words64RO_append, h9]
  have h72 : C + BitVec.ofNat 64 (8 * 9) = C + 72#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h80 : C + 72#64 + 8#64 = C + 80#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := C.isLt; omega
  rw [h72, pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, h80]
  simp only [hget 1 (by omega), hget 2 (by omega), hget 4 (by omega), hget 5 (by omega),
    hget 6 (by omega), hget9]
  xent

end ConLecheX86.F2.Prove.F11.NestN.Nctx
