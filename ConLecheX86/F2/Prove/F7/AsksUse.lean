import ConLecheX86.F2.Prove.F7.AsksCalls
import ConLecheX86.F2.Prove.Head.AsksK
import ConLecheX86.Hand.Prove.F7.AsksC
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Hand.Model.SeenBy

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KSig cStackSlack fuelTop)
open ConLecheX86.F2.Prove.Head (rmCQ)

namespace ConLecheX86.F2.Prove.F7.Asks

variable [XHost] {W : KView} (hs : W.Stk)

omit [XHost] in
theorem eax_zero {r : BitVec 64} {a : Nat} (h : r.toNat = a) (ha : a < 2 ^ 32) : (BitVec.setWidth 32 r == 0#32) = decide (a = 0) := by
  have e : (BitVec.setWidth 32 r).toNat = a := by rw [BitVec.toNat_setWidth, h]; exact Nat.mod_eq_of_lt ha
  by_cases h0 : a = 0
  · rw [decide_eq_true h0]
    exact beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [e, h0]; rfl))
  · rw [decide_eq_false h0]
    exact beq_eq_false_iff_ne.mpr fun hz => h0 (by rw [← e, hz]; rfl)

theorem asks_get_meets {k ng ng' : Nat} (hk : XInfixAt codeGet k) (hn : ng + 16 ≤ ng') (hsl : ng' ≤ cStackSlack) (wm : ConLecheX86.F2.Prove.Head.WMem (KView.withEnv W))
    (hwm : ∀ (x : KImg (KView.withEnv W)) (p : HmWords), wm.gen (hs.setSws x p).kept = wm.gen x.kept ∧ wm.walk (hs.setSws x p).kept = wm.walk x.kept)
    (h : (ConLecheX86.F2.Prove.Head.getQC (KView.withEnv W) (fun fe e => probeU fe e .whnf) ng).Meets 0 (Kraken.Labels.label! "kr_x_get")) :
    (ConLecheX86.F2.Prove.Head.asksGetK (KView.withEnv W) wm ng').Meets 0 (Kraken.Labels.label! "asks_get") := by
  refine asks_get_of hs hk (nd := ng) (qo := fun _ σ x φ _ σ' x' φ' => σ' = σ ∧ x' = x ∧ φ' = φ) (f := fun h fe e => probeU fe e .whnf h) (c := fun a => a.isSome)
    ⟨hn, hsl, ?_, ?_, ?_, ?_, ?_⟩ ?_ h
  · intro σ a t t' h1 h2 h3
    exact ⟨by rw [h1]; exact h3.1, by rw [h2]; exact h3.2.1, h3.2.2⟩
  · intro v σ σ1 s s' h0 h1 h2
    cases v with
    | none => show s'.regs.rax.toBitVec.toNat = 0; rw [h1]; exact h2
    | some a => exact ⟨by rw [h1]; exact h2.1, by rw [h0]; exact h2.2⟩
  · intro a fe e σ v σ' h1
    cases v with
    | none => show (probeU fe e .whnf a σ >>= fun p => _) = _; rw [h1]; rfl
    | some b => show (probeU fe e .whnf a σ >>= fun p => _) = _; rw [h1]; rfl
  · intro a σ x φ v σ' x' φ' h0 h1
    cases v with
    | none => exact ⟨fun _ => ⟨h1.1, h1.2.1⟩, fun hne => absurd rfl hne, h1.2.2⟩
    | some b => cases h0
  · intro a σ x φ v σ' x' φ' h0 h1
    cases v with
    | none => cases h0
    | some b =>
      obtain ⟨e1, e2, e3⟩ := h1
      subst e1; subst e2; subst e3
      exact ⟨fun hc => absurd hc (Option.some_ne_none _), fun _ => ⟨rfl, (hwm x' _).1, (hwm x' _).2⟩, rfl⟩
  · intro v fe x σ s hrep h1
    cases v with
    | none => rw [eax_zero (a := 0) h1 (by decide)]; rfl
    | some b =>
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h1.2
      obtain ⟨-, -, h2, -, h32⟩ := ConLecheX86.Prove.Store.live_facts2 hrep.1 he
      have h0 : b ≠ 0 := by rintro rfl; exact absurd h2 (by decide)
      rw [eax_zero h1.1 h32, decide_eq_false h0]; rfl

end ConLecheX86.F2.Prove.F7.Asks
