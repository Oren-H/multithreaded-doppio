import ConLecheX86.Prove.Nat.NatEntries
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.Nat.View
import ConLecheX86.Prove.Nat.Make
import ConLecheX86.Prove.Nat.Sub
import ConLecheX86.Prove.Nat.LimbHelp
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import X86WP.Rules.Gap.Stack

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Nat.SuccPred

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.Pilot

/-! ## Word lists and the arena slice -/

theorem take_split (p : BitVec 64) (l : List (BitVec 64)) (n : Nat) (hn : n ≤ l.length) :
    (p ↦₆₄* l) = (p ↦₆₄* l.take n) ∗ ((p + BitVec.ofNat 64 (8 * n)) ↦₆₄* l.drop n) := by
  conv => lhs; rw [← List.take_append_drop n l]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left hn]

/-- The value of `n`'s limbs plus `[1]` is `n + 1`. -/
theorem add_one (l : List (BitVec 64)) : Nat.add (natOfWords l) (natOfWords [1#64]) = natOfWords l + 1 := by
  simp [natOfWords]

theorem sub_one (l : List (BitVec 64)) : natOfWords l - natOfWords [1#64] = natOfWords l - 1 := by
  simp [natOfWords]

/-- A value on at most `2^24` limbs passes con-leche's size limit. -/
theorem size_le {l : List (BitVec 64)} {v : Nat} (hv : natOfWords l = v) (h0 : v ≠ 0) (hl : l.length ≤ 2 ^ 24) :
    ConLeche.Cached.natSizeBytes v ≤ Node.maxNat := by
  have h1 := natOfWords_lt l
  rw [hv] at h1
  have h2 := (Nat.log2_lt h0).2 h1
  unfold ConLeche.Cached.natSizeBytes
  simp only [Node.maxNat, ConLeche.Cached.maxNatSizeDefault]
  have h3 : v.log2 / 64 < l.length := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact h2
  omega

variable [XHost]

/-! ## The callees on owned memory (`meets_lend`) -/

/-- `pilot_nat_add` with both inputs owned by the caller. -/
def natAddOwnC : Contract ConLecheX86.Pilot.Args :=
  lendC natAddC (fun x _ => (x.pa ↦₆₄* x.a) ∗ (x.pb ↦₆₄* x.b)) (fun x _ => x.po ↦₆₄* x.o)
    (fun x _ s => ∃∗ o' : List (BitVec 64), ⌜AddResult x s.regs.rax.toBitVec o'⌝ ∗ (x.po ↦₆₄* o'))

theorem natAddOwn_meets {d : Nat} {e : Int64} (h : natAddC.Meets d e) : natAddOwnC.Meets d e := by
  refine meets_lend h _ (fun x _ => (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b)) _ _
    (fun x _ => Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.pointsToWords64 _ _))
    (fun x _ => by simp only [natAddC]; rw [SepProp.sepConj_assoc]; exact SepProp.entails_refl _)
    (fun x _ s => ?_) (fun x _ s => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.pointsToWords64 _ _))
  simp only [natAddC]
  refine Lend.post_sepExists fun o' => ?_
  exact keep_last3 _ _ _ _

/-- `nat_sub` with both inputs owned by the caller. -/
def natSubOwnC : Contract Sub.Args :=
  lendC Sub.natSubC (fun x _ => (x.pa ↦₆₄* x.a) ∗ (x.pb ↦₆₄* x.b)) (fun x _ => x.po ↦₆₄* x.o)
    (fun x _ s => ∃∗ o' : List (BitVec 64), ⌜Sub.SubResult x s.regs.rax.toBitVec o'⌝ ∗ (x.po ↦₆₄* o'))

theorem natSubOwn_meets {d : Nat} {e : Int64} (h : Sub.natSubC.Meets d e) : natSubOwnC.Meets d e := by
  refine meets_lend h _ (fun x _ => (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b)) _ _
    (fun x _ => Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.pointsToWords64 _ _))
    (fun x _ => by simp only [Sub.natSubC]; rw [SepProp.sepConj_assoc]; exact SepProp.entails_refl _)
    (fun x _ s => ?_) (fun x _ s => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.pointsToWords64 _ _))
  simp only [Sub.natSubC]
  refine Lend.post_sepExists fun o' => ?_
  exact keep_last3 _ _ _ _

/-! ## The answer -/

/-- The post of `nat_view` (a pure fact and the store) opened in the continuation of the call. -/
theorem wpS_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F P : SepProp} {φ : Prop}
    (h : φ → X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ (B ∗ (P ∗ F))))) :
    X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ (B ∗ ((⌜φ⌝ ∗ P) ∗ F)))) := by
  intro m hm
  rw [SepProp.sepConj_assoc (⌜φ⌝) P F, SepProp.sepConj_left_comm B (⌜φ⌝) _,
    SepProp.sepConj_left_comm A (⌜φ⌝) _] at hm
  obtain ⟨hφ, hm⟩ := sat_pure_out hm
  exact h hφ m hm

/-- The pushed word `[1]` is readable (it lies in the entry's stack room). -/
theorem push_rd {r : BitVec 64} {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hW : X86WP.WrOK (r - BitVec.ofNat 64 (dg + 16)) (dg + 24)) : X86WP.RdOK (r - 8#64) (8 * [1#64].length) :=
  X86WP.RdOK.within_wr hW (by
    rw [X86WP.sub_sub_sub_cancel]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, List.length_cons,
      List.length_nil]; omega)

/-! ## `nat_succ` -/

/-! ## `nat_pred` -/

/-! ## The functions -/

end ConLecheX86.Prove.Nat.SuccPred
