import ConLecheX86.Plain.F2.Prove.F1.PsLines6Cuts

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The fixed words and the multiplier. -/
def KtFix (S : BitVec 64) : SepProp := ((S + 2425240#64) ↦₆₄* ktxt) ∗ ((S + 2425560#64) ↦₆₄ cMul)

/-- The names' table with these keys and lengths. -/
def KnOpen (S : BitVec 64) (ks : List (BitVec 64)) (ns : List (BitVec 32)) : SepProp :=
  ((S + 2428928#64) ↦₆₄* ks) ∗ X86WP.Heap.pointsToWords32 (S + 2461696#64) ns

/-- The loop's memory with the table open. -/
abbrev LoopKn (dc : Nat) (x : LsArgs V (withTab W)) (A R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W)) (g : Rd) (r : BitVec 64)
    (ks : List (BitVec 64)) (ns : List (BitVec 32)) : SepProp :=
  LoopMem dc x (A ∗ ((KtFix t.regs.r14.toBitVec ∗ KnOpen t.regs.r14.toBitVec ks ns) ∗ R)) ra t q g r

theorem loopMem_fr (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W)) (g : Rd) (r : BitVec 64) :
    LoopMem dc x R ra t q g r = (LoopMem dc x emp ra t q g r ∗ R) := by
  simp only [LoopMem, sepConj_emp, sepConj_assoc]

/-- **The table opened.** -/
theorem kn_open {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {dc : Nat} {x : LsArgs V (withTab W)} {A R : SepProp}
    {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd} {r : BitVec 64}
    (h : ∀ (ks : List (BitVec 64)) (ns : List (BitVec 32)), KnTab ks ns → ks[0]? ≠ some 0#64 → wpS p Q E s (Satisfies (LoopKn dc x A R ra t q g r ks ns))) :
    wpS p Q E s (Satisfies (LoopMem dc x (A ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t q g r)) := by
  intro m hm
  rw [loopMem_fr] at hm
  have h1 : (LoopMem dc x emp ra t q g r ∗ (A ∗ (KtCells t.regs.r14.toBitVec ∗ R))) ⊢
      ∃∗ ks : List (BitVec 64), ∃∗ ns : List (BitVec 32), ⌜KnTab ks ns ∧ ks[0]? ≠ some 0#64⌝ ∗ LoopKn dc x A R ra t q g r ks ns := by
    simp only [LoopKn]
    rw [show (fun ks : List (BitVec 64) => ∃∗ ns : List (BitVec 32), ⌜KnTab ks ns ∧ ks[0]? ≠ some 0#64⌝ ∗
        LoopMem dc x (A ∗ ((KtFix t.regs.r14.toBitVec ∗ KnOpen t.regs.r14.toBitVec ks ns) ∗ R)) ra t q g r) =
        (fun ks => ∃∗ ns : List (BitVec 32), ⌜KnTab ks ns ∧ ks[0]? ≠ some 0#64⌝ ∗
        (LoopMem dc x emp ra t q g r ∗ (A ∗ ((KtFix t.regs.r14.toBitVec ∗ KnOpen t.regs.r14.toBitVec ks ns) ∗ R)))) from by
      funext ks; congr 1; funext ns; rw [loopMem_fr]]
    generalize LoopMem dc x emp ra t q g r = B
    unfold KtCells KnCells KtFix KnOpen
    simp only [sepExists_sepConj, sepConj_sepExists]
    refine sepExists_elim fun ks => sepExists_elim fun ns => entails_trans ?_ (sepExists_intro ks)
    refine entails_trans (Entails.of_eq ?_) (sepExists_intro ns)
    ac_rfl
  have hm1 := Satisfies.mono h1 hm
  obtain ⟨hh, ⟨ks, ns, hs⟩, hd⟩ := hm1
  dsimp only at hs
  rw [pure_sepConj] at hs
  obtain ⟨⟨hT, h0⟩, hs⟩ := hs
  exact h ks ns hT h0 m ⟨hh, hs, hd⟩

/-- **The table closed**, with whatever stands in it now. -/
theorem kn_close {m : Mem 64} {dc : Nat} {x : LsArgs V (withTab W)} {A R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd} {r : BitVec 64}
    {ks : List (BitVec 64)} {ns : List (BitVec 32)} (hT : KnTab ks ns) (h0 : ks[0]? ≠ some 0#64) (hm : m ⊨ LoopKn dc x A R ra t q g r ks ns) :
    m ⊨ LoopMem dc x (A ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t q g r := by
  rw [LoopKn, loopMem_fr] at hm
  rw [loopMem_fr]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm
  unfold KtCells KnCells KtFix KnOpen
  rw [sepConj_assoc]
  refine sepConj_mono_right (sepConj_mono_right ?_)
  exact entails_trans (entails_trans (pure_intro ⟨hT, h0⟩) (sepExists_intro (P := fun ns => ⌜KnTab ks ns ∧ ks[0]? ≠ some 0#64⌝ ∗ ((_ ↦₆₄* ks) ∗ X86WP.Heap.pointsToWords32 _ ns)) ns))
    (sepExists_intro (P := fun ks => ∃∗ ns : List (BitVec 32), ⌜KnTab ks ns ∧ ks[0]? ≠ some 0#64⌝ ∗ ((_ ↦₆₄* ks) ∗ X86WP.Heap.pointsToWords32 _ ns)) ks)

section
variable {dc : Nat} {x : LsArgs V (withTab W)} {A R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd} {r S idx : BitVec 64}
  {ks : List (BitVec 64)} {ns : List (BitVec 32)}

theorem kn_mul_rd (hS : S = t.regs.r14.toBitVec) : X86WP.MemRd (Satisfies (LoopKn dc x A R ra t q g r ks ns)) (S + 2425560#64) .W64 cMul := by
  subst hS
  exact MemRd.of_pts64 (by simp only [LoopKn, LoopMem, KtFix]; xent)

theorem kn_key_rd (hS : S = t.regs.r14.toBitVec) (hi : idx.toNat < ks.length) :
    X86WP.MemRd (Satisfies (LoopKn dc x A R ra t q g r ks ns)) (S + idx * 8#64 + 2428928#64) .W64 (ks.getD idx.toNat 0#64) := by
  subst hS
  exact tab_rd64 2428928 rfl (IxForm.intro _ _ _ _) (by simp only [LoopKn, LoopMem, KnOpen]; xent) hi

theorem kn_ix4 (S idx : BitVec 64) (h : idx.toNat < 4096) : (S + idx * 4#64 + 2461696#64 - (S + 2461696#64)).toNat = 4 * idx.toNat := by
  rw [show S + idx * 4#64 + 2461696#64 - (S + 2461696#64) = idx * 4#64 by generalize idx * 4#64 = z; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

theorem kn_len_rd (hS : S = t.regs.r14.toBitVec) (hl : ns.length = 4096) (hi : idx.toNat < 4096) :
    X86WP.MemRd (Satisfies (LoopKn dc x A R ra t q g r ks ns)) (S + idx * 4#64 + 2461696#64) .W32 (ns.getD idx.toNat 0#32) := by
  subst hS
  have h := MemRd.of_words32_in (P := LoopKn dc x A R ra t q g r ks ns) (a := t.regs.r14.toBitVec + 2461696#64) (vs := ns)
    (by simp only [LoopKn, LoopMem, KnOpen]; xent) (kn_ix4 _ idx hi) (by lia) (by lia)
  rwa [show 4 * idx.toNat / 4 = idx.toNat by lia] at h

/-- The accesses. -/
theorem kn_key_ok (h : WrOK (S + 2428928#64) 49152) (hi : idx.toNat < 4096) : WrOK (S + idx * 8#64 + 2428928#64) 8 := by
  refine h.within ?_
  rw [show S + idx * 8#64 + 2428928#64 - (S + 2428928#64) = idx * 8#64 by generalize idx * 8#64 = z; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

theorem kn_len_ok (h : WrOK (S + 2428928#64) 49152) (hi : idx.toNat < 4096) : WrOK (S + idx * 4#64 + 2461696#64) 4 := by
  refine h.within ?_
  rw [show S + idx * 4#64 + 2461696#64 - (S + 2428928#64) = idx * 4#64 + 32768#64 by generalize idx * 4#64 = z; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia
end

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
