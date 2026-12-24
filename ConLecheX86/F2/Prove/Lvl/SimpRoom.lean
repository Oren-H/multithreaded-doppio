import ConLecheX86.F2.Prove.Lvl.SimpBin
import ConLecheX86.F2.Prove.Lvl.SimpImax
import ConLecheX86.F2.Prove.Lvl.SimpWrap

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode)
open_if_ns ConLecheX86.F2.Prove.Lvl.LvlC
open ConLecheX86.F2.Prove.Lvl.Simp

namespace ConLecheX86.F2.Prove.Lvl.SimpRoom

variable [XHost]

/-- **`lvl_simplify` with its guard's word**: at a return the entry's `rsp` is not below the limit. -/
def simpRC (V : Tables2) : Contract (LArgs V) :=
  { simpC V with res := fun x t _ => x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat }

inductive GCut | entry

/-- The entry below the limit. -/
def gcuts (V : Tables2) (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts GCut where
  lab | .entry => "lvl_simplify"
  pre | .entry => fun s => s = t ∧ s.df = false ∧ (simpC V).acc x s.noMem ∧ ¬ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat
  mem | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((simpC V).pre x t.noMem ∗ R))
  meas | .entry => fun _ => 0

theorem g_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (gcuts V x R ra t).Region ((simpRC V).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hs, hdf, hacc, hlow⟩ := hpre
  obtain ⟨hsa, -, -⟩ := hacc
  change StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img at hsa
  have epre : (simpC V).pre x t.noMem = LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi x.lim ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) := rfl
  subst hs
  rw [epre]
  have hrS : RdOK (s.regs.r14.toBitVec + 56#64) 8 := RdOK.within_wr hsa.1 (by
    rw [show s.regs.r14.toBitVec + 56#64 - s.regs.r14.toBitVec = 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  simp only [LCells, StoreCells2]
  xstep 2
  xstep 1
  · xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, rfl, rfl, hdf, Kept.intro⟩,
      ConLecheX86.Prove.Lvl.Zeroness.any_of (R := R) (by xent) hm⟩
  · exact absurd (by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h) hlow

/-- **`lvl_simplify` meets `simpRC`.** -/
theorem simpRC_meets {k : Nat} (hk : XInfixAt code k) {V : Tables2}
    (h : (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify")) :
    (simpRC V).Meets 0 (Kraken.Labels.label! "lvl_simplify") := by
  intro x R ra t hcall hargs hacc hstk
  by_cases hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  · refine eventually_trans _ _ _ _ (h x R ra t hcall hargs hacc hstk) (fun st hst => Eventually.done _ ?_)
    rcases hst with ⟨h1, h2, h3, -⟩ | he
    · exact Or.inl ⟨h1, h2, h3, hg⟩
    · exact Or.inr he
  · have hmem := sysv_call_heap (by decide) hcall
    exact (gcuts V x R ra t).runs_label (fun | .entry => g_entry hk V x R ra t) .entry rfl ⟨rfl, hcall.2.1, hacc, hg⟩ hmem

end ConLecheX86.F2.Prove.Lvl.SimpRoom
