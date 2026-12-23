import ConLecheX86.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86.Prove.F11.G4.Part144.MtRO
import ConLecheX86.Prove.F11.G4.P2Lemmas
import X86WP.Heap.Words
import ConLecheX86.Prove.F11.G4.Part144.MtRConclC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.Mt

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.WalkPureAux
open ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits)

/-! ## What the region owes the copy loops -/

section Model

variable {σ : Type} [IndCtx σ]

end Model

/-! ## The spine the machine counts -/

/-- One step of the machine's spine count at an `app` node. -/
theorem numArgsS_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h)
    (n : Nat) : Red.numArgsS st h n = Red.numArgsS st f (n + 1) := by
  rw [Red.numArgsS, hv]; simp only [hf, ite_true]

/-- The count at anything else is the accumulator. -/
theorem numArgsS_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) (n : Nat) : Red.numArgsS st h n = some n := by
  rw [Red.numArgsS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

/-! ## The class record inside the G -/

/-- One TMAJ further on (`TMAJ_BYTES` = 64). -/
theorem addr64_step (b : BitVec 64) (j : Nat) :
    b + 64#64 + BitVec.ofNat 64 (64 * j) = b + BitVec.ofNat 64 (64 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

section RO

variable [XHost]

theorem msRO_split : ∀ (j : Nat) (b : BitVec 64) (ms : List TargetMajor) (hj : j < ms.length),
    msRO b ms = (msRO b (ms.take j) ∗ (TmajRO (b + BitVec.ofNat 64 (64 * j)) ms[j] ∗
      msRO (b + BitVec.ofNat 64 (64 * (j + 1))) (ms.drop (j + 1))))
  | 0, b, M :: ms, _ => by
    simp only [msRO, List.take_zero, emp_sepConj, List.getElem_cons_zero, List.drop_succ_cons,
      List.drop_zero]
    congr 1
    · congr 1; exact (BitVec.add_zero b).symm
  | j + 1, b, M :: ms, hj => by
    rw [msRO, msRO_split j (b + 64#64) ms (by simpa using hj)]
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, msRO, addr64_step]
    rw [sepConj_assoc]

/-- A G without the class record of class `c`. -/
def groTmajHole (a : BitVec 64) (g : ClassGen) (q : GGhost) (c : Nat) : SepProp :=
  ⌜GOK g q.gw ∧ RdOK a 64 ∧ q.rd.slots = g.slots ∧ RdFits q.rd q.Ps ∧ RdOK (gRD q.gw) 24 ∧
      RdOK q.SA (24 * q.rd.slots.length)⌝ ∗ (a ↦₆₄ᵣ* q.gw) ∗
    HsRO (gParams q.gw) g.params ∗
    (msRO (gMS q.gw) (g.cls.take c) ∗
      msRO (gMS q.gw + BitVec.ofNat 64 (64 * (c + 1))) (g.cls.drop (c + 1))) ∗
    HsRO (gFormers q.gw) g.formerTys ∗ RdRO (gRD q.gw) q.rd g.cls.length q.SA q.RC q.Ps ∗
    CtorsRO (gCtors q.gw) g.ctors ∗ HsRO (gPre q.gw) g.pre

theorem gro_tmaj_split {a : BitVec 64} {g : ClassGen} {q : GGhost} {c : Nat} (hc : c < g.cls.length) :
    GRO a g q = (TmajRO (gMS q.gw + BitVec.ofNat 64 (64 * c)) g.cls[c] ∗ groTmajHole a g q c) := by
  unfold GRO GROw groTmajHole
  rw [msRO_split c (gMS q.gw) g.cls hc]
  ac_rfl

end RO

end ConLecheX86.Prove.F11.G4.Part144.Mt

namespace ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

theorem roomOK_allocX {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; omega
  · have := h.le2; omega
  · have := h.al_top; omega

theorem callEntry_r14s (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- `callEntry` keeps `rdi` too: the argument register the callee's own postcondition speaks of. -/
theorem callEntry_rdis (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem round8_le {n m : Nat} (h : n ≤ m) (hm : m % 8 = 0) : round8 n ≤ m := by
  unfold round8; omega

/-- **The ghost handles stay live across a call.** `GhLive` is six liveness facts about
handles the function itself made, and every region has to re-establish it after its own calls; the cut table
says so and leaves the work to the region. -/
theorem ghLive_ext {st st' : Store} {p : Pre4} {ihs : List Handle} (hx : st.Ext st')
    (h : GhLive st p ihs) : GhLive st' p ihs :=
  ⟨h.1.ext hx, fun e he => (h.2.1 e he).ext hx, fun e he => (h.2.2.1 e he).ext hx,
    fun e he => (h.2.2.2.1 e he).ext hx,
    ⟨ConLecheX86.Link.isSome_decodeN_ext hx h.2.2.2.2.1.1,
      ConLecheX86.Link.isSome_decodeLs_ext hx h.2.2.2.2.1.2⟩,
    fun e he => (h.2.2.2.2.2 e he).ext hx⟩

theorem hsRO_nil (a : BitVec 64) : (SepProp.emp : SepProp) ⊢ HsRO a ([] : List Handle) := by
  unfold HsRO
  refine SepProp.entails_trans ?_
    (SepProp.sepExists_intro (P := fun vs : List (BitVec 32) =>
      ⌜List.map BitVec.toNat vs = ([] : List Handle) ∧ RdOK a (4 * vs.length)⌝ ∗
        (a ↦₃₂ᵣ* vs)) ([] : List (BitVec 32)))
  rw [F9.pointsToWords32RO_nil]
  exact SepProp.pure_intro ⟨rfl, by intro j hj; simp at hj⟩

/-- A give-up's memory: everything but the caller's own frame absorbed. -/
theorem end_any_mtC {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

end ConLecheX86.Prove.F11.G4.Part144.MinorTy
