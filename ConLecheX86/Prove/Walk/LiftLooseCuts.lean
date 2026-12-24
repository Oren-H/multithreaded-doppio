import ConLecheX86.Prove.Walk.LiftGoEnds
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.LiftLoose

open ConLecheX86.Prove.Walk

variable [XHost]

/-- The cuts of `lift_loose`. -/
inductive LooseCut
  | entry
  | go
  | run (g : BitVec 32) (ws : List (BitVec 64))

/-- The registers every cut keeps from the entry `t`. -/
def LooseRegs (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx

/-! ## The stack -/

omit [XHost] in
/-- The reservation `dd + 16` below `r`: the cell of `r13`, the callee's return cell, the callee's `dd` bytes. -/
theorem rLoose_split (r : BitVec 64) {dd : Nat} (hd : dd + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dd + 16)) (dd + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dd) dd) := by
  rw [region_top_split (n := 8) (by lia) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    show dd + 16 - 8 = dd + 8 by lia,
    region_top_split (r := r - 8#64) (d := dd + 8) (n := 8) (by lia) (by lia),
    show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show dd + 8 - 8 = dd by lia]

/-- A callee's stack `n` bytes below the entry's (`e + n ≤ D`). -/
theorem rLoose_stk {D n e : Nat} {r : BitVec 64} (h : StackAt D r) (he : e + n ≤ D) :
    StackAt e (r - BitVec.ofNat 64 n) := by
  have hr := r.isLt
  have key : ∀ j, j < e + 8 → ((r - BitVec.ofNat 64 D).toNat + (D - n - e + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n - BitVec.ofNat 64 e).toNat + j) % 2 ^ 64 := by
    intro j _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (D - n - e + j) (by lia); rwa [key j hj] at this
  · have := h.2 (D - n - e + j) (by lia); rwa [key j hj] at this

/-! ## The two ways out -/

/-! ## The model at the three tops -/

omit [XHost] in
theorem rLoose_ne0 {a : BitVec 64} (h : (a == 0#64) = false) : a.toNat ≠ 0 := by
  intro h0
  have : a = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
  simp [this] at h

omit [XHost] in
theorem rLoose_eq0 {a : BitVec 64} (h : a = 0#64) : a.toNat = 0 := by
  rw [h]; rfl

omit [XHost] in
/-- The text's two tests of the range `L` (the header's `lbr`) against `65535` and the cursor `rdx`. -/
theorem rLoose_cut_sat {st : Store} {e c : Nat} {L : BitVec 64} (hL : L.toNat = st.lbr e)
    (h : L.ult 65535#64 = false) : lbrCut st e c = false := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
  rw [hL] at h
  unfold lbrCut
  simp only [satLbr]
  have : ¬ st.lbr e < 65535 := by simp only [BitVec.toNat_ofNat] at h; lia
  simp [this]

omit [XHost] in
theorem rLoose_cut_gt {st : Store} {e : Nat} {L c : BitVec 64} (hL : L.toNat = st.lbr e)
    (h : c.ult L = true) : lbrCut st e c.toNat = false := by
  simp only [BitVec.ult, decide_eq_true_eq] at h
  rw [hL] at h
  unfold lbrCut
  have : ¬ st.lbr e ≤ c.toNat := by lia
  simp [this]

omit [XHost] in
theorem rLoose_cut_le {st : Store} {e : Nat} {L c : BitVec 64} (hL : L.toNat = st.lbr e)
    (h1 : L.ult 65535#64 = true) (h2 : c.ult L = false) : lbrCut st e c.toNat = true := by
  simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
  rw [hL] at h1 h2
  unfold lbrCut
  simp only [satLbr]
  have h1' : st.lbr e < 65535 := by simp only [BitVec.toNat_ofNat] at h1; lia
  simp [h1', h2]

omit [XHost] in
theorem rLoose_lt32 {a : BitVec 64} (h : a >>> 32 = 0#64) : a.toNat < 2 ^ 32 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at this
  have := a.isLt
  lia

omit [XHost] in
theorem rLoose_sat {a : BitVec 64} (h : a.ult 65535#64 = true) : a.toNat < satLbr := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
  unfold satLbr; lia

omit [XHost] in
theorem rLoose_nc {g : BitVec 32} (h : decide (4294967296 ≤ 1 + g.toNat) = false) : g.toNat + 1 < 2 ^ 32 := by
  simp only [decide_eq_false_iff_not] at h
  lia

/-! ## Opening a callee's post inside `wpS` -/

omit [XHost] in
theorem rLoose_sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem rLoose_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := rLoose_sat_openE hm; h a m hm'

omit [XHost] in
theorem rLoose_sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem rLoose_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := rLoose_sat_pure hm; h hφ m hm'

end ConLecheX86.Prove.Walk.LiftLoose
