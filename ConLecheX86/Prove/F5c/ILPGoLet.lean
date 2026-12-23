import ConLecheX86.Prove.F5c.ILPGoFacts
import ConLecheX86.Prove.F1.ApplyLN
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)

namespace ConLecheX86.Prove.F5c.ILPGo.Let

open ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo

/-! ## The memory of a cut at its stack pointer -/

variable [XHost]

/-! ## Words and bits -/

omit [XHost] in
/-- `testl $512` on a header's low half: zero iff the header's bit 9 (F_LPARAM) is clear. -/
theorem lp_zero (w : BitVec 64) : (BitVec.setWidth 32 w &&& 512#32 = 0#32) ↔ fld w 9 1 = 0 := by
  have e : (512#32 : BitVec 32) = BitVec.twoPow 32 9 := by decide
  rw [e, BitVec.and_twoPow]
  have hb : (BitVec.setWidth 32 w).getLsbD 9 = w.toNat.testBit 9 := by
    simp only [BitVec.getLsbD, BitVec.toNat_setWidth]
    rw [Nat.testBit_mod_two_pow]; rfl
  rw [hb, Nat.testBit_eq_decide_div_mod_eq]
  have h0 : BitVec.twoPow 32 9 ≠ 0#32 := by decide
  unfold fld
  by_cases h : w.toNat / 2 ^ 9 % 2 = 1
  · simp only [h, decide_true, ite_true]
    constructor
    · intro h'; exact absurd h' h0
    · intro h'; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    constructor
    · intro _; omega
    · intro _; trivial

omit [XHost] in
theorem hasLP_eq (st : Store) (h : Handle) : st.hasLP h = (st.hdrD h).lp := rfl

/-! ## The children of a node -/

omit [XHost] in
theorem kids_fvar {st : Store} (hwf : st.WF) {h ty : Handle} {idx : Nat} (hv : st.viewE? h = some (.fvar idx ty)) :
    (st.decodeE ty).isSome := by
  have := decodeE_isSome_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at this
  simpa using this

omit [XHost] in
theorem fvar_idx_lt {st : Store} (hwf : st.WF) {h ty : Handle} {idx : Nat} (hv : st.viewE? h = some (.fvar idx ty)) :
    idx < 2 ^ 32 := by
  obtain ⟨ent, hent, hn⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  have := hwf.fits h ent hent
  rw [hn] at this
  exact of_decide_eq_true this

omit [XHost] in
theorem proj_i_lt {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat} (hv : st.viewE? h = some (.proj sn i e)) :
    i < 2 ^ 64 := by
  obtain ⟨ent, hent, hn⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  have := hwf.fits h ent hent
  rw [hn] at this
  exact of_decide_eq_true this

/-! ## Opening a callee's post -/

omit [XHost] in
theorem open_post {α : Type} {A F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

omit [XHost] in
theorem open_pure {φ : Prop} {A C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

/-! ## The recursive call -/

omit [XHost] in
theorem ce_r15 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r15 = s.regs.r15 := rfl
omit [XHost] in
theorem ce_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := rfl
omit [XHost] in
theorem ce_rsp (s : MachineData) (ra : Int64) :
    (callEntry s ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp s ra

/-! ## A maker call -/

/-! ## The ends and the children -/

/-! ## Registers at a call, words of a node -/

omit [XHost] in
theorem ce_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := rfl
omit [XHost] in
theorem ce_rsi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rsi = s.regs.rsi := rfl
omit [XHost] in
theorem ce_rdx (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdx = s.regs.rdx := rfl

omit [XHost] in
/-- `movl %eax, %e..` of a value below `2^32`. -/
theorem zx32 {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; omega

omit [XHost] in
theorem ofNat_toNat64 (r : BitVec 64) : BitVec.ofNat 64 r.toNat = r := by
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  simp only [BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem toNat_ofNat64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  simp only [BitVec.toNat_ofNat]; omega

/-- A `wpS` from a stronger assertion (a step left the cells in another order). -/
theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

end ConLecheX86.Prove.F5c.ILPGo.Let

/-! ## The regions of the let arm -/

namespace ConLecheX86.Prove.F5c.ILPGo

open ConLecheX86.Prove.F5c

variable [XHost]

end ConLecheX86.Prove.F5c.ILPGo
