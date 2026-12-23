import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinLib
import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinB
import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinLend
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.G4T.NSpec
import ConLecheX86.Prove.F11.G4T.ASpec

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.Code.IbClassesCtors (code)

theorem ja_ce_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
theorem ja_ce_rsi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rsi = s.regs.rsi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
theorem ja_ce_rdx (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdx = s.regs.rdx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
theorem ja_ce_rcx (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rcx = s.regs.rcx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
theorem ja_ce_r8 (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.r8 = s.regs.r8 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
theorem ja_ce_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
theorem ja_ce_r15 (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.r15 = s.regs.r15 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
theorem ja_ce_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]
theorem ja_ce_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]
theorem ja_ce_rsi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rsi = s.regs.rsi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]
theorem ja_ce_rdx' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdx = s.regs.rdx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]
theorem ja_ce_rcx' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rcx = s.regs.rcx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]
theorem ja_ce_r8' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r8 = s.regs.r8 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- A give-up's memory: the frame `R` beside anything. -/
theorem ja_end_any {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

variable (T : TierI) [XHost]

omit [XHost] in
theorem ja_w2_lt (lo hi : BitVec 32) : lo.toNat + hi.toNat * 2 ^ 32 < 2 ^ 64 := by
  have h1 := lo.isLt
  have h2 : hi.toNat * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (by have := hi.isLt; omega)
  have e : (2 ^ 32 - 1) * 2 ^ 32 + 2 ^ 32 = 2 ^ 64 := by decide
  omega
omit [XHost] in
theorem ja_w2_ex0 (lo hi : BitVec 32) : (BitVec.ofNat 64 (lo.toNat + hi.toNat * 2 ^ 32)).extractLsb' 0 32 = lo := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ja_w2_lt lo hi), Nat.shiftRight_zero,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo.isLt]
omit [XHost] in
theorem ja_w2_ex32 (lo hi : BitVec 32) : (BitVec.ofNat 64 (lo.toNat + hi.toNat * 2 ^ 32)).extractLsb' 32 32 = hi := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ja_w2_lt lo hi), Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt lo.isLt, Nat.zero_add, Nat.mod_eq_of_lt hi.isLt]

/-- A u32 list read-only standing for handles below `2^32`. -/
theorem ja_hsRO_intro {F : BitVec 64} {fvs : List Handle} (hr : RdOK F (4 * fvs.length))
    (h32 : ∀ f ∈ fvs, f < 2 ^ 32) : pointsToWords32RO F (fvs.map (BitVec.ofNat 32)) ⊢ HsRO F fvs := by
  have hmap : (fvs.map (BitVec.ofNat 32)).map BitVec.toNat = fvs := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id fvs]
    apply List.map_congr_left
    intro f hf
    simp only [Function.comp, BitVec.toNat_ofNat, id]
    exact Nat.mod_eq_of_lt (h32 f hf)
  have hr' : RdOK F (4 * (fvs.map (BitVec.ofNat 32)).length) := by rw [List.length_map]; exact hr
  unfold HsRO
  exact entails_trans (pure_intro ⟨hmap, hr'⟩) (sepExists_intro (P := fun vs : List (BitVec 32) =>
    ⌜vs.map BitVec.toNat = fvs ∧ RdOK F (4 * vs.length)⌝ ∗ pointsToWords32RO F vs) (fvs.map (BitVec.ofNat 32)))

/-- An entries' table read-only from its words and cells. -/
theorem ja_nfsTbl_intro {E : BitVec 64} {ew : List (BitVec 64)} {es : List NestCtorNf} (hl : ew.length = es.length)
    (hr : RdOK E (8 * ew.length)) : (E ↦₆₄ᵣ* ew) ∗ nfsCellsRO ew es ⊢ NfsTblRO E es := by
  unfold NfsTblRO
  exact entails_trans (pure_intro ⟨hl, hr⟩) (sepExists_intro (P := fun as : List (BitVec 64) =>
    ⌜as.length = es.length ∧ RdOK E (8 * as.length)⌝ ∗ (E ↦₆₄ᵣ* as) ∗ nfsCellsRO as es) ew)

variable (L : Leaf.EnvLink T.V)

end ConLecheX86.Prove.F11.G4T.ClassesCtors
