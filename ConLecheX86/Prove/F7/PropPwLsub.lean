import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F5.Spine
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.PropPw

open ConLecheX86.Prove.F7

section Facts

/-- The count of a counted u32 list is the low half of its first word. -/
theorem listAt_count {ws : List (BitVec 64)} {lim p : Nat} {L : List Nat} (hL : ListAt ws lim p L) :
    ConLecheX86.Prove.Store.fld (ws.getD p 0#64) 0 32 = L.length := by
  have := hL.2.1
  simp only [u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
  exact this

/-- A 32-bit load of the high half of word `j` of a word list. -/
theorem rd_hi32 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = 8 * j + 4) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD j 0#64) 32 32)) := by
  have hr := ConLecheX86.Prove.Store.MemRd.of_words64_in_at (w := .W32) h hk (by omega)
    (by show (8 * j + 4) % 8 + 4 ≤ 8; omega) (by omega)
  have e1 : (8 * j + 4) / 8 = j := by omega
  have e2 : (8 * j + 4) % 8 = 4 := by omega
  rw [e1, e2] at hr
  have hv : (BitVec.setWidth Width.W32.bits (ws.getD j 0#64 >>> (8 * 4)) : BitVec Width.W32.bits) =
      BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD j 0#64) 32 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      ConLecheX86.Prove.Store.fld, Nat.shiftRight_eq_div_pow, Nat.mod_mod, show (8 : Nat) * 4 = 32 from rfl]
  rw [hv] at hr
  exact hr

/-- A 32-bit load of the low half of word `j` of a word list. -/
theorem rd_lo32 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = 8 * j) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD j 0#64) 0 32)) := by
  have hr := ConLecheX86.Prove.Store.MemRd.of_words64_in_low (w := .W32) h hk (by omega) (by omega)
  have e1 : 8 * j / 8 = j := by omega
  rw [e1] at hr
  have hv : (BitVec.setWidth Width.W32.bits (ws.getD j 0#64) : BitVec Width.W32.bits) =
      BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD j 0#64) 0 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one, Nat.mod_mod]
  rw [hv] at hr
  exact hr

/-- Two read-write cells at one byte cannot be separate. -/
theorem bytes_overlap_false {a : BitVec 64} {v w : BitVec 8} {G : SepProp} {h : Heap}
    (hh : ((a ↦₈ v) ∗ (a ↦₈ w) ∗ G).holds h) : False := by
  obtain ⟨h1, h2, hd, -, hp1, h21, h22, -, rfl, hp21, -⟩ := hh
  change h1 = Heap.singleton a v at hp1
  change h21 = Heap.singleton a w at hp21
  subst hp1
  subst hp21
  have := hd.1 a
  simp [Heap.CellDisjoint, Heap.singleton, Heap.union] at this

theorem rb_ne_eb {P F : SepProp} {m : DataMem} {S : BitVec 64} {e : EnvImg} (hP : P ⊢ EnvCells S e ∗ F)
    (hm : m ⊨ P) (h1 : e.ews ≠ []) (h2 : e.rws ≠ []) : e.rb ≠ e.eb := by
  intro heq
  obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil h1
  obtain ⟨r, rs, hr⟩ := List.exists_cons_of_ne_nil h2
  obtain ⟨G, hent⟩ : ∃ G, (EnvCells S e ∗ F) ⊢
      ((e.eb + 0#64) ↦₈ w.extractLsb' 0 8) ∗ ((e.eb + 0#64) ↦₈ r.extractLsb' 0 8) ∗ G :=
    ⟨_, by
      unfold EnvCells
      rw [hw, hr, heq]
      simp only [pointsToWords64, pointsTo64]
      xent⟩
  obtain ⟨h, hh, -⟩ := hm
  exact bytes_overlap_false (hent h (hP h hh))

/-- A fact about the memory before a run. -/
theorem wpS_fact [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {φ : Prop} (h1 : ∀ m, M m → φ) (h2 : φ → wpS p Q E s M) : wpS p Q E s M :=
  fun m hm => h2 (h1 m hm) m hm

/-- An offset `a + b` above a base, without wrap. -/
theorem off_toNat {A : BitVec 64} {a b : Nat} (h : a + b < 2 ^ 64) :
    (A + BitVec.ofNat 64 a + BitVec.ofNat 64 b - A).toNat = a + b := by
  have e : A + BitVec.ofNat 64 a + BitVec.ofNat 64 b - A = BitVec.ofNat 64 (a + b) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.add_comm A, BitVec.add_sub_cancel]
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A 32-bit load of the high half of word `j` of a word list, as a read of a memory operand. -/
theorem rdm_hi32 [XHost] {s : MachineData} {P F : SepProp} {a : AddrExpr} {A ea : BitVec 64}
    {ws : List (BitVec 64)} {j : Nat} (ha : AddrEq s.regs a ea) (h : P ⊢ (A ↦₆₄* ws) ∗ F)
    (hk : (ea - A).toNat = 8 * j + 4) (hj : j < ws.length) (hw : WrOK A (8 * ws.length)) :
    RdM .W64 s (Satisfies P) (.mem a) (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD j 0#64) 32 32) :
      Width.W32.type) :=
  RdM.mem ha (rd_hi32 h hk hj) (RdOK.within_wr hw (by rw [hk]; show 8 * j + 4 + 4 ≤ _; omega))

/-- A 32-bit load of the low half of word `j` of a word list, as a read of a memory operand. -/
theorem rdm_lo32 [XHost] {s : MachineData} {P F : SepProp} {a : AddrExpr} {A ea : BitVec 64}
    {ws : List (BitVec 64)} {j : Nat} (ha : AddrEq s.regs a ea) (h : P ⊢ (A ↦₆₄* ws) ∗ F)
    (hk : (ea - A).toNat = 8 * j) (hj : j < ws.length) (hw : WrOK A (8 * ws.length)) :
    RdM .W64 s (Satisfies P) (.mem a) (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD j 0#64) 0 32) :
      Width.W32.type) :=
  RdM.mem ha (rd_lo32 h hk hj) (RdOK.within_wr hw (by rw [hk]; show 8 * j + 4 ≤ _; omega))

/-- The offset `Y * 8 + c` above a base, without wrap. -/
theorem ix_toNat {A Y : BitVec 64} {p c : Nat} (hY : Y.toNat = p) (hp : 8 * p + c < 2 ^ 64) :
    (A + Y * 8#64 + BitVec.ofNat 64 c - A).toNat = 8 * p + c := by
  have e : A + Y * 8#64 + BitVec.ofNat 64 c - A = Y * 8#64 + BitVec.ofNat 64 c := by
    rw [BitVec.add_assoc, BitVec.add_comm A, BitVec.add_sub_cancel]
  rw [e, BitVec.toNat_add, BitVec.toNat_mul, hY, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A u32 below `2^32`, zero-extended. -/
theorem zx_ofNat32 {p : Nat} (hp : p < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 p)).toNat = p := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem fld32_lt (w : BitVec 64) (lo : Nat) : ConLecheX86.Prove.Store.fld w lo 32 < 2 ^ 32 := by
  unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)

/-- `B + Y * 8 + c` as one offset above `B`. -/
theorem addr_eq {B Y : BitVec 64} {p c d : Nat} (hY : Y.toNat = p) (hd : d = 8 * p + c) (_h : 8 * p + c < 2 ^ 64) :
    B + Y * 8#64 + BitVec.ofNat 64 c = B + BitVec.ofNat 64 d := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, hY, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hd]
  omega

end Facts

section Region

variable [XHost] (W : KView)

/-- `lsubC`'s signature and model (its outcomes are `rmC`'s: `rmCF.outcome_eq`). -/
abbrev lsubSig (ndS : Nat) : KSig LsubA Handle := { regs := LsubA.regs, res := resLv, need := ndS + 32 }

inductive LCut | entry

end Region

end ConLecheX86.Prove.F7.PropPw
