import ConLecheX86.Prove.F1.ApplyB
import ConLecheX86.Prove.F1.ListBuf
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.GenMakersVC
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.ListBuf

namespace ConLecheX86.Prove.F1.PaConst

/-! ## The model -/

def regs : ExprRec → MachineData → Prop
  | .const n us, t => t.regs.rsi.toBitVec.toNat = n ∧ t.regs.rcx.toBitVec.toNat = us.length ∧
      8 * us.length < 2 ^ 64 ∧ ∀ u ∈ us, u < 2 ^ 64
  | _, _ => False

/-- The scanner's 64-bit words of the level ids. -/
def ids64 (us : List Nat) : List (BitVec 64) := us.map (BitVec.ofNat 64)

/-- The handles of the first `i` level ids, as the map's cells hold them. -/
def hsOf (m : MapImg) (us : List Nat) (i : Nat) : List (BitVec 32) :=
  (us.take i).map (fun u => m.cells.getD u 0#32)

theorem mapM_lk {a : Array Handle} : ∀ {us : List Nat}, (∀ u ∈ us, u < a.size) →
    us.mapM (lk a) = .ok (us.map (fun u => a[u]?.getD 0))
  | [], _ => rfl
  | u :: us, h => by
    have hu : u < a.size := h u (List.mem_cons_self ..)
    have ih := mapM_lk (us := us) (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [List.mapM_cons, ih]
    simp only [lk, Array.getElem?_eq_getElem hu, bind, Except.bind, List.map_cons, Option.getD_some]
    rfl

/-- A handle that decodes as a level list is live. -/
theorem live_of_decodeLs {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome) :
    ∃ v, st.node? h = some (.ls v) := by
  have hne : st.viewLs? h ≠ none := by
    intro h0
    rw [Store.decodeLs, h0] at hd
    simp at hd
  unfold Store.viewLs? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

theorem toNat_sw32 {v : BitVec 64} (h : v.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by lia)]

theorem toNat_sw32' (c : BitVec 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 c))).toNat = c.toNat := by
  have := c.isLt
  rw [toNat_sw32 (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]; exact this),
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]

variable [XHost]

omit [XHost] in
/-- The grant below the three slots: the call's return slot and the callee's grant. -/
theorem grant_call (r : BitVec 64) (dg : Nat) (hd : dg + 8 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 8)) (dg + 8) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dg) dg := by
  rw [memRegion_split_top (n := 8) (by lia) hd, show dg + 8 - 8 = dg by lia]
  have hb : r - BitVec.ofNat 64 8 = r - 8#64 := rfl
  have hc : r - BitVec.ofNat 64 (dg + 8) = r - 8#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hb, hc]

/-- The caller's buffer: the level ids as 64-bit words at `rdx`. -/
def buf : ExprRec → MachineData → SepProp
  | .const _ us, t => t.regs.rdx.toBitVec ↦₆₄* ids64 us
  | _, _ => emp

/-- The buffer given back: its bytes, owned (rewritten in place, contents not specified). -/
def bufOut : ExprRec → MachineData → SepProp
  | .const _ us, t => memRegion t.regs.rdx.toBitVec (8 * us.length)
  | _, _ => emp

/-- The buffer's access fact: its bytes may be written. -/
def bufAcc : ExprRec → MachineData → Prop
  | .const _ us, t => WrOK t.regs.rdx.toBitVec (8 * us.length)
  | _, _ => True

omit [XHost] in
theorem hsOf_succ (m : MapImg) {us : List Nat} {i : Nat} (hi : i < us.length) :
    hsOf m us (i + 1) = hsOf m us i ++ [m.cells.getD us[i] 0#32] := by
  simp only [hsOf, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.map_cons, List.map_nil]

/-- A load the proof states itself, given to the stepper as an assumption (the memory assertion as in the goal). -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

omit [XHost] in
/-- A 32-bit load of cell `j` of a list of 32-bit cells, its value as the cell. -/
theorem rd32_at {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {j : Nat} (h : P ⊢ (a ↦₃₂* vs) ∗ F)
    (hk : (ea - a).toNat = 4 * j) (hj : j < vs.length) : MemRd (Satisfies P) ea .W32 (vs.getD j 0#32) := by
  have := MemRd.of_words32_in h hk (by lia) (by lia : 4 * j / 4 < vs.length)
  rwa [show 4 * j / 4 = j by lia] at this

/-- A store the proof states itself, given to the stepper as an assumption. -/
theorem wpS_wr {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} {M : DataMem → Prop} (hw : MemWr (Satisfies P) a w v M)
    (k : MemWr (Satisfies P) a w v M → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hw

omit [XHost] in
theorem regs_const {r : ExprRec} {t : MachineData} (h : regs r t) : ∃ n us, r = .const n us := by
  cases r <;> simp only [regs] at h
  exact ⟨_, _, rfl⟩

end ConLecheX86.Prove.F1.PaConst
