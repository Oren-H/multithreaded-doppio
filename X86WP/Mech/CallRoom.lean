module

public import X86WP.Rules.Call
public import X86WP.Mech.Conseq
public import X86WP.Stack
public import X86WP.Tactic

open Kraken.X64

@[expose] public section

open Std Std.ExtHashMap
open X86WP.Heap

namespace X86WP.Mech

/-- The caller's room of `D` bytes below `r`: the return slot just below `r`, the callee's grant of `d` bytes below
it, and the rest of the room at its bottom. -/
theorem room_carve (r : BitVec 64) {d D : Nat} (h : 8 + d ≤ D) (hD : D < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 D) D =
      memRegion (r - 8) 8 ∗ (memRegion (r - 8 - BitVec.ofNat 64 d) d ∗
        memRegion (r - BitVec.ofNat 64 D) (D - 8 - d)) := by
  rw [X86WP.region_top_split (n := 8) (by omega) hD]
  rw [X86WP.region_top_split (r := r - BitVec.ofNat 64 8) (d := D - 8) (n := d) (by omega) (by omega)]
  have ha : r - BitVec.ofNat 64 8 - BitVec.ofNat 64 d - BitVec.ofNat 64 (D - 8 - d) = r - BitVec.ofNat 64 D := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [show D - 8 - d = D - 8 - d from rfl, ha]
  rfl

variable [XHost] {α : Type}

/-- **A call to a contract with the caller's room in one piece** (`call f`, `call *%r`, `call *f@GOTPCREL(%rip)`,
`call *k(%r)`). The return slot and the callee's grant `d` are carved from the top of the room `D` below `rsp`
(`8 + d ≤ D`); the continuation gets the room back whole beside the callee's `post` and the frame `F`; an end of the
callee is an exit with `anyHeap ∗ F`. -/
theorem wpS_callR {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr a)
    {c : Contract α} {d : Nat} (hc : c.Meets d (Int64.ofBitVec a)) {x : α} {F : SepProp} {D : Nat}
    (hroom : 8 + d ≤ D) (hD : D < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ (c.pre x (callEntry s 0).noMem ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies
        (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗
          (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s')
    (hacc : c.acc x (callEntry s 0).noMem) (hstk : StackAt d (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hcarve := room_carve (s.regs.get64 .rsp) hroom hD
  refine X86WP.wpS_callH htgt hc (x := x)
    (F := memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) ∗ F) (by omega) ?_ hal hdf hargs ?_ ?_ hacc hstk
  · refine SepProp.entails_trans hmem ?_
    rw [hcarve]
    xent
  · intro s' hres
    refine X86WP.wpS_conseq (M' := SepProp.Satisfies
      (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗
        (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F))) ?_ (hret s' hres)
    intro m hm
    refine SepProp.Satisfies.mono ?_ hm
    rw [hcarve]
    xent
  · intro ra a' s' hends hsat
    refine hend ra a' s' hends (SepProp.Satisfies.mono ?_ hsat)
    rw [← SepProp.sepConj_assoc]
    exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- **A tail jump to a contract with the caller's room in one piece**: at the jump `rsp` holds the return address
`ra` (the function's entry stack pointer) and the room `D` is below it; the callee's grant `d ≤ D` is lifted to `D`
(`Contract.Meets.mono_room`), so every outcome of the callee is an outcome at the room `D`. -/
theorem wpS_jmpR {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr a)
    {c : Contract α} {d : Nat} (hc : c.Meets d (Int64.ofBitVec a)) {x : α} {R : SepProp} {ra : Int64} {D : Nat}
    (hdD : d ≤ D) (hD : D < 2 ^ 64)
    (hmem : P ⊢ (s.regs.get64 .rsp ↦₆₄ ra.toBitVec) ∗
      (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ (c.pre x s.noMem ∗ R)))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hout : ∀ m st, SepProp.Satisfies P m → c.Outcome D x R ra { s with dmem := m } st → E st.pc st.data)
    (hacc : c.acc x s.noMem) (hstk : StackOK D s) :
    wpS (.instr (.regular aw .W64 (.jmp tgt)) :: rest) Q E s (SepProp.Satisfies P) :=
  X86WP.wpS_jmpH htgt (hc.mono_room hdD hD) (x := x) (R := R) (ra := ra) (by omega) hmem hal hdf hargs hout hacc hstk

/-- `wpS_callR` with the callee's entry as it stands in the hypothesis (`hc : c.Meets d e`, e.g. a model's
`.Meets S (label! f)`): the target is `e.toBitVec`, so no unification of `Int64.ofBitVec ?a` with `label! f` is needed. -/
theorem wpS_callR' {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {e : Int64}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {c : Contract α} {d : Nat} (hc : c.Meets d e) {x : α} {F : SepProp} {D : Nat}
    (hroom : 8 + d ≤ D) (hD : D < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ (c.pre x (callEntry s 0).noMem ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies
        (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗
          (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s')
    (hacc : c.acc x (callEntry s 0).noMem) (hstk : StackAt d (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) :=
  wpS_callR htgt (by rw [Int64.ofBitVec_toBitVec]; exact hc) hroom hD hmem hal hdf hargs hret hend hacc hstk

/-- `wpS_jmpR` with the callee's entry as it stands in the hypothesis (see `wpS_callR'`). -/
theorem wpS_jmpR' {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {e : Int64}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {c : Contract α} {d : Nat} (hc : c.Meets d e) {x : α} {R : SepProp} {ra : Int64} {D : Nat}
    (hdD : d ≤ D) (hD : D < 2 ^ 64)
    (hmem : P ⊢ (s.regs.get64 .rsp ↦₆₄ ra.toBitVec) ∗
      (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ (c.pre x s.noMem ∗ R)))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hout : ∀ m st, SepProp.Satisfies P m → c.Outcome D x R ra { s with dmem := m } st → E st.pc st.data)
    (hacc : c.acc x s.noMem) (hstk : StackOK D s) :
    wpS (.instr (.regular aw .W64 (.jmp tgt)) :: rest) Q E s (SepProp.Satisfies P) :=
  wpS_jmpR htgt (by rw [Int64.ofBitVec_toBitVec]; exact hc) hdD hD hmem hal hdf hargs hout hacc hstk

/-- The address `k(%r)` given in the form the assertion states its cell at (`h` by `rfl` after the state's
normalisation): the target of a call through a table slot `callq *k(%r)`. -/
theorem addrEq_base_disp_eq {regs : Reg64s} {r : Reg64} {d : Int64} {ea : BitVec 64}
    (h : regs.get64 r + d.toBitVec = ea) : X86WP.AddrEq regs ⟨some (.reg r), none, .int64 d⟩ ea :=
  h ▸ X86WP.AddrEq.base_disp

end X86WP.Mech

/-- `xcallR hc` (or `xcallR hc with x`): a call over the contract `hc` with the caller's room in one piece
(`X86WP.Mech.wpS_callR`); the target by `xtgt`. Goals left: `8 + d ≤ D`, `D < 2^64`, the memory split, alignment,
direction flag, arguments, the continuation after the return, the other ends. -/
syntax "xcallR " term (" with " term)? : tactic
macro_rules
  | `(tactic| xcallR $h) =>
    `(tactic| refine X86WP.Mech.wpS_callR (F := ?frame) (D := ?room) (by xtgt) $h ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk)
  | `(tactic| xcallR $h with $x) =>
    `(tactic| refine X86WP.Mech.wpS_callR (x := $x) (F := ?frame) (D := ?room) (by xtgt) $h ?hroom ?hD ?hmem ?hal ?hdf ?hargs
      ?hret ?hend ?hacc ?hstk)

/-- `xjmpR hc` (or `xjmpR hc with x`): a tail jump over the contract `hc` with the caller's room in one piece
(`X86WP.Mech.wpS_jmpR`); the target by `xtgt`. Goals left: `d ≤ D`, `D < 2^64`, the memory split, alignment,
direction flag, arguments, the outcomes as exits. -/
syntax "xjmpR " term (" with " term)? : tactic
macro_rules
  | `(tactic| xjmpR $h) =>
    `(tactic| refine X86WP.Mech.wpS_jmpR (R := ?frame) (D := ?room) (ra := ?ra) (by xtgt) $h ?hdD ?hD ?hmem ?hal ?hdf ?hargs ?hout ?hacc ?hstk)
  | `(tactic| xjmpR $h with $x) =>
    `(tactic| refine X86WP.Mech.wpS_jmpR (x := $x) (R := ?frame) (D := ?room) (ra := ?ra) (by xtgt) $h ?hdD ?hD ?hmem ?hal ?hdf ?hargs ?hout ?hacc ?hstk)

syntax "xcallRe " term (" with " term)? : tactic
macro_rules
  | `(tactic| xcallRe $h) => `(tactic| refine X86WP.Mech.wpS_callR' (F := ?frame) (D := ?room) (by xtgt) $h ?hroom ?hD
      ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk)
  | `(tactic| xcallRe $h with $x) => `(tactic| refine X86WP.Mech.wpS_callR' (x := $x) (F := ?frame) (D := ?room)
      (by xtgt) $h ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk)

syntax "xcallRe " term " with " term " at " term : tactic
macro_rules
  | `(tactic| xcallRe $h with $x at $ea) => `(tactic| refine X86WP.Mech.wpS_callR' (x := $x) (F := ?frame)
      (D := ?room) (X86WP.tgt_mem (ea := $ea) (X86WP.Mech.addrEq_base_disp_eq (by rfl))
        (X86WP.Heap.MemRd.of_pts64RO (by xent))) $h ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk)

/-- `xjmpRe hc with x` (or `xjmpRe hc`, `xjmpRe hc with x at ea`): `xjmpR` with the hypothesis as it stands (see
`xcallRe`). Same goals as `xjmpR`. -/
syntax "xjmpRe " term (" with " term)? : tactic
macro_rules
  | `(tactic| xjmpRe $h) => `(tactic| refine X86WP.Mech.wpS_jmpR' (R := ?frame) (D := ?room) (ra := ?ra) (by xtgt) $h
      ?hdD ?hD ?hmem ?hal ?hdf ?hargs ?hout ?hacc ?hstk)
  | `(tactic| xjmpRe $h with $x) => `(tactic| refine X86WP.Mech.wpS_jmpR' (x := $x) (R := ?frame) (D := ?room)
      (ra := ?ra) (by xtgt) $h ?hdD ?hD ?hmem ?hal ?hdf ?hargs ?hout ?hacc ?hstk)

syntax "xjmpRe " term " with " term " at " term : tactic
macro_rules
  | `(tactic| xjmpRe $h with $x at $ea) => `(tactic| refine X86WP.Mech.wpS_jmpR' (x := $x) (R := ?frame)
      (D := ?room) (ra := ?ra) (X86WP.tgt_mem (ea := $ea) (X86WP.Mech.addrEq_base_disp_eq (by rfl))
        (X86WP.Heap.MemRd.of_pts64RO (by xent))) $h ?hdD ?hD ?hmem ?hal ?hdf ?hargs ?hout ?hacc ?hstk)
