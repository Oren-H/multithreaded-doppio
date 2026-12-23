import ConLecheX86.F2.Prove.F1.FrParseCutsC16
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Prove.F1.FrLinesC16
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep applyLineM_succ linesM_nil linesM_cons streamM_nil streamM_cons linesM_append streamM_append fold_cons loopM_rdSpec loopM_rdSpec_zero
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16

namespace ConLecheX86.F2.Prove.F1.FrParseC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.FrParseC16
variable {V : Tables2} {W : RestView} [XHost]

/-! ## Separation-logic helpers -/

omit [XHost] in
theorem lend_split_fk (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

omit [XHost] in
theorem own_split_fk (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ₛ L) = (a ↦ₛ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ₛ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytes_append, List.length_take, Nat.min_eq_left hj]

omit [XHost] in
theorem lends_bytes_fk (a : BitVec 64) (bs : List (BitVec 8)) : Lends (a ↦ₛ bs) (a ↦ᵣ bs) :=
  fun h hh => Lends.pointsToBytes a bs (pointsToBytes_length hh) h hh

omit [XHost] in
theorem noro_words32_fk (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih => rw [X86WP.Heap.pointsToWords32_cons]; exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem noro_words32s_fk (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih => rw [ConLecheX86.Prove.Store.pointsToWords32_cons]; exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem noro_pcells_fk (hV : ∀ S vi, SepProp.NoRO (V.cells S vi)) (B S : BitVec 64) (q : PImg V W) :
    SepProp.NoRO (PCells V W B S q) := by
  simp only [PCells, StoreCells2, HotCells, IdCells]
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsTo8 _ _ | exact SepProp.NoRO.pointsToWords64 _ _ |
    exact noro_words32_fk _ _ | exact noro_words32s_fk _ _ | exact hV _ _ | exact W.noRO _ _ | apply SepProp.NoRO.sepConj)

omit [XHost] in
theorem dup_fk {D P X : SepProp} (hD : ROPlain D) (h1 : P ⊢ D ∗ X) (h2 : D ∗ X ⊢ P) : P ⊢ D ∗ P := by
  refine entails_trans h1 (entails_trans (sepConj_mono_left (Lend.dup hD)) ?_)
  rw [sepConj_assoc]; exact sepConj_mono_right h2

omit [XHost] in
theorem post3_fk {φ : Prop} {A B D : SepProp} : ⌜φ⌝ ∗ (A ∗ B ∗ D) ⊢ (⌜φ⌝ ∗ D) ∗ anyHeap := by
  refine pure_elim (fun hφ => ?_)
  rw [sepConj_comm B D, sepConj_left_comm A D]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

omit [XHost] in
theorem post4_fk {φ : Prop} {A B C D : SepProp} : ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D) ⊢ (⌜φ⌝ ∗ D) ∗ anyHeap := by
  refine pure_elim (fun hφ => ?_)
  rw [sepConj_comm C D, sepConj_left_comm B D, sepConj_left_comm A D]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

/-! ## The lent contracts: TAIL (read-write in `fr_parse`) lent read-only to `pg_line` and `ps_lines` -/

/-- What the caller holds of `pg_line`'s bytes: read-write. -/
def pgOwn_fk (a : PgArgs V W) (_ : MachineData) : SepProp := a.base ↦ₛ a.L
/-- What the caller passes to `pg_line` besides the lent bytes. -/
def pgQ_fk (a : PgArgs V W) (t : MachineData) : SepProp :=
  W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec a.q

/-- What the caller holds of `ps_lines`' bytes: read-write. -/
def lsOwn_fk (a : LsArgs V W) (_ : MachineData) : SepProp := a.base ↦ₛ a.L
/-- What the caller passes to `ps_lines` besides the lent bytes. -/
def lsQ_fk (a : LsArgs V W) (t : MachineData) : SepProp :=
  (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec a.q

/-! ## The region's other helpers -/

omit [XHost] in
theorem ofNat_add3_fk (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The callee's stack at a call from a cut of `fr_parse` (`rsp` = `r`, the entry's `rsp` `r + 40`). -/
theorem stk_fk {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 40#64) (hstk : StackAt (dc + 48) tr) :
    StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 40#64 - BitVec.ofNat 64 (dc + 48) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

theorem wpS_openL_fk {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B O F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ (O ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ ∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) := by
  rw [sepConj_assoc O, sepConj_left_comm O]
  exact wpS_open2 h

/-- `FrMem` is monotone in TAIL's assertion. -/
theorem FrMem_mono_fk {dc : Nat} {x : FrArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W}
    {r : BitVec 64} {TL TL' : SepProp} (h : TL ⊢ TL') :
    FrMem dc x R ra t TL q r ⊢ FrMem dc x R ra t TL' q r := by
  simp only [FrMem]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h))))))))))))

omit [XHost] in
theorem stream3_fk {room : Room} {p p1 p2 p3 : PState} {hd : List UInt8} {rest tl : List (List UInt8)}
    (h1 : headStep room p hd = .ok p1) (h2 : linesM room p1 rest = .ok p2) (h3 : linesM room p2 tl = .ok p3) :
    streamM room p ((hd :: rest) ++ tl) = .ok p3 := by
  rw [List.cons_append, streamM_cons, h1]
  simp only [linesM_append, h2, h3]

omit [XHost] in
theorem stream2_fk {room : Room} {p p1 p2 : PState} {hd : List UInt8} {rest : List (List UInt8)}
    (h1 : headStep room p hd = .ok p1) (h2 : linesM room p1 rest = .ok p2) :
    streamM room p (hd :: rest) = .ok p2 := by
  rw [streamM_cons, h1]
  simp only [h2]

omit [XHost] in
theorem head_fk {room : Room} {p p1 : PState} {L : List (BitVec 8)} {hd : List UInt8} (hl : line L = hd)
    (h : stepOf room true p (line L) = .ok p1) : headStep room p hd = .ok p1 := by
  rw [← hl]; simpa [stepOf] using h

/-- Everything in front of the frame `R` is dropped into `anyHeap`. -/
macro "fk_drop " h:ident : tactic =>
  `(tactic| (simp only [sepConj_assoc] at $h:ident; repeat (first | exact $h:ident | replace $h:ident := any_absorb $h:ident)))

/-! ## The region `lf` -/

end ConLecheX86.F2.Prove.F1.FrParseC16
