import ConLecheX86.F2.Prove.F1.PvRecs

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.PvRecs

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PvRecs (D wpS_rd rec_bytes rec_size entry_of_node meas_next Cut grant64 any_of
  ofNat_toNat64)

/-! ## The store side over units -/

/-- A node of a well-formed store whose arena units stand for it: inside the arena, its tag byte its kind's. -/
theorem node_facts2 {st : Store} {us : List (BitVec 32)} {h : Nat} {v : Node} (hwf : st.WF2)
    (har : ArenaOK2 st us) (hn : st.node? h = some v) :
    h + v.units ≤ us.length ∧ (BitVec.setWidth 8 (us.getD h 0#32)).toNat = tagOf v ∧ FieldsOK2 us h v ∧
      v.fits = true := by
  obtain ⟨hd, he⟩ := entry_of_node hn
  obtain ⟨-, hsp⟩ := hwf.span h _ he
  have hsp' : h + v.units ≤ st.top := hsp
  have hnd := har.node h _ he
  have htop := hwf.top_le
  refine ⟨by rw [har.len]; lia, ?_, hnd.2, hwf.fits h _ he⟩
  rw [ConLecheX86.F2.Prove.F1.PvTele.tag_byte]
  exact hnd.1.tag

theorem name_str2 {st : Store} {us : List (BitVec 32)} {h p sx : Nat} (hwf : st.WF2) (har : ArenaOK2 st us)
    (hv : st.viewN? h = some (.str p sx)) :
    u64At us (h + 2) = pack p sx ∧ p < h ∧ sx < h ∧ (st.viewS? sx).isSome := by
  have hn := ConLecheX86.Link.node?_of_viewN hv
  have hf := (node_facts2 hwf har hn).2.2.1
  have hd := hwf.toWF.decodes_node hn
  simp only [Store.Decodes] at hd
  rw [Store.decodeN.eq_def, hv] at hd
  simp only at hd
  by_cases hp : p < h
  · rw [dif_pos hp] at hd
    by_cases hs : sx < h
    · refine ⟨hf, hp, hs, ?_⟩
      simp only [below, if_pos hs] at hd
      cases e : st.decodeS sx with
      | none => rw [e] at hd; cases (st.decodeN p) <;> simp [opt2] at hd
      | some y => rw [Store.decodeS] at e; rw [e]; rfl
    · simp only [below, if_neg hs] at hd
      cases (st.decodeN p) <;> simp [opt2] at hd
  · rw [dif_neg hp] at hd; simp at hd

/-- A string node: inside the arena (`2 * words` units), tag 28, its length word and (1 to 8 bytes) its payload
word. -/
theorem str_node2 {st : Store} {us : List (BitVec 32)} {sx : Nat} {y : String} (hwf : st.WF2)
    (har : ArenaOK2 st us) (hstr : StrOK st us) (hy : st.viewS? sx = some y) :
    sx + 2 * (2 + (y.utf8ByteSize + 7) / 8) ≤ us.length ∧ (BitVec.setWidth 8 (us.getD sx 0#32)).toNat = 28 ∧
      y.utf8ByteSize < 2 ^ 32 ∧ u64At us (sx + 2) = BitVec.ofNat 64 y.utf8ByteSize ∧
      (0 < y.utf8ByteSize → y.utf8ByteSize ≤ 8 →
        u64At us (sx + 4) = BitVec.ofNat 64 (ConLecheX86.Prove.F1.PvRecs.bytesLE y.toUTF8.toList)) := by
  have hn := ConLecheX86.Link.node?_of_viewS hy
  obtain ⟨h1, h2, -, h4⟩ := node_facts2 hwf har hn
  simp only [Node.fits, decide_eq_true_eq] at h4
  exact ⟨h1, h2, h4, (hstr sx y hy).1, (hstr sx y hy).2⟩

/-- A name node: inside the arena (6 units at least), its tag byte its kind's. -/
theorem name_node2 {st : Store} {us : List (BitVec 32)} {h : Nat} {v : NodeN} (hwf : st.WF2)
    (har : ArenaOK2 st us) (hv : st.viewN? h = some v) :
    h + 6 ≤ us.length ∧ (BitVec.setWidth 8 (us.getD h 0#32)).toNat = tagOf (.n v) := by
  have hn := ConLecheX86.Link.node?_of_viewN hv
  obtain ⟨h1, h2, -, -⟩ := node_facts2 hwf har hn
  refine ⟨?_, h2⟩
  have : 6 ≤ (Node.n v).units := by
    have hw : 3 ≤ (Node.n v).words := by cases v <;> simp [Node.words]
    have hu : (Node.n v).units = 2 * (Node.n v).words := rfl
    lia
  lia

/-- The high unit of `u64At us j = pack p q`, zero-extended, is `q`. -/
theorem hi_unit {us : List (BitVec 32)} {j k p q : Nat} (h : u64At us j = pack p q) (hp : p < 2 ^ 32)
    (hq : q < 2 ^ 32) (hk : k = j + 1) :
    (BitVec.setWidth 64 (us.getD k 0#32)).toNat = q := by
  subst hk
  have e := WordsU.u64At_hi us j
  rw [h, pack_hiU hp] at e
  rw [← e]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-- The low unit of `u64At us j = pack p q`, zero-extended, is `p`. -/
theorem lo_unit {us : List (BitVec 32)} {j p q : Nat} (h : u64At us j = pack p q) (hp : p < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD j 0#32) = BitVec.ofNat 64 p := by
  have e := WordsU.u64At_lo us j
  rw [h, pack_loU] at e
  rw [← e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

theorem byte_eq32 {w : BitVec 32} {c : Nat} (_hc : c < 256)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 c) : (BitVec.setWidth 8 w).toNat = c := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
  lia

theorem byte_ne32 {w : BitVec 32} {c : Nat} (_hc : c < 256)
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 w) == BitVec.ofNat 32 c) = false) :
    (BitVec.setWidth 8 w).toNat ≠ c := by
  intro e
  apply absurd h
  simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at e ⊢
  lia

/-- The address `a + idx * 4 + d` of unit `j` when `idx` holds `j - c` and `d = 4 c`. -/
theorem ix4d (a idx : BitVec 64) (d c j : Nat) (hd : d = 4 * c) (hj : j = idx.toNat + c) :
    a + idx * 4#64 + BitVec.ofNat 64 d = a + BitVec.ofNat 64 (4 * j) := by
  subst hd hj
  rw [ConLecheX86.F2.Prove.F1.PvTele.ix4_addr a idx _ _ rfl]
  congr 2
  lia

variable [XHost]

/-- A load of at most 4 bytes at byte 0 of unit `j` of the arena, stated in front of a `wpS` goal at the goal's own
memory. -/
theorem wpS_rdu {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (j : Nat) (hj : j < us.length) (w : Width) (hw : w.bytes ≤ 4) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (4 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w ((us.getD j 0#32).setWidth w.bits) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  k (by subst haddr; exact ConLecheX86.Prove.Store.MemRd.of_words32_unit_lowU h hw hj)

/-- A 64-bit load at unit `j` of the arena (units `j`, `j + 1`): `u64At us j`. -/
theorem wpS_rdp {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (j : Nat) (hj : j + 1 < us.length) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (4 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr .W64 (u64At us j) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  k (by subst haddr; exact ConLecheX86.Prove.Store.MemRd.of_words32_pairU h hj)

omit [XHost] in
/-- A recursor whose name is not `T.rec` passes `recCheck` once its counts do. -/
theorem recOK_vac {x : Args} {r : Nat} (hc : CountsOK x r)
    (h : ∀ T sx, x.st.viewN? (wn x.IW (x.or + 15 * r + 7)) = some (.str T sx) → x.st.decodeS sx = some "rec" → False) :
    RecOK x r :=
  ⟨hc.1, hc.2.1, hc.2.2, fun T sx h1 h2 => absurd (h T sx h1 h2) id⟩

omit [XHost] in
/-- A recursor named `T.rec` whose every type named `T` passed. -/
theorem recOK_tys {x : Args} {r T : Nat} (hc : CountsOK x r) (hp : PrefixIs x r T)
    (h : ∀ j, j < x.n → TyOK x r T j) : RecOK x r := by
  refine ⟨hc.1, hc.2.1, hc.2.2, fun T' sx h1 _ i hi hn => ?_⟩
  have e := hp T' sx h1
  subst e
  exact h i hi hn

/-- The registers of the frame cuts at recursor block `r`: the stack pointer 56 bytes below the entry's (four
pushes, three slots), `rbp` LREC, `r12` `nPd`, `rbx` the REC block `r`, `r14` and `r15` as at the call. -/
def FrameRegs (x : Args) (t s : MachineData) (r : Nat) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.rbp.toBitVec = x.lr ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 x.nPd ∧
  s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.or + 15 * r)) ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.r15.toBitVec = x.B ∧ s.df = false ∧ Kept t s ∧
  X86WP.RdOK (s.regs.rsp.toBitVec - 8#64) 72 ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 72 ∧
  X86WP.RdOK s.regs.rbp.toBitVec (8 * x.LR.length) ∧
  X86WP.RdOK s.regs.rbx.toBitVec (8 * (x.IW.length - (x.or + 15 * r))) ∧
  X86WP.RdOK s.regs.r15.toBitVec (4 * x.us.length) ∧ Facts x

/-- The registers of the type loop at type block `i`: `r13` the TYPE block `i`. -/
def TyRegs (x : Args) (s : MachineData) (i : Nat) : Prop :=
  s.regs.r13.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * i)) ∧
  X86WP.RdOK s.regs.r13.toBitVec (8 * (x.IW.length - (x.o + 20 * i)))

/-- The measure's width per recursor block. -/
def W (x : Args) : Nat := 2 * x.n + 5

/-- The frame of the frame cuts, written at the cut's own `rsp` `sp`: the return cell, the four saved words, the
three slots (`S16`, `S8`, `S0`), the call's return slot, the call's memory and the caller's frame. -/
def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pv_recs" | .nest => "pv_recs__nest" | .rc _ => "pv_recs__rec" | .next _ => "pv_recs__next"
    | .ty .. => "pv_recs__ty" | .tynext .. => "pv_recs__tynext"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pvRecsC.args x s ∧ pvRecsC.acc x s ∧ StackAt D s.regs.rsp.toBitVec
    | .nest => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ StackAt D s.regs.rsp.toBitVec ∧
        s.regs.rdi.toBitVec = x.lr ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.nPd ∧ s.regs.r15.toBitVec = x.B ∧
        X86WP.RdOK s.regs.rdi.toBitVec (8 * x.LR.length) ∧ Facts x ∧
        ∃ i, i ≤ x.n ∧ s.regs.rax.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * i)) ∧
          s.regs.rcx.toBitVec = BitVec.ofNat 64 (x.n - i) ∧
          X86WP.RdOK s.regs.rax.toBitVec (8 * (x.IW.length - (x.o + 20 * i))) ∧
          ∀ j, j < i → wn x.IW (x.o + 20 * j + 12) = 0
    | .rc r => fun s => FrameRegs x t s r ∧ r ≤ x.m ∧ ∀ r', r' < r → RecOK x r'
    | .next r => fun s => FrameRegs x t s r ∧ r < x.m ∧ ∀ r', r' ≤ r → RecOK x r'
    | .ty r i T => fun s => FrameRegs x t s r ∧ TyRegs x s i ∧ r < x.m ∧ i ≤ x.n ∧ T < 2 ^ 32 ∧
        (∀ r', r' < r → RecOK x r') ∧ CountsOK x r ∧ PrefixIs x r T ∧ ∀ j, j < i → TyOK x r T j
    | .tynext r i T => fun s => FrameRegs x t s r ∧ TyRegs x s i ∧ r < x.m ∧ i < x.n ∧ T < 2 ^ 32 ∧
        (∀ r', r' < r → RecOK x r') ∧ CountsOK x r ∧ PrefixIs x r T ∧ ∀ j, j ≤ i → TyOK x r T j
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (x.lr ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R)
    | .nest => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (s.regs.rdi.toBitVec ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R)
    | .rc r => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (x.m - r)) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (s.regs.rbp.toBitVec ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R)
    | .next r => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (x.m - r)) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (s.regs.rbp.toBitVec ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R)
    | .ty r i T => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 T) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (x.n - i)) ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (x.m - r)) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (s.regs.rbp.toBitVec ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R)
    | .tynext r i T => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 T) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (x.n - i)) ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (x.m - r)) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (s.regs.rbp.toBitVec ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R)
  meas
    | .entry => fun _ => (x.m + 1) * W x + 2 ^ 64
    | .nest => fun s => (x.m + 1) * W x + s.regs.rcx.toBitVec.toNat
    | .rc r => fun _ => (x.m - r + 1) * W x - 1
    | .next r => fun _ => (x.m - r) * W x + 1
    | .ty r i _ => fun _ => (x.m - r) * W x + 2 * (x.n - i) + 2
    | .tynext r i _ => fun _ => (x.m - r) * W x + 2 * (x.n - i) + 1

/-- A return from the nest loop (a nested type): what the contract's outcome asks. -/
theorem nest_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : Nested x ∨ ∀ r, r < x.m → RecOK x r)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - 64#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 56#64) 8 ∗
        memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
        memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
        memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗
        (x.lr ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R) :
    pvRecsC.Outcome D x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by show 64 ≤ 2 ^ 64; lia) ?_⟩, hkept, hres⟩
  rw [show D = 64 from rfl, grant64]
  simp only [pvRecsC, Cells]
  xsep hm

/-- A give-up at `cl_reject`: the caller's frame unchanged. -/
theorem rej_out {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) {A : SepProp}
    (hm : st.dmem ⊨ A ∗ R) : pvRecsC.Outcome D x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨Or.inr (Or.inl rfl), h14, h15, hdf, hkept⟩,
    SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm⟩

omit [XHost] in
/-- The recursor's name, when it is `T.rec`: the name node `str p sx` the code reads, its string `"rec"`. -/
theorem rec_name {x : Args} {r p sx : Nat} {y : String}
    (hv : x.st.viewN? (wn x.IW (x.or + 15 * r + 7)) = some (.str p sx)) (hy : x.st.viewS? sx = some y)
    {T sx' : Nat} (h1 : x.st.viewN? (wn x.IW (x.or + 15 * r + 7)) = some (.str T sx'))
    (h2 : x.st.decodeS sx' = some "rec") : y = "rec" ∧ T = p := by
  rw [hv] at h1
  obtain ⟨e1, e2⟩ := NodeN.str.inj (Option.some.inj h1)
  rw [← e2, Store.decodeS, hy] at h2
  exact ⟨Option.some.inj h2, e1.symm⟩

omit [XHost] in
theorem rec_le {x : Args} {r : Nat} (hok : ∀ r', r' < r → RecOK x r') (hr : RecOK x r) :
    ∀ r', r' ≤ r → RecOK x r' := fun r' hr' => by
  rcases Nat.lt_or_ge r' r with h | h
  · exact hok r' h
  · have e : r' = r := by lia
    subst e; exact hr

omit [XHost] in
theorem meas_ty0 {x : Args} (q : Nat) : q * W x + 2 * (x.n - 0) + 2 < (q + 1) * W x - 1 := by
  have hW : W x = 2 * x.n + 5 := rfl
  rw [Nat.add_mul, Nat.one_mul]; lia

/-- A return from the frame cuts (`pv_recs__ret`): what the contract's outcome asks. -/
theorem frame_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {sp v0 : BitVec 64}
    (hsp : t.regs.rsp.toBitVec = sp + 56#64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : Nested x ∨ ∀ r, r < x.m → RecOK x r)
    (hm : st.dmem ⊨ ((sp + 56#64) ↦₆₄ ra.toBitVec) ∗ ((sp + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((sp + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((sp + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (sp + 16#64) 8 ∗ memRegion (sp + 8#64) 8 ∗
        (sp ↦₆₄ v0) ∗ memRegion (sp - 8#64) 8 ∗
        (x.lr ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R) :
    pvRecsC.Outcome D x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by show 64 ≤ 2 ^ 64; lia) ?_⟩, hkept, hres⟩
  rw [show D = 64 from rfl, grant64]
  simp only [pvRecsC, Cells]
  rw [hsp, show sp + 56#64 - 64#64 = sp - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show sp + 56#64 - 56#64 = sp by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show sp + 56#64 - 48#64 = sp + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show sp + 56#64 - 40#64 = sp + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show sp + 56#64 - 32#64 = sp + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show sp + 56#64 - 24#64 = sp + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show sp + 56#64 - 16#64 = sp + 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show sp + 56#64 - 8#64 = sp + 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xsep hm

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pvRecsC.Outcome D x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
  have hF := facts_of hargs hacc.2.1 hacc.2.2
  obtain ⟨hdi, hsi, h15, -⟩ := hargs
  have hrd : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.LR.length) := by rw [hdi]; exact hacc.1
  have hl12 := hF.lr_len
  refine wpS_rd (by xent) 2 (by lia) (addr := s.regs.rdi.toBitVec + 16#64) (by rw [hdi]) (fun r2 => ?_)
  refine wpS_rd (by xent) 3 (by lia) (addr := s.regs.rdi.toBitVec + 24#64) (by rw [hdi]) (fun r3 => ?_)
  xrun hk
  xcut .nest
  · refine ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, h15, hrd, hF, 0, Nat.zero_le _, ?_, ?_, ?_,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · rw [hF.lr2]; simp
    · rw [hF.lr3]; simp
    · rw [hF.lr2]
      exact hF.aIW.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; have := hF.iw64; have := hF.tyl; lia)
  · rw [hdi]; exact hm
  · show (x.m + 1) * W x + (x.LR.getD 3 0#64).toNat < (x.m + 1) * W x + 2 ^ 64
    have := (x.LR.getD 3 0#64).isLt
    lia

theorem r_nest {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pvRecsC.Outcome D x R ra t) .nest := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, h15, hrd, hF, i, hi, hax, hcx, hra, hdone⟩ := hpre
  have hsr : X86WP.RdOK (s.regs.rsp.toBitVec - 64#64) 72 := hstk.1
  have hsw : X86WP.WrOK (s.regs.rsp.toBitVec - 64#64) 72 := hstk.2
  have hl12 := hF.lr_len
  have htyl := hF.tyl
  have hiw := hF.iw64
  xrun hk
  ·
    have hnz : (s.regs.rcx.toBitVec == 0#64) = false := by assumption
    rw [hcx] at hnz
    have hlt : i < x.n := by have := bne_zero_of (by lia) hnz; lia
    refine wpS_rd (a := x.ib) (ws := x.IW) (by xent) (x.o + 20 * i + 12) (by lia)
      (addr := s.regs.rax.toBitVec + 96#64)
      (by rw [hax, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, addr_add,
        show 8 * (x.o + 20 * i) + 96 = 8 * (x.o + 20 * i + 12) by lia]) (fun r0 => ?_)
    xrun hk
    ·
      have hw : x.IW.getD (x.o + 20 * i + 12) 0#64 = 0#64 := by assumption
      xcut .nest
      · refine ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, h15, hrd, hF, i + 1, hlt, ?_, ?_, ?_, ?_⟩
        · show s.regs.rax.toBitVec + 160#64 = _
          rw [hax, show (160#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl, addr_add,
            show 8 * (x.o + 20 * i) + 160 = 8 * (x.o + 20 * (i + 1)) by lia]
        · show s.regs.rcx.toBitVec - 1#64 = _
          rw [hcx, sub_one_ofNat (by lia) (by lia), show x.n - i - 1 = x.n - (i + 1) by lia]
        · exact hra.within (by
            rw [X86WP.bv_add_sub_cancel_left, show (160#64 : BitVec 64).toNat = 160 from rfl]; lia)
        · intro j hj
          rcases Nat.lt_or_ge j i with h | h
          · exact hdone j h
          · have e : j = i := by lia
            subst e; exact word_eq_zero hw
      · exact hm
      · show (x.m + 1) * W x + (s.regs.rcx.toBitVec - 1#64).toNat < (x.m + 1) * W x + s.regs.rcx.toBitVec.toNat
        rw [hcx, sub_one_ofNat (by lia) (by lia), ofNat_toNat_lt (by lia), ofNat_toNat_lt (by lia)]
        lia
    ·
      have hw : (x.IW.getD (x.o + 20 * i + 12) 0#64 == 0#64) = false := by assumption
      xend
      rw [hsp, hdi] at hm
      exact nest_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        (Or.inl ⟨i, hlt, word_ne_zero hw⟩) hm
  ·
    have hz : s.regs.rcx.toBitVec = 0#64 := by assumption
    rw [hcx] at hz
    have hin : i = x.n := by have := eq_zero_of (by lia) hz; lia
    have hW : 0 < W x := by unfold W; lia
    xcut (.rc 0)
    · refine ⟨⟨?_, ?_, hdi, hsi, ?_, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, h15, hdf, hkept, ?_, ?_, hrd, ?_, ?_, hF⟩,
        Nat.zero_le _, fun r' hr' => absurd hr' (Nat.not_lt_zero _)⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
        rw [hsp, BitVec.sub_add_cancel]
      · show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
      · show x.LR.getD 6 0#64 = x.ib + BitVec.ofNat 64 (8 * (x.or + 15 * 0))
        rw [hF.lr6]; simp
      · show X86WP.RdOK (s.regs.rsp.toBitVec - 56#64 - 8#64) 72
        rw [show s.regs.rsp.toBitVec - 56#64 - 8#64 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hsr
      · show X86WP.WrOK (s.regs.rsp.toBitVec - 56#64 - 8#64) 72
        rw [show s.regs.rsp.toBitVec - 56#64 - 8#64 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hsw
      · show X86WP.RdOK (x.LR.getD 6 0#64) (8 * (x.IW.length - (x.or + 15 * 0)))
        rw [hF.lr6]
        exact hF.aIW.within (by
          rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; have := hF.recl; lia)
      · show X86WP.RdOK s.regs.r15.toBitVec (4 * x.us.length)
        rw [h15]; exact hF.aAW
    · rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, Nat.sub_zero]
      rw [hF.lr7] at hm
      xsep hm
    · show (x.m - 0 + 1) * W x - 1 < (x.m + 1) * W x + s.regs.rcx.toBitVec.toNat
      have : 0 < (x.m + 1) * W x := Nat.mul_pos (by lia) hW
      rw [Nat.sub_zero]
      lia

set_option maxHeartbeats 4000000 in
theorem r_rec {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (r : Nat) : (cuts x R ra t).Region (pvRecsC.Outcome D x R ra t) (.rc r) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbp, h12, hbx, h14, h15, hB, hdf, hkept, hsr, hsw, hrb, hrx, hrf, hF⟩, hr, hok⟩ := hpre
  have hrecl := hF.recl
  have hiw := hF.iw64
  have hl12 := hF.lr_len
  xrun hk
  ·
    have hnz : (BitVec.ofNat 64 (x.m - r) == 0#64) = false := by assumption
    have hlt : r < x.m := by have := bne_zero_of (by lia) hnz; lia
    refine wpS_rd (a := x.ib) (ws := x.IW) (by xent) (x.or + 15 * r + 11) (by lia)
      (addr := s.regs.rbx.toBitVec + 88#64)
      (by rw [hbx, show (88#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl, addr_add,
        show 8 * (x.or + 15 * r) + 88 = 8 * (x.or + 15 * r + 11) by lia]) (fun r11 => ?_)
    refine wpS_rd (a := x.ib) (ws := x.IW) (by xent) (x.or + 15 * r + 10) (by lia)
      (addr := s.regs.rbx.toBitVec + 80#64)
      (by rw [hbx, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, addr_add,
        show 8 * (x.or + 15 * r) + 80 = 8 * (x.or + 15 * r + 10) by lia]) (fun r10 => ?_)
    refine wpS_rd (a := x.ib) (ws := x.IW) (by xent) (x.or + 15 * r + 9) (by lia)
      (addr := s.regs.rbx.toBitVec + 72#64)
      (by rw [hbx, show (72#64 : BitVec 64) = BitVec.ofNat 64 72 from rfl, addr_add,
        show 8 * (x.or + 15 * r) + 72 = 8 * (x.or + 15 * r + 9) by lia]) (fun r9 => ?_)
    refine wpS_rd (a := x.ib) (ws := x.IW) (by xent) (x.or + 15 * r + 7) (by lia)
      (addr := s.regs.rbx.toBitVec + 56#64)
      (by rw [hbx, show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, addr_add,
        show 8 * (x.or + 15 * r) + 56 = 8 * (x.or + 15 * r + 7) by lia]) (fun r7 => ?_)
    xrun hk
    · xend
      simp only [← SepProp.sepConj_assoc] at hm
      exact rej_out h14 h15 hdf hkept hm
    · xend
      simp only [← SepProp.sepConj_assoc] at hm
      exact rej_out h14 h15 hdf hkept hm
    · xend
      simp only [← SepProp.sepConj_assoc] at hm
      exact rej_out h14 h15 hdf hkept hm
    have e11 : s.regs.r12.toBitVec = x.IW.getD (x.or + 15 * r + 11) 0#64 := by assumption
    have e10 : x.LR.getD 3 0#64 = x.IW.getD (x.or + 15 * r + 10) 0#64 := by assumption
    have e9 : x.LR.getD 5 0#64 = x.IW.getD (x.or + 15 * r + 9) 0#64 := by assumption
    have hcnt : CountsOK x r := by
      have hnpd := hF.npd64; have hc := hF.c64
      have hn : x.n < 2 ^ 64 := by have := hF.tyl; lia
      refine ⟨?_, ?_, ?_⟩
      · show (x.IW.getD (x.or + 15 * r + 11) 0#64).toNat = x.nPd
        rw [← e11, h12, ofNat_toNat_lt hnpd]
      · show (x.IW.getD (x.or + 15 * r + 10) 0#64).toNat = x.n
        rw [← e10, hF.lr3, ofNat_toNat_lt hn]
      · show (x.IW.getD (x.or + 15 * r + 9) 0#64).toNat = x.c
        rw [← e9, hF.lr5, ofNat_toNat_lt hc]
    clear r11 r10 r9 r7
    obtain ⟨hrn32, hrnv⟩ := hF.recs r hlt
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hrnv
    obtain ⟨hrnA, htag⟩ := name_node2 hF.wf hF.arena hv
    simp only [wn] at hrn32 hrnA htag hv
    have hUS : x.us.length ≤ 2 ^ 32 := by rw [hF.arena.len]; exact hF.wf.cap_le
    have hfr0 : FrameRegs x t s r := ⟨hsp, hal, hbp, h12, hbx, h14, h15, hB, hdf, hkept, hsr, hsw, hrb, hrx, hrf, hF⟩
    have hW : 5 ≤ W x := by unfold W; lia
    refine wpS_rdu (a := x.B) (us := x.us) (by xent) (x.IW.getD (x.or + 15 * r + 7) 0#64).toNat (by lia) .W8
      (by decide) (addr := s.regs.r15.toBitVec + x.IW.getD (x.or + 15 * r + 7) 0#64 * 4#64)
      (by rw [hB, ConLecheX86.F2.Prove.F1.PvTele.ix4_addr0 _ _ _ rfl]) (fun t0 => ?_)
    refine wpS_rdu (a := x.B) (us := x.us) (by xent) ((x.IW.getD (x.or + 15 * r + 7) 0#64).toNat + 3) (by lia)
      .W32 (by decide) (addr := s.regs.r15.toBitVec + x.IW.getD (x.or + 15 * r + 7) 0#64 * 4#64 + 12#64)
      (by rw [hB]; exact ix4d _ _ 12 3 _ rfl rfl) (fun t1 => ?_)
    refine wpS_rdu (a := x.B) (us := x.us) (by xent) ((x.IW.getD (x.or + 15 * r + 7) 0#64).toNat + 2) (by lia)
      .W32 (by decide) (addr := s.regs.r15.toBitVec + x.IW.getD (x.or + 15 * r + 7) 0#64 * 4#64 + 8#64)
      (by rw [hB]; exact ix4d _ _ 8 2 _ rfl rfl) (fun t3 => ?_)
    xstep 4
    ·
      have hne : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD (x.IW.getD (x.or + 15 * r + 7) 0#64).toNat 0#32))
        == 25#32) = false := by assumption
      have hne' := byte_ne32 (by decide) hne
      xcut (.next r)
      · refine ⟨hfr0, hlt, fun r' hr' => ?_⟩
        rcases Nat.lt_or_ge r' r with h | h
        · exact hok r' h
        · have e : r' = r := by lia
          subst e
          refine recOK_vac hcnt (fun T sx h1 _ => ?_)
          simp only [wn] at h1
          rw [hv] at h1
          cases h1
          exact hne' (by rw [htag]; rfl)
      · exact hm
      · exact meas_next hW
    have heq : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD (x.IW.getD (x.or + 15 * r + 7) 0#64).toNat 0#32))
        = 25#32 := by assumption
    have htag25 := byte_eq32 (by decide) heq
    obtain ⟨p, sx, rfl⟩ : ∃ p sx, v = .str p sx := by
      rw [htag] at htag25
      cases v with
      | anonymous => exact absurd htag25 (by simp [tagOf])
      | str p sx => exact ⟨p, sx, rfl⟩
      | num _ _ => exact absurd htag25 (by simp [tagOf])
    obtain ⟨hpack, hp, hsx, hsxv⟩ := name_str2 hF.wf hF.arena hv
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsxv
    obtain ⟨hsxA, hsx28, hy32, hlen1, hpay⟩ := str_node2 hF.wf hF.arena hF.str hy
    have hrdx : (BitVec.setWidth 64
        (x.us.getD ((x.IW.getD (x.or + 15 * r + 7) 0#64).toNat + 3) 0#32)).toNat = sx :=
      hi_unit hpack (by lia) (by lia) (by lia)
    refine wpS_rdu (a := x.B) (us := x.us) (by xent) sx (by lia) .W8 (by decide)
      (addr := s.regs.r15.toBitVec + BitVec.setWidth 64
        (x.us.getD ((x.IW.getD (x.or + 15 * r + 7) 0#64).toNat + 3) 0#32) * 4#64)
      (by rw [hB, ConLecheX86.F2.Prove.F1.PvTele.ix4_addr0 _ _ _ hrdx]) (fun t2 => ?_)
    refine wpS_rdp (a := x.B) (us := x.us) (by xent) (sx + 2) (by lia)
      (addr := s.regs.r15.toBitVec + BitVec.setWidth 64
        (x.us.getD ((x.IW.getD (x.or + 15 * r + 7) 0#64).toNat + 3) 0#32) * 4#64 + 8#64)
      (by rw [hB]; exact ix4d _ _ 8 2 _ rfl (by rw [hrdx])) (fun t4 => ?_)
    xstep 5
    ·
      exact absurd hsx28 (byte_ne32 (by decide) (by assumption))
    ·
      have hne : (u64At x.us (sx + 2) == 3#64) = false := by assumption
      xcut (.next r)
      · refine ⟨hfr0, hlt, rec_le hok (recOK_vac hcnt (fun T sx' h1 h2 => ?_))⟩
        obtain ⟨rfl, -⟩ := rec_name hv hy h1 h2
        rw [hlen1, rec_size] at hne
        exact absurd hne (by decide)
      · exact hm
      · exact meas_next hW
    rename_i h3
    have h3' : u64At x.us (sx + 2) = 3#64 := h3
    have hys : y.utf8ByteSize = 3 := by
      rw [hlen1] at h3'
      have := congrArg BitVec.toNat h3'
      simp only [BitVec.toNat_ofNat] at this
      lia
    have hsxA' : sx + 6 ≤ x.us.length := by rw [hys] at hsxA; lia
    clear h3 h3' hlen1 hpack
    refine wpS_rdp (a := x.B) (us := x.us) (by xent) (sx + 4) (by lia)
      (addr := s.regs.r15.toBitVec + BitVec.setWidth 64
        (x.us.getD ((x.IW.getD (x.or + 15 * r + 7) 0#64).toNat + 3) 0#32) * 4#64 + 16#64)
      (by rw [hB]; exact ix4d _ _ 16 4 _ rfl (by rw [hrdx])) (fun t5 => ?_)
    generalize u64At x.us (sx + 4) = w4 at t5 hpay
    xrun hk
    ·
      have hne : (w4 == 6514034#64) = false := by assumption
      xcut (.next r)
      · refine ⟨hfr0, hlt, rec_le hok (recOK_vac hcnt (fun T sx' h1 h2 => ?_))⟩
        obtain ⟨rfl, -⟩ := rec_name hv hy h1 h2
        rw [hpay (by lia) (by lia), rec_bytes] at hne
        exact absurd hne (by decide)
      · exact hm
      · exact meas_next hW
    ·
      xcut (.ty r 0 p)
      · refine ⟨hfr0, ⟨?_, ?_⟩, hlt, Nat.zero_le _, by lia, hok, hcnt,
          fun T' sx' h1 => (NodeN.str.inj (Option.some.inj (hv.symm.trans h1))).1.symm,
          fun j hj => absurd hj (Nat.not_lt_zero _)⟩
        · show x.LR.getD 2 0#64 = x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * 0))
          rw [hF.lr2]; simp
        · show X86WP.RdOK (x.LR.getD 2 0#64) (8 * (x.IW.length - (x.o + 20 * 0)))
          rw [hF.lr2]
          exact hF.aIW.within (by
            rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; have := hF.iw64; have := hF.tyl; lia)
      · rw [lo_unit (name_str2 hF.wf hF.arena hv).1 (by lia), hF.lr3] at hm
        simp only [Nat.sub_zero]
        xsep hm
      · exact meas_ty0 (x.m - r)
  ·
    have hz : BitVec.ofNat 64 (x.m - r) = 0#64 := by assumption
    have hrm : r = x.m := by have := eq_zero_of (by lia) hz; lia
    xend
    rw [hbp] at hm
    exact frame_ret hsp (by show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept (Or.inr fun r' hr' => hok r' (by lia)) hm

theorem r_next {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (r : Nat) : (cuts x R ra t).Region (pvRecsC.Outcome D x R ra t) (.next r) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbp, h12, hbx, h14, h15, hB, hdf, hkept, hsr, hsw, hrb, hrx, hrf, hF⟩, hr, hok⟩ := hpre
  have hrecl := hF.recl
  have hiw := hF.iw64
  xrun hk
  xcut (.rc (r + 1))
  · refine ⟨⟨hsp, hal, hbp, h12, ?_, h14, h15, hB, hdf, hkept, hsr, hsw, hrb, ?_, hrf, hF⟩, hr,
      fun r' hr' => hok r' (by lia)⟩
    · show s.regs.rbx.toBitVec + 120#64 = _
      rw [hbx, show (120#64 : BitVec 64) = BitVec.ofNat 64 120 from rfl, addr_add,
        show 8 * (x.or + 15 * r) + 120 = 8 * (x.or + 15 * (r + 1)) by lia]
    · exact hrx.within (by
        rw [X86WP.bv_add_sub_cancel_left, show (120#64 : BitVec 64).toNat = 120 from rfl]; lia)
  · rw [sub_one_ofNat (by lia) (by lia), show x.m - r - 1 = x.m - (r + 1) by lia] at hm
    xsep hm
  · show (x.m - (r + 1) + 1) * W x - 1 < (x.m - r) * W x + 1
    rw [show x.m - (r + 1) + 1 = x.m - r by lia]; lia

theorem r_ty {k : Nat} (hk : XInfixAt code k)
    (hte : ConLecheX86.F2.Prove.F1.PvTele.pvTeleC.Meets 0 (Kraken.Labels.label! "pv_tele"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (r i T : Nat) : (cuts x R ra t).Region (pvRecsC.Outcome D x R ra t) (.ty r i T) := by
  xenter hk
  obtain ⟨hfr, ⟨h13, hr13⟩, hr, hi, hT, hok, hcnt, hpfx, hdone⟩ := hpre
  obtain ⟨hsp, hal, hbp, h12, hbx, h14, h15, hB, hdf, hkept, hsr, hsw, hrb, hrx, hrf, hF⟩ := id hfr
  have htyl := hF.tyl
  have hiw := hF.iw64
  have hrecl := hF.recl
  have hn64 : x.n < 2 ^ 64 := by lia
  have hW : 5 ≤ W x := by unfold W; lia
  xstep 3
  ·
    have hz : BitVec.ofNat 64 (x.n - i) = 0#64 := by assumption
    have hin : i = x.n := by have := eq_zero_of (by lia) hz; lia
    xcut (.next r)
    · exact ⟨hfr, hr, rec_le hok (recOK_tys hcnt hpfx (fun j hj => hdone j (by lia)))⟩
    · xsep hm
    · show (x.m - r) * W x + 1 < (x.m - r) * W x + 2 * (x.n - i) + 2
      lia
  have hnz : (BitVec.ofNat 64 (x.n - i) == 0#64) = false := by assumption
  have hlt : i < x.n := by have := bne_zero_of (by lia) hnz; lia
  obtain ⟨hty32, htyE⟩ := hF.tys i hlt
  refine wpS_rd (a := x.ib) (ws := x.IW) (by xent) (x.o + 20 * i + 10) (by lia)
    (addr := s.regs.r13.toBitVec + 80#64)
    (by rw [h13, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, addr_add,
      show 8 * (x.o + 20 * i) + 80 = 8 * (x.o + 20 * i + 10) by lia]) (fun q10 => ?_)
  refine wpS_rd (a := x.ib) (ws := x.IW) (by xent) (x.o + 20 * i + 14) (by lia)
    (addr := s.regs.r13.toBitVec + 112#64)
    (by rw [h13, show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, addr_add,
      show 8 * (x.o + 20 * i) + 112 = 8 * (x.o + 20 * i + 14) by lia]) (fun q14 => ?_)
  xrun hk
  ·
    have hne : (BitVec.ofNat 64 T == x.IW.getD (x.o + 20 * i + 10) 0#64) = false := by assumption
    xcut (.tynext r i T)
    · refine ⟨hfr, ⟨h13, hr13⟩, hr, hlt, hT, hok, hcnt, hpfx, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j i with h | h
      · exact hdone j h
      · have e : j = i := by lia
        subst e
        intro heq
        have e2 : BitVec.ofNat 64 T = x.IW.getD (x.o + 20 * j + 10) 0#64 := by
          rw [← heq]; exact ofNat_toNat64 _
        rw [e2] at hne
        exact absurd hne (by simp)
    · xsep hm
    · show (x.m - r) * W x + 2 * (x.n - i) + 1 < (x.m - r) * W x + 2 * (x.n - i) + 2
      lia
  have heqT : BitVec.ofNat 64 T = x.IW.getD (x.o + 20 * i + 10) 0#64 := by assumption
  simp only [wn] at hty32 htyE
  xcallHe hte with (⟨x.B, x.us, x.st, (x.IW.getD (x.o + 20 * i + 14) 0#64).toNat⟩ :
      ConLecheX86.F2.Prove.F1.PvTele.Args) (frame := fr)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F1.PvTele.pvTeleC]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    show ConLecheX86.F2.Prove.F1.PvTele.ArgsOK _ _
    refine ⟨hB, ?_, hty32, hF.wf, hF.arena, htyE⟩
    show x.IW.getD (x.o + 20 * i + 14) 0#64 = BitVec.ofNat 64 (x.IW.getD (x.o + 20 * i + 14) 0#64).toNat
    rw [ofNat_toNat64]
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
      ⟨hends.2.2.2.2.1.trans hkept.1, hends.2.2.2.2.2.1.trans hkept.2.1, hends.2.2.2.2.2.2.1.trans hkept.2.2.1,
       hends.2.2.2.2.2.2.2.trans hkept.2.2.2⟩⟩, any_of (by xent) hm'⟩))
  case hacc => exact hF.aAW
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
      hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  case hret =>
    intro s' hres
    obtain ⟨len, hlen, hrax, hsort⟩ := hres
    change piTeleLenH x.st (x.IW.getD (x.o + 20 * i + 14) 0#64).toNat 0 = .ok len at hlen
    change s'.regs.rax.toBitVec.toNat = len at hrax
    change (s'.regs.rdx.toBitVec = 1#64 ∧
        piSortTeleLenH x.st (x.IW.getD (x.o + 20 * i + 14) 0#64).toNat 0 = .ok (some len)) ∨
      (s'.regs.rdx.toBitVec = 0#64 ∧ piSortTeleLenH x.st (x.IW.getD (x.o + 20 * i + 14) 0#64).toNat 0 = .ok none)
      at hsort
    xstep 2
    ·
      have hz : BitVec.setWidth 32 s'.regs.rdx.toBitVec = 0#32 := by assumption
      have hnone : piSortTeleLenH x.st (x.IW.getD (x.o + 20 * i + 14) 0#64).toNat 0 = .ok none := by
        rcases hsort with ⟨h1, -⟩ | ⟨-, h0⟩
        · rw [h1] at hz; exact absurd hz (by decide)
        · exact h0
      xcut (.tynext r i T)
      · refine ⟨⟨hsp, hal, hbp, h12, hbx, h14, h15, hB, rfl, hkept, hsr, hsw, hrb, hrx, hrf, hF⟩, ⟨h13, hr13⟩, hr, hlt,
          hT, hok, hcnt, hpfx, fun j hj => ?_⟩
        rcases Nat.lt_or_ge j i with h | h
        · exact hdone j h
        · have e : j = i := by lia
          subst e
          exact fun _ => ⟨none, hnone, fun _ h => nomatch h⟩
      · simp only [ConLecheX86.F2.Prove.F1.PvTele.pvTeleC] at hm
        xsep hm
      · show (x.m - r) * W x + 2 * (x.n - i) + 1 < (x.m - r) * W x + 2 * (x.n - i) + 2
        lia
    have hnz32 : (BitVec.setWidth 32 s'.regs.rdx.toBitVec == 0#32) = false := by assumption
    have hsome : piSortTeleLenH x.st (x.IW.getD (x.o + 20 * i + 14) 0#64).toNat 0 = .ok (some len) := by
      rcases hsort with ⟨-, h1⟩ | ⟨h0, -⟩
      · exact h1
      · rw [h0] at hnz32; exact absurd hnz32 (by decide)
    refine wpS_rd (a := x.ib) (ws := x.IW) (by xent) (x.or + 15 * r + 8) (by lia)
      (addr := s.regs.rbx.toBitVec + 64#64)
      (by rw [hbx, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, addr_add,
        show 8 * (x.or + 15 * r) + 64 = 8 * (x.or + 15 * r + 8) by lia]) (fun q8 => ?_)
    xrun hk
    ·
      xend
      simp only [← SepProp.sepConj_assoc] at hm
      exact rej_out h14 h15 rfl hkept hm
    ·
      xend
      simp only [← SepProp.sepConj_assoc] at hm
      exact rej_out h14 h15 rfl hkept hm
    ·
      have hult : s'.regs.rax.toBitVec.ult s.regs.r12.toBitVec = false := by assumption
      have heq8 : s'.regs.rax.toBitVec - s.regs.r12.toBitVec = x.IW.getD (x.or + 15 * r + 8) 0#64 := by
        assumption
      have hnpd := hF.npd64
      have hrlt := s'.regs.rax.toBitVec.isLt
      rw [h12] at hult heq8
      have hle : x.nPd ≤ s'.regs.rax.toBitVec.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at hult
        lia
      have hsum : x.nPd + (x.IW.getD (x.or + 15 * r + 8) 0#64).toNat = len := by
        rw [← heq8, BitVec.toNat_sub, BitVec.toNat_ofNat]
        lia
      xcut (.tynext r i T)
      · refine ⟨⟨hsp, hal, hbp, h12, hbx, h14, h15, hB, rfl, hkept, hsr, hsw, hrb, hrx, hrf, hF⟩, ⟨h13, hr13⟩, hr, hlt,
          hT, hok, hcnt, hpfx, fun j hj => ?_⟩
        rcases Nat.lt_or_ge j i with h | h
        · exact hdone j h
        · have e : j = i := by lia
          subst e
          exact fun _ => ⟨some len, hsome, fun l hl => by cases hl; exact hsum⟩
      · simp only [ConLecheX86.F2.Prove.F1.PvTele.pvTeleC] at hm
        xsep hm
      · show (x.m - r) * W x + 2 * (x.n - i) + 1 < (x.m - r) * W x + 2 * (x.n - i) + 2
        lia

theorem r_tynext {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (r i T : Nat) : (cuts x R ra t).Region (pvRecsC.Outcome D x R ra t) (.tynext r i T) := by
  xenter hk
  obtain ⟨hfr, ⟨h13, hr13⟩, hr, hi, hT, hok, hcnt, hpfx, hdone⟩ := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsr, hsw, -, -, -, hF⟩ := id hfr
  have htyl := hF.tyl
  have hiw := hF.iw64
  xrun hk
  xcut (.ty r (i + 1) T)
  · refine ⟨hfr, ⟨?_, ?_⟩, hr, by lia, hT, hok, hcnt, hpfx, fun j hj => hdone j (by lia)⟩
    · show s.regs.r13.toBitVec + 160#64 = _
      rw [h13, show (160#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl, addr_add,
        show 8 * (x.o + 20 * i) + 160 = 8 * (x.o + 20 * (i + 1)) by lia]
    · exact hr13.within (by
        rw [X86WP.bv_add_sub_cancel_left, show (160#64 : BitVec 64).toNat = 160 from rfl]; lia)
  · rw [sub_one_ofNat (by lia) (by lia), show x.n - i - 1 = x.n - (i + 1) by lia] at hm
    xsep hm
  · show (x.m - r) * W x + 2 * (x.n - (i + 1)) + 2 < (x.m - r) * W x + 2 * (x.n - i) + 1
    lia

theorem pvRecs_meets_code {k : Nat} (hk : XInfixAt code k)
    (hte : ConLecheX86.F2.Prove.F1.PvTele.pvTeleC.Meets 0 (Kraken.Labels.label! "pv_tele")) :
    pvRecsC.Meets D (Kraken.Labels.label! "pv_recs") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by show 64 ≤ 2 ^ 64; lia) hcall
  rw [show D = 64 from rfl, grant64] at hmem
  simp only [pvRecsC, Cells, SepProp.sepConj_assoc] at hmem
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .nest => r_nest hk x R ra t | .rc r => r_rec hk x R ra t r
         | .next r => r_next hk x R ra t r | .ty r i T => r_ty hk hte x R ra t r i T
         | .tynext r i T => r_tynext hk x R ra t r i T)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F1.PvRecs
