import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Walk.Inst1N
import ConLecheX86.Compose.Bridge.Room

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link

namespace ConLecheX86.F2.Compose.Bridge.KeptTblB

open ConLecheX86.F2.Prove.Kept.MemoTable
open ConLecheX86.F2.Prove.View (KeptW)

/-! ## The field before and after the call -/

/-- **The kept field after a call of a memo top level** that gives the two tables back as `b`: `b`'s two tables,
`a`'s other tenants (`instFrom`). -/
def memAfter (a b : TblImg) : TblImg := instFrom a b

/-- **The field's cells that a call at `imT` does not take** (`tblRest`: the zero side's mask word and the free
range's tenants). -/
def memRest (S : BitVec 64) (m : TblImg) : SepProp := tblRest S m

theorem tblAll_split {S : BitVec 64} {m : TblImg} : tblAll S m = (tblCells S m ∗ memRest S m) := rfl

theorem cells_after {S : BitVec 64} {a b : TblImg} : tblCells S (memAfter a b) = tblCells S b :=
  tblCells_instFrom S a b

/-- A call that keeps the tables' place keeps the cells it does not take. -/
theorem rest_after' {S : BitVec 64} {a b : TblImg} (hs : TblSame a b) : memRest S (memAfter a b) = memRest S a :=
  tblRest_instFrom S hs

theorem rest_after {S : BitVec 64} {g b : TblImg} {k : KeptW} (hs : TblSame g b) (hg : k.mem = g) :
    memRest S (memAfter k.mem b) = memRest S k.mem := by
  subst hg
  exact rest_after' hs

/-- What the kept image's geometry asks of the field after the call. -/
theorem same_after' {a b : TblImg} (hs : TblSame a b) : MemSame a (memAfter a b) := MemSame.instFrom hs

theorem same_after {g b : TblImg} {k : KeptW} (hs : TblSame g b) (hg : k.mem = g) :
    MemSame k.mem (memAfter k.mem b) := by
  subst hg
  exact same_after' hs

/-- The place of the call is the kept image's own. -/
theorem TblSame.at_kept {g : TblImg} {k : KeptW} (hg : k.mem = g) : TblSame g k.mem := by
  rw [← hg]; exact TblSame.refl _

/-! ## The kept image after the call and the frame lemmas -/

/-- The kept image after a call of `inst_rev_range_m` (or `inst_list`) at `imT`: the walk memo area's generation
and words, the scratch words `S_IR_TOP`, `S_IR_K`, `S_IR_K48`, and the kept field replaced. -/
def keptRangeT (k : KeptW) (gen' : BitVec 32) (ws' : List (BitVec 64)) (tp kk c : BitVec 64) (m : TblImg) :
    KeptW :=
  { k with gen := gen', walk := ws', irTop := tp, irK := kk, irK48 := c, mem := m }

/-- The kept image after a call of `inst1_m` (or `inst1`) at `imT`: the walk memo area's generation and words, the
scratch words `S_IR_TOP`, `S_IR_K`, `S_IR_ONE`, `S_IR_K48`, and the kept field replaced. -/
def keptNewT (k : KeptW) (tp kk : BitVec 64) (one gen' : BitVec 32) (ws' : List (BitVec 64)) (c : BitVec 64)
    (m : TblImg) : KeptW :=
  { k with gen := gen', walk := ws', irTop := tp, irK := kk, irOne := one, irK48 := c, mem := m }

/-- Nineteen cells (`keptRestW` with `irTailW` and `tblAll` unfolded: six tables, S+448, S+456, eight more,
S+3840, the memo code's cells, the field's rest): S+448, S+456, S+3840 and the memo code's cells to the front, then
the field's rest, then the others. -/
theorem sep19_irT (a b c d e f i1 i2 u1 u2 u3 u4 u5 u6 u7 u8 i3 m1 m2 : SepProp) :
    (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ i1 ∗ i2 ∗ u1 ∗ u2 ∗ u3 ∗ u4 ∗ u5 ∗ u6 ∗ u7 ∗ u8 ∗ i3 ∗ (m1 ∗ m2)) =
      ((i1 ∗ i2 ∗ i3 ∗ m1) ∗ (m2 ∗ (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ u1 ∗ u2 ∗ u3 ∗ u4 ∗ u5 ∗ u6 ∗ u7 ∗ u8))) := by
  ac_rfl

/-- Nineteen cells (as `sep19_irT`, with S+464 the ninth): S+448, S+456, S+464, S+3840 and the memo code's cells
to the front, then the field's rest, then the others. -/
theorem sep19_i1T (a b c d e f i1 i2 i3 u1 u2 u3 u4 u5 u6 u7 i4 m1 m2 : SepProp) :
    (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ i1 ∗ i2 ∗ i3 ∗ u1 ∗ u2 ∗ u3 ∗ u4 ∗ u5 ∗ u6 ∗ u7 ∗ i4 ∗ (m1 ∗ m2)) =
      ((i1 ∗ i2 ∗ i3 ∗ i4 ∗ m1) ∗ (m2 ∗ (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ u1 ∗ u2 ∗ u3 ∗ u4 ∗ u5 ∗ u6 ∗ u7))) := by
  ac_rfl

/-- `keptRestW_irT` over the map (`WholeM.keptRestW M`). -/
theorem keptRestW_irTM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : KeptW) :
    ∃ R : SepProp, ∀ (g : BitVec 32) (ws : List (BitVec 64)) (tp kk c : BitVec 64) (m : TblImg),
      ConLecheX86.F2.Prove.View.WholeM.keptRestW M S (keptRangeT k g ws tp kk c m) =
        ((((S + 448#64) ↦₆₄ tp) ∗ ((S + 456#64) ↦₆₄ kk) ∗ ((S + 3840#64) ↦₆₄ c) ∗ tblCells S m) ∗
          (memRest S m ∗ R)) :=
  Exists.intro _ fun g ws tp kk c m => by
    simp only [ConLecheX86.F2.Prove.View.WholeM.keptRestW, keptRangeT, ConLecheX86.F2.Prove.View.KeptW.lbvI,
      ConLecheX86.F2.Prove.View.irTailW, tblAll_split]
    exact sep19_irT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `keptRestW_i1T` over the map (`WholeM.keptRestW M`). -/
theorem keptRestW_i1TM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : KeptW) :
    ∃ R : SepProp, ∀ (tp kk : BitVec 64) (one g : BitVec 32) (ws : List (BitVec 64)) (c : BitVec 64) (m : TblImg),
      ConLecheX86.F2.Prove.View.WholeM.keptRestW M S (keptNewT k tp kk one g ws c m) =
        ((((S + 448#64) ↦₆₄ tp) ∗ ((S + 456#64) ↦₆₄ kk) ∗ ((S + 464#64) ↦₃₂ one) ∗ ((S + 3840#64) ↦₆₄ c) ∗
          tblCells S m) ∗ (memRest S m ∗ R)) :=
  Exists.intro _ fun tp kk one g ws c m => by
    simp only [ConLecheX86.F2.Prove.View.WholeM.keptRestW, keptNewT, ConLecheX86.F2.Prove.View.KeptW.lbvI,
      ConLecheX86.F2.Prove.View.irTailW, tblAll_split]
    exact sep19_i1T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

variable [XHost]

/-- The tables' clause, out of the kept field's. -/
theorem ok_of {fe : EnvV} {σ : RState} {m : TblImg} (h : KeptTblOK fe σ m) : TblOK σ.store m := h.1

/-- The kept field's clause after the call: the two tables' clause at the state, and the other tenants'. -/
theorem more_after {fe : EnvV} {σ : RState} {a b : TblImg} (h : KeptTblOK fe σ a) (hb : TblOK σ.store b) :
    KeptTblOK fe σ (memAfter a b) := ⟨hb, h.2⟩

/-- The two tables' access facts, out of the kept tables' over the map (the field's, their last conjunct). -/
theorem keptAccWM_mem {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {S B : BitVec 64} {k : KeptW}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) : TblAcc k.mem :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end ConLecheX86.F2.Compose.Bridge.KeptTblB
