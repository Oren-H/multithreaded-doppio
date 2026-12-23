import ConLecheX86.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.M4a.NamesLink
import ConLecheX86.Prove.F9.PinView
import ConLecheX86.Prove.Nat.NatNode
import ConLecheX86.M1.Layout
import ConLecheX86.Prove.View.LitBasisDef
import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.Prove.Kept.LocRelSteps
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Model.Layout
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Hand.Kept.ImView

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Kept

namespace ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.Prove.View
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.View

variable [XHost]

/-! ## The store's other tables -/

abbrev wT : Tables2 := storeT2

/-- What a knot call keeps of `wT`'s image: the two tables' place and size (so their access facts carry over):
the bvar table's base, T_GEN's base and log size. -/
def wTGeom (a b : StoreTImg) : Prop := b.bv.base = a.bv.base ∧ b.gen.base = a.gen.base ∧ b.gen.lg = a.gen.lg

/-! ## The environment (as `KView.withEnv`) -/

abbrev wEnv : Type := ConLecheX86.Prove.Env.EnvImg
def wEnvCells (S _B : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) : SepProp := ConLecheX86.Prove.Env.EnvCells S e
def wEnvOK (fe : EnvV) (st : Store) (img : StoreImg2) (e : ConLecheX86.Prove.Env.EnvImg) : Prop :=
  ConLecheX86.F2.Prove.F7.EnvOKW fe st img e
def wEnvAcc (_S _B : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) : Prop := ConLecheX86.Prove.Env.EnvAcc e

/-! ## The H area -/

/-! ## The kept tables -/

/-- **The image of the kept tables** besides the arena's cache words. -/
structure KeptW where
  /-- T3-T5: the X-map and its records -/
  x : XImg
  /-- T7: the PAIR -/
  p : PairImg
  /-- T10: the rule bodies, direct-mapped -/
  rule : DImg
  /-- T12: the level equivalences, direct-mapped -/
  leqv : DImg
  /-- T14: the walk memo area's base `[S + S_WALK_BASE]`, its generation `S_WALK_GEN` (u32), its words -/
  wb : BitVec 64
  gen : BitVec 32
  walk : List (BitVec 64)
  /-- `S_LIT_RES` (`S + 704`): the literal-resolution word, bit 0 `natRes`, bit 1 `strRes` -/
  lr : BitVec 64
  irTop : BitVec 64
  irK : BitVec 64
  irOne : BitVec 32
  ilTop : BitVec 64
  ilK : BitVec 64
  /-- the limb space's words: the big-Nat operations write them, of any value, with the length kept -/
  lsp : List (BitVec 64)
  /-- `S_BOOL_TRUE` (`S + 728`), `S_BOOL_FALSE` (`S + 736`): the handles of `const Bool.true []` / `const Bool.false []`
  (`bi_init` writes them; `KeptMore.bools`) -/
  bt : BitVec 64
  bf : BitVec 64
  l : LImg
  /-- LBV, the loose-bvar memo: its base word `[S + S_LBV_BASE]` (`S + 1488`) and its
  words, two per slot -/
  lbvB : BitVec 64
  lbv : List (BitVec 64)
  /-- T1M, T2M: the plain infer / whnfCore memos of the 12-byte nodes, forgetting side tables -/
  t1m : SideImg
  t2m : SideImg
  irK48 : BitVec 64
  /-- the kept memo table (T13; `MemoTable.TblImg`): its state words and its words -/
  mem : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg

/-- The last atom of the kept tables' cells: `S_IR_K48` and all the kept memo table's cells (`tblAll`: the memo
code's cells and the zero side's mask word of its area). -/
def irTailW (S : BitVec 64) (k : KeptW) : SepProp :=
  ((S + 3840#64) ↦₆₄ k.irK48) ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblAll S k.mem

abbrev KeptW.lbvI (k : KeptW) : ConLecheX86.Prove.F5.Read.LbvImg := ⟨k.lbvB, k.lbv⟩

omit [XHost] in
/-- **Store growth keeps LBV's soundness** (`KeptOKW.lbvOK` in `kept_step`): every slot it constrains names a node,
so `looseBVarInS_ext` applies at the well-formed source store. -/
theorem lbvOK_ext {li : ConLecheX86.Prove.F5.Read.LbvImg} {st st' : Store} (h : li.OK st) (hwf : st.WF2)
    (hx : st.Ext st') : li.OK st' := by
  intro i hi e c w a hc hw hs
  obtain ⟨hn, ha, hl⟩ := h i hi e c w a hc hw hs
  refine ⟨?_, ha, ?_⟩
  · obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hn
    rw [hx.nodes e ent he]
    rfl
  · rw [ConLecheX86.Model.looseBVarInS_ext hwf.toWF hx w e c hn]
    exact hl

def limbW (S : BitVec 64) : BitVec 64 := S + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_LIMB

def keptCellsW (S _B : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.F2.Prove.View.limbW S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ irTailW S k

/-- The kept tables' cells other than the walk's three: the frame of a walk contract. It follows `keptCellsW` at every step of the view, so a bridge that names it builds across the steps. -/
abbrev keptRestW (S : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.F2.Prove.View.limbW S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ irTailW S k

/-- The walk's three cells of `keptCellsW`: its base word, its generation and its words. -/
abbrev walkCellsW (S : BitVec 64) (k : KeptW) : SepProp :=
  ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk)

omit [XHost] in
theorem keptCellsW_split (S B : BitVec 64) (k : KeptW) :
    keptCellsW S B k = (keptRestW S k ∗ walkCellsW S k) := by
  have h : ∀ a b l c d e w1 w2 w3 i1 i2 i3 i4 i5 i6 i7 i8 : SepProp,
      (a ∗ b ∗ l ∗ c ∗ d ∗ e ∗ w1 ∗ w2 ∗ w3 ∗ i1 ∗ i2 ∗ i3 ∗ i4 ∗ i5 ∗ i6 ∗ i7 ∗ i8) =
      ((a ∗ b ∗ l ∗ c ∗ d ∗ e ∗ i1 ∗ i2 ∗ i3 ∗ i4 ∗ i5 ∗ i6 ∗ i7 ∗ i8) ∗ (w1 ∗ w2 ∗ w3)) := by
    intro a b l c d e w1 w2 w3 i1 i2 i3 i4 i5 i6 i7 i8
    simp only [sepConj_assoc]
    rw [← sepConj_assoc w2 w3 (i1 ∗ i2 ∗ i3 ∗ i4 ∗ i5 ∗ i6 ∗ i7 ∗ i8),
      ← sepConj_assoc w1 (w2 ∗ w3) (i1 ∗ i2 ∗ i3 ∗ i4 ∗ i5 ∗ i6 ∗ i7 ∗ i8),
      sepConj_comm (w1 ∗ w2 ∗ w3) (i1 ∗ i2 ∗ i3 ∗ i4 ∗ i5 ∗ i6 ∗ i7 ∗ i8)]
    simp only [sepConj_assoc]
  unfold keptCellsW
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The kept tables' cells other than the literal word `S_LIT_RES` (`LitCell`): the frame of a bridge that reads
only that word. It follows `keptCellsW` at every step of the view. -/
abbrev keptLitRestW (S : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.F2.Prove.View.limbW S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ irTailW S k

omit [XHost] in
theorem keptCellsW_splitLit (S B : BitVec 64) (k : KeptW) :
    keptCellsW S B k = (LitCell S k.lr ∗ keptLitRestW S k) := by
  unfold keptCellsW
  rw [sepConj_left_comm (LGCells S k.l), sepConj_left_comm (PairCells S k.p), sepConj_left_comm (XCells S k.x)]

/-- The kept tables' cells other than T12's three state words (`DCells S oLeqvB oLeqvM oLeqvS k.leqv`, the native
level contracts' own `EquivN.TCells`): the frame of a level call. It follows
`keptCellsW` at every step of the view. -/
abbrev keptNoLeqvW (S : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.F2.Prove.View.limbW S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ irTailW S k

omit [XHost] in
theorem keptCellsW_splitLeqv (S B : BitVec 64) (k : KeptW) :
    keptCellsW S B k = (DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗ keptNoLeqvW S k) := by
  have h : ∀ a b l c d e t : SepProp, (a ∗ b ∗ l ∗ c ∗ d ∗ e ∗ t) = (e ∗ a ∗ b ∗ l ∗ c ∗ d ∗ t) := by
    intro a b l c d e t
    rw [sepConj_left_comm d e t, sepConj_left_comm c e, sepConj_left_comm l e, sepConj_left_comm b e,
      sepConj_left_comm a e]
  unfold keptCellsW
  exact h _ _ _ _ _ _ _

/-- The kept tables' cells other than LBV's (`Read.LbvImg.cells`): the frame of a call of the loose-bvar memo
(`lbvReadC`). It follows `keptCellsW` at every step of the view. -/
abbrev keptNoLbvW (S : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.F2.Prove.View.limbW S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ irTailW S k

omit [XHost] in
/-- **LBV's cells split off the kept tables' cells** (first), for `lbvReadC`'s pre. -/
theorem keptCellsW_splitLbv (S B : BitVec 64) (k : KeptW) :
    keptCellsW S B k = (k.lbvI.cells S ∗ keptNoLbvW S k) := by
  have h : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 l m1 m2 : SepProp,
      (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ a11 ∗ a12 ∗ a13 ∗ a14 ∗ a15 ∗ a16 ∗ l ∗ m1 ∗ m2) =
      (l ∗ a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ a11 ∗ a12 ∗ a13 ∗ a14 ∗ a15 ∗ a16 ∗ m1 ∗ m2) := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 l m1 m2
    ac_rfl
  unfold keptCellsW
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The access facts of the kept tables' areas: each area writable over its words, and the walk memo area
not wrapping. The state
block's words are covered by the store's `StoreAcc`; LBV's base word and table are LBV's own; the kept memo field's are `MemoTable.MemAcc`, last. -/
def keptAccW (S _B : BitVec 64) (k : KeptW) : Prop :=
  WrOK k.x.mbase (8 * k.x.slots.length) ∧ WrOK k.x.rbase (8 * k.x.recs.length) ∧
    WrOK k.p.base (8 * k.p.ws.length) ∧ WrOK k.rule.base (8 * k.rule.ws.length) ∧
    WrOK k.leqv.base (8 * k.leqv.ws.length) ∧ WrOK k.wb (8 * k.walk.length) ∧
    k.wb.toNat + 8 * k.walk.length ≤ 2 ^ 64 ∧
    WrOK (ConLecheX86.F2.Prove.View.limbW S) ConLecheX86.F2.Model.Layout.C_LIMB ∧ S.toNat + ConLecheX86.F2.Model.Layout.W_END ≤ 2 ^ 64 ∧
    WrOK k.l.base (8 * k.l.ws.length) ∧ k.lbvI.acc S ∧ SideAcc k.t1m ∧ SideAcc k.t2m ∧ ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc S k.mem

/-- What a knot call keeps of the kept tables' image: every area's place and size (LBV: its base; its size is
`KeptOKW.lbvLen`; the kept memo field: its place, `MemoTable.MemSame`, last). -/
def keptGeomW (a b : KeptW) : Prop :=
  b.x.mbase = a.x.mbase ∧ b.x.slots.length = a.x.slots.length ∧ b.x.rbase = a.x.rbase ∧
    b.x.recs.length = a.x.recs.length ∧ b.p.base = a.p.base ∧ b.p.ws.length = a.p.ws.length ∧
    b.rule.base = a.rule.base ∧ b.rule.ws.length = a.rule.ws.length ∧
    b.leqv.base = a.leqv.base ∧ b.leqv.ws.length = a.leqv.ws.length ∧
    b.wb = a.wb ∧ b.walk.length = a.walk.length ∧ b.l.base = a.l.base ∧ b.l.ws.length = a.l.ws.length ∧
    b.lbvB = a.lbvB ∧ b.t1m.base = a.t1m.base ∧ b.t1m.lg = a.t1m.lg ∧ b.t2m.base = a.t2m.base ∧ b.t2m.lg = a.t2m.lg ∧
    ConLecheX86.F2.Prove.Kept.MemoTable.MemSame a.mem b.mem

/-- LBV's access facts out of the kept tables' (`lbvReadC`'s `acc`). -/
theorem keptAccW_lbv {S B : BitVec 64} {k : KeptW} (h : keptAccW S B k) : k.lbvI.acc S :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- The state block's fit out of the kept tables' access facts (named, so that a reader does not count conjuncts). -/
theorem keptAccW_sfit {S B : BitVec 64} {k : KeptW} (h : keptAccW S B k) :
    S.toNat + ConLecheX86.F2.Model.Layout.W_END ≤ 2 ^ 64 :=
  h.2.2.2.2.2.2.2.2.1

/-- T15's area may be written, out of the kept tables' access facts. -/
theorem keptAccW_l {S B : BitVec 64} {k : KeptW} (h : keptAccW S B k) : WrOK k.l.base (8 * k.l.ws.length) :=
  h.2.2.2.2.2.2.2.2.2.1

/-- LBV's access facts read only its base, which `keptGeomW` keeps. -/
theorem lbvAcc_of_base {S : BitVec 64} {a b : KeptW} (he : b.lbvB = a.lbvB) (h : a.lbvI.acc S) : b.lbvI.acc S := by
  show ConLecheX86.Prove.F5.Read.LbvImg.acc ⟨b.lbvB, b.lbv⟩ S
  rw [he]
  exact h

/-- The kept tables' access facts do not see LBV's words (only its base). -/
theorem keptAccW_setLbv {S B : BitVec 64} {k : KeptW} (ws : List (BitVec 64)) (h : keptAccW S B k) :
    keptAccW S B { k with lbv := ws } := h

omit [XHost] in
/-- A write of LBV's words keeps the kept tables' geometry. -/
theorem keptGeomW_setLbv (k : KeptW) (ws : List (BitVec 64)) : keptGeomW k { k with lbv := ws } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩

/-! ### EQUAL STATE of the tables not in `KRel` -/

structure T89Rel (s : RState) (us : List (BitVec 32)) : Prop where
  ty : ∀ h, ConLecheX86.Prove.View.IsConstN s.store h → s.constTy.get? h = dec32 (us.getD (h + 6) 0#32).toNat
  val : ∀ h, ConLecheX86.Prove.View.IsConstN s.store h → s.constVal.get? h = dec32 (us.getD (h + 7) 0#32).toNat
  tydom : ∀ h, (s.constTy.get? h).isSome → ConLecheX86.Prove.View.IsConstN s.store h
  valdom : ∀ h, (s.constVal.get? h).isSome → ConLecheX86.Prove.View.IsConstN s.store h

structure T11Rel (s : RState) (us : List (BitVec 32)) : Prop where
  simp : ∀ h, ConLecheX86.Prove.View.IsLevelN s.store h → s.lsimp.get? h = dec32 (us.getD (h + 4) 0#32).toNat
  dom : ∀ h, (s.lsimp.get? h).isSome → ConLecheX86.Prove.View.IsLevelN s.store h
  lnz : ∀ h, s.lnz.get? h = none

/-- **THE GEOMETRY OF THE SEVEN AREAS THE ZERO SIDE WALKS**. The flush's zero step asks these of each
area before it writes a word of it, and nothing else in the kept view said them: a base that is 8-aligned, so
that a qword store is in range; a lower bound on `lg`, so that the area has at least the slots the text's
unrolled head writes; the X-records' limit even, so that the records' two-word entries divide it; and, for
RULET and LEQV, that the area does not wrap (`PairOK.wrap`, `LOK.wrap` and `KeptMore.wfit` already say it for
the PAIR, T15 and the walk memo).

The lower bounds are the ones the text's own prologue establishes (`entry_layout.s`): XMAP `lg ≥ 3`, PAIR
`lg ≥ 1`, RULET and LEQV `lg ≥ 2`, T15 `lg ≥ 1`. They are LOWER bounds only; the upper ones stay where they
are (`XOK`, `PairOK.lg_le`, `LOK.lg_le`). -/
structure KeptGeomOK (x : XImg) (p : PairImg) (rule leqv : DImg) (l : LImg) (lbvB wb : BitVec 64) (m1 m2 : SideImg) :
    Prop where
  /-- the eight bases are 8-aligned: XMAP, the X-records, the PAIR, RULET, LEQV, T15, LBV, the walk memo -/
  align_xm : x.mbase.toNat % 8 = 0
  align_xr : x.rbase.toNat % 8 = 0
  align_pair : p.base.toNat % 8 = 0
  align_rule : rule.base.toNat % 8 = 0
  align_leqv : leqv.base.toNat % 8 = 0
  align_loc : l.base.toNat % 8 = 0
  align_lbv : lbvB.toNat % 8 = 0
  align_walk : wb.toNat % 8 = 0
  /-- the slot counts the zero side's unrolled head needs -/
  lg_xm : 3 ≤ x.lg
  lg_pair : 1 ≤ p.lg
  lg_rule : 2 ≤ rule.lg
  lg_leqv : 2 ≤ leqv.lg
  lg_loc : 1 ≤ l.lg
  /-- the X-records' limit counts two-word entries -/
  rlim_even : ∃ m : Nat, x.rlim = 2 * m
  /-- RULET and LEQV do not wrap (the other five areas say it elsewhere) -/
  wrap_rule : rule.base.toNat + 8 * rule.ws.length < 2 ^ 64
  wrap_leqv : leqv.base.toNat + 8 * leqv.ws.length < 2 ^ 64
  /-- T1M and T2M: 8-aligned bases and at least 8 slots, so that the zero
  side's 64-byte rounds (`cap_zero_words`) end at the exact size (`SideOK` gives only `1 ≤ lg`) -/
  align_t1m : m1.base.toNat % 8 = 0
  align_t2m : m2.base.toNat % 8 = 0
  lg_t1m : 3 ≤ m1.lg
  lg_t2m : 3 ≤ m2.lg

namespace KeptGeomOK

open_if_ns ConLecheX86.Prove.View.KeptGeomOK
omit [XHost] in
/-- **The geometry only reads a base, a `lg`, a word count and the X-records' limit**, so a step that keeps
those four of each area keeps it, whatever it writes into the words. Every put of a side table, of the PAIR or
of T15 is of that kind. -/
theorem of_parts {x x' : XImg} {p p' : PairImg} {rule rule' leqv leqv' : DImg} {l l' : LImg}
    {lbvB lbvB' wb wb' : BitVec 64} {m1 m1' m2 m2' : SideImg}
    (h : KeptGeomOK x p rule leqv l lbvB wb m1 m2)
    (hx : x'.mbase = x.mbase ∧ x'.rbase = x.rbase ∧ x'.lg = x.lg ∧ x'.rlim = x.rlim)
    (hp : p'.base = p.base ∧ p'.lg = p.lg)
    (hr : rule'.base = rule.base ∧ rule'.lg = rule.lg ∧ rule'.ws.length = rule.ws.length)
    (hq : leqv'.base = leqv.base ∧ leqv'.lg = leqv.lg ∧ leqv'.ws.length = leqv.ws.length)
    (hl : l'.base = l.base ∧ l'.lg = l.lg) (hlbv : lbvB' = lbvB) (hwb : wb' = wb)
    (hm1 : m1'.base = m1.base ∧ m1'.lg = m1.lg) (hm2 : m2'.base = m2.base ∧ m2'.lg = m2.lg) :
    KeptGeomOK x' p' rule' leqv' l' lbvB' wb' m1' m2' where
  align_xm := by rw [hx.1]; exact h.align_xm
  align_xr := by rw [hx.2.1]; exact h.align_xr
  align_pair := by rw [hp.1]; exact h.align_pair
  align_rule := by rw [hr.1]; exact h.align_rule
  align_leqv := by rw [hq.1]; exact h.align_leqv
  align_loc := by rw [hl.1]; exact h.align_loc
  align_lbv := by rw [hlbv]; exact h.align_lbv
  align_walk := by rw [hwb]; exact h.align_walk
  lg_xm := by rw [hx.2.2.1]; exact h.lg_xm
  lg_pair := by rw [hp.2]; exact h.lg_pair
  lg_rule := by rw [hr.2.1]; exact h.lg_rule
  lg_leqv := by rw [hq.2.1]; exact h.lg_leqv
  lg_loc := by rw [hl.2]; exact h.lg_loc
  rlim_even := by rw [hx.2.2.2]; exact h.rlim_even
  wrap_rule := by rw [hr.1, hr.2.2]; exact h.wrap_rule
  wrap_leqv := by rw [hq.1, hq.2.2]; exact h.wrap_leqv
  align_t1m := by rw [hm1.1]; exact h.align_t1m
  align_t2m := by rw [hm2.1]; exact h.align_t2m
  lg_t1m := by rw [hm1.2]; exact h.lg_t1m
  lg_t2m := by rw [hm2.2]; exact h.lg_t2m

omit [XHost] in
/-- Every put of a side table keeps the three fields the geometry reads of it (`DImg.put` writes two words
and changes nothing else), so a side put is `of_side` with this on either side. -/
theorem dput (t : DImg) (i : Nat) (a b : BitVec 64) :
    (t.put i a b).base = t.base ∧ (t.put i a b).lg = t.lg ∧ (t.put i a b).ws.length = t.ws.length :=
  ⟨rfl, rfl, by simp [DImg.put]⟩

omit [XHost] in
/-- The same with the two side tables replaced and the other five areas as they were (the shape of a side put
and of `keptOKW_of_lstep`). -/
theorem of_side {x : XImg} {p : PairImg} {rule rule' leqv leqv' : DImg} {l : LImg} {lbvB wb : BitVec 64}
    {m1 m2 : SideImg} (h : KeptGeomOK x p rule leqv l lbvB wb m1 m2)
    (hr : rule'.base = rule.base ∧ rule'.lg = rule.lg ∧ rule'.ws.length = rule.ws.length)
    (hq : leqv'.base = leqv.base ∧ leqv'.lg = leqv.lg ∧ leqv'.ws.length = leqv.ws.length) :
    KeptGeomOK x p rule' leqv' l lbvB wb m1 m2 :=
  of_parts h ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ hr hq ⟨rfl, rfl⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

end KeptGeomOK

/-- **EQUAL STATE of the kept tables**: every table of `σ` besides the store, at the arena's words `img.ws` and
the kept image `k`; the dropped T13 memo empty; the walk memos' stamps at most
the generation. A structure with named fields, so that a clause added later breaks no proof. -/
structure KeptOKW (L2 : Lim2) (fe : EnvV) (img : StoreImg2) (k : KeptW) (σ : RState) : Prop where
  krel : KRel L2 σ img.us k.t1m k.t2m k.x k.p
  t89 : T89Rel σ img.us
  t11 : T11Rel σ img.us
  side : ConLecheX86.Prove.View.SideRel σ k.rule k.leqv
  leqvVals : ConLecheX86.Prove.View.LeqvVals k.leqv
  inst : ∀ key, σ.inst.get? key = none
  walkLen : k.walk.length = Walk.aWords
  stamps : Walk.StampsLe k.gen k.walk
  /-- T15: the model's `loc` and `lgen` are the decoded image, with `LOK` -/
  lrel : LocRel σ k.l
  lbound : k.l.gen + fe.ovl.length ≤ LM_GEN_LIMIT + C_OVL
  lbvLen : k.lbv.length = ConLecheX86.Prove.F5.Read.lbvWords
  lbvFit : k.lbvB.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64
  lbvOK : k.lbvI.OK σ.store
  geom : KeptGeomOK k.x k.p k.rule k.leqv k.l k.lbvB k.wb k.t1m k.t2m

/-- **The kept part's other invariants** (beside the tables' EQUAL STATE `KeptOKW`; a structure of its own, so
that the steps of one table, which build `KeptOKW`, need no line for them). `lit` (step 2c) holds the meaning of
the word `S_LIT_RES`: its two bits are the literal basis over the well-known names AND the store's literal flags. -/
structure KeptMore (fe : EnvV) (k : KeptW) (σ : RState) : Prop where
  live : ∀ (e : Bool) (sl : Slot) (key v : Handle), ((σ.memos e).get sl).get? key = some v →
    ConLecheX86.Prove.F7.LiveE σ.store v
  wfit : k.wb.toNat + 8 * Walk.aWords ≤ 2 ^ 64
  lsBack : ∀ u v, σ.lsimp.get? u = some v → ∃ lu,
    σ.store.decodeL u = some lu ∧ σ.store.decodeL v = some (Level.simplify lu)
  /-- the answers of T8 / T9 are live expression nodes -/
  liveT89 : ∀ h v, (σ.constTy.get? h = some v ∨ σ.constVal.get? h = some v) → ConLecheX86.Prove.F7.LiveE σ.store v
  /-- the answers of T10 are live expression nodes (iota instantiates the rule body; M3k `KOK.ruleBody`) -/
  liveRB : ∀ key v, σ.ruleBody.get? key = some v → ConLecheX86.Prove.F7.LiveE σ.store v
  /-- the numeral bound is con-leche's default; no step changes it -/
  maxNat : σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault
  /-- the limb space keeps its size (`S + 720 = C_LIMB >> 3`; the natives ask `|lsp| < 2 ^ 53`) -/
  limbLen : k.lsp.length = ConLecheX86.F2.Model.Layout.C_LIMB / 8
  /-- `S_BOOL_TRUE` / `S_BOOL_FALSE` hold the handles of `const Bool.true []` / `const Bool.false []` over the
  well-known name handles. Stated by the nodes, so that `Store.Ext` keeps it; the
  natives' `BoolsOK` (intern hits) at a well-formed store is `LimbView.boolsOK_of_keptMore`. -/
  bools : ∃ nil : Handle, σ.store.node? nil = some (.ls []) ∧
    σ.store.node? k.bt.toNat = some (.e (.const (fe.wk.get .boolTrueName) nil)) ∧
    σ.store.node? k.bf.toNat = some (.e (.const (fe.wk.get .boolFalseName) nil))
  /-- the word `S_LIT_RES` (`LitCell S k.lr`): bit 0 is set iff the three `Nat` names are found in the table, bit 1
  iff all ten literal names are (`LitBasisWk`, the readers' `LitBasis` over `fe.wk`), and its two bits are the
  store's `natRes` / `strRes` (`LitResOK`). A `StoreStep` keeps both (it keeps `decl` and the two flags); an
  install rewrites the word and the flags together (`LitInstall`). -/
  lit : LitBasisWk σ.store fe k.lr ∧ LitResOK σ.store k.lr
  res : RBase σ.store fe
  /-- the low byte of the word `S_LIT_RES` is below 8: its bits 3..7 are clear (`lit` reads bits 0, 1 and 2 only, and
  `LitView` reads the low byte: `litView_of_litResOK`). Only the install writes the word. -/
  lrHi : k.lr.toNat % 2 ^ 8 < 8
  /-- T15's phase memo holds live values: a T15 hit in `probeU`
  returns a live expression node, as `live` gives for the memos (which read `σ.memos` only). -/
  llive : ConLecheX86.Prove.Kept.LocLive σ
  mem : ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK fe σ k.mem

omit [XHost] in
/-- `KeptMore` sees the environment view only through its table (`lit`) and its well-known handles (`bools`,
`lit`); an overlay change keeps both. -/
theorem KeptMore.of_view {fe fe' : EnvV} {k : KeptW} {σ : RState} (hb : fe'.base = fe.base) (hw : fe'.wk = fe.wk)
    (h : KeptMore fe k σ) : KeptMore fe' k σ :=
  { h with
    bools := by rw [hw]; exact h.bools
    lit := by
      refine ⟨?_, h.lit.2⟩
      have hl := h.lit.1
      unfold LitBasisWk foundBaseWk at hl ⊢
      rw [hb, hw]
      exact hl
    res := RBase.of_view hb hw h.res
    mem := ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK.view hb h.mem }

omit [XHost] in
/-- The word `S_LIT_RES` in the two forms in use: M1-side `LitResOK` (`fld`, the environment's installs and the
makers) and `kr_fresh`'s bits (`getLsbD`, the form of step 2's `KeptMore.lit`). -/
theorem litResOK_iff (st : Store) (lr : BitVec 64) :
    LitResOK st lr ↔ (lr.getLsbD 0 = st.natRes ∧ (lr.getLsbD 1, lr.getLsbD 2) = st.strRes) := by
  have hb : ∀ (i : Nat) (b : Bool), (ConLecheX86.Prove.Store.fld lr i 1 = 1 ↔ b = true) ↔ lr.getLsbD i = b := by
    intro i b
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    unfold ConLecheX86.Prove.Store.fld
    cases b <;> simp
  unfold LitResOK
  rw [hb 0, hb 1, hb 2, Prod.ext_iff]

/-- The kept part of the knot's view (`KView.keptOK`): the tables' EQUAL STATE and the other invariants. -/
abbrev keptOKW (L2 : Lim2) (fe : EnvV) (img : StoreImg2) (k : KeptW) (σ : RState) : Prop :=
  KeptOKW L2 fe img k σ ∧ KeptMore fe k σ

omit [XHost] in
/-- LBV's three facts out of the kept part (`lbvReadC`'s `args`, at the state's store). -/
theorem keptOKW_lbv {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : KeptW} {σ : RState} (h : keptOKW L2 fe img k σ) :
    k.lbv.length = ConLecheX86.Prove.F5.Read.lbvWords ∧
      k.lbvB.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64 ∧ k.lbvI.OK σ.store :=
  ⟨h.1.lbvLen, h.1.lbvFit, h.1.lbvOK⟩

omit [XHost] in
/-- **LBV's new words put back** (`lbvReadC`'s post): the kept part holds at the image with LBV's words replaced,
given their length and their soundness at the state's store. -/
theorem keptOKW_setLbv {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : KeptW} {σ : RState} (h : keptOKW L2 fe img k σ)
    (ws : List (BitVec 64)) (hl : ws.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hok : ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨k.lbvB, ws⟩ σ.store) :
    keptOKW L2 fe img { k with lbv := ws } σ :=
  ⟨{ h.1 with lbvLen := hl, lbvOK := hok }, { h.2 with }⟩

/-! ## The whole image and its cells -/

/-- **The image of the reduction state** (the data of `KImg` at the whole view). -/
structure WholeImg where
  img : StoreImg2
  tv : StoreTImg
  env : ConLecheX86.Prove.Env.EnvImg
  kept : KeptW
  hs : List (BitVec 32)

/-- **Its cells** at `S` (`r14`), `B` (`r15`), in `KCells`'s order: the store, its other tables, the environment,
the H area, the kept tables. -/
def WholeCells (S B : BitVec 64) (x : WholeImg) : SepProp :=
  StoreCells2 B S x.img ∗ wT.cells S x.tv ∗ wEnvCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    keptCellsW S B x.kept

/-- **The image stands for the model state** (EQUAL STATE), in `KRep`'s order. -/
def WholeRep (L2 : Lim2) (fe : EnvV) (x : WholeImg) (σ : RState) : Prop :=
  StoreImgOK2 σ.store x.img ∧ wT.ok σ.store x.img x.tv ∧ wEnvOK fe σ.store x.img x.env ∧
    ConLecheX86.Prove.View.hOKW fe σ.store x.hs ∧ keptOKW L2 fe x.img x.kept σ

/-- **Its access facts**. -/
def WholeAcc (S B : BitVec 64) (x : WholeImg) : Prop :=
  StoreAcc2 B S x.img ∧ wT.acc S x.tv ∧ wEnvAcc S B x.env ∧ keptAccW S B x.kept

/-! ## The laws, and the knot's view at the whole view -/

structure WholeLaws (L2 : Lim2) : Prop where
  payload : ∀ {st img tv}, wT.ok st img tv → PayloadOK2 st img.us
  env_step : ∀ {fe st st' img img' en}, wEnvOK fe st img en → StoreImgOK2 st img → st.Ext st' →
    ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img' → wEnvOK fe st' img' en
  h_step : ∀ {fe st st' hs}, ConLecheX86.Prove.View.hOKW fe st hs → st.Ext st' → ConLecheX86.Prove.View.hOKW fe st' hs
  kept_step : ∀ {fe img img' k σ st'}, keptOKW L2 fe img k σ → StoreImgOK2 σ.store img → σ.store.Ext st' →
    ConLecheX86.F2.Prove.F7.StoreStep2 σ.store st' img img' → keptOKW L2 fe img' k { σ with store := st' }
  tGeom_acc : ∀ {S a b}, wTGeom a b → wT.acc S a → wT.acc S b
  keptGeom_acc : ∀ {S B a b}, keptGeomW a b → keptAccW S B a → keptAccW S B b

def wholeKView {L2 : Lim2} (L : WholeLaws L2) : F2.Prove.F7.KView where
  T := wT
  tGeom := wTGeom
  Env := wEnv
  envCells := wEnvCells
  envOK := wEnvOK
  envAcc := wEnvAcc
  Kept := KeptW
  keptCells := keptCellsW
  keptOK := keptOKW L2
  keptAcc := keptAccW
  keptGeom := keptGeomW
  hOK := ConLecheX86.Prove.View.hOKW
  payload := L.payload
  env_step := L.env_step
  h_step := L.h_step
  kept_step := L.kept_step
  tGeom_refl := fun _ => ⟨rfl, rfl, rfl⟩
  tGeom_trans := fun h1 h2 => ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
  tGeom_acc := L.tGeom_acc
  keptGeom_refl := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩
  keptGeom_trans := fun h1 h2 =>
    ⟨h2.1.trans h1.1,
      h2.2.1.trans h1.2.1,
      h2.2.2.1.trans h1.2.2.1,
      h2.2.2.2.1.trans h1.2.2.2.1,
      h2.2.2.2.2.1.trans h1.2.2.2.2.1,
      h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  keptGeom_acc := L.keptGeom_acc
  envG := ConLecheX86.Prove.Env.EnvGrow
  envG_refl := ConLecheX86.Prove.Env.EnvGrow.refl
  envG_trans := fun h1 h2 => ConLecheX86.Prove.Env.EnvGrow.trans h1 h2

/-- The whole image as the knot's image. -/
def WholeImg.toK {L2 : Lim2} (L : WholeLaws L2) (x : WholeImg) : F2.Prove.F7.KImg (wholeKView L) :=
  ⟨x.img, x.tv, x.env, x.kept, x.hs⟩

/-- The knot's cells at the whole view ARE the whole cells (by `rfl`). -/
theorem kcells_whole {L2 : Lim2} (L : WholeLaws L2) (S B : BitVec 64) (x : WholeImg) :
    F2.Prove.F7.KCells (wholeKView L) S B (x.toK L) = WholeCells S B x := rfl

/-- The knot's representation at the whole view IS the whole representation (by `rfl`). -/
theorem krep_whole {L2 : Lim2} (L : WholeLaws L2) (fe : EnvV) (x : WholeImg) (σ : RState) :
    F2.Prove.F7.KRep (wholeKView L) fe (x.toK L) σ = WholeRep L2 fe x σ := rfl

end ConLecheX86.F2.Prove.View
