import ConLecheX86.Prove.F1.Rn.Table
import ConLecheX86.Prove.F1.PgJson
import ConLecheX86.Prove.F1.IdMaps
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.PgView ConLecheX86.Prove.F1.PgLine ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.Rn

/-! ## The renumbered line -/

/-- The payload with every number that is looked up replaced. -/
def renPl (m : RenMap) : LinePayload → LinePayload
  | .name r => .name (nameIds m.names.word r)
  | .level r => .level (levelIds m.names.word m.levels.word r)
  | .expr r => .expr (exprIds m.names.word m.levels.word m.exprs.word r)
  | .decl d => .decl (declIds m.names.word m.exprs.word d)
  | .header => .header
  | .absent => .absent

/-- The renumbering of the kind that an index key binds. -/
def kindOf (m : RenMap) : IdxKey → IdRen
  | .in => m.names
  | .il => m.levels
  | .ie => m.exprs

/-- The index key with the next dense number of its kind. -/
def renIdx (m : RenMap) : Option (IdxKey × Nat) → Option (IdxKey × Nat)
  | none => none
  | some (k, _) => some (k, (kindOf m k).next)

/-- The line's own number is free. -/
def FreeIdx (m : RenMap) : Option (IdxKey × Nat) → Prop
  | none => True
  | some (k, i) => (kindOf m k).free i = true

/-- The renumbering after the line. -/
def after (m : RenMap) : Option (IdxKey × Nat) → RenMap
  | none => m
  | some (.in, i) => { m with names := m.names.bind i }
  | some (.il, i) => { m with levels := m.levels.bind i }
  | some (.ie, i) => { m with exprs := m.exprs.bind i }

theorem plCode_renPl (m : RenMap) (pl : LinePayload) : plCode (renPl m pl) = plCode pl := by
  cases pl with
  | name r => cases r <;> rfl
  | level r => cases r <;> rfl
  | expr r => cases r <;> rfl
  | decl d => cases d <;> rfl
  | header => rfl
  | absent => rfl

theorem idxCode_renIdx (m : RenMap) (idx : Option (IdxKey × Nat)) : idxCode (renIdx m idx) = idxCode idx := by
  rcases idx with _ | ⟨_ | _ | _, i⟩ <;> rfl

theorem renLine_recOf {m : RenMap} {pl : LinePayload} {idx : Option (IdxKey × Nat)} (hne : plCode pl ≠ 0)
    (hc : idxCode idx = clsOf (plCode pl)) (hf : FreeIdx m idx) :
    renLine m (recOf pl idx) = some (recOf (renPl m pl) (renIdx m idx), after m idx) := by
  rcases idx with _ | ⟨_ | _ | _, i⟩
  · cases pl with
    | name r => cases r <;> cases hc
    | level r => cases r <;> cases hc
    | expr r => cases r <;> cases hc
    | decl d => rfl
    | header => rfl
    | absent => exact absurd rfl hne
  · cases pl with
    | name r => show renLine m (.name i r) = _; unfold renLine; dsimp only; rw [ite_eq_left (show m.names.free i = true from hf)]; rfl
    | level r => cases r <;> cases hc
    | expr r => cases r <;> cases hc
    | decl d => cases d <;> cases hc
    | header => cases hc
    | absent => exact absurd rfl hne
  · cases pl with
    | name r => cases r <;> cases hc
    | level r => show renLine m (.level i r) = _; unfold renLine; dsimp only; rw [ite_eq_left (show m.levels.free i = true from hf)]; rfl
    | expr r => cases r <;> cases hc
    | decl d => cases d <;> cases hc
    | header => cases hc
    | absent => exact absurd rfl hne
  · cases pl with
    | name r => cases r <;> cases hc
    | level r => cases r <;> cases hc
    | expr r => show renLine m (.expr i r) = _; unfold renLine; dsimp only; rw [ite_eq_left (show m.exprs.free i = true from hf)]; rfl
    | decl d => cases d <;> cases hc
    | header => cases hc
    | absent => exact absurd rfl hne

/-! ## The record in memory -/

/-- **LREC and the reader's buffers `wi` stand for the payload `pl` with the index key `idx`**, strings in the line
`L` at `base` or in the string buffer. -/
structure RecAt (base : BitVec 64) (L : List (BitVec 8)) (wi : LImg) (pl : LinePayload)
    (idx : Option (IdxKey × Nat)) : Prop where
  words : PlAt base L wi wi.lr pl
  word1 : idx.isSome → wn wi.lr 1 = idxVal idx
  code : idxCode idx = clsOf (plCode pl)
  ne : plCode pl ≠ 0
  len : wi.lr.length = 12
  ok : wi.c.OK

/-- The image with other words in LREC and in the three buffers: every address, top and capacity is the same. -/
def rewords (wi : LImg) (lr LW IW RW : List (BitVec 64)) : LImg :=
  { wi with lr := lr, c := { wi.c with LA := { wi.c.LA with W := LW }, IA := { wi.c.IA with W := IW },
                                       RA := { wi.c.RA with W := RW } } }

/-- **`rn_line` and `rn_ind` change words only**: the lengths of LREC and of the three buffers stay. -/
structure Reworded (wi wi' : LImg) : Prop where
  eq : wi' = rewords wi wi'.lr wi'.c.LA.W wi'.c.IA.W wi'.c.RA.W
  lr : wi'.lr.length = wi.lr.length
  LA : wi'.c.LA.W.length = wi.c.LA.W.length
  IA : wi'.c.IA.W.length = wi.c.IA.W.length
  RA : wi'.c.RA.W.length = wi.c.RA.W.length

theorem Reworded.refl (wi : LImg) : Reworded wi wi := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## The tables of the three kinds -/

/-- The words of the three tables. -/
structure TabImg where
  names : List (BitVec 32)
  levels : List (BitVec 32)
  exprs : List (BitVec 32)

/-- The three tables' memory. -/
def TabCells (S : BitVec 64) (T : TabImg) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 1) T.names ∗
    ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 2) T.levels ∗
    ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 3) T.exprs

/-- **The tables stand for the renumbering.** -/
structure TabsOK (m : RenMap) (T : TabImg) : Prop where
  names : TabOK m.names T.names
  levels : TabOK m.levels T.levels
  exprs : TabOK m.exprs T.exprs

/-- The counters of the id maps are the next dense numbers. -/
structure CountsAt (m : RenMap) (ids : IdImg) : Prop where
  names : ids.nn = m.names.next
  levels : ids.nl = m.levels.next
  exprs : ids.ne = m.exprs.next

variable [XHost]

/-- The three tables may be read and written. -/
def TabAcc (S : BitVec 64) : Prop :=
  WrOK (tabAt S 1) (4 * tabLen) ∧ WrOK (tabAt S 2) (4 * tabLen) ∧ WrOK (tabAt S 3) (4 * tabLen)

/-! ## The contracts -/

/-- The ghost values of a call of `rn_line` or `rn_ind`. -/
structure RnArgs where
  base : BitVec 64
  L : List (BitVec 8)
  wi : LImg
  pl : LinePayload
  idx : Option (IdxKey × Nat)
  m : RenMap
  T : TabImg
  ids : IdImg

/-- LREC's words and the words of the three buffers. -/
def RecCells (S : BitVec 64) (wi : LImg) : SepProp :=
  ((S + 1280#64) ↦₆₄* wi.lr) ∗ (wi.c.LA.b ↦₆₄* wi.c.LA.W) ∗ (wi.c.IA.b ↦₆₄* wi.c.IA.W) ∗ (wi.c.RA.b ↦₆₄* wi.c.RA.W)

/-- They may be read and written. -/
def RecAcc (S : BitVec 64) (wi : LImg) : Prop :=
  WrOK S 4096 ∧ WrOK wi.c.LA.b (8 * wi.c.LA.W.length) ∧ WrOK wi.c.IA.b (8 * wi.c.IA.W.length) ∧
    WrOK wi.c.RA.b (8 * wi.c.RA.W.length)

def lineC : Contract RnArgs where
  pre x t := RecCells t.regs.r14.toBitVec x.wi ∗ IdCells t.regs.r14.toBitVec x.ids ∗ TabCells t.regs.r14.toBitVec x.T
  args x t := t.regs.rdi.toBitVec = t.regs.r14.toBitVec + 1280#64 ∧ RecAt x.base x.L x.wi x.pl x.idx ∧
    plCode x.pl ≠ 23 ∧ TabsOK x.m x.T ∧ CountsAt x.m x.ids
  post x t _ := ∃∗ wi' : LImg, ∃∗ T' : TabImg,
    ⌜RecAt x.base x.L wi' (renPl x.m x.pl) (renIdx x.m x.idx) ∧ FreeIdx x.m x.idx ∧ TabsOK (after x.m x.idx) T' ∧
      Reworded x.wi wi'⌝ ∗
      (RecCells t.regs.r14.toBitVec wi' ∗ IdCells t.regs.r14.toBitVec x.ids ∗ TabCells t.regs.r14.toBitVec T')
  ends _ t a s := GiveUpAt t a s
  acc x t := RecAcc t.regs.r14.toBitVec x.wi ∧ TabAcc t.regs.r14.toBitVec

def indC : Contract RnArgs where
  pre x t := RecCells t.regs.r14.toBitVec x.wi ∗ TabCells t.regs.r14.toBitVec x.T
  args x t := t.regs.rdi.toBitVec = t.regs.r14.toBitVec + 1280#64 ∧ RecAt x.base x.L x.wi x.pl x.idx ∧
    plCode x.pl = 22 ∧ TabsOK x.m x.T
  post x t _ := ∃∗ wi' : LImg,
    ⌜RecAt x.base x.L wi' (renPl x.m x.pl) x.idx ∧ Reworded x.wi wi'⌝ ∗
      (RecCells t.regs.r14.toBitVec wi' ∗ TabCells t.regs.r14.toBitVec x.T)
  ends _ _ _ _ := False
  acc x t := RecAcc t.regs.r14.toBitVec x.wi ∧ TabAcc t.regs.r14.toBitVec

end ConLecheX86.Prove.F1.Rn
