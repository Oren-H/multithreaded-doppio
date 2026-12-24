import ConLecheX86.F2.Models.Head.MaskH
import ConLecheX86.M3k.MaskTrace
import ConLecheX86.Prove.F7.Knot

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head

namespace ConLecheX86.F2.Prove.F7.Mask

/-- The word of an open argument. -/
def holeW (j : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ 63 + j * 2 ^ 48 + 2 ^ (32 + j))

/-- The word of a node under the environment whose top is the word `top`; `o`: an open argument stands in it, or may. -/
def cloW (t top : Nat) (o : Bool) : BitVec 64 := BitVec.ofNat 64 (t + 8 * top * 2 ^ 32 + if o then 2 ^ 63 else 0)

/-- **The word `x` stands for the value `v`**, whose environment is at or below the word `p`; `M` open arguments in the whole walk. -/
inductive VRep (M : Nat) (st : Store) (ws : List (BitVec 64)) : Nat → BitVec 64 → MV → Prop
  | hole {p j : Nat} (hj : j < M) : VRep M st ws p (holeW j) (.hole j)
  /-- a node that needs no environment -/
  | node {p : Nat} {t : Handle} (hl : LiveE st t) (hr : st.lbr t = 0) : VRep M st ws p (cloW t 0 false) (.clo t [] false)
  | clo {p top : Nat} {t : Handle} {V : List MV} {o : Bool} (hl : LiveE st t) (hr : st.lbr t ≤ V.length) (h5 : 5 + V.length ≤ top) (hp : top ≤ p)
      (hV : ∀ (i : Nat) (h : i < V.length), VRep M st ws (top - 1 - i) (ws.getD (top - 1 - i) 0#64) V[i]) : VRep M st ws p (cloW t top o) (.clo t V o)

/-- The environment `V` below the word `top`. -/
def ERep (M : Nat) (st : Store) (ws : List (BitVec 64)) (top : Nat) (V : List MV) : Prop :=
  5 + V.length ≤ top ∧ ∀ (i : Nat) (h : i < V.length), VRep M st ws (top - 1 - i) (ws.getD (top - 1 - i) 0#64) V[i]

variable {M : Nat} {st st' : Store} {ws ws' : List (BitVec 64)}

/-- A higher place. -/
theorem VRep.mono {p q : Nat} {x : BitVec 64} {v : MV} (h : VRep M st ws p x v) (hq : p ≤ q) : VRep M st ws q x v := by
  cases h with
  | hole hj => exact .hole hj
  | node hl hr => exact .node hl hr
  | clo hl hr h5 hp hV => exact .clo hl hr h5 (Nat.le_trans hp hq) hV

/-- What a grown store keeps for a walk: a live node stays live with its stored range. -/
def LKeep (st st' : Store) : Prop := ∀ t, LiveE st t → LiveE st' t ∧ st'.lbr t = st.lbr t

theorem LKeep.refl (st : Store) : LKeep st st := fun _ h => ⟨h, rfl⟩

/-- **A value stays** when the store grows and no word of the environments below its place changes. -/
theorem VRep.keep (hx : LKeep st st') {p : Nat} {x : BitVec 64} {v : MV} (h : VRep M st ws p x v) :
    (∀ i, 5 ≤ i → i < p → ws'.getD i 0#64 = ws.getD i 0#64) → VRep M st' ws' p x v := by
  induction h with
  | hole hj => intro _; exact .hole hj
  | node hl h0 => intro _; exact .node (hx _ hl).1 ((hx _ hl).2.trans h0)
  | @clo p top t V o hl h0 h5 hp hV ih =>
    intro hw
    refine .clo (hx _ hl).1 ((hx _ hl).2 ▸ h0) h5 hp fun i hi => ?_
    rw [hw (top - 1 - i) (by omega) (by omega)]
    exact ih i hi fun k h1 h2 => hw k h1 (by omega)

theorem ERep.keep {top : Nat} {V : List MV} (h : ERep M st ws top V) (hx : LKeep st st')
    (hw : ∀ i, 5 ≤ i → i < top → ws'.getD i 0#64 = ws.getD i 0#64) : ERep M st' ws' top V :=
  ⟨h.1, fun i hi => by
    have h5 := h.1
    rw [hw (top - 1 - i) (by omega) (by omega)]
    exact (h.2 i hi).keep hx fun k h1 h2 => hw k h1 (by omega)⟩

/-- **The environment that a register names**: `a` is the address of the end of the environment, not read when nothing stands in it; `nx` values stand in the area. -/
def EnvR (M : Nat) (st : Store) (ws : List (BitVec 64)) (A a : BitVec 64) (nx : Nat) (V : List MV) : Prop :=
  V = [] ∨ ∃ top, a = A + BitVec.ofNat 64 (8 * top) ∧ top ≤ 5 + nx ∧ ERep M st ws top V

theorem EnvR.keep {A a : BitVec 64} {nx nx' : Nat} {V : List MV} (h : EnvR M st ws A a nx V) (hx : LKeep st st') (hn : nx ≤ nx')
    (hw : ∀ i, 5 ≤ i → i < 5 + nx → ws'.getD i 0#64 = ws.getD i 0#64) : EnvR M st' ws' A a nx' V := by
  rcases h with h | ⟨top, ha, ht, h⟩
  · exact .inl h
  · exact .inr ⟨top, ha, by omega, h.keep hx fun i h1 h2 => hw i h1 (by omega)⟩

/-- The arguments `L` in the frame that begins at the word `b`, the next one last; their environments are at or below the word `p`. -/
def ARep (M : Nat) (st : Store) (ws : List (BitVec 64)) (b p : Nat) (L : List MV) : Prop :=
  L.length ≤ 31 ∧ ∀ (i : Nat) (h : i < L.length), VRep M st ws p (ws.getD (b + (L.length - 1 - i)) 0#64) L[i]

/-- The first word of the frame of a head that has `lv` more below it. -/
def frameAt (lv : Nat) : Nat := 1792 + 32 * lv

/-- The place of con-leche's comparison in word 31 of a frame. -/
def placeR (x : BitVec 64) : MF → Prop
  | .loop => x = 0#64
  | .field => x = 32#64
  | .new => x ≠ 0#64 ∧ x ≠ 32#64

/-- The bits of the arguments that stand in the row. -/
def rowSet (row : List Nat) : Nat := (row.map (2 ^ ·)).sum

/-- The row of a walk before `M` open arguments: no number twice, each below `M`, at most six. -/
def RowOK (M : Nat) (row : List Nat) : Prop := row.Nodup ∧ row.length ≤ maskRow ∧ ∀ j ∈ row, j < M

/-- **The area's words stand for the walk's words `w`** in the frame of level `lv`; `M` open arguments in the whole walk. -/
structure AreaSt (A : BitVec 64) (ws : List (BitVec 64)) (M : Nat) (w : MW) (lv : Nat) : Prop where
  len : ws.length = 2048
  nx : ws.getD 0 0#64 = BitVec.ofNat 64 (40 + 8 * w.nx) ∧ w.nx ≤ maskEnvCap
  row : ws.getD 1 0#64 = BitVec.ofNat 64 (rowW w.row + 2 ^ 32 * rowSet w.row) ∧ RowOK M w.row ∧ M ≤ 16
  steps : ws.getD 2 0#64 = BitVec.ofNat 64 w.steps ∧ w.steps ≤ maskSteps
  wait : ws.getD 3 0#64 = 0#64 ∧ w.wait = false
  frame : ws.getD 4 0#64 = A + BitVec.ofNat 64 (8 * frameAt lv)
  lv : lv ≤ maskLevels

/-- What a walk leaves as it was: this head's frame word, the environments that stood, the frames above. -/
def AKept (ws ws' : List (BitVec 64)) (nx lv : Nat) : Prop :=
  ws'.length = 2048 ∧ ws'.getD 4 0#64 = ws.getD 4 0#64 ∧ (∀ i, 5 ≤ i → i < 5 + nx → ws'.getD i 0#64 = ws.getD i 0#64) ∧
    ∀ i, frameAt (lv + 1) ≤ i → ws'.getD i 0#64 = ws.getD i 0#64

end ConLecheX86.F2.Prove.F7.Mask
