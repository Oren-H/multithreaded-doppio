import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Walk.WkCode
import ConLecheX86.F2.Prove.Walk.WkDeepCode
import ConLecheX86.F2.Prove.Walk.WasCode
import ConLecheX86.F2.Prove.Walk.WkBackCode
import ConLecheX86.F2.Prove.Walk.SpineCode
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Cap16.ZeroSide.Defs
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

/-! ## The walk memo T14 of inst_rev (kind 0) -/

/-- The key's field of a live prefix `k`: `k` itself below `2^16`, and `0` from there on. -/
def kF (k : Nat) : Nat := if k < 2 ^ 16 then k else 0

theorem kF_lt (k : Nat) : kF k < 2 ^ 16 := by
  unfold kF; split <;> lia

theorem kF_of_lt {k : Nat} (h : k < 2 ^ 16) : kF k = k := if_pos h

/-- **The live prefixes of one walk over `n` arguments**: never empty, and below `2^16` or all `n`. So the field `0`
stands for `n` alone. -/
def KOK (n k : Nat) : Prop := 0 < k ∧ (k < 2 ^ 16 ∨ k = n)

theorem KOK.of_small {n k : Nat} (h0 : 0 < k) (h : k < 2 ^ 16) : KOK n k := ⟨h0, Or.inl h⟩

/-- The field names the prefix. -/
theorem kF_inj {n k k' : Nat} (h : KOK n k) (h' : KOK n k') (he : kF k = kF k') : k = k' := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨h0', h1'⟩ := h'
  unfold kF at he
  split at he <;> split at he <;> lia

def mkKey (e d k : Nat) : BitVec 64 := BitVec.ofNat 64 (e + d * 2 ^ 32 + kF k * 2 ^ 48)

/-- **What the live slots of nodes with level names hold**, when another walk shares the memo with this one. `on` says
whether there is such a walk; `slot st e d k r` is its fact about a slot of the visit of the node `e` at the depth `d`
and the prefix `k` with the result `r`, and `ext` that a larger store keeps it. -/
structure Rest where
  on : Bool
  slot : Store → Handle → Nat → Nat → BitVec 32 → Prop
  ext : ∀ {st st' : Store} {e : Handle} {d k : Nat} {r : BitVec 32}, slot st e d k r → (∃ E, st.decodeE e = some E) →
    st.WF2 → st'.WF2 → Ext st st' → slot st' e d k r

/-- No other walk: every live slot is this walk's. -/
def Rest.none : Rest := ⟨false, fun _ _ _ _ _ => True, fun h _ _ _ _ => h⟩

/-- Whether the slots of a node of value `E` are the other walk's. -/
def Rest.other (q : Rest) (E : Expr) : Bool := q.on && E.hasLevelParam

theorem Rest.other_none (E : Expr) : Rest.none.other E = false := rfl

theorem Rest.other_of {q : Rest} {E : Expr} (h : q.on = true → E.hasLevelParam = false) : q.other E = false := by
  unfold Rest.other
  cases hq : q.on with
  | false => rfl
  | true => simp [h hq]

/-- **What a live slot of inst_rev holds** at the store `st`: for every visit `(e, d, k)` its key encodes, the
visited node decodes, and unless its slots are the other walk's (`q`), it is past the cutoff and the memo-free walk
returns the slot's result from `st`, leaving `st` unchanged. -/
def RevSlot (q : Rest) (args : Array Handle) (n : Nat) (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop :=
  ∀ e d k, key = mkKey e d k → e < 2 ^ 32 → d < 2 ^ 16 → KOK n k →
    ∃ E, st.decodeE e = some E ∧
      if q.other E = true then q.slot st e d k res
      else d ≤ satLbr ∧ lbrCut st e d = false ∧ k ≤ n ∧ StableAt args n k e d st res.toNat

/-- **The memo invariant**: every live slot of kind 0 (stamp = the generation) holds what `RevSlot` says. -/
abbrev MemoInv (q : Rest) (args : Array Handle) (n : Nat) (st : Store) (gen : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  MemoOK (RevSlot q args n st) 0 gen ws

def RestOK (q : Rest) (memo : Bool) (st : Store) (E : Expr) (args : Array Handle) : Prop :=
  (memo = false → q = Rest.none) ∧
    (q.on = true → E.hasLevelParam = false ∧
      ∀ (j : Nat) (w : Handle), args[j]? = some w → lbrCut st w 0 = true ∨ ∀ A, st.decodeE w = some A → A.hasLevelParam = false)

theorem RestOK.none (memo : Bool) (st : Store) (E : Expr) (args : Array Handle) : RestOK Rest.none memo st E args :=
  ⟨fun _ => rfl, fun h => absurd h (by decide)⟩

theorem RestOK.of_none {q : Rest} (h : q = Rest.none) (memo : Bool) (st : Store) (E : Expr) (args : Array Handle) :
    RestOK q memo st E args := h ▸ RestOK.none memo st E args

/-! ## The contract -/

/-- The ghost values of a call of the walk. -/
structure GoArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  /-- The decoded arguments and their cells (`vs`, ending at `top`; arg `j` from the cursor at `top - 4 (j+1)`). -/
  As : Array Expr
  vs : List (BitVec 32)
  top : BitVec 64
  /-- The live prefix (`S_IR_K`). -/
  k : Nat
  /-- The value of the visited term. -/
  E : Expr
  /-- The T14 area (all 16 kinds), its base, the generation, the stack limit. -/
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64
  /-- Whether the live slots of the generation hold for THIS call's arguments (`MemoInv`): always for go_m; for
  go_p when its caller is a memo walk (go_m's re-entry), not at the top level's plain path (no bump there: the
  slots of an earlier call may be live, and go_p never reads them). -/
  mi : Bool

/-- The argument handles. -/
def GoArgs.args {V : Tables2} (x : GoArgs V) : Array Handle := (x.vs.map (fun v => v.toNat)).toArray

/-- The state words the walk reads: `S_STACK_LIMIT` (56), `S_IR_TOP` (448), `S_IR_K` (456), `S_WALK_GEN` (532,
u32), `S_WALK_BASE` (928). -/
def StateCells (s14 lim top : BitVec 64) (k : Nat) (gen : BitVec 32) (wbase : BitVec 64) : SepProp :=
  ((s14 + 56#64) ↦₆₄ lim) ∗ ((s14 + 448#64) ↦₆₄ top) ∗ ((s14 + 456#64) ↦₆₄ BitVec.ofNat 64 k) ∗
    ((s14 + 532#64) ↦₃₂ gen) ∗ ((s14 + 928#64) ↦₆₄ wbase)

/-- The walk's memory besides the store: the state words, the T14 area, the argument cells. -/
def WalkCells {V : Tables2} (s14 : BitVec 64) (x : GoArgs V) (gen : BitVec 32) (ws : List (BitVec 64)) :
    SepProp :=
  StateCells s14 x.lim x.top x.k gen x.wbase ∗ (x.wbase ↦₆₄* ws) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs

variable [XHost]

/-- **What the walk calls**, as hypotheses (each discharged where the callee is proved): the hot makers in their
own contracts (reservation 0) with `TablesKeep V`; `st_mk_bvar`, `st_mk_let`, `st_mk_proj` in the `mkVC V` form
at the reservation `dm`; `walk_wrap`; `V.ok` gives `DeclWordOK` (st_mk_proj's need). -/
structure Callees (V : Tables2) (dm : Nat) : Prop where
  app : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")
  lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")
  pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi")
  keep : TablesKeep2 V
  bvar : (mkBVarVC V).Meets dm (Kraken.Labels.label! "st_mk_bvar")
  letE : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let")
  proj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj")
  wrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")
  decl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us
  dm_lt : dm < 2 ^ 64

structure GoMArgs (V : Tables2) extends GoArgs V where
  c48 : BitVec 64
  q : Rest := Rest.none

/-- The value the cell 3840 holds for the live prefix `k`: its key field at bit 48 (`shlq $48`). -/
def k48 (k : Nat) : BitVec 64 := BitVec.ofNat 64 (kF k) <<< 48

def kd48 (k d : Nat) : BitVec 64 := k48 k ||| BitVec.ofNat 64 d <<< 32

def WalkCellsM {V : Tables2} (s14 : BitVec 64) (x : GoArgs V) (gen : BitVec 32) (ws : List (BitVec 64))
    (c : BitVec 64) : SepProp :=
  WalkCells s14 x gen ws ∗ ((s14 + 3840#64) ↦₆₄ c)

/-- **Every argument is cut at depth 0**: it has no loose variable, so a walk never goes into it. -/
def Shut (st : Store) (args : Array Handle) : Prop := ∀ (j : Nat) (w : Handle), args[j]? = some w → lbrCut st w 0 = true

omit [XHost] in
/-- A larger store keeps it. -/
theorem Shut.grow {st st' : Store} {args : Array Handle} {As : Array Expr} (h : Shut st args) (ha : ArgsDec st args As) (hx : Ext st st') : Shut st' args := by
  intro j w hw
  obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp hw
  rw [lbrCut_ext hx (ha.2 j hj (ha.1 ▸ hj))]
  exact h j _ hw

omit [XHost] in
/-- An argument that is cut at depth 0 is cut at every depth. -/
theorem Shut.at {st : Store} {args : Array Handle} (h : Shut st args) {j d : Nat} {w : Handle} (hw : args[j]? = some w) : lbrCut st w d = true := by
  have := h j w hw
  simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  exact ⟨this.1, by lia⟩

def goMC (V : Tables2) (dm : Nat) (memo : Bool) (dd : Nat) : Contract (GoMArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    WalkCellsM t.regs.r14.toBitVec x.toGoArgs x.gen x.ws x.c48
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ ArgsDec x.st x.args x.As ∧
    x.k ≤ x.vs.length ∧ (memo = true → KOK x.vs.length x.k) ∧ (memo = true → x.c48 = kd48 x.k t.regs.rbp.toBitVec.toNat) ∧
    4 * x.vs.length ≤ x.top.toNat ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
    t.regs.rbp.toBitVec.toNat < satLbr ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat = false ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    (memo = true → x.mi = true) ∧ (x.mi = true → MemoInv x.q x.args x.vs.length x.st x.gen x.ws) ∧
    StampsLe x.gen x.ws ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat) ∧
    (memo = true → t.regs.r13.toBitVec = BitVec.setWidth 64 x.gen) ∧ RestOK x.q memo x.st x.E x.args
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64), ∃∗ c' : BitVec 64,
    ⌜instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
        { st := x.st } = some (s.regs.rax.toBitVec.toNat, { st := st' }) ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ (x.mi = true → MemoInv x.q x.args x.vs.length st' gen' ws') ∧ StampsLe gen' ws' ∧
      c' = x.c48 ∧ (memo = true → gen' = x.gen) ∧ (memo = false → Shut x.st x.args → gen' = x.gen ∧ ws' = x.ws)⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      WalkCellsM t.regs.r14.toBitVec x.toGoArgs gen' ws' c')
  res _ _ _ := True
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length)

structure CalleesM (V : Tables2) (dm : Nat) : Prop where
  /-- Called by `inst_rev_go_e`, the walk at the depth `satLbr`. -/
  app : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")
  appSwk : MkApp.mkAppSwkC2.Meets 0 (Kraken.Labels.label! "st_mk_app_swk")
  /-- An application made right behind its younger child. -/
  appNew : MkApp.mkAppNewC2.Meets 0 (Kraken.Labels.label! "st_mk_app_new")
  lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")
  pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi")
  keep : TablesKeep2 V
  bvar : (mkBVarVC V).Meets dm (Kraken.Labels.label! "st_mk_bvar")
  letE : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let")
  proj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj")
  wrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")
  /-- Called by `inst_rev_n_clear`, when the numbers of the walks are used up. -/
  zero : ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words")
  wk : ∃ k, XInfixAt WkCode.code_walk_keep k
  deep : ∃ k, XInfixAt WkDeepCode.code_walk_deep k
  spine : ∃ k, XInfixAt SpineCode.code_inst_rev_q k
  was : ∃ k, XInfixAt WasCode.code_walk_was k
  back : ∃ k, XInfixAt WkBackCode.code_wk_back k
  decl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us
  dm_lt : dm < 2 ^ 64
  /-- `inst_rev_go_n` with `inst_rev_n_old` writes 64 bytes below the stack's limit: 48 and these. -/
  dm_ge : 16 ≤ dm

def GoBelow (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m")

end ConLecheX86.F2.Prove.Walk
