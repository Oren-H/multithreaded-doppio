import ConLecheX86.Prove.F5.InstLiftC
import ConLecheX86.Prove.F5.InstLiftModel
import ConLecheX86.Prove.Walk.LiftLooseCuts
import ConLecheX86.F2.Prove.F5.InstLiftC
import ConLecheX86.F2.Prove.F5.InstLiftModel
import ConLecheX86.F2.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.Walk.LiftLooseCuts
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk (liftKind liftKey LiftCells MemoOK StampsLe LiveFrom aWords)

namespace ConLecheX86.F2.Prove.F5.InstLift

/-! ## The memo of inst_lift (kind 4) -/

/-- **What a live slot of kind 4 holds** at the store `st`, for the call's values `vs`: the memo-free walk from
`st` returns the slot's result for the visit the key encodes, and leaves `st` as it is. -/
def ILiftP (vs : Array Handle) (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop :=
  ∀ e c, e < 2 ^ 32 → c < 2 ^ 16 → key = liftKey e c → IStable vs st e c res.toNat

/-- `ILiftP` survives a growth of the store (the values decode in the smaller one). -/
theorem ILiftP.mono {vs : Array Handle} {st st' : Store} (hwf : st.WF)
    (hvs : ConLecheX86.Prove.F5.InstLift.VsOK st vs) (hx : Ext st st')
    (hwf' : st'.WF) {key : BitVec 64} {res : BitVec 32} (h : ILiftP vs st key res) : ILiftP vs st' key res :=
  fun e c he hc hk => (h e c he hc hk).mono hwf hvs hx hwf'

/-! ## The two numbers of the walk and its cells -/

/-- The generation `S_WALK_GEN` (`S + 532`) and the walk's own stamp (`S + 484`). -/
structure Gens where
  walk : BitVec 32
  own : BitVec 32

/-- No slot of the area carries a stamp above the generation; the walk's own stamp is between 1 and the generation. -/
def ILStamps (g : Gens) (ws : List (BitVec 64)) : Prop :=
  StampsLe g.walk ws ∧ 1 ≤ g.own.toNat ∧ g.own.toNat ≤ g.walk.toNat

/-- The stack limit, `S_WALK_GEN`, the walk's own stamp at `S + 484`, `S_WALK_BASE` and the area: `Walk.LiftCells` with the
stamp's cell added (`ILCells_eq`). -/
def ILCells [XHost] (S lim : BitVec 64) (g : Gens) (wbase : BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  ((S + 56#64) ↦₆₄ lim) ∗ ((S + 532#64) ↦₃₂ g.walk) ∗ ((S + 484#64) ↦₃₂ g.own) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* ws)

/-- The range's words: `S_ILIFT_TOP` (`S + 472`) = `top`, the lower half of `S_ILIFT_K` (`S + 480`) = the number of cells, and
the range cells from `top - 4k` upward (`vs = cs.reverse`: `vs[j]` is the u32 at `top - 4(j+1)`). -/
def ILRange [XHost] (S top : BitVec 64) (cs : List (BitVec 32)) : SepProp :=
  ((S + 472#64) ↦₆₄ top) ∗ ((S + 480#64) ↦₃₂ BitVec.ofNat 32 cs.length) ∗
    X86WP.Heap.pointsToWords32 (top - BitVec.ofNat 64 (4 * cs.length)) cs

/-! ## `inst_lift_go` -/

/-- The ghost values of a call of `inst_lift_go`. -/
structure GoArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : Gens
  lim : BitVec 64
  /-- the range cells from `top - 4k` upward -/
  cs : List (BitVec 32)
  /-- the word `S_ILIFT_TOP` -/
  top : BitVec 64

/-- **The depths at which `inst_lift_go` is called**: below `satLbr`; at `satLbr` on a bound variable only (the edge walk
`inst_lift_go_e`, which runs at that depth, leaves its variables to this routine). -/
def DepthOK (st : Store) (h c : Nat) : Prop := c < satLbr ∨ c = satLbr ∧ ∃ j, st.viewE? h = some (.bvar j)

theorem DepthOK.le {st : Store} {h c : Nat} (hd : DepthOK st h c) : c ≤ satLbr := by
  rcases hd with h | ⟨h, -⟩ <;> omega

theorem DepthOK.lt {st : Store} {h c : Nat} (hd : DepthOK st h c) {v : NodeE} (hv : st.viewE? h = some v)
    (hn : tagOf (.e v) ≠ 1) : c < satLbr := by
  rcases hd with h | ⟨-, j, hj⟩
  · exact h
  · rw [hv] at hj; cases hj; exact absurd rfl hn

/-- The values of a call, as the model's array. -/
abbrev GoArgs.vs {V : Tables2} (x : GoArgs V) : Array Handle := ConLecheX86.Prove.F5.InstLift.valsOf x.cs

variable [XHost]

/-- **The contract of `inst_lift_go`** at the reservation `dd`, the makers' reservation `m`. -/
def instLiftGoC (V : Tables2) (m dd : Nat) : Contract (GoArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    ILCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗
    ILRange t.regs.r14.toBitVec x.top x.cs
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    DepthOK x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat ∧
    lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = false ∧
    (4 * x.cs.length ≤ x.top.toNat ∧ x.cs.length < 2 ^ 32) ∧ (∀ c ∈ x.cs, (x.st.decodeE c.toNat).isSome) ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    MemoOK (ILiftP x.vs x.st) ConLecheX86.Prove.F5.InstLift.ilKind x.gen.own x.ws ∧ ILStamps x.gen x.ws ∧
    48 + m ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : Gens,
    ∃∗ ws' : List (BitVec 64),
    ⌜ilw x.vs t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ MemoOK (ILiftP x.vs st') ConLecheX86.Prove.F5.InstLift.ilKind gen'.own ws' ∧
      ILStamps gen' ws' ∧
      ∀ k, k < 16 → k ≠ liftKind → k ≠ ConLecheX86.Prove.F5.InstLift.ilKind → LiveFrom k x.gen.walk x.ws gen'.walk ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      ILCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗
      ILRange t.regs.r14.toBitVec x.top x.cs)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ RdOK (x.top - BitVec.ofNat 64 (4 * x.cs.length)) (4 * x.cs.length)

/-- **The contract of `inst_lift_go_e`**: the walk at the depth `satLbr` (no register holds the depth), at the reservation `dd`,
the makers' reservation `m`. -/
def instLiftGoEC (V : Tables2) (m dd : Nat) : Contract (GoArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    ILCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗
    ILRange t.regs.r14.toBitVec x.top x.cs
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    lbrCut x.st t.regs.rdi.toBitVec.toNat satLbr = false ∧
    (4 * x.cs.length ≤ x.top.toNat ∧ x.cs.length < 2 ^ 32) ∧ (∀ c ∈ x.cs, (x.st.decodeE c.toNat).isSome) ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    MemoOK (ILiftP x.vs x.st) ConLecheX86.Prove.F5.InstLift.ilKind x.gen.own x.ws ∧ ILStamps x.gen x.ws ∧
    48 + m ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : Gens,
    ∃∗ ws' : List (BitVec 64),
    ⌜ilw x.vs t.regs.rdi.toBitVec.toNat satLbr x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ MemoOK (ILiftP x.vs st') ConLecheX86.Prove.F5.InstLift.ilKind gen'.own ws' ∧
      ILStamps gen' ws' ∧
      ∀ k, k < 16 → k ≠ liftKind → k ≠ ConLecheX86.Prove.F5.InstLift.ilKind → LiveFrom k x.gen.walk x.ws gen'.walk ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      ILCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗
      ILRange t.regs.r14.toBitVec x.top x.cs)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ RdOK (x.top - BitVec.ofNat 64 (4 * x.cs.length)) (4 * x.cs.length)

/-- **What the walk's regions assume**: the other tables' keep lemmas and declaration words, the walk itself at
the reservation `dd - 48` (the induction hypothesis), `lift_loose` at every reservation in the
form that keeps the other kinds' slots at every stamp (`liftLooseKC`), the makers at the reservation `mk`. -/
structure Callees (V : Tables2) (mk dd : Nat) : Prop where
  keep : TablesKeep2 V
  decl : ConLecheX86.F2.Prove.Walk.VDecl V
  go : 48 ≤ dd → (instLiftGoC V mk (dd - 48)).Meets (dd - 48) (Kraken.Labels.label! "inst_lift_go")
  edge : 48 ≤ dd → (instLiftGoEC V mk (dd - 48)).Meets (dd - 48) (Kraken.Labels.label! "inst_lift_go_e")
  loose : ∀ dd', (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC V mk dd').Meets (dd' + 16)
    (Kraken.Labels.label! "lift_loose")
  app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets mk (Kraken.Labels.label! "st_mk_app")
  lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets mk (Kraken.Labels.label! "st_mk_lam")
  pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets mk (Kraken.Labels.label! "st_mk_pi")
  bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar")
  lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let")
  proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj")

end ConLecheX86.F2.Prove.F5.InstLift
