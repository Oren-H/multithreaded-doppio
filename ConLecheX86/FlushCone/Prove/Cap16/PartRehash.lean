import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.M2.FlushTiles

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

variable [XHost]

/-! ## The two tier words -/

def O_SCR_BASE : Nat := 2048

def O_PROMO_TOP : Nat := 2104

/-- The two state-block words `cap_rehash` reads and does not write. -/
def TierCells (S : BitVec 64) (P sb : Nat) : SepProp :=
  ((S + BitVec.ofNat 64 O_PROMO_TOP) ↦₆₄ BitVec.ofNat 64 P) ∗
    ((S + BitVec.ofNat 64 O_SCR_BASE) ↦₆₄ BitVec.ofNat 64 sb)

/-! ## The cut store -/

structure CutAt (st : Store) (P : Nat) (st' : Store) : Prop where
  wf : st'.WF
  nodes_below : ∀ h : Handle, h < P → st'.nodes[h]? = st.nodes[h]?
  /-- Nothing at or above `P`. -/
  nodes_above : ∀ h : Handle, P ≤ h → st'.nodes[h]? = none
  resBit : ∀ h : Handle, h < P → st'.resBit h = st.resBit h
  resBit_above : ∀ h : Handle, P ≤ h → st'.resBit h = false
  /-- The capacity, which is the arena's word count (`ArenaOK.len`). -/
  cap : st'.cap = st.cap
  top : st'.top = P
  /-- The two literal flags are the store's (`restrict_natRes`). -/
  natRes : st'.natRes = st.natRes
  /-- As above (`restrict_strRes`). -/
  strRes : st'.strRes = st.strRes
  /-- The same variables are open. -/
  ctx : st'.ctx = st.ctx
  /-- The declaration rows of the handles that are kept (`restrict_declOf`). -/
  declOf_below : ∀ h : Handle, h < P → st'.declOf h = st.declOf h
  /-- No declaration row at or above `P`. -/
  declOf_above : ∀ h : Handle, P ≤ h → st'.declOf h = 0

omit [XHost] in
/-- The nodes below `P` are the cut store's, read through `node?`. -/
theorem CutAt.below {st : Store} {P : Nat} {st' : Store} (hc : CutAt st P st') (h : Handle)
    (hlt : h < P) : st'.node? h = st.node? h := by
  unfold ConLecheX86.Model.Store.node?; rw [hc.nodes_below h hlt]

omit [XHost] in
/-- No node at or above `P`, read through `node?`. -/
theorem CutAt.above {st : Store} {P : Nat} {st' : Store} (hc : CutAt st P st') (h : Handle)
    (hge : P ≤ h) : st'.node? h = none := by
  unfold ConLecheX86.Model.Store.node?; rw [hc.nodes_above h hge]; rfl

/-! ## What the scan of `[1, P)` needs of the store and of the tables -/

structure ZeroOK (img : StoreImg) (g : GenImg) : Prop where
  lg_app : 4 ≤ img.tapp.lg
  lg_lam : 4 ≤ img.tlam.lg
  lg_pi : 4 ≤ img.tpi.lg
  lg_gen : 3 ≤ g.lg
  al_app : img.tapp.base.toNat % 8 = 0
  al_lam : img.tlam.base.toNat % 8 = 0
  al_pi : img.tpi.base.toNat % 8 = 0
  al_gen : g.base.toNat % 8 = 0
  wrap_app : img.tapp.base.toNat + 4 * img.tapp.n ≤ 2 ^ 64
  wrap_lam : img.tlam.base.toNat + 4 * img.tlam.n ≤ 2 ^ 64
  wrap_pi : img.tpi.base.toNat + 4 * img.tpi.n ≤ 2 ^ 64
  wrap_gen : g.base.toNat + 8 * g.n ≤ 2 ^ 64

/-! ## What the scan leaves of the arena -/

/-- A 32-bit half after the scan: as it was, or 0 where it held a scratch handle (`sb ≤` it). -/
def HalfCut (sb a b : Nat) : Prop := b = a ∨ (b = 0 ∧ sb ≤ a)

def HalfCutF (sb a b : Nat) : Prop := (sb ≤ a → b = 0) ∧ (a < sb → b = a)

/-- One visited arena word, both halves decided. -/
def WordCutF (sb : Nat) (w w' : BitVec 64) : Prop :=
  HalfCutF sb (w.toNat % 2 ^ 32) (w'.toNat % 2 ^ 32) ∧ HalfCutF sb (w.toNat / 2 ^ 32) (w'.toNat / 2 ^ 32)

/-- One visited arena word whose LOW half alone is decided, the high half kept as it was: the level arm writes byte 16 and never byte 20. -/
def WordCutFLo (sb : Nat) (w w' : BitVec 64) : Prop :=
  HalfCutF sb (w.toNat % 2 ^ 32) (w'.toNat % 2 ^ 32) ∧ w'.toNat / 2 ^ 32 = w.toNat / 2 ^ 32

/-! ## What the four tables hold afterwards -/

/-! ## Counting the nodes of one kind: the tables' room -/

/-! ## The contract -/

end ConLecheX86.Prove.Cap16
