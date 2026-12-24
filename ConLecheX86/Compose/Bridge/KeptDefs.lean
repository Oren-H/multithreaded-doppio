import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F7.HeadLam
import ConLecheX86.Prove.Kept.ModelLink
import ConLecheX86.Prove.Kept.ResWalkDefs
import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.Prove.Kept.LocRelSteps
import ConLecheX86.Hand.Kept.FrHome
import ConLecheX86.Hand.Prove.F0.X2Layout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open ConLecheX86.Prove.Kept.Fresh (NameOK)

namespace ConLecheX86.Compose.Bridge.Kept

/-! ## The model side -/

/-- **The memo liveness**: every answer a memo of either tower holds is a live expression node of the store; what is kept at an application is a lambda's (`HeadLam`). -/
def MemoLive (σ : RState) : Prop :=
  (∀ (e : Bool) (sl : Slot) (k v : Handle), ((σ.memos e).get sl).get? k = some v → LiveE σ.store v) ∧ HeadLam σ

/-- The model slot of the memo number `f` of `kr_x_get` / `kr_x_put` in tower `e` (the text reads `esi`: the
number is `f mod 2^32`). -/
def xSlot (e : Bool) (f : Nat) : Slot :=
  if (XImg.xslot e (f % 2 ^ 32)).isSome then slotOfF (f % 2 ^ 32) else .whnfCoreCheap

def xProbe (fe : EnvV) (e : Bool) (f : Nat) (h : Handle) : RM (Option Handle) :=
  if (XImg.xslot e (f % 2 ^ 32)).isSome then probeU fe e (xSlot e f) h else pure none

theorem xSlot_zero (e : Bool) : xSlot e 0 = .whnf := by
  cases e <;> rfl

theorem probeU_run (fe : EnvV) (e : Bool) (sl : Slot) (k : Handle) (σ : RState) :
    probeU fe e sl k σ =
      .ok (match σ.getU e sl k with
        | some r => some r
        | none => if !fe.ovl.isEmpty then σ.getL (sl.sid e) k else none, σ) := by
  have h : ((σ.memos e).get sl).get? k = σ.getU e sl k := by cases sl <;> rfl
  show (match ((σ.memos e).get sl).get? k with
      | some r => (pure (some r) : RM (Option Handle))
      | none => if !fe.ovl.isEmpty then pure (σ.getL (sl.sid e) k) else pure none) σ = _
  rw [h]
  cases σ.getU e sl k with
  | some r => rfl
  | none => cases (!fe.ovl.isEmpty) <;> rfl

/-- At `f = 0` the probe is the whnf memo's. -/
theorem xprobe_zero (fe : EnvV) (e : Bool) (h : Handle) : xProbe fe e 0 h = probeU fe e .whnf h := by
  cases e <;> rfl

/-- At `f = 1` the probe is the inferIO memo's in both towers (the eager one keeps none: both answer `none`). -/
theorem xprobe_one (fe : EnvV) (e : Bool) (h : Handle) : xProbe fe e 1 h = probeU fe e .inferIO h := by
  cases e
  · rfl
  · funext σ
    show probeU fe true (xSlot true 1) h σ = probeU fe true .inferIO h σ
    rw [probeU_run, probeU_run]
    rfl

/-- At a memo number with NO slot in this tower the probe answers `none` and reads no table - which is
what the machine does (`XGet.ans` returns `0` there without reaching `lm_get`). True by the guard in
`xProbe`; it is the `hxp` premise `xGetK_of_meets` carries while the guard is absent. -/
theorem xprobe_none (fe : EnvV) (e : Bool) (f : Nat) (h : Handle)
    (hf : XImg.xslot e (f % 2 ^ 32) = none) : xProbe fe e f h = pure none := by
  unfold xProbe; rw [hf]; rfl

/-! ## The image change of a put -/

/-- **The words a kept put may change**: the length is kept; a changed word is the header of a node with its R bit
(bit 10, `F_NRES`) cleared and every other bit kept (`kr_fresh`, as `FreshW`), or word 2 of an expression node
(a T1 / T2 half). -/
def PutWords (st : Store) (ws ws' : List (BitVec 64)) : Prop :=
  ws'.length = ws.length ∧ ∀ j : Nat, ws'.getD j 0#64 = ws.getD j 0#64 ∨
    ((st.node? j).isSome ∧ ws'.getD j 0#64 = ws.getD j 0#64 &&& ~~~1024#64) ∨
    ∃ h : Nat, j = h + 2 ∧ IsE st h

/-- **What a kept put does to the store and its image**: the store changes only its R set, the image only its
arena words (`PutWords`). -/
def StorePut (st st' : Store) (img img' : StoreImg) : Prop :=
  st' = { st with res := st'.res } ∧ img' = { img with ws := img'.ws } ∧ PutWords st img.ws img'.ws

def PutStep (σ σ' : RState) (img img' : StoreImg) : Prop :=
  StorePut σ.store σ'.store img img' ∧
    σ' = { σ with store := σ'.store, t1 := σ'.t1, t2 := σ'.t2, xrec := σ'.xrec, xrec2 := σ'.xrec2, pair := σ'.pair,
                  pup := σ'.pup, pair2 := σ'.pair2, pair2At := σ'.pair2At, loc := σ'.loc }

/-! ## What the view must give -/

/-- **The kept tables of a knot view as the bridge reads them.** -/
structure KeptKRel [XHost] (V : KView) where
  /-- the X-map and records (T3-T5) -/
  xi : V.Kept → XImg
  pi : V.Kept → PairImg
  /-- the PAIR's second home -/
  hi : V.Kept → ConLecheX86.F2.Prove.Kept.PairHome.HImg
  /-- T15, the phase memo: `lm_get` reads it, `lm_put` writes it (`kr_x_put`'s phase
  path tail-jumps there), so it is held as the X-map is; its cells
  `LGCells` carry the generation word `S + 528` at the ghost `(li k).gen` -/
  li : V.Kept → LImg
  /-- the rest of the kept tables' cells (untouched by the four functions) -/
  rest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  cells : ∀ S B k, V.keptCells S B k = (XCells S (xi k) ∗ PairCells S (pi k) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (hi k) ∗ LGCells S (li k) ∗ rest S B k)
  /-- EQUAL STATE of T1 / T2 / T3-T5 / T7 -/
  krel : ∀ {fe img k σ}, V.keptOK fe img k σ → KRel σ img.ws (xi k) (pi k) (hi k)
  /-- EQUAL STATE of T15, with its `LOK`, beside `krel` so that `krel`'s users are unchanged -/
  lrel : ∀ {fe img k σ}, V.keptOK fe img k σ → LocRel σ (li k)
  lbound : ∀ {fe img k σ}, V.keptOK fe img k σ → (li k).gen + fe.ovl.length ≤ LM_GEN_LIMIT + C_OVL
  /-- the same of the pairs' number: a push looks at it before it rises, a pop does not; and the overlay's own bound -/
  hbound : ∀ {fe img k σ}, V.keptOK fe img k σ → (hi k).num + fe.ovl.length ≤ ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT + C_OVL ∧ fe.ovl.length ≤ C_OVL
  /-- every stored answer is live -/
  live : ∀ {fe img k σ}, V.keptOK fe img k σ → MemoLive σ
  /-- every value T15 holds is live: a T15 hit's answer is `LiveE` by
  `LocLive.getL` -/
  llive : ∀ {fe img k σ}, V.keptOK fe img k σ → LocLive σ
  /-- the X-map's, the PAIR's and T15's areas may be written -/
  acc : ∀ {S B k}, V.keptAcc S B k →
    WrOK (xi k).mbase (8 * (xi k).slots.length) ∧ (WrOK (xi k).rbase (8 * (xi k).recs.length) ∧ WrOK (xi k).base2 ConLecheX86.F2.Prove.Kept.SecondX.x2Bytes) ∧
      WrOK (pi k).base (8 * (pi k).ws.length) ∧ WrOK (hi k).base (8 * (hi k).ws.length) ∧ WrOK (li k).base (8 * (li k).ws.length)
  rbase : ∀ {fe img k σ}, V.keptOK fe img k σ → ConLecheX86.Prove.View.RBase σ.store fe
  back : ∀ {fe img img' k σ σ'} {t : XImg} {p : PairImg} {h : ConLecheX86.F2.Prove.Kept.PairHome.HImg} {l : LImg}, V.keptOK fe img k σ → StoreImgOK σ.store img →
    PutStep σ σ' img img' → KRel σ' img'.ws t p h → LocRel σ' l → MemoLive σ' → LocLive σ' →
    ConLecheX86.Prove.View.RBase σ'.store fe →
    t.mbase = (xi k).mbase → t.slots.length = (xi k).slots.length → (t.rbase, t.base2) = ((xi k).rbase, (xi k).base2) →
    t.recs.length = (xi k).recs.length → p.base = (pi k).base → p.ws.length = (pi k).ws.length → h.base = (hi k).base → h.ws.length = (hi k).ws.length → h.num + fe.ovl.length ≤ ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT + C_OVL →
    l.base = (li k).base → l.ws.length = (li k).ws.length →
    ∃ k', V.keptOK fe img' k' σ' ∧ V.keptGeom k k' ∧ xi k' = t ∧ pi k' = p ∧ hi k' = h ∧ li k' = l ∧
      ∀ S B, rest S B k' = rest S B k
  bump : ∀ {fe img k σ} (c : CInfoH), V.keptOK fe img k σ → (li k).gen < LM_GEN_LIMIT → (hi k).num < ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT → fe.ovl.length < C_OVL →
    ∃ k', V.keptOK (fe.pushOvl c) img k' { σ with lgen := σ.lgen + 1 } ∧ V.keptGeom k k' ∧ xi k' = xi k ∧
      pi k' = pi k ∧ hi k' = ConLecheX86.Prove.Kept.riseH (hi k) ∧ li k' = { li k with gen := (li k).gen + 1 } ∧ ∀ S B, rest S B k' = rest S B k
  /-- **a generation bump at an `ovl_pop_to` that pops** (`v < fe.ovl.length`): `ovl_pop_to.s:61-62` writes the count
  and `gen + 1`, with no test on the generation; `lbound` leaves the room -/
  bumpPop : ∀ {fe img k σ} (v : Nat), V.keptOK fe img k σ → v < fe.ovl.length →
    ∃ k', V.keptOK (fe.popOvlTo v) img k' { σ with lgen := σ.lgen + 1 } ∧ V.keptGeom k k' ∧ xi k' = xi k ∧
      pi k' = pi k ∧ hi k' = ConLecheX86.Prove.Kept.riseH (hi k) ∧ li k' = { li k with gen := (li k).gen + 1 } ∧ ∀ S B, rest S B k' = rest S B k

/-- **The words `kr_fresh` reads besides the store**, with their meaning: `S_OVL_N` among the store's other
tables' and the environment's cells, `S_LIT_RES` in the kept tables' rest. -/
structure FreshEnv [XHost] (V : KView) (K : KeptKRel V) where
  /-- `S_OVL_N` (`S + 536`) -/
  ovl : V.T.Img → V.Env → BitVec 64
  rest : BitVec 64 → BitVec 64 → V.T.Img → V.Env → SepProp
  cells : ∀ S B tv en, (V.T.cells S tv ∗ V.envCells S B en) = (((S + 536#64) ↦₆₄ ovl tv en) ∗ rest S B tv en)
  /-- `S_LIT_RES` (`S + 704`) -/
  lit : V.Kept → BitVec 64
  krest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  litCells : ∀ S B k, K.rest S B k = (((S + 704#64) ↦₆₄ lit k) ∗ krest S B k)
  ok : ∀ {fe st img tv en}, StoreImgOK st img → V.T.ok st img tv → V.envOK fe st img en →
    (ovl tv en = 0#64 ↔ fe.ovl = []) ∧ NameOK st { fe with ovl := [] } img.ws
  litOK : ∀ {fe img k σ}, StoreImgOK σ.store img → V.keptOK fe img k σ →
    (lit k).getLsbD 0 = σ.store.natRes ∧ ((lit k).getLsbD 1, (lit k).getLsbD 2) = σ.store.strRes

end ConLecheX86.Compose.Bridge.Kept
