import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.Kept.ModelLink
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.Prove.Kept.LocRelSteps
import ConLecheX86.Hand.Kept.FrHome
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Kept.Fresh (NameOK)

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

/-! ## The image change of a put -/

def PutWords (st : Store) (us us' : List (BitVec 32)) : Prop :=
  us'.length = us.length ∧ ∀ j : Nat, us'.getD j 0#32 = us.getD j 0#32 ∨
    ((st.node? j).isSome ∧ us'.getD j 0#32 = us.getD j 0#32 &&& ~~~1024#32) ∨
    ∃ h : Nat, (j = h + 4 ∨ j = h + 5) ∧ IsE st h ∧ st.smallAt h = false

/-- **What a kept put does to the store and its image**: the store changes only its R set, the image only its
arena words (`PutWords`). -/
def StorePut (st st' : Store) (img img' : StoreImg2) : Prop :=
  st' = { st with res := st'.res } ∧ img' = { img with us := img'.us } ∧ PutWords st img.us img'.us

def PutStep (σ σ' : RState) (img img' : StoreImg2) : Prop :=
  StorePut σ.store σ'.store img img' ∧
    σ' = { σ with store := σ'.store, t1 := σ'.t1, t2 := σ'.t2, xrec := σ'.xrec, xrec2 := σ'.xrec2, pair := σ'.pair,
                  pup := σ'.pup, pair2 := σ'.pair2, pair2At := σ'.pair2At, loc := σ'.loc }

/-! ## What the view must give -/

/-- **The kept tables of a knot view as the bridge reads them.** -/
structure KeptKRel [XHost] (L2 : Lim2) (V : ConLecheX86.F2.Prove.F7.KView) where
  /-- the X-map and records (T3-T5) -/
  xi : V.Kept → XImg
  pi : V.Kept → PairImg
  /-- the PAIR's second home -/
  hi : V.Kept → ConLecheX86.F2.Prove.Kept.PairHome.HImg
  /-- T15, the phase memo: `lm_get` reads it, `lm_put` writes it (`kr_x_put`'s phase
  path tail-jumps there), so it is held as the X-map is; its cells
  `LGCells` carry the generation word `S + 528` at the ghost `(li k).gen` -/
  li : V.Kept → LImg
  /-- the side table T1M -/
  t1m : V.Kept → SideImg
  /-- the side table T2M -/
  t2m : V.Kept → SideImg
  /-- the rest of the kept tables' cells (untouched by the four functions) -/
  rest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  cells : ∀ S B k, V.keptCells S B k = (XCells S (xi k) ∗ PairCells S (pi k) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (hi k) ∗ LGCells S (li k) ∗ T1MCells S (t1m k) ∗
    T2MCells S (t2m k) ∗ rest S B k)
  lenW : V.Kept → BitVec 32
  lenRest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  lenCells : ∀ S B k, rest S B k = (((S + 3888#64) ↦₃₂ lenW k) ∗ lenRest S B k)
  lenOK : ∀ {fe img k σ}, V.keptOK fe img k σ → lenW k = BitVec.ofNat 32 fe.ovl.length
  /-- EQUAL STATE of T1 / T2 / T3-T5 / T7 -/
  krel : ∀ {fe img k σ}, V.keptOK fe img k σ → KRel L2 σ img.us (t1m k) (t2m k) (xi k) (pi k) (hi k)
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
      WrOK (pi k).base (8 * (pi k).ws.length) ∧ WrOK (hi k).base (8 * (hi k).ws.length) ∧ WrOK (li k).base (8 * (li k).ws.length) ∧
      T1Acc B (t1m k) ∧ SideAcc (t2m k)
  rbase : ∀ {fe img k σ}, V.keptOK fe img k σ → ConLecheX86.Prove.View.RBase σ.store fe
  back : ∀ {fe img img' k σ σ'} {t : XImg} {p : PairImg} {h : ConLecheX86.F2.Prove.Kept.PairHome.HImg} {l : LImg} {m1 m2 : SideImg}, V.keptOK fe img k σ → StoreImgOK2 σ.store img →
    PutStep σ σ' img img' → KRel L2 σ' img'.us m1 m2 t p h → LocRel σ' l → MemoLive σ' → LocLive σ' →
    ConLecheX86.Prove.View.RBase σ'.store fe →
    t.mbase = (xi k).mbase → t.slots.length = (xi k).slots.length → (t.rbase, t.base2) = ((xi k).rbase, (xi k).base2) →
    t.recs.length = (xi k).recs.length → p.base = (pi k).base → p.ws.length = (pi k).ws.length → h.base = (hi k).base → h.ws.length = (hi k).ws.length → h.num + fe.ovl.length ≤ ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT + C_OVL →
    l.base = (li k).base → l.ws.length = (li k).ws.length →
    (m1.base, m1.bbase) = ((t1m k).base, (t1m k).bbase) → m1.lg = (t1m k).lg → m2.base = (t2m k).base → m2.lg = (t2m k).lg →
    ∃ k', V.keptOK fe img' k' σ' ∧ V.keptGeom k k' ∧ xi k' = t ∧ pi k' = p ∧ hi k' = h ∧ li k' = l ∧
      t1m k' = m1 ∧ t2m k' = m2 ∧
      ∀ S B, rest S B k' = rest S B k
  bump : ∀ {fe img k σ} (c : CInfoH), V.keptOK fe img k σ → (li k).gen < LM_GEN_LIMIT → (hi k).num < ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT → fe.ovl.length < C_OVL →
    ∃ k', V.keptOK (fe.pushOvl c) img k' { σ with lgen := σ.lgen + 1 } ∧ V.keptGeom k k' ∧ xi k' = xi k ∧
      pi k' = pi k ∧ hi k' = ConLecheX86.Prove.Kept.riseH (hi k) ∧ li k' = { li k with gen := (li k).gen + 1 } ∧ t1m k' = t1m k ∧ t2m k' = t2m k ∧
      ∀ S B, lenRest S B k' = lenRest S B k
  /-- **a generation bump at an `ovl_pop_to` that pops** (`v < fe.ovl.length`): `ovl_pop_to.s:61-62` writes the count
  and `gen + 1`, with no test on the generation; `lbound` leaves the room -/
  bumpPop : ∀ {fe img k σ} (v : Nat), V.keptOK fe img k σ → v < fe.ovl.length →
    ∃ k', V.keptOK (fe.popOvlTo v) img k' { σ with lgen := σ.lgen + 1 } ∧ V.keptGeom k k' ∧ xi k' = xi k ∧
      pi k' = pi k ∧ hi k' = ConLecheX86.Prove.Kept.riseH (hi k) ∧ li k' = { li k with gen := (li k).gen + 1 } ∧ t1m k' = t1m k ∧ t2m k' = t2m k ∧
      ∀ S B, lenRest S B k' = lenRest S B k

/-- **The words `kr_fresh` reads besides the store**, with their meaning: `S_OVL_N` among the store's other
tables' and the environment's cells, `S_LIT_RES` in the kept tables' rest. -/
structure FreshEnv [XHost] (L2 : Lim2) (V : ConLecheX86.F2.Prove.F7.KView) (K : KeptKRel L2 V) where
  /-- `S_OVL_N` (`S + 536`) -/
  ovl : V.T.Img → V.Env → BitVec 64
  rest : BitVec 64 → BitVec 64 → V.T.Img → V.Env → SepProp
  cells : ∀ S B tv en, (V.T.cells S tv ∗ V.envCells S B en) = (((S + 536#64) ↦₆₄ ovl tv en) ∗ rest S B tv en)
  /-- `S_LIT_RES` (`S + 704`) -/
  lit : V.Kept → BitVec 64
  krest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  litCells : ∀ S B k, K.rest S B k = (((S + 704#64) ↦₆₄ lit k) ∗ krest S B k)
  ok : ∀ {fe st img tv en}, StoreImgOK2 st img → V.T.ok st img tv → V.envOK fe st img en →
    (ovl tv en = 0#64 ↔ fe.ovl = []) ∧ ConLecheX86.F2.Prove.Kept.Fresh.NameOK st { fe with ovl := [] } img.us
  len : ∀ {fe st img tv en}, StoreImgOK2 st img → V.T.ok st img tv → V.envOK fe st img en → ovl tv en = BitVec.ofNat 64 fe.ovl.length ∧ fe.ovl.length < 2 ^ 32
  litOK : ∀ {fe img k σ}, StoreImgOK2 σ.store img → V.keptOK fe img k σ →
    (lit k).getLsbD 0 = σ.store.natRes ∧ ((lit k).getLsbD 1, (lit k).getLsbD 2) = σ.store.strRes

/-- **The view's laws at a put** (beside `KView`'s laws at a store step): the store's other tables and the
environment's view are kept when the store changes only its R set and the image only R bits and cache words. -/
structure PutLaws (V : ConLecheX86.F2.Prove.F7.KView) : Prop where
  t_put : ∀ {st st' img img' tv}, V.T.ok st img tv → StoreImgOK2 st img → StoreImgOK2 st' img' →
    StorePut st st' img img' → V.T.ok st' img' tv
  env_put : ∀ {fe st st' img img' en}, V.envOK fe st img en → StoreImgOK2 st img → StoreImgOK2 st' img' →
    StorePut st st' img img' → V.envOK fe st' img' en

end ConLecheX86.F2.Compose.Bridge.Kept
