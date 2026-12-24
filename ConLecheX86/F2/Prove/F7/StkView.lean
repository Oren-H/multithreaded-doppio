import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.Hand.Kept.FrXs
import ConLecheX86.Hand.Kept.FrAsk

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7

/-- The explicit stack: its top and its limit, as the single words of the state block hold them. -/
structure XStk where
  top : BitVec 64
  lim : BitVec 64

namespace XStk

/-- The two words and the bytes from the top to the limit. -/
def cells (S : BitVec 64) (k : XStk) : SepProp :=
  ((S + 680#64) ↦₆₄ k.top) ∗ ((S + 688#64) ↦₆₄ k.lim) ∗ memRegion k.top (k.lim.toNat - k.top.toNat)

/-- The free bytes. -/
def room (k : XStk) : Nat := k.lim.toNat - k.top.toNat

/-- The top is not above the limit; the bytes between them may be read and written; the top is not below 266,240 and is a multiple of 8; the top
plus an area's bytes, and plus 65,536 and four times up to `2 ^ 24`, does not wrap. -/
def acc [XHost] (k : XStk) : Prop :=
  k.top.toNat ≤ k.lim.toNat ∧ WrOK k.top (k.lim.toNat - k.top.toNat) ∧ ConLecheX86.Hand.Kept.FrXs.LOW ≤ k.top.toNat ∧ k.top.toNat % 8 = 0 ∧
    k.lim.toNat + 134217728 ≤ 2 ^ 64

/-- The top `n` bytes higher. -/
def raise (k : XStk) (n : Nat) : XStk := { k with top := k.top + BitVec.ofNat 64 n }

theorem raise_toNat {k : XStk} {n : Nat} (h : k.top.toNat + n ≤ k.lim.toNat) :
    (k.top + BitVec.ofNat 64 n).toNat = k.top.toNat + n := by
  have := k.lim.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The area opened**: the single words, the first `n` bytes, the bytes above them. -/
theorem region_raise {k : XStk} {n : Nat} (h : k.top.toNat + n ≤ k.lim.toNat) :
    memRegion k.top (k.lim.toNat - k.top.toNat) =
      memRegion k.top n ∗ memRegion (k.raise n).top ((k.raise n).lim.toNat - (k.raise n).top.toNat) := by
  have hl := k.lim.isLt
  show _ = memRegion k.top n ∗ memRegion (k.top + BitVec.ofNat 64 n) (k.lim.toNat - (k.top + BitVec.ofNat 64 n).toNat)
  rw [raise_toNat h, show k.lim.toNat - k.top.toNat = n + (k.lim.toNat - (k.top.toNat + n)) by omega]
  exact memRegion_split _ _ _ (by omega)

/-- What the raised area may access. -/
theorem acc_raise [XHost] {k : XStk} {n : Nat} (h : k.top.toNat + n ≤ k.lim.toNat) (hn : n % 8 = 0) (ha : k.acc) :
    (k.raise n).acc ∧ WrOK k.top n := by
  obtain ⟨_, hw, hlow, h8, hend⟩ := ha
  refine ⟨⟨?_, ?_, ?_, ?_, hend⟩, ?_⟩
  · show (k.top + BitVec.ofNat 64 n).toNat ≤ k.lim.toNat
    rw [raise_toNat h]; exact h
  · show WrOK (k.top + BitVec.ofNat 64 n) (k.lim.toNat - (k.top + BitVec.ofNat 64 n).toNat)
    rw [raise_toNat h]
    exact hw.sub n _ (by omega)
  · show _ ≤ (k.top + BitVec.ofNat 64 n).toNat
    rw [raise_toNat h]; omega
  · show (k.top + BitVec.ofNat 64 n).toNat % 8 = 0
    rw [raise_toNat h]; omega
  · have := hw.sub 0 n (by omega)
    simpa using this

end XStk

/-- The counts' table's place. -/
def cntAt (S : BitVec 64) : BitVec 64 :=
  ConLecheX86.Prove.F0.Layout.at' S ConLecheX86.Hand.Prove.F0.CellsLayout.W_LVCNT

theorem cntAt_eq (S : BitVec 64) : cntAt S = S + 2785280#64 := rfl

/-- The masks' table's place. -/
def maskAt (S : BitVec 64) : BitVec 64 :=
  ConLecheX86.Prove.F0.Layout.at' S ConLecheX86.Hand.Prove.F0.CellsLayout.W_FMASK

theorem maskAt_eq (S : BitVec 64) : maskAt S = S + 2850816#64 := rfl

/-- The place of the kept answers about recursors. -/
def rkAt (S : BitVec 64) : BitVec 64 := ConLecheX86.Hand.Kept.FrAsk.rkBase S

theorem rkAt_eq (S : BitVec 64) : rkAt S = S + 56623104#64 := rfl

/-- The place of the table of the heads that come back. -/
def hotAt (S : BitVec 64) : BitVec 64 := ConLecheX86.Hand.Kept.FrAsk.hotBase S

theorem hotAt_eq (S : BitVec 64) : hotAt S = S + 57671680#64 := rfl

/-- **The view `W` holds the explicit stack, the counts' table, the masks' table, the table of the states met before and the kept answers about recursors in its kept part.** -/
structure KView.Stk [XHost] (W : KView) where
  get : W.Kept → XStk
  set : W.Kept → XStk → W.Kept
  rest : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cells : ∀ S B k, W.keptCells S B k = (rest S B k ∗ (get k).cells S)
  rest_set : ∀ S B k s, rest S B (set k s) = rest S B k
  get_set : ∀ k s, get (set k s) = s
  set_get : ∀ k, set k (get k) = k
  set_set : ∀ k s s', set (set k s) s' = set k s'
  /-- the image with another area stands for the state with that area's room -/
  ok_set : ∀ {fe img k σ} s, W.keptOK fe img k σ → W.keptOK fe img (set k s) { σ with hm := { σ.hm with room := s.room } }
  /-- the state's room is the area's -/
  ok_room : ∀ {fe img k σ}, W.keptOK fe img k σ → σ.hm.room = (get k).room
  acc : ∀ {S B k}, W.keptAcc S B k → (get k).acc
  acc_set : ∀ {S B k s}, W.keptAcc S B k → s.acc → W.keptAcc S B (set k s)
  geom : ∀ {k k'}, W.keptGeom k k' → get k' = get k
  geom_set : ∀ {k k' s}, W.keptGeom (set k s) k' → W.keptGeom k (set k' (get k))
  /-- the counts' table's words -/
  cnt : W.Kept → List (BitVec 64)
  setCnt : W.Kept → List (BitVec 64) → W.Kept
  restC : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cellsC : ∀ S B k, W.keptCells S B k = (restC S B k ∗ (cntAt S ↦₆₄* cnt k))
  restC_set : ∀ S B k ws, restC S B (setCnt k ws) = restC S B k
  cnt_set : ∀ k ws, cnt (setCnt k ws) = ws
  /-- the state's counts are the table's words, 8,192 of them -/
  ok_cnt : ∀ {fe img k σ}, W.keptOK fe img k σ → σ.hm.counts = cnt k ∧ (cnt k).length = 8192
  /-- the image with other words stands for the state with those counts -/
  ok_setCnt : ∀ {fe img k σ ws}, W.keptOK fe img k σ → ws.length = (cnt k).length →
    W.keptOK fe img (setCnt k ws) { σ with hm := { σ.hm with counts := ws } }
  accC : ∀ {S B k}, W.keptAcc S B k → WrOK (cntAt S) (8 * (cnt k).length)
  accC_set : ∀ {S B k ws}, W.keptAcc S B k → ws.length = (cnt k).length → W.keptAcc S B (setCnt k ws)
  geomC_set : ∀ {k ws}, ws.length = (cnt k).length → W.keptGeom k (setCnt k ws)
  /-- the two do not touch each other -/
  get_setCnt : ∀ k ws, get (setCnt k ws) = get k
  cnt_setStk : ∀ k s, cnt (set k s) = cnt k
  /-- the masks' table's words -/
  mask : W.Kept → List (BitVec 64)
  setMask : W.Kept → List (BitVec 64) → W.Kept
  restM : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cellsM : ∀ S B k, W.keptCells S B k = (restM S B k ∗ (maskAt S ↦₆₄* mask k))
  restM_set : ∀ S B k ws, restM S B (setMask k ws) = restM S B k
  mask_set : ∀ k ws, mask (setMask k ws) = ws
  /-- the state's masks are the table's words, 32,768 of them, and each names arguments that the application has -/
  ok_mask : ∀ {fe img k σ}, W.keptOK fe img k σ → σ.hm.mask = mask k ∧ (mask k).length = 32768 ∧ ∀ x ∈ mask k, ConLecheX86.Hand.Kept.FrXs.RowBelow x
  /-- the image with other words stands for the state with those masks -/
  ok_setMask : ∀ {fe img k σ ws}, W.keptOK fe img k σ → ws.length = (mask k).length → (∀ x ∈ ws, ConLecheX86.Hand.Kept.FrXs.RowBelow x) →
    W.keptOK fe img (setMask k ws) { σ with hm := { σ.hm with mask := ws } }
  accM : ∀ {S B k}, W.keptAcc S B k → WrOK (maskAt S) (8 * (mask k).length)
  accM_set : ∀ {S B k ws}, W.keptAcc S B k → ws.length = (mask k).length → W.keptAcc S B (setMask k ws)
  geomM_set : ∀ {k ws}, ws.length = (mask k).length → W.keptGeom k (setMask k ws)
  /-- the masks' table touches neither the area nor the counts -/
  get_setMask : ∀ k ws, get (setMask k ws) = get k
  mask_setStk : ∀ k s, mask (set k s) = mask k
  cnt_setMask : ∀ k ws, cnt (setMask k ws) = cnt k
  mask_setCnt : ∀ k ws, mask (setCnt k ws) = mask k
  /-- the address of the table of the states met before -/
  askB : W.Kept → BitVec 64
  /-- its words by four bytes -/
  ask : W.Kept → List (BitVec 32)
  setAsk : W.Kept → List (BitVec 32) → W.Kept
  restA : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cellsA : ∀ S B k, W.keptCells S B k = (restA S B k ∗ ((S + 3688#64) ↦₆₄ askB k) ∗ X86WP.Heap.pointsToWords32 (askB k) (ask k))
  restA_set : ∀ S B k us, restA S B (setAsk k us) = restA S B k
  askB_set : ∀ k us, askB (setAsk k us) = askB k
  ask_set : ∀ {k us}, us.length = (ask k).length → ask (setAsk k us) = us
  /-- the words stand for the state's map, the table does not wrap, and every kept term is a node -/
  ok_ask : ∀ {fe img k σ}, W.keptOK fe img k σ → ConLecheX86.Hand.Kept.FrAsk.AskTab (fun p => σ.hm.ask[p]?) (ask k) ∧ (askB k).toNat + 33554432 < 2 ^ 64 ∧
    ∀ (p : Nat) (s : AskSlot), σ.hm.ask[p]? = some s → (σ.store.viewE? s.e).isSome = true
  /-- the image with other words stands for the state with the map that these words stand for -/
  ok_setAsk : ∀ {fe img k σ us} {m : Std.HashMap Nat AskSlot}, W.keptOK fe img k σ → us.length = (ask k).length →
    ConLecheX86.Hand.Kept.FrAsk.AskTab (fun p => m[p]?) us → (∀ (p : Nat) (s : AskSlot), m[p]? = some s → (σ.store.viewE? s.e).isSome = true) →
      W.keptOK fe img (setAsk k us) { σ with hm := { σ.hm with ask := m } }
  accA : ∀ {S B k}, W.keptAcc S B k → WrOK (askB k) (4 * (ask k).length) ∧ (askB k).toNat % 8 = 0
  accA_set : ∀ {S B k us}, W.keptAcc S B k → us.length = (ask k).length → W.keptAcc S B (setAsk k us)
  geomA : ∀ {k k'}, W.keptGeom k k' → askB k' = askB k ∧ (ask k').length = (ask k).length
  geomA_set : ∀ {k us}, us.length = (ask k).length → W.keptGeom k (setAsk k us)
  /-- the states' table touches neither the area nor the counts nor the masks -/
  get_setAsk : ∀ k us, get (setAsk k us) = get k
  cnt_setAsk : ∀ k us, cnt (setAsk k us) = cnt k
  mask_setAsk : ∀ k us, mask (setAsk k us) = mask k
  ask_setStk : ∀ k s, ask (set k s) = ask k
  ask_setCnt : ∀ k ws, ask (setCnt k ws) = ask k
  ask_setMask : ∀ k ws, ask (setMask k ws) = ask k
  /-- the single words that last between calls -/
  sw : W.Kept → HmWords
  setSw : W.Kept → HmWords → W.Kept
  restSw : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cellsSw : ∀ S B k, W.keptCells S B k = (restSw S B k ∗ ConLecheX86.Hand.Kept.HmW.cells S (sw k))
  restSw_set : ∀ S B k p, restSw S B (setSw k p) = restSw S B k
  sw_set : ∀ k p, sw (setSw k p) = p
  /-- they are the state's -/
  ok_sw : ∀ {fe img k σ}, W.keptOK fe img k σ → σ.hm.w = sw k
  /-- the image with other single words stands for the state with those -/
  ok_setSw : ∀ {fe img k σ} p, W.keptOK fe img k σ → W.keptOK fe img (setSw k p) { σ with hm := { σ.hm with w := p } }
  accSw_set : ∀ {S B k} p, W.keptAcc S B k → W.keptAcc S B (setSw k p)
  geomSw_set : ∀ k p, W.keptGeom k (setSw k p)
  /-- the single words touch none of the four, and none of the four touches them -/
  get_setSw : ∀ k p, get (setSw k p) = get k
  cnt_setSw : ∀ k p, cnt (setSw k p) = cnt k
  mask_setSw : ∀ k p, mask (setSw k p) = mask k
  ask_setSw : ∀ k p, ask (setSw k p) = ask k
  sw_setStk : ∀ k s, sw (set k s) = sw k
  sw_setCnt : ∀ k ws, sw (setCnt k ws) = sw k
  sw_setMask : ∀ k ws, sw (setMask k ws) = sw k
  sw_setAsk : ∀ k us, sw (setAsk k us) = sw k
  /-- the cells beside the explicit stack without the eight bytes at `S + 3712`, which hold one word between a jump to `wm_core` and its first read -/
  restW : BitVec 64 → BitVec 64 → W.Kept → SepProp
  rest_word : ∀ S B k, rest S B k = (restW S B k ∗ memRegion (S + 3712#64) 8)
  /-- the words of the kept answers about recursors -/
  rk : W.Kept → List (BitVec 64)
  setRk : W.Kept → List (BitVec 64) → W.Kept
  restR : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cellsR : ∀ S B k, W.keptCells S B k = (restR S B k ∗ (rkAt S ↦₆₄* rk k))
  restR_set : ∀ S B k ws, restR S B (setRk k ws) = restR S B k
  rk_set : ∀ k ws, rk (setRk k ws) = ws
  /-- the words stand for the state's map, and every kept body is a node -/
  ok_rk : ∀ {fe img k σ}, W.keptOK fe img k σ → ConLecheX86.Hand.Kept.FrRk.RkTab (fun p => σ.hm.rk[p]?) (rk k) ∧ ConLecheX86.Hand.Kept.FrAsk.RkLive σ
  /-- the image with other words stands for the state with the map that these words stand for -/
  ok_setRk : ∀ {fe img k σ ws} {m : Std.HashMap Nat RkSlot}, W.keptOK fe img k σ → ConLecheX86.Hand.Kept.FrRk.RkTab (fun p => m[p]?) ws →
    (∀ (p r c b nf na : Nat), m[p]? = some (.rule r c b nf na) → (σ.store.viewE? b).isSome = true) → W.keptOK fe img (setRk k ws) { σ with hm := { σ.hm with rk := m } }
  accR : ∀ {S B k}, W.keptAcc S B k → WrOK (rkAt S) (8 * (rk k).length)
  accR_set : ∀ {S B k ws}, W.keptAcc S B k → ws.length = (rk k).length → W.keptAcc S B (setRk k ws)
  geomR_set : ∀ {k ws}, ws.length = (rk k).length → W.keptGeom k (setRk k ws)
  /-- the words of the table of the heads that come back -/
  hot : W.Kept → List (BitVec 64)
  setHot : W.Kept → List (BitVec 64) → W.Kept
  restH : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cellsH : ∀ S B k, W.keptCells S B k = (restH S B k ∗ (hotAt S ↦₆₄* hot k))
  restH_set : ∀ S B k ws, restH S B (setHot k ws) = restH S B k
  hot_set : ∀ k ws, hot (setHot k ws) = ws
  /-- they are the state's, 4,096 of them; the upper half of each is a count below 16 or a node -/
  ok_hot : ∀ {fe img k σ}, W.keptOK fe img k σ → (σ.hm.hot = hot k ∧ (hot k).length = 4096) ∧ ConLecheX86.Hand.Kept.FrAsk.HotLive σ
  /-- the image with other words stands for the state with those -/
  ok_setHot : ∀ {fe img k σ ws}, W.keptOK fe img k σ → ws.length = (hot k).length →
    (∀ x ∈ ws, x.toNat / 2 ^ 32 < 16 ∨ (σ.store.viewE? (x.toNat / 2 ^ 32)).isSome = true) → W.keptOK fe img (setHot k ws) { σ with hm := { σ.hm with hot := ws } }
  accH : ∀ {S B k}, W.keptAcc S B k → WrOK (hotAt S) (8 * (hot k).length)
  accH_set : ∀ {S B k ws}, W.keptAcc S B k → ws.length = (hot k).length → W.keptAcc S B (setHot k ws)
  geomH_set : ∀ {k ws}, ws.length = (hot k).length → W.keptGeom k (setHot k ws)
  /-- that table touches neither the area nor the counts nor the masks nor the states met before nor the single words, and none of them touches it -/
  get_setHot : ∀ k ws, get (setHot k ws) = get k
  cnt_setHot : ∀ k ws, cnt (setHot k ws) = cnt k
  mask_setHot : ∀ k ws, mask (setHot k ws) = mask k
  ask_setHot : ∀ k ws, ask (setHot k ws) = ask k
  sw_setHot : ∀ k ws, sw (setHot k ws) = sw k
  hot_setStk : ∀ k s, hot (set k s) = hot k
  hot_setCnt : ∀ k ws, hot (setCnt k ws) = hot k
  hot_setMask : ∀ k ws, hot (setMask k ws) = hot k
  hot_setAsk : ∀ k us, hot (setAsk k us) = hot k
  hot_setSw : ∀ k p, hot (setSw k p) = hot k

namespace KView.Stk

variable [XHost] {W : KView} (hs : W.Stk)

/-- The explicit stack of an image. -/
def stk (x : KImg (KView.withEnv W)) : XStk := hs.get x.kept

/-- The image with another top. -/
def setTop (x : KImg (KView.withEnv W)) (a : BitVec 64) : KImg (KView.withEnv W) :=
  { x with kept := hs.set x.kept { hs.get x.kept with top := a } }

/-- The image's cells without the explicit stack. -/
def kRest (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp :=
  StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hs.rest S B x.kept

/-- **The image's cells are the rest beside the explicit stack.** -/
theorem kcells_eq (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = (hs.kRest S B x ∗ (hs.stk x).cells S) := by
  show (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ W.keptCells S B x.kept) = _
  have e : W.keptCells S B x.kept = (hs.rest S B x.kept ∗ (hs.get x.kept).cells S) := hs.cells S B x.kept
  rw [e]
  simp only [kRest, stk, sepConj_assoc]

/-- The image's cells without the explicit stack and without the eight bytes at `S + 3712`. -/
def kRestW (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp :=
  StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hs.restW S B x.kept

theorem kRest_word (S B : BitVec 64) (x : KImg (KView.withEnv W)) : hs.kRest S B x = (hs.kRestW S B x ∗ memRegion (S + 3712#64) 8) := by
  have e : hs.rest S B x.kept = (hs.restW S B x.kept ∗ memRegion (S + 3712#64) 8) := hs.rest_word S B x.kept
  simp only [kRest, kRestW, e, sepConj_assoc]

/-- The image's cells without the eight bytes at `S + 3712`. -/
def kScr (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp := hs.kRestW S B x ∗ (hs.stk x).cells S

/-- **The image's cells are the rest beside the eight bytes at `S + 3712`.** -/
theorem kcells_word (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = (hs.kScr S B x ∗ memRegion (S + 3712#64) 8) := by
  rw [hs.kcells_eq, hs.kRest_word, kScr, sepConj_assoc, sepConj_assoc, sepConj_comm (memRegion _ _)]

theorem stk_setTop (x : KImg (KView.withEnv W)) (a : BitVec 64) : hs.stk (hs.setTop x a) = { hs.stk x with top := a } :=
  hs.get_set _ _

theorem kRest_setTop (S B : BitVec 64) (x : KImg (KView.withEnv W)) (a : BitVec 64) :
    hs.kRest S B (hs.setTop x a) = hs.kRest S B x :=
  congrArg (fun z => (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ z : SepProp)) (hs.rest_set S B x.kept _)

theorem setTop_setTop (x : KImg (KView.withEnv W)) (a b : BitVec 64) : hs.setTop (hs.setTop x a) b = hs.setTop x b := by
  have e : ∀ k : W.Kept, hs.set (hs.set k { hs.get k with top := a })
      { hs.get (hs.set k { hs.get k with top := a }) with top := b } = hs.set k { hs.get k with top := b } := by
    intro k; rw [hs.get_set, hs.set_set]
  exact congrArg (fun k : W.Kept => ({ x with kept := k } : KImg (KView.withEnv W))) (e x.kept)

theorem setTop_self (x : KImg (KView.withEnv W)) : hs.setTop x (hs.stk x).top = x := by
  exact congrArg (fun k : W.Kept => ({ x with kept := k } : KImg (KView.withEnv W))) (hs.set_get x.kept)

/-- **The image at another top stands for the state with that top's room.** -/
theorem krep_setTop {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (a : BitVec 64)
    (h : KRep (KView.withEnv W) fe x σ) :
    KRep (KView.withEnv W) fe (hs.setTop x a)
      { σ with hm := { σ.hm with room := (hs.stk x).lim.toNat - a.toNat } } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, hs.ok_set _ h5⟩

/-- The state's room is the image's. -/
theorem krep_room {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) :
    σ.hm.room = (hs.stk x).lim.toNat - (hs.stk x).top.toNat := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact hs.ok_room h5

/-- A call keeps the explicit stack. -/
theorem stk_geom {x x' : KImg (KView.withEnv W)} (h : KGeom (KView.withEnv W) x x') : hs.stk x' = hs.stk x := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact hs.geom h5

/-- **What a call at another top keeps, the image at the old top keeps.** -/
theorem kgeom_setTop {x x' : KImg (KView.withEnv W)} {a : BitVec 64} (h : KGeom (KView.withEnv W) (hs.setTop x a) x') :
    KGeom (KView.withEnv W) x (hs.setTop x' (hs.stk x).top) ∧ hs.stk x' = { hs.stk x with top := a } := by
  have hk := (hs.stk_geom h).trans (hs.stk_setTop x a)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨h1, h2, h3, h4, ?_⟩, hk⟩
  have e : ({ hs.get x'.kept with top := (hs.get x.kept).top } : XStk) = hs.get x.kept := by
    rw [show hs.get x'.kept = { hs.get x.kept with top := a } from hk]
  have h6 := hs.geom_set h5
  rw [← e] at h6
  exact h6

/-- The access facts at the raised top, and those of the bytes below it. -/
theorem kacc_setTop {S B : BitVec 64} {x : KImg (KView.withEnv W)} {n : Nat}
    (h : (hs.stk x).top.toNat + n ≤ (hs.stk x).lim.toNat) (hn : n % 8 = 0) (ha : KAcc (KView.withEnv W) S B x) :
    KAcc (KView.withEnv W) S B (hs.setTop x ((hs.stk x).top + BitVec.ofNat 64 n)) ∧ WrOK (hs.stk x).top n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  obtain ⟨g1, g2⟩ := XStk.acc_raise h hn (hs.acc h5)
  exact ⟨⟨h1, h2, h3, h4, hs.acc_set h5 g1⟩, g2⟩

/-- **The image's cells with the first `n` bytes of the area taken out**: the rest, the single words, the taken bytes, the
bytes above. -/
theorem kcells_open {S B : BitVec 64} {x : KImg (KView.withEnv W)} {n : Nat}
    (h : (hs.stk x).top.toNat + n ≤ (hs.stk x).lim.toNat) :
    KCells (KView.withEnv W) S B x =
      (hs.kRest S B x ∗ ((S + 680#64) ↦₆₄ (hs.stk x).top) ∗ ((S + 688#64) ↦₆₄ (hs.stk x).lim) ∗ memRegion (hs.stk x).top n ∗
        memRegion ((hs.stk x).top + BitVec.ofNat 64 n)
          ((hs.stk x).lim.toNat - ((hs.stk x).top + BitVec.ofNat 64 n).toNat)) := by
  rw [hs.kcells_eq, XStk.cells, XStk.region_raise h]; rfl

/-- The image's cells at a raised top, from the parts `kcells_open` gives once the top's word is written. -/
theorem kcells_raised (S B : BitVec 64) (x : KImg (KView.withEnv W)) (a : BitVec 64) :
    KCells (KView.withEnv W) S B (hs.setTop x a) =
      (hs.kRest S B x ∗ ((S + 680#64) ↦₆₄ a) ∗ ((S + 688#64) ↦₆₄ (hs.stk x).lim) ∗
        memRegion a ((hs.stk x).lim.toNat - a.toNat)) := by
  rw [hs.kcells_eq, hs.kRest_setTop, hs.stk_setTop]; rfl

/-! ### The counts' table -/

/-- The counts of an image. -/
def words (x : KImg (KView.withEnv W)) : List (BitVec 64) := hs.cnt x.kept

/-- The image with other counts. -/
def setWords (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : KImg (KView.withEnv W) :=
  { x with kept := hs.setCnt x.kept ws }

/-- The image's cells without the counts' table. -/
def kRestC (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp :=
  StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hs.restC S B x.kept

/-- **The image's cells are the rest beside the counts' table.** -/
theorem kcells_cnt (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = (hs.kRestC S B x ∗ (cntAt S ↦₆₄* hs.words x)) := by
  show (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ W.keptCells S B x.kept) = _
  have e : W.keptCells S B x.kept = (hs.restC S B x.kept ∗ (cntAt S ↦₆₄* hs.cnt x.kept)) := hs.cellsC S B x.kept
  rw [e]
  simp only [kRestC, words, sepConj_assoc]

theorem words_setWords (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : hs.words (hs.setWords x ws) = ws :=
  hs.cnt_set _ _

theorem kRestC_setWords (S B : BitVec 64) (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) :
    hs.kRestC S B (hs.setWords x ws) = hs.kRestC S B x :=
  congrArg (fun z => (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ z : SepProp)) (hs.restC_set S B x.kept _)

/-- The state's counts are the image's, 8,192 of them. -/
theorem krep_words {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) :
    σ.hm.counts = hs.words x ∧ (hs.words x).length = 8192 := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact hs.ok_cnt h5

/-- **The image with other counts stands for the state with those counts.** -/
theorem krep_setWords {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} {ws : List (BitVec 64)}
    (h : KRep (KView.withEnv W) fe x σ) (hl : ws.length = (hs.words x).length) :
    KRep (KView.withEnv W) fe (hs.setWords x ws) { σ with hm := { σ.hm with counts := ws } } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, hs.ok_setCnt h5 hl⟩

/-! ### The masks' table -/

/-- The masks of an image. -/
def masks (x : KImg (KView.withEnv W)) : List (BitVec 64) := hs.mask x.kept

/-- The image with other masks. -/
def setMasks (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : KImg (KView.withEnv W) :=
  { x with kept := hs.setMask x.kept ws }

/-- The image's cells without the masks' table. -/
def kRestM (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp :=
  StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hs.restM S B x.kept

/-- **The image's cells are the rest beside the masks' table.** -/
theorem kcells_mask (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = (hs.kRestM S B x ∗ (maskAt S ↦₆₄* hs.masks x)) := by
  show (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ W.keptCells S B x.kept) = _
  have e : W.keptCells S B x.kept = (hs.restM S B x.kept ∗ (maskAt S ↦₆₄* hs.mask x.kept)) := hs.cellsM S B x.kept
  rw [e]
  simp only [kRestM, masks, sepConj_assoc]

theorem masks_setMasks (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : hs.masks (hs.setMasks x ws) = ws :=
  hs.mask_set _ _

theorem kRestM_setMasks (S B : BitVec 64) (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) :
    hs.kRestM S B (hs.setMasks x ws) = hs.kRestM S B x :=
  congrArg (fun z => (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ z : SepProp)) (hs.restM_set S B x.kept _)

/-- The state's masks are the image's, 32,768 of them, each `RowBelow`. -/
theorem krep_masks {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) :
    σ.hm.mask = hs.masks x ∧ (hs.masks x).length = 32768 ∧ ∀ y ∈ hs.masks x, ConLecheX86.Hand.Kept.FrXs.RowBelow y := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact hs.ok_mask h5

/-- **The image with other masks stands for the state with those masks.** -/
theorem krep_setMasks {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} {ws : List (BitVec 64)}
    (h : KRep (KView.withEnv W) fe x σ) (hl : ws.length = (hs.masks x).length) (hr : ∀ y ∈ ws, ConLecheX86.Hand.Kept.FrXs.RowBelow y) :
    KRep (KView.withEnv W) fe (hs.setMasks x ws) { σ with hm := { σ.hm with mask := ws } } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, hs.ok_setMask h5 hl hr⟩

/-- The access facts with other masks, and the table's own. -/
theorem kacc_setMasks {S B : BitVec 64} {x : KImg (KView.withEnv W)} {ws : List (BitVec 64)}
    (hl : ws.length = (hs.masks x).length) (ha : KAcc (KView.withEnv W) S B x) :
    KAcc (KView.withEnv W) S B (hs.setMasks x ws) ∧ WrOK (maskAt S) (8 * (hs.masks x).length) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  exact ⟨⟨h1, h2, h3, h4, hs.accM_set h5 hl⟩, hs.accM h5⟩

/-! ### The table of the states met before -/

/-- The table's address in an image. -/
def askBase (x : KImg (KView.withEnv W)) : BitVec 64 := hs.askB x.kept

/-- The table's words in an image, by four bytes. -/
def askWs (x : KImg (KView.withEnv W)) : List (BitVec 32) := hs.ask x.kept

/-- The image with other words in the table. -/
def setAsks (x : KImg (KView.withEnv W)) (us : List (BitVec 32)) : KImg (KView.withEnv W) := { x with kept := hs.setAsk x.kept us }

/-- The image's cells without the table and its address. -/
def kRestA (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp :=
  StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hs.restA S B x.kept

/-- **The image's cells are the rest beside the table's address and the table.** -/
theorem kcells_ask (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = (hs.kRestA S B x ∗ ((S + 3688#64) ↦₆₄ hs.askBase x) ∗ X86WP.Heap.pointsToWords32 (hs.askBase x) (hs.askWs x)) := by
  show (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ W.keptCells S B x.kept) = _
  have e : W.keptCells S B x.kept = (hs.restA S B x.kept ∗ ((S + 3688#64) ↦₆₄ hs.askB x.kept) ∗ X86WP.Heap.pointsToWords32 (hs.askB x.kept) (hs.ask x.kept)) :=
    hs.cellsA S B x.kept
  rw [e]
  simp only [kRestA, askBase, askWs, sepConj_assoc]

theorem askBase_setAsks (x : KImg (KView.withEnv W)) (us : List (BitVec 32)) : hs.askBase (hs.setAsks x us) = hs.askBase x := hs.askB_set _ _

theorem askWs_setAsks {x : KImg (KView.withEnv W)} {us : List (BitVec 32)} (hl : us.length = (hs.askWs x).length) : hs.askWs (hs.setAsks x us) = us :=
  hs.ask_set hl

theorem kRestA_setAsks (S B : BitVec 64) (x : KImg (KView.withEnv W)) (us : List (BitVec 32)) : hs.kRestA S B (hs.setAsks x us) = hs.kRestA S B x :=
  congrArg (fun z => (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ z : SepProp)) (hs.restA_set S B x.kept _)

/-- The image's cells behind the leaf's writes. -/
theorem kcells_setAsks {S B : BitVec 64} {x : KImg (KView.withEnv W)} {us : List (BitVec 32)} (hl : us.length = (hs.askWs x).length) :
    KCells (KView.withEnv W) S B (hs.setAsks x us) =
      (hs.kRestA S B x ∗ ((S + 3688#64) ↦₆₄ hs.askBase x) ∗ X86WP.Heap.pointsToWords32 (hs.askBase x) us) := by
  rw [hs.kcells_ask, hs.kRestA_setAsks, hs.askBase_setAsks, hs.askWs_setAsks hl]

/-- **The words stand for the state's map**, and the table does not wrap. -/
theorem krep_asks {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) :
    ConLecheX86.Hand.Kept.FrAsk.AskTab (fun p => σ.hm.ask[p]?) (hs.askWs x) ∧ (hs.askBase x).toNat + 33554432 < 2 ^ 64 := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact ⟨(hs.ok_ask h5).1, (hs.ok_ask h5).2.1⟩

include hs in
/-- **The kept term of a place is a node.** -/
theorem krep_askLive {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) {p : Nat} {s : AskSlot} (hp : σ.hm.ask[p]? = some s) :
    (σ.store.viewE? s.e).isSome = true := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact (hs.ok_ask h5).2.2 p s hp

/-- **The image with other words stands for the state with the map that these words stand for.** -/
theorem krep_setAsks {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} {us : List (BitVec 32)} {m : Std.HashMap Nat AskSlot}
    (h : KRep (KView.withEnv W) fe x σ) (hl : us.length = (hs.askWs x).length) (ht : ConLecheX86.Hand.Kept.FrAsk.AskTab (fun p => m[p]?) us)
    (hv : ∀ (p : Nat) (s : AskSlot), m[p]? = some s → (σ.store.viewE? s.e).isSome = true) :
    KRep (KView.withEnv W) fe (hs.setAsks x us) { σ with hm := { σ.hm with ask := m } } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, hs.ok_setAsk h5 hl ht hv⟩

/-- The table's own access facts. -/
theorem kacc_asks {S B : BitVec 64} {x : KImg (KView.withEnv W)} (ha : KAcc (KView.withEnv W) S B x) :
    WrOK (hs.askBase x) (4 * (hs.askWs x).length) ∧ (hs.askBase x).toNat % 8 = 0 := by
  obtain ⟨-, -, -, -, h5⟩ := ha
  exact hs.accA h5

/-! ### The kept answers about recursors -/

/-- The words of the kept answers in an image. -/
def rks (x : KImg (KView.withEnv W)) : List (BitVec 64) := hs.rk x.kept

/-- The image with other words. -/
def setRks (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : KImg (KView.withEnv W) := { x with kept := hs.setRk x.kept ws }

/-- The image's cells without the kept answers. -/
def kRestR (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp :=
  StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hs.restR S B x.kept

/-- **The image's cells are the rest beside the kept answers.** -/
theorem kcells_rk (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = (hs.kRestR S B x ∗ (rkAt S ↦₆₄* hs.rks x)) := by
  show (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ W.keptCells S B x.kept) = _
  have e : W.keptCells S B x.kept = (hs.restR S B x.kept ∗ (rkAt S ↦₆₄* hs.rk x.kept)) := hs.cellsR S B x.kept
  rw [e]
  simp only [kRestR, rks, sepConj_assoc]

theorem rks_setRks (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : hs.rks (hs.setRks x ws) = ws := hs.rk_set _ _

theorem kRestR_setRks (S B : BitVec 64) (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : hs.kRestR S B (hs.setRks x ws) = hs.kRestR S B x :=
  congrArg (fun z => (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ z : SepProp)) (hs.restR_set S B x.kept _)

/-- The image's cells behind a write. -/
theorem kcells_setRks (S B : BitVec 64) (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) :
    KCells (KView.withEnv W) S B (hs.setRks x ws) = (hs.kRestR S B x ∗ (rkAt S ↦₆₄* ws)) := by
  rw [hs.kcells_rk, hs.kRestR_setRks, hs.rks_setRks]

/-- **The words stand for the state's map.** -/
theorem krep_rks {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) :
    ConLecheX86.Hand.Kept.FrRk.RkTab (fun p => σ.hm.rk[p]?) (hs.rks x) := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact (hs.ok_rk h5).1

include hs in
/-- **The body of a kept rule is a node.** -/
theorem krep_rkLive {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) : ConLecheX86.Hand.Kept.FrAsk.RkLive σ := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact (hs.ok_rk h5).2

/-- **The image with other words stands for the state with the map that these words stand for.** -/
theorem krep_setRks {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} {ws : List (BitVec 64)} {m : Std.HashMap Nat RkSlot}
    (h : KRep (KView.withEnv W) fe x σ) (ht : ConLecheX86.Hand.Kept.FrRk.RkTab (fun p => m[p]?) ws)
    (hv : ∀ (p r c b nf na : Nat), m[p]? = some (.rule r c b nf na) → (σ.store.viewE? b).isSome = true) :
    KRep (KView.withEnv W) fe (hs.setRks x ws) { σ with hm := { σ.hm with rk := m } } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, hs.ok_setRk h5 ht hv⟩

/-- The table's own access facts. -/
theorem kacc_rks {S B : BitVec 64} {x : KImg (KView.withEnv W)} (ha : KAcc (KView.withEnv W) S B x) : WrOK (rkAt S) (8 * (hs.rks x).length) := by
  obtain ⟨-, -, -, -, h5⟩ := ha
  exact hs.accR h5

/-- The place is the same with other words. -/
theorem kgeom_setRks {x x' : KImg (KView.withEnv W)} {ws : List (BitVec 64)} (h : KGeom (KView.withEnv W) x x') (hl : ws.length = (hs.rks x').length) :
    KGeom (KView.withEnv W) x (hs.setRks x' ws) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, W.keptGeom_trans h5 (hs.geomR_set hl)⟩

/-! ### The single words -/

/-- The single words in an image. -/
def sws (x : KImg (KView.withEnv W)) : HmWords := hs.sw x.kept

/-- The image with other single words. -/
def setSws (x : KImg (KView.withEnv W)) (p : HmWords) : KImg (KView.withEnv W) := { x with kept := hs.setSw x.kept p }

/-- The image's cells without the single words. -/
def kRestSw (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp :=
  StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hs.restSw S B x.kept

/-- **The image's cells are the rest beside the single words.** -/
theorem kcells_sw (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = (hs.kRestSw S B x ∗ ConLecheX86.Hand.Kept.HmW.cells S (hs.sws x)) := by
  show (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ W.keptCells S B x.kept) = _
  have e : W.keptCells S B x.kept = (hs.restSw S B x.kept ∗ ConLecheX86.Hand.Kept.HmW.cells S (hs.sw x.kept)) :=
    hs.cellsSw S B x.kept
  rw [e]
  simp only [kRestSw, sws, sepConj_assoc]

theorem sws_setSws (x : KImg (KView.withEnv W)) (p : HmWords) : hs.sws (hs.setSws x p) = p := hs.sw_set _ _

theorem kRestSw_setSws (S B : BitVec 64) (x : KImg (KView.withEnv W)) (p : HmWords) : hs.kRestSw S B (hs.setSws x p) = hs.kRestSw S B x :=
  congrArg (fun z => (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ z : SepProp)) (hs.restSw_set S B x.kept _)

/-- The image's cells behind a write of the single words. -/
theorem kcells_setSws (S B : BitVec 64) (x : KImg (KView.withEnv W)) (p : HmWords) :
    KCells (KView.withEnv W) S B (hs.setSws x p) = (hs.kRestSw S B x ∗ ConLecheX86.Hand.Kept.HmW.cells S p) := by
  rw [hs.kcells_sw, hs.kRestSw_setSws, hs.sws_setSws]

/-- The state's single words are the image's. -/
theorem krep_sw {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) :
    σ.hm.w = hs.sws x := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact hs.ok_sw h5

/-- **The image with other single words stands for the state with those.** -/
theorem krep_setSws {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (p : HmWords) (h : KRep (KView.withEnv W) fe x σ) :
    KRep (KView.withEnv W) fe (hs.setSws x p) { σ with hm := { σ.hm with w := p } } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, hs.ok_setSw p h5⟩

/-- The access facts with other single words. -/
theorem kacc_setSws {S B : BitVec 64} {x : KImg (KView.withEnv W)} (p : HmWords) (ha : KAcc (KView.withEnv W) S B x) :
    KAcc (KView.withEnv W) S B (hs.setSws x p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  exact ⟨h1, h2, h3, h4, hs.accSw_set p h5⟩

/-- The place is the same with other single words. -/
theorem kgeom_setSws {x x' : KImg (KView.withEnv W)} (p : HmWords) (h : KGeom (KView.withEnv W) x x') :
    KGeom (KView.withEnv W) x (hs.setSws x' p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, W.keptGeom_trans h5 (hs.geomSw_set _ p)⟩

/-! ### The table of the heads that come back -/

/-- The table's words in an image. -/
def hots (x : KImg (KView.withEnv W)) : List (BitVec 64) := hs.hot x.kept

/-- The image with other words in the table. -/
def setHots (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : KImg (KView.withEnv W) := { x with kept := hs.setHot x.kept ws }

/-- The image's cells without the table. -/
def kRestH (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp :=
  StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hs.restH S B x.kept

/-- **The image's cells are the rest beside the table.** -/
theorem kcells_hot (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = (hs.kRestH S B x ∗ (hotAt S ↦₆₄* hs.hots x)) := by
  show (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ W.keptCells S B x.kept) = _
  have e : W.keptCells S B x.kept = (hs.restH S B x.kept ∗ (hotAt S ↦₆₄* hs.hot x.kept)) := hs.cellsH S B x.kept
  rw [e]
  simp only [kRestH, hots, sepConj_assoc]

theorem hots_setHots (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : hs.hots (hs.setHots x ws) = ws := hs.hot_set _ _

theorem kRestH_setHots (S B : BitVec 64) (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : hs.kRestH S B (hs.setHots x ws) = hs.kRestH S B x :=
  congrArg (fun z => (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ z : SepProp)) (hs.restH_set S B x.kept _)

/-- The image's cells behind a write into the table. -/
theorem kcells_setHots (S B : BitVec 64) (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) :
    KCells (KView.withEnv W) S B (hs.setHots x ws) = (hs.kRestH S B x ∗ (hotAt S ↦₆₄* ws)) := by
  rw [hs.kcells_hot, hs.kRestH_setHots, hs.hots_setHots]

/-- The state's words are the image's, 4,096 of them; the upper half of each is a count below 16 or a node. -/
theorem krep_hots {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) :
    (σ.hm.hot = hs.hots x ∧ (hs.hots x).length = 4096) ∧ ConLecheX86.Hand.Kept.FrAsk.HotLive σ := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact hs.ok_hot h5

/-- **The image with other words in the table stands for the state with those.** -/
theorem krep_setHots {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} {ws : List (BitVec 64)} (h : KRep (KView.withEnv W) fe x σ)
    (hl : ws.length = (hs.hots x).length) (hv : ∀ y ∈ ws, y.toNat / 2 ^ 32 < 16 ∨ (σ.store.viewE? (y.toNat / 2 ^ 32)).isSome = true) :
    KRep (KView.withEnv W) fe (hs.setHots x ws) { σ with hm := { σ.hm with hot := ws } } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, hs.ok_setHot h5 hl hv⟩

/-- The access facts with other words in the table, and the table's own. -/
theorem kacc_setHots {S B : BitVec 64} {x : KImg (KView.withEnv W)} {ws : List (BitVec 64)} (hl : ws.length = (hs.hots x).length)
    (ha : KAcc (KView.withEnv W) S B x) : KAcc (KView.withEnv W) S B (hs.setHots x ws) ∧ WrOK (hotAt S) (8 * (hs.hots x).length) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  exact ⟨⟨h1, h2, h3, h4, hs.accH_set h5 hl⟩, hs.accH h5⟩

/-- The place is the same with other words in the table. -/
theorem kgeom_setHots {x x' : KImg (KView.withEnv W)} {ws : List (BitVec 64)} (h : KGeom (KView.withEnv W) x x') (hl : ws.length = (hs.hots x').length) :
    KGeom (KView.withEnv W) x (hs.setHots x' ws) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, W.keptGeom_trans h5 (hs.geomH_set hl)⟩

/-! ### The six do not touch each other -/

end KView.Stk

end ConLecheX86.F2.Prove.F7
