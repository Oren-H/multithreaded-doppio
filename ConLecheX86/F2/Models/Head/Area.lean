module

public import ConLecheX86.M3k.Model
public import ConLecheX86.F2.Models.Head.Run
import ConLeche.Verify.Cached.OpsC
public import ConLecheX86.F2.Models.Head.State

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Link

structure Area where
  hp : List (BitVec 32)
  rc : List (BitVec 32)
  nx : Nat

namespace Area

def nSlots : Nat := 1024
def recLo : Nat := 8320
def recHi : Nat := 24848

/-- The byte offset of the slot `i`, and the slot at a byte offset. -/
def off (i : Nat) : Nat := 128 + 4 * i
def ix (o : Nat) : Nat := (o - 128) / 4

def h (A : Area) (i : Nat) : Handle := (A.hp.getD i 0#32).toNat
def p (A : Area) (i : Nat) : Nat := (A.hp.getD (nSlots + i) 0#32).toNat

def r (A : Area) (o k : Nat) : Nat := (A.rc.getD ((o - recLo) / 4 + k) 0#32).toNat
def rt (A : Area) (o : Nat) : Handle := A.r o 0
def rtop (A : Area) (o : Nat) : Nat := A.r o 1
def rh (A : Area) (o : Nat) : Handle := A.r o 2
def rl (A : Area) (o : Nat) : Handle := A.r o 3

/-- Write a slot's first word, its second word. -/
def setH (A : Area) (i : Nat) (v : Nat) : Area := { A with hp := A.hp.set i (BitVec.ofNat 32 v) }
def setP (A : Area) (i : Nat) (v : Nat) : Area := { A with hp := A.hp.set (nSlots + i) (BitVec.ofNat 32 v) }

/-- The slot `j`'s two words into the slot `i`. -/
def copy (A : Area) (i j : Nat) : Area := (A.setH i (A.h j)).setP i (A.p j)

def setR (A : Area) (o k : Nat) (v : Nat) : Area := { A with rc := A.rc.set ((o - recLo) / 4 + k) (BitVec.ofNat 32 v) }

/-- **A new record** for the term `t` under the environment with the top `e`, its levels still to come from `L` (`0`: none), at the next place. -/
def newRec (A : Area) (t : Handle) (e : Nat) (L : Handle) : Area :=
  { (((A.setR A.nx 0 t).setR A.nx 1 (off e)).setR A.nx 2 0).setR A.nx 3 L with nx := A.nx + 16 }

/-- Room for one more record. -/
def room (A : Area) : Bool := decide (A.nx ≤ recHi)

/-- The word lists have their lengths; the next place is one of a record. -/
structure Wf (A : Area) : Prop where
  hp : A.hp.length = 2048
  rc : A.rc.length = 4140
  lo : recLo ≤ A.nx
  hi : A.nx ≤ recHi + 16
  al : A.nx % 16 = 0

end Area

/-! ## What the words stand for -/

def LvR (st : Store) (env : Env) (L : Handle) (T T' : Expr) : Prop :=
  (L = 0 ∧ T' = T) ∨ (L ≠ 0 ∧ ∃ K us cv v hint, st.decodeE L = some (.const K us) ∧ env.find? K = some (.defnInfo cv v hint) ∧
    us.length = cv.levelParams.length ∧ T' = T.instantiateLevelParams cv.levelParams us)

/-- The place `o` is one of a record that has been made. -/
structure Area.Made (A : Area) (o : Nat) : Prop where
  lo : Area.recLo ≤ o
  hi : o + 16 ≤ A.nx
  al : o % 16 = 0

section Rel

variable (Gd : Nat → Expr → Prop) (Lv : Store → Handle → Expr → Expr → Prop)

mutual
/-- **The term a slot stands for.** `lo` bounds from below the slots of every environment a record of it names; `bt` and `hi` bound the
place of its record, `bt` those of all records it leads to. -/
inductive SlotR (st : Store) (A : Area) (lo bt : Nat) : Nat → Nat → Expr → Prop
  | node {hi i : Nat} {X : Expr} : i < Area.nSlots → A.h i ≠ 0 → st.decodeE (A.h i) = some X → Gd 0 X → SlotR st A lo bt hi i X
  | rcd {hi i : Nat} {X : Expr} : i < Area.nSlots → A.h i = 0 → bt ≤ A.p i → A.p i < hi → RecR st A lo bt (A.p i) X → SlotR st A lo bt hi i X
/-- **The term a record stands for**: its term, with its levels, under its environment, whose slots name earlier records only; its handle, once built, is
that term's. -/
inductive RecR (st : Store) (A : Area) (lo bt : Nat) : Nat → Expr → Prop
  | mk {o e : Nat} {T T' : Expr} {V : List Expr} : A.Made o → st.decodeE (A.rt o) = some T → st.lbr (A.rt o) < satLbr → Lv st (A.rl o) T T' →
      A.rtop o = Area.off e → EnvR st A lo bt o e V → Gd V.length T' →
      (A.rh o ≠ 0 → st.decodeE (A.rh o) = some (T'.instantiateList V)) → RecR st A lo bt o (T'.instantiateList V)
/-- **The values under the top `e`**, the variable 0's first, as many as wanted. -/
inductive EnvR (st : Store) (A : Area) (lo bt : Nat) : Nat → Nat → List Expr → Prop
  | nil {hi e : Nat} : EnvR st A lo bt hi e []
  | cons {hi e' e : Nat} {X : Expr} {V : List Expr} : e' = e + 1 → lo ≤ e → SlotR st A lo bt hi e X → EnvR st A lo bt hi e V → EnvR st A lo bt hi e' (X :: V)
end

/-- **The arguments** at `a .. sb - 1`. -/
inductive ArgsR (st : Store) (A : Area) (lo bt hi sb : Nat) : Nat → List Expr → Prop
  | nil : ArgsR st A lo bt hi sb sb []
  | cons {a : Nat} {X : Expr} {S : List Expr} : a < sb → SlotR Gd Lv st A lo bt hi a X → ArgsR st A lo bt hi sb (a + 1) S → ArgsR st A lo bt hi sb a (X :: S)

/-- **The state the words stand for**: the head `t` with its levels still to come from `L`, under the environment with the top `e`, the arguments from `a` to `sb`, no record below the place `bt`. -/
structure StateR (st : Store) (A : Area) (bt : Nat) (t L : Handle) (e a sb : Nat) (s : TState) : Prop where
  head : ∃ T, st.decodeE t = some T ∧ st.lbr t < satLbr ∧ Lv st L T s.T
  bound : Gd s.V.length s.T
  vals : EnvR Gd Lv st A sb bt A.nx e s.V
  args : ArgsR Gd Lv st A sb bt A.nx sb a s.A

end Rel

/-! ## The relations under growth of the store, a lower bound, and the writes -/

theorem LvR.ext {env : Env} {st st' : Store} (hx : st.Ext st') {L : Handle} {T T' : Expr} (h : LvR st env L T T') : LvR st' env L T T' := by
  rcases h with h | ⟨h0, K, us, cv, v, hint, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨h0, K, us, cv, v, hint, decodeE_ext hx h1, h2⟩

/-- The stored range of a term stays when the store grows. -/
theorem lbr_ext {st st' : Store} (hx : st.Ext st') {h : Handle} {X : Expr} (hd : st.decodeE h = some X) : st'.lbr h = st.lbr h := by
  obtain ⟨v, hv⟩ : ∃ v, st.viewE? h = some v := by
    rw [Store.decodeE.eq_def] at hd
    cases hv : st.viewE? h with
    | none => rw [hv] at hd; simp at hd
    | some v => exact ⟨v, rfl⟩
  cases hn : st.nodes[h]? with
  | none => simp [Store.viewE?, Store.node?, hn] at hv
  | some ent => simp only [Store.lbr, Store.hdrD, Store.hdr?, hn, hx.nodes h ent hn]

section Laws

variable {Gd : Nat → Expr → Prop} {Lv : Store → Handle → Expr → Expr → Prop} {st : Store} {A : Area} {lo bt hi : Nat}

/-- What the laws ask of `Gd`: values put in for all the variables leave a term without one. -/
def GdInst (Gd : Nat → Expr → Prop) : Prop := ∀ (V : List Expr) (T : Expr), (∀ v ∈ V, Gd 0 v) → Gd V.length T → Gd 0 (T.instantiateList V)

/-- What the laws ask of `Lv`: it survives the store's growth. -/
def LvExt (Lv : Store → Handle → Expr → Expr → Prop) : Prop := ∀ (st st' : Store) (L : Handle) (T T' : Expr), st.Ext st' → Lv st L T T' → Lv st' L T T'

theorem gdInst_good (d : Nat) : GdInst (Good d) := fun _ _ hV h => Good.inst0 hV h

theorem lvExt_lvR (env : Env) : LvExt (fun st => LvR st env) := fun _ _ _ _ _ hx h => h.ext hx

/-- What a slot stands for has no loose variable. -/
theorem SlotR.good (hG : GdInst Gd) {i : Nat} {X : Expr} (h : SlotR Gd Lv st A lo bt hi i X) : Gd 0 X :=
  SlotR.rec (motive_1 := fun _ _ X _ => Gd 0 X) (motive_2 := fun _ X _ => Gd 0 X) (motive_3 := fun _ _ V _ => ∀ v ∈ V, Gd 0 v)
    (fun _ _ _ hg => hg) (fun _ _ _ _ _ ih => ih) (fun _ _ _ _ _ _ hg _ ih => hG _ _ ih hg) (fun _ hv => absurd hv (by simp))
    (fun _ _ _ _ ih ihE v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ih
      · exact ihE v hv) h

theorem RecR.good (hG : GdInst Gd) {o : Nat} {X : Expr} (h : RecR Gd Lv st A lo bt o X) : Gd 0 X :=
  RecR.rec (motive_1 := fun _ _ X _ => Gd 0 X) (motive_2 := fun _ X _ => Gd 0 X) (motive_3 := fun _ _ V _ => ∀ v ∈ V, Gd 0 v)
    (fun _ _ _ hg => hg) (fun _ _ _ _ _ ih => ih) (fun _ _ _ _ _ _ hg _ ih => hG _ _ ih hg) (fun _ hv => absurd hv (by simp))
    (fun _ _ _ _ ih ihE v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ih
      · exact ihE v hv) h

theorem EnvR.good (hG : GdInst Gd) {e : Nat} {V : List Expr} (h : EnvR Gd Lv st A lo bt hi e V) : ∀ v ∈ V, Gd 0 v :=
  EnvR.rec (motive_1 := fun _ _ X _ => Gd 0 X) (motive_2 := fun _ X _ => Gd 0 X) (motive_3 := fun _ _ V _ => ∀ v ∈ V, Gd 0 v)
    (fun _ _ _ hg => hg) (fun _ _ _ _ _ ih => ih) (fun _ _ _ _ _ _ hg _ ih => hG _ _ ih hg) (fun _ hv => absurd hv (by simp))
    (fun _ _ _ _ ih ihE v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ih
      · exact ihE v hv) h

/-- **What a step of the words must keep for the readings at `lo` to stay**: the store grows; the terms, tops and levels of the records made stay, and the
places that the slots name; a record or a slot that has been built meanwhile is built to what it stood for. The slots spoken of are those at or above `lo`,
and those in `P` (the arguments). -/
structure Keep (Gd : Nat → Expr → Prop) (Lv : Store → Handle → Expr → Expr → Prop) (st : Store) (A : Area) (lo : Nat) (P : Nat → Prop) (st' : Store)
    (A' : Area) : Prop where
  ext : st.Ext st'
  made : ∀ {o}, A.Made o → A'.Made o
  rt : ∀ {o}, A.Made o → A'.rt o = A.rt o
  rtop : ∀ {o}, A.Made o → A'.rtop o = A.rtop o
  rl : ∀ {o}, A.Made o → A'.rl o = A.rl o
  rh : ∀ {bt o X}, RecR Gd Lv st A lo bt o X → A'.rh o = A.rh o ∨ st'.decodeE (A'.rh o) = some X
  h : ∀ {bt hi i X}, lo ≤ i ∨ P i → SlotR Gd Lv st A lo bt hi i X → A'.h i = A.h i ∨ (A'.h i ≠ 0 ∧ st'.decodeE (A'.h i) = some X)
  p : ∀ {bt hi i X}, lo ≤ i ∨ P i → SlotR Gd Lv st A lo bt hi i X → A.h i = 0 → A'.h i = 0 → A'.p i = A.p i

section
variable {st' : Store} {A' : Area} {P : Nat → Prop}

private theorem keep_node (k : Keep Gd Lv st A lo P st' A') {i : Nat} {X : Expr} (hn : i < Area.nSlots) (h0 : A.h i ≠ 0) (h1 : st.decodeE (A.h i) = some X)
    (hg : Gd 0 X) (hP : lo ≤ i ∨ P i) : SlotR Gd Lv st' A' lo bt hi i X := by
  rcases k.h (bt := bt) (hi := hi) hP (.node hn h0 h1 hg) with e | ⟨e0, e1⟩
  · exact .node hn (by rw [e]; exact h0) (by rw [e]; exact decodeE_ext k.ext h1) hg
  · exact .node hn e0 e1 hg

private theorem keep_rcd (hG : GdInst Gd) (k : Keep Gd Lv st A lo P st' A') {i : Nat} {X : Expr} (hn : i < Area.nSlots) (h0 : A.h i = 0) (hq : bt ≤ A.p i) (hp : A.p i < hi) (hr : RecR Gd Lv st A lo bt (A.p i) X)
    (ih : RecR Gd Lv st' A' lo bt (A.p i) X) (hP : lo ≤ i ∨ P i) : SlotR Gd Lv st' A' lo bt hi i X := by
  rcases k.h hP (.rcd hn h0 hq hp hr) with e | ⟨e0, e1⟩
  · have ep := k.p hP (.rcd hn h0 hq hp hr) h0 (by rw [e]; exact h0)
    exact .rcd hn (by rw [e]; exact h0) (by rw [ep]; exact hq) (by rw [ep]; exact hp) (by rw [ep]; exact ih)
  · exact .node hn e0 e1 (hr.good hG)

private theorem keep_mk (hL : LvExt Lv) (k : Keep Gd Lv st A lo P st' A') {o e : Nat} {T T' : Expr} {V : List Expr} (hm : A.Made o)
    (h1 : st.decodeE (A.rt o) = some T) (hs : st.lbr (A.rt o) < satLbr) (h2 : Lv st (A.rl o) T T') (h3 : A.rtop o = Area.off e) (hV : EnvR Gd Lv st A lo bt o e V) (hg : Gd V.length T')
    (hb : A.rh o ≠ 0 → st.decodeE (A.rh o) = some (T'.instantiateList V)) (ih : EnvR Gd Lv st' A' lo bt o e V) :
    RecR Gd Lv st' A' lo bt o (T'.instantiateList V) := by
  refine .mk (T := T) (k.made hm) (by rw [k.rt hm]; exact decodeE_ext k.ext h1)
    (by rw [k.rt hm, lbr_ext k.ext h1]; exact hs) (by rw [k.rl hm]; exact hL _ _ _ _ _ k.ext h2)
    (by rw [k.rtop hm]; exact h3) ih hg (fun h0 => ?_)
  rcases k.rh (.mk hm h1 hs h2 h3 hV hg hb) with e | e
  · rw [e] at h0 ⊢; exact decodeE_ext k.ext (hb h0)
  · exact e

/-- **A slot keeps what it stands for.** -/
theorem SlotR.keep (hG : GdInst Gd) (hL : LvExt Lv) (k : Keep Gd Lv st A lo P st' A') {i : Nat} {X : Expr} (hP : lo ≤ i ∨ P i)
    (h : SlotR Gd Lv st A lo bt hi i X) : SlotR Gd Lv st' A' lo bt hi i X :=
  SlotR.rec (motive_1 := fun hi i X _ => lo ≤ i ∨ P i → SlotR Gd Lv st' A' lo bt hi i X) (motive_2 := fun o X _ => RecR Gd Lv st' A' lo bt o X)
    (motive_3 := fun hi e V _ => EnvR Gd Lv st' A' lo bt hi e V)
    (fun hn h0 h1 hg hP => keep_node k hn h0 h1 hg hP) (fun hn h0 hq hp hr ih hP => keep_rcd hG k hn h0 hq hp hr ih hP)
    (fun hm h1 h0 h2 h3 hV hg hb ih => keep_mk hL k hm h1 h0 h2 h3 hV hg hb ih) .nil (fun he hl _ _ ih ihE => .cons he hl (ih (.inl hl)) ihE) h hP

/-- **A record keeps what it stands for.** -/
theorem RecR.keep (hG : GdInst Gd) (hL : LvExt Lv) (k : Keep Gd Lv st A lo P st' A') {o : Nat} {X : Expr} (h : RecR Gd Lv st A lo bt o X) :
    RecR Gd Lv st' A' lo bt o X :=
  RecR.rec (motive_1 := fun hi i X _ => lo ≤ i ∨ P i → SlotR Gd Lv st' A' lo bt hi i X) (motive_2 := fun o X _ => RecR Gd Lv st' A' lo bt o X)
    (motive_3 := fun hi e V _ => EnvR Gd Lv st' A' lo bt hi e V)
    (fun hn h0 h1 hg hP => keep_node k hn h0 h1 hg hP) (fun hn h0 hq hp hr ih hP => keep_rcd hG k hn h0 hq hp hr ih hP)
    (fun hm h1 h0 h2 h3 hV hg hb ih => keep_mk hL k hm h1 h0 h2 h3 hV hg hb ih) .nil (fun he hl _ _ ih ihE => .cons he hl (ih (.inl hl)) ihE) h

/-- **An environment keeps its values.** -/
theorem EnvR.keep (hG : GdInst Gd) (hL : LvExt Lv) (k : Keep Gd Lv st A lo P st' A') {e : Nat} {V : List Expr} (h : EnvR Gd Lv st A lo bt hi e V) :
    EnvR Gd Lv st' A' lo bt hi e V :=
  EnvR.rec (motive_1 := fun hi i X _ => lo ≤ i ∨ P i → SlotR Gd Lv st' A' lo bt hi i X) (motive_2 := fun o X _ => RecR Gd Lv st' A' lo bt o X)
    (motive_3 := fun hi e V _ => EnvR Gd Lv st' A' lo bt hi e V)
    (fun hn h0 h1 hg hP => keep_node k hn h0 h1 hg hP) (fun hn h0 hq hp hr ih hP => keep_rcd hG k hn h0 hq hp hr ih hP)
    (fun hm h1 h0 h2 h3 hV hg hb ih => keep_mk hL k hm h1 h0 h2 h3 hV hg hb ih) .nil (fun he hl _ _ ih ihE => .cons he hl (ih (.inl hl)) ihE) h

theorem ArgsR.keep (hG : GdInst Gd) (hL : LvExt Lv) (k : Keep Gd Lv st A lo P st' A') {sb a : Nat} {S : List Expr} (hP : ∀ i, a ≤ i → i < sb → lo ≤ i ∨ P i)
    (h : ArgsR Gd Lv st A lo bt hi sb a S) : ArgsR Gd Lv st' A' lo bt hi sb a S := by
  induction h with
  | nil => exact .nil
  | cons hlt hs _ ih => exact .cons hlt (hs.keep hG hL k (hP _ (Nat.le_refl _) hlt)) (ih (fun i h1 h2 => hP i (by omega) h2))

end

/-- The bound may fall. -/
theorem SlotR.mono {lo' : Nat} (hl : lo' ≤ lo) {i : Nat} {X : Expr} (h : SlotR Gd Lv st A lo bt hi i X) : SlotR Gd Lv st A lo' bt hi i X :=
  SlotR.rec (motive_1 := fun hi i X _ => SlotR Gd Lv st A lo' bt hi i X) (motive_2 := fun o X _ => RecR Gd Lv st A lo' bt o X)
    (motive_3 := fun hi e V _ => EnvR Gd Lv st A lo' bt hi e V) (fun hn h0 h1 hg => .node hn h0 h1 hg) (fun hn h0 hq hp _ ih => .rcd hn h0 hq hp ih)
    (fun hm h1 h0 h2 h3 _ hg hb ih => .mk hm h1 h0 h2 h3 ih hg hb) .nil (fun he h _ _ ih ihE => .cons he (Nat.le_trans hl h) ih ihE) h

theorem EnvR.mono {lo' : Nat} (hl : lo' ≤ lo) {e : Nat} {V : List Expr} (h : EnvR Gd Lv st A lo bt hi e V) : EnvR Gd Lv st A lo' bt hi e V :=
  EnvR.rec (motive_1 := fun hi i X _ => SlotR Gd Lv st A lo' bt hi i X) (motive_2 := fun o X _ => RecR Gd Lv st A lo' bt o X)
    (motive_3 := fun hi e V _ => EnvR Gd Lv st A lo' bt hi e V) (fun hn h0 h1 hg => .node hn h0 h1 hg) (fun hn h0 hq hp _ ih => .rcd hn h0 hq hp ih)
    (fun hm h1 h0 h2 h3 _ hg hb ih => .mk hm h1 h0 h2 h3 ih hg hb) .nil (fun he h _ _ ih ihE => .cons he (Nat.le_trans hl h) ih ihE) h

theorem RecR.mono {lo' : Nat} (hl : lo' ≤ lo) {o : Nat} {X : Expr} (h : RecR Gd Lv st A lo bt o X) : RecR Gd Lv st A lo' bt o X := by
  obtain ⟨hm, h1, h0, h2, h3, hV, hg, hb⟩ := h
  exact .mk hm h1 h0 h2 h3 (hV.mono hl) hg hb

/-- The lower bound of the places may fall. -/
theorem SlotR.monoBt {bt' : Nat} (hl : bt' ≤ bt) {i : Nat} {X : Expr} (h : SlotR Gd Lv st A lo bt hi i X) : SlotR Gd Lv st A lo bt' hi i X :=
  SlotR.rec (motive_1 := fun hi i X _ => SlotR Gd Lv st A lo bt' hi i X) (motive_2 := fun o X _ => RecR Gd Lv st A lo bt' o X)
    (motive_3 := fun hi e V _ => EnvR Gd Lv st A lo bt' hi e V) (fun hn h0 h1 hg => .node hn h0 h1 hg)
    (fun hn h0 hq hp _ ih => .rcd hn h0 (Nat.le_trans hl hq) hp ih) (fun hm h1 h0 h2 h3 _ hg hb ih => .mk hm h1 h0 h2 h3 ih hg hb) .nil
    (fun he h _ _ ih ihE => .cons he h ih ihE) h

theorem EnvR.monoBt {bt' : Nat} (hl : bt' ≤ bt) {V : List Expr} : ∀ {e : Nat}, EnvR Gd Lv st A lo bt hi e V → EnvR Gd Lv st A lo bt' hi e V := by
  induction V with
  | nil => intro e _; exact .nil
  | cons Y V ih => intro e h; cases h with | cons he h1 hs hE => exact .cons he h1 (hs.monoBt hl) (ih hE)

theorem ArgsR.monoBt {bt' : Nat} (hl : bt' ≤ bt) {sb a : Nat} {S : List Expr} (h : ArgsR Gd Lv st A lo bt hi sb a S) : ArgsR Gd Lv st A lo bt' hi sb a S := by
  induction h with
  | nil => exact .nil
  | cons hlt hs _ ih => exact .cons hlt (hs.monoBt hl) ih

/-- The bound of the records may rise. -/
theorem SlotR.monoHi {hi' : Nat} (hl : hi ≤ hi') {i : Nat} {X : Expr} (h : SlotR Gd Lv st A lo bt hi i X) : SlotR Gd Lv st A lo bt hi' i X := by
  cases h with
  | node hn h0 h1 hg => exact .node hn h0 h1 hg
  | rcd hn h0 hq hp hr => exact .rcd hn h0 hq (by omega) hr

theorem EnvR.monoHi {hi' : Nat} (hl : hi ≤ hi') {V : List Expr} : ∀ {e : Nat}, EnvR Gd Lv st A lo bt hi e V → EnvR Gd Lv st A lo bt hi' e V := by
  induction V with
  | nil => intro e _; exact .nil
  | cons Y V ih => intro e h; cases h with | cons he h1 hs hE => exact .cons he h1 (hs.monoHi hl) (ih hE)

theorem ArgsR.monoHi {hi' : Nat} (hl : hi ≤ hi') {sb a : Nat} {S : List Expr} (h : ArgsR Gd Lv st A lo bt hi sb a S) : ArgsR Gd Lv st A lo bt hi' sb a S := by
  induction h with
  | nil => exact .nil
  | cons hlt hs _ ih => exact .cons hlt (hs.monoHi hl) ih

/-- A value of the environment stands at its variable's slot. -/
theorem EnvR.get {V : List Expr} : ∀ {e j : Nat} {X : Expr}, EnvR Gd Lv st A lo bt hi e V → V[j]? = some X →
    j < e ∧ lo ≤ e - 1 - j ∧ SlotR Gd Lv st A lo bt hi (e - 1 - j) X := by
  induction V with
  | nil => intro e j X _ hj; simp at hj
  | cons Y V ih =>
    intro e j X h hj
    cases h with
    | cons he hl hs hE =>
      subst he
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        exact ⟨Nat.succ_pos _, by simpa using hl, by simpa using hs⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        obtain ⟨h1, h2, h3⟩ := ih hE hj
        rename_i e
        exact ⟨by omega, by rw [show e + 1 - 1 - (j + 1) = e - 1 - j by omega]; exact h2,
          by rw [show e + 1 - 1 - (j + 1) = e - 1 - j by omega]; exact h3⟩

theorem EnvR.take {V : List Expr} : ∀ {e : Nat} (n : Nat), EnvR Gd Lv st A lo bt hi e V → EnvR Gd Lv st A lo bt hi e (V.take n) := by
  induction V with
  | nil => intro e n _; simp only [List.take_nil]; exact .nil
  | cons Y V ih =>
    intro e n h
    cases n with
    | zero => simp only [List.take_zero]; exact .nil
    | succ n =>
      cases h with
      | cons he hl hs hE => simp only [List.take_succ_cons]; exact .cons he hl hs (ih n hE)

/-- An environment does not reach below the bound. -/
theorem EnvR.length_le {V : List Expr} : ∀ {e : Nat}, EnvR Gd Lv st A lo bt hi e V → V ≠ [] → V.length + lo ≤ e := by
  induction V with
  | nil => intro e _ h; exact absurd rfl h
  | cons Y V ih =>
    intro e h _
    cases h with
    | cons he hl hs hE =>
      rcases V with _ | ⟨Z, V⟩
      · simp only [List.length_cons, List.length_nil]; omega
      · have := ih hE (by simp); simp only [List.length_cons] at this ⊢; omega

/-! ## The words after a write -/

theorem Area.ix_off (e : Nat) : Area.ix (Area.off e) = e := by simp only [Area.ix, Area.off]; omega

theorem getD_set_u32 (l : List (BitVec 32)) (i j : Nat) (v : BitVec 32) :
    (l.set i v).getD j 0#32 = if i = j ∧ i < l.length then v else l.getD j 0#32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases h' : i < l.length
    · simp [h']
    · simp [h', List.getElem?_eq_none (Nat.le_of_not_lt h')]
  · simp [h]

theorem Area.h_setH (hw : A.Wf) {i j v : Nat} (hi : i < Area.nSlots) (hv : v < 2 ^ 32) : (A.setH i v).h j = if i = j then v else A.h j := by
  have hl : i < A.hp.length := by rw [hw.hp]; simp only [Area.nSlots] at hi; omega
  simp only [Area.h, Area.setH, getD_set_u32, hl, and_true]
  by_cases h : i = j <;> simp [h, Nat.mod_eq_of_lt hv]

theorem Area.p_setH {i j v : Nat} (hi : i < Area.nSlots) : (A.setH i v).p j = A.p j := by
  simp only [Area.p, Area.setH, getD_set_u32]
  rw [ite_eq_right (by omega)]

theorem Area.h_setP {i j v : Nat} (hj : j < Area.nSlots) : (A.setP i v).h j = A.h j := by
  simp only [Area.h, Area.setP, getD_set_u32]
  rw [ite_eq_right (by omega)]

theorem Area.p_setP (hw : A.Wf) {i j v : Nat} (hi : i < Area.nSlots) (hv : v < 2 ^ 32) : (A.setP i v).p j = if i = j then v else A.p j := by
  have hl : Area.nSlots + i < A.hp.length := by rw [hw.hp]; simp only [Area.nSlots] at hi ⊢; omega
  simp only [Area.p, Area.setP, getD_set_u32, hl, and_true, Nat.add_left_cancel_iff]
  by_cases h : i = j <;> simp [h, Nat.mod_eq_of_lt hv]

theorem Area.Wf.setH (hw : A.Wf) (i v : Nat) : (A.setH i v).Wf := ⟨by simp only [Area.setH, List.length_set]; exact hw.hp, hw.rc, hw.lo, hw.hi, hw.al⟩

theorem Area.Wf.setP (hw : A.Wf) (i v : Nat) : (A.setP i v).Wf := ⟨by simp only [Area.setP, List.length_set]; exact hw.hp, hw.rc, hw.lo, hw.hi, hw.al⟩

theorem Area.Wf.setR (hw : A.Wf) (o k v : Nat) : (A.setR o k v).Wf := ⟨hw.hp, by simp only [Area.setR, List.length_set]; exact hw.rc, hw.lo, hw.hi, hw.al⟩

theorem Area.r_setR (hw : A.Wf) {o o' k k' v : Nat} (ho : Area.recLo ≤ o) (hh : o ≤ Area.recHi) (ha : o % 16 = 0) (ho' : Area.recLo ≤ o') (ha' : o' % 16 = 0)
    (hk : k < 4) (hk' : k' < 4) (hv : v < 2 ^ 32) : (A.setR o k v).r o' k' = if o = o' ∧ k = k' then v else A.r o' k' := by
  have hl : (o - Area.recLo) / 4 + k < A.rc.length := by rw [hw.rc]; simp only [Area.recLo, Area.recHi] at ho hh ⊢; omega
  have hq : (o - Area.recLo) / 4 + k = (o' - Area.recLo) / 4 + k' ↔ o = o' ∧ k = k' := by
    simp only [Area.recLo] at ho ho' ⊢; omega
  simp only [Area.r, Area.setR, getD_set_u32, hl, and_true, hq]
  by_cases h : o = o' ∧ k = k' <;> simp [h, Nat.mod_eq_of_lt hv]

theorem ne_of_below {i j : Nat} {P : Nat → Prop} (hj : lo ≤ j ∨ P j) (hi : i < lo) (hP : ∀ j, P j → j ≠ i) : ¬ i = j := by
  intro h
  subst h
  rcases hj with h | h
  · omega
  · exact hP _ h rfl

/-- A slot below the bound may be written. -/
theorem Keep.setH (hw : A.Wf) {i v : Nat} {P : Nat → Prop} (hi : i < lo) (hin : i < Area.nSlots) (hv : v < 2 ^ 32) (hP : ∀ j, P j → j ≠ i) :
    Keep Gd Lv st A lo P st (A.setH i v) where
  ext := Store.Ext.refl _
  made := fun h => ⟨h.lo, h.hi, h.al⟩
  rt := fun _ => rfl
  rtop := fun _ => rfl
  rl := fun _ => rfl
  rh := fun _ => .inl rfl
  h := fun {_ _ j _} hj _ => .inl (by rw [Area.h_setH hw hin hv, ite_eq_right (ne_of_below hj hi hP)])
  p := fun _ _ _ _ => Area.p_setH hin

theorem Keep.setP (hw : A.Wf) {i v : Nat} {P : Nat → Prop} (hi : i < lo) (hin : i < Area.nSlots) (hv : v < 2 ^ 32) (hP : ∀ j, P j → j ≠ i) :
    Keep Gd Lv st A lo P st (A.setP i v) where
  ext := Store.Ext.refl _
  made := fun h => ⟨h.lo, h.hi, h.al⟩
  rt := fun _ => rfl
  rtop := fun _ => rfl
  rl := fun _ => rfl
  rh := fun _ => .inl rfl
  h := fun {_ _ j _} _ hs => .inl (Area.h_setP (by cases hs <;> assumption))
  p := fun {_ _ j _} hj _ _ _ => by rw [Area.p_setP hw hin hv, ite_eq_right (ne_of_below hj hi hP)]

/-- The next place is not one of a record that has been made. -/
theorem Area.Made.lt {o : Nat} (h : A.Made o) : o < A.nx := by have := h.hi; omega

/-- The words of a record that has been made, after a new one. -/
theorem Area.r_newRec (hw : A.Wf) (hr : A.room = true) {t e L : Nat} {o k : Nat} (ho : A.Made o) (hk : k < 4) (ht : t < 2 ^ 32) (he : Area.off e < 2 ^ 32)
    (hL : L < 2 ^ 32) : (A.newRec t e L).r o k = A.r o k := by
  have hh : A.nx ≤ Area.recHi := by simpa [Area.room] using hr
  have hne : ¬ A.nx = o := by have := ho.lt; omega
  show (((((A.setR A.nx 0 t).setR A.nx 1 (Area.off e)).setR A.nx 2 0).setR A.nx 3 L)).r o k = _
  have w1 := hw.setR A.nx 0 t
  have w2 := w1.setR A.nx 1 (Area.off e)
  have w3 := w2.setR A.nx 2 0
  rw [Area.r_setR w3 hw.lo hh hw.al ho.lo ho.al (by omega) hk hL, Area.r_setR w2 hw.lo hh hw.al ho.lo ho.al (by omega) hk (by omega),
    Area.r_setR w1 hw.lo hh hw.al ho.lo ho.al (by omega) hk he, Area.r_setR hw hw.lo hh hw.al ho.lo ho.al (by omega) hk ht]
  simp only [hne, false_and, ite_false]

/-- The words of the new record. -/
theorem Area.r_newRec_nx (hw : A.Wf) (hr : A.room = true) {t e L : Nat} (ht : t < 2 ^ 32) (he : Area.off e < 2 ^ 32) (hL : L < 2 ^ 32) :
    (A.newRec t e L).rt A.nx = t ∧ (A.newRec t e L).rtop A.nx = Area.off e ∧ (A.newRec t e L).rh A.nx = 0 ∧ (A.newRec t e L).rl A.nx = L := by
  have hh : A.nx ≤ Area.recHi := by simpa [Area.room] using hr
  have w1 := hw.setR A.nx 0 t
  have w2 := w1.setR A.nx 1 (Area.off e)
  have w3 := w2.setR A.nx 2 0
  have key : ∀ k, k < 4 → (A.newRec t e L).r A.nx k = if 3 = k then L else if 2 = k then 0 else if 1 = k then Area.off e else if 0 = k then t else A.r A.nx k := by
    intro k hk
    show (((((A.setR A.nx 0 t).setR A.nx 1 (Area.off e)).setR A.nx 2 0).setR A.nx 3 L)).r A.nx k = _
    rw [Area.r_setR w3 hw.lo hh hw.al hw.lo hw.al (by omega) hk hL, Area.r_setR w2 hw.lo hh hw.al hw.lo hw.al (by omega) hk (by omega),
      Area.r_setR w1 hw.lo hh hw.al hw.lo hw.al (by omega) hk he, Area.r_setR hw hw.lo hh hw.al hw.lo hw.al (by omega) hk ht]
    simp only [true_and]
  exact ⟨by rw [Area.rt, key 0 (by omega)]; rfl, by rw [Area.rtop, key 1 (by omega)]; rfl, by rw [Area.rh, key 2 (by omega)]; rfl,
    by rw [Area.rl, key 3 (by omega)]; rfl⟩

theorem Area.Wf.newRec (hw : A.Wf) (hr : A.room = true) (t e L : Nat) : (A.newRec t e L).Wf := by
  have hh : A.nx ≤ Area.recHi := by simpa [Area.room] using hr
  have w := (((hw.setR A.nx 0 t).setR A.nx 1 (Area.off e)).setR A.nx 2 0).setR A.nx 3 L
  have hl := hw.lo; have ha := hw.al
  exact ⟨w.hp, w.rc, by show _ ≤ A.nx + 16; omega, by show A.nx + 16 ≤ _; omega, by show (A.nx + 16) % 16 = 0; omega⟩

theorem Area.made_newRec (hw : A.Wf) (t e L : Nat) : (A.newRec t e L).Made A.nx := ⟨hw.lo, Nat.le_refl _, hw.al⟩

theorem Keep.newRec (hw : A.Wf) (hr : A.room = true) {t e L : Nat} (ht : t < 2 ^ 32) (he : Area.off e < 2 ^ 32) (hL : L < 2 ^ 32) (P : Nat → Prop) :
    Keep Gd Lv st A lo P st (A.newRec t e L) where
  ext := Store.Ext.refl _
  made := fun h => ⟨h.lo, by have := h.hi; show _ ≤ A.nx + 16; omega, h.al⟩
  rt := fun h => Area.r_newRec hw hr h (by omega) ht he hL
  rtop := fun h => Area.r_newRec hw hr h (by omega) ht he hL
  rl := fun h => Area.r_newRec hw hr h (by omega) ht he hL
  rh := fun h => .inl (Area.r_newRec hw hr (by cases h; assumption) (by omega) ht he hL)
  h := fun _ _ => .inl rfl
  p := fun _ _ _ _ => rfl

/-- **PUSH, what the new record stands for.** -/
theorem RecR.new (hG : GdInst Gd) (hL : LvExt Lv) (hw : A.Wf) (hr : A.room = true) {t e L : Handle} {T T' : Expr} {V : List Expr} (ht : t < 2 ^ 32)
    (he : Area.off e < 2 ^ 32) (hLl : L < 2 ^ 32) (h1 : st.decodeE t = some T) (h0 : st.lbr t < satLbr) (h2 : Lv st L T T')
    (hV : EnvR Gd Lv st A lo bt A.nx e V) (hg : Gd V.length T') :
    RecR Gd Lv st (A.newRec t e L) lo bt A.nx (T'.instantiateList V) := by
  obtain ⟨g1, g2, g3, g4⟩ := Area.r_newRec_nx (A := A) hw hr ht he hLl
  exact .mk (T := T) (Area.made_newRec hw t e L) (by rw [g1]; exact h1) (by rw [g1]; exact h0) (by rw [g4]; exact h2) g2
    (hV.keep hG hL (Keep.newRec hw hr ht he hLl (fun _ => False))) hg (fun h => absurd g3 h)

/-- **FORCE**: a record and the slot that names it are built to the node of what they stand for. -/
theorem Keep.force (hG : GdInst Gd) (hw : A.Wf) {o r : Nat} {X : Expr} (hm : A.Made o) (hr : r < 2 ^ 32) (hX : st.decodeE r = some X)
    (hu : ∀ bt Y, RecR Gd Lv st A lo bt o Y → Y = X) (P : Nat → Prop) : Keep Gd Lv st A lo P st (A.setR o 2 r) where
  ext := Store.Ext.refl _
  made := fun h => ⟨h.lo, h.hi, h.al⟩
  rt := fun h => by
    rw [Area.rt, Area.r_setR hw hm.lo (by have := hm.hi; have := hw.hi; omega) hm.al h.lo h.al (by omega) (by omega) hr, ite_eq_right (by omega)]; rfl
  rtop := fun h => by
    rw [Area.rtop, Area.r_setR hw hm.lo (by have := hm.hi; have := hw.hi; omega) hm.al h.lo h.al (by omega) (by omega) hr, ite_eq_right (by omega)]; rfl
  rl := fun h => by
    rw [Area.rl, Area.r_setR hw hm.lo (by have := hm.hi; have := hw.hi; omega) hm.al h.lo h.al (by omega) (by omega) hr, ite_eq_right (by omega)]; rfl
  rh := fun {_ o' Y} h => by
    have h' : A.Made o' := by cases h; assumption
    rw [Area.rh, Area.r_setR hw hm.lo (by have := hm.hi; have := hw.hi; omega) hm.al h'.lo h'.al (by omega) (by omega) hr]
    by_cases ho : o = o'
    · subst ho
      rw [ite_eq_left ⟨rfl, rfl⟩, hu _ _ h]; exact .inr hX
    · rw [ite_eq_right (fun h => ho h.1)]; exact .inl rfl
  h := fun _ _ => .inl rfl
  p := fun _ _ _ _ => rfl

/-- The slot built. -/
theorem Keep.forceSlot (hw : A.Wf) {i r : Nat} {X : Expr} (hin : i < Area.nSlots) (hr : r < 2 ^ 32) (h0 : r ≠ 0) (hX : st.decodeE r = some X)
    (hu : ∀ bt hi Y, SlotR Gd Lv st A lo bt hi i Y → Y = X) (P : Nat → Prop) : Keep Gd Lv st A lo P st (A.setH i r) where
  ext := Store.Ext.refl _
  made := fun h => ⟨h.lo, h.hi, h.al⟩
  rt := fun _ => rfl
  rtop := fun _ => rfl
  rl := fun _ => rfl
  rh := fun _ => .inl rfl
  h := fun {_ _ j Y} _ hs => by
    rw [Area.h_setH hw hin hr]
    by_cases hj : i = j
    · subst hj; rw [ite_eq_left rfl, hu _ _ _ hs]; exact .inr ⟨h0, hX⟩
    · rw [ite_eq_right hj]; exact .inl rfl
  p := fun _ _ _ _ => Area.p_setH hin

/-- **What the laws of this file ask of `Gd` and `Lv`.** -/
structure RelOK (Gd : Nat → Expr → Prop) (Lv : Store → Handle → Expr → Expr → Prop) : Prop where
  inst : GdInst Gd
  ext : LvExt Lv
  bound : ∀ {n : Nat} {X : Expr}, Gd n X → X.looseBVarsBounded n = true
  /-- the levels are one thing -/
  det : ∀ {st : Store} {L : Handle} {T T1 T2 : Expr}, Lv st L T T1 → Lv st L T T2 → T1 = T2
  zero : ∀ {st : Store} {T T' : Expr}, Lv st 0 T T' → T' = T
  /-- levels do not move the variables -/
  range : ∀ {st : Store} {L : Handle} {T T' : Expr}, Lv st L T T' → T'.bvarBound = T.bvarBound

/-- One step after another. -/
theorem Keep.trans (hG : GdInst Gd) (hL : LvExt Lv) {st1 st2 : Store} {A1 A2 : Area} {P : Nat → Prop} (k1 : Keep Gd Lv st A lo P st1 A1)
    (k2 : Keep Gd Lv st1 A1 lo P st2 A2) : Keep Gd Lv st A lo P st2 A2 where
  ext := k1.ext.trans k2.ext
  made := fun h => k2.made (k1.made h)
  rt := fun h => (k2.rt (k1.made h)).trans (k1.rt h)
  rtop := fun h => (k2.rtop (k1.made h)).trans (k1.rtop h)
  rl := fun h => (k2.rl (k1.made h)).trans (k1.rl h)
  rh := fun h => by
    rcases k2.rh (h.keep hG hL k1) with e | e
    · rcases k1.rh h with e' | e'
      · exact .inl (e.trans e')
      · exact .inr (by rw [e]; exact decodeE_ext k2.ext e')
    · exact .inr e
  h := fun hi h => by
    rcases k2.h hi (h.keep hG hL k1 hi) with e | e
    · rcases k1.h hi h with e' | ⟨e0, e'⟩
      · exact .inl (e.trans e')
      · exact .inr (by rw [e]; exact ⟨e0, decodeE_ext k2.ext e'⟩)
    · exact .inr e
  p := fun {bt hi i X} hP h h0 h2 => by
    have h' := h.keep hG hL k1 hP
    have h1 : A1.h i = 0 := by
      rcases k2.h hP h' with e | ⟨e0, _⟩
      · rw [← e]; exact h2
      · exact absurd h2 e0
    exact (k2.p hP h' h1 h2).trans (k1.p hP h h0 h1)

/-- Only the store grows. -/
theorem Keep.ofExt {st' : Store} (hx : st.Ext st') (P : Nat → Prop) : Keep Gd Lv st A lo P st' A where
  ext := hx
  made := fun h => h
  rt := fun _ => rfl
  rtop := fun _ => rfl
  rl := fun _ => rfl
  rh := fun _ => .inl rfl
  h := fun _ _ => .inl rfl
  p := fun _ _ _ _ => rfl

/-- Values behind those that a term's range covers do not matter. -/
theorem inst_take {T : Expr} {V : List Expr} {n : Nat} (hb : T.looseBVarsBounded n = true) : T.instantiateList (V.take n) = T.instantiateList V := by
  by_cases hn : n ≤ V.length
  · have h := Expr.instantiateList_append_of_bounded (vs := V.take n) (ws := V.drop n) (L := n) (by rw [List.length_take]; omega) T 0
      (by rw [Nat.zero_add]; exact hb)
    rw [List.take_append_drop] at h
    exact h.symm
  · rw [List.take_of_length_le (by omega)]

theorem inst_prefix {T : Expr} {V W : List Expr} (hV : T.looseBVarsBounded V.length = true) (hW : T.looseBVarsBounded W.length = true)
    (h : ∀ (j : Nat) (X Y : Expr), V[j]? = some X → W[j]? = some Y → X = Y) : T.instantiateList V = T.instantiateList W := by
  have key : ∀ (V W : List Expr), V.length ≤ W.length → (∀ (j : Nat) (X Y : Expr), V[j]? = some X → W[j]? = some Y → X = Y) → V = W.take V.length := by
    intro V W hl h
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take]
    by_cases hj : j < V.length
    · rw [ite_eq_left hj, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)]
      exact congrArg some (h j _ _ (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem (by omega)))
    · rw [ite_eq_right hj, List.getElem?_eq_none (by omega)]
  rcases Nat.le_total V.length W.length with hl | hl
  · rw [key V W hl h, inst_take hV]
  · rw [key W V hl (fun j X Y h1 h2 => (h j Y X h2 h1).symm), inst_take hW]

/-- **A slot stands for one term.** -/
theorem SlotR.det (hR : RelOK Gd Lv) {i : Nat} {X Y : Expr} {lo' bt' hi' : Nat} (h : SlotR Gd Lv st A lo bt hi i X) (h' : SlotR Gd Lv st A lo' bt' hi' i Y) : X = Y :=
  SlotR.rec (motive_1 := fun _ i X _ => ∀ hi' Y, SlotR Gd Lv st A lo' bt' hi' i Y → X = Y) (motive_2 := fun o X _ => ∀ Y, RecR Gd Lv st A lo' bt' o Y → X = Y)
    (motive_3 := fun _ e V _ => ∀ (hi' e' : Nat) (W : List Expr), e' = e → EnvR Gd Lv st A lo' bt' hi' e' W → ∀ (j : Nat) (X Y : Expr), V[j]? = some X → W[j]? = some Y → X = Y)
    (fun _ h0 h1 _ _ Y h => by
      cases h with
      | node _ _ g1 _ => exact Option.some.inj (h1.symm.trans g1)
      | rcd _ g0 _ _ _ => exact absurd g0 h0)
    (fun _ h0 _ _ _ ih _ Y h => by
      cases h with
      | node _ g0 _ _ => exact absurd h0 g0
      | rcd _ _ _ _ g => exact ih Y g)
    (fun {o e T T' V} _ h1 _ h2 h3 _ hg _ ih Y h => by
      cases h with
      | @mk _ e2 T2 T2' V2 _ g1 _ g2 g3 gV gg _ =>
        obtain rfl : T = T2 := Option.some.inj (h1.symm.trans g1)
        obtain rfl : T' = T2' := hR.det h2 g2
        have he : e2 = e := by rw [← Area.ix_off e2, ← g3, h3, Area.ix_off]
        exact inst_prefix (hR.bound hg) (hR.bound gg) (ih _ e2 V2 he gV))
    (fun _ _ _ _ _ _ _ _ hj _ => by simp at hj)
    (fun {_ e1 e X V} he _ _ _ ih ihE hi' e' W hee h j X' Y' hj hj' => by
      cases h with
      | nil => simp at hj'
      | @cons _ _ e2 X2 V2 he2 _ hs2 hE2 =>
        obtain rfl : e2 = e := by omega
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hj'
          subst hj; subst hj'; exact ih _ _ hs2
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj hj'
          exact ihE _ _ _ rfl hE2 j _ _ hj hj') h _ Y h'

theorem RecR.det (hR : RelOK Gd Lv) {o : Nat} {X Y : Expr} {lo' bt' : Nat} (h : RecR Gd Lv st A lo bt o X) (h' : RecR Gd Lv st A lo' bt' o Y) : X = Y := by
  cases h with
  | @mk _ e T T' V hm h1 h0 h2 h3 hV hg hb =>
    cases h' with
    | @mk _ e2 T2 T2' V2 _ g1 _ g2 g3 gV gg _ =>
      obtain rfl : T = T2 := Option.some.inj (h1.symm.trans g1)
      obtain rfl : T' = T2' := hR.det h2 g2
      obtain rfl : e2 = e := by rw [← Area.ix_off e2, ← g3, h3, Area.ix_off]
      refine inst_prefix (hR.bound hg) (hR.bound gg) (fun j X Y hj hj' => ?_)
      exact (hV.get hj).2.2.det hR (gV.get hj').2.2

end Laws

end ConLecheX86.Link.Head
