import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M3k.Model
import ConLecheX86.Prove.View.RBitsDef

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7

/-! ## The knot's three words of the state block (R0: `S_STACK_LIMIT` 56, `S_FUEL` 64, `S_EAGER` 1240) -/

/-- `S_STACK_LIMIT` (R0 56): the stack guard's limit (`cmpq 56(%r14), %rsp; jb cl_exhausted`). -/
def LimitCell (S lim : BitVec 64) : SepProp := (S + 56#64) ↦₆₄ lim

/-- `S_FUEL` (R0 64): the one fuel word. -/
def FuelCell (S : BitVec 64) (φ : Nat) : SepProp := (S + 64#64) ↦₆₄ BitVec.ofNat 64 φ

def TowerCell (S : BitVec 64) (e : Bool) : SepProp := (S + 1240#64) ↦₆₄ BitVec.ofNat 64 e.toNat

/-- The knot's words: limit, fuel, tower. -/
def KnotWords (S lim : BitVec 64) (φ : Nat) (e : Bool) : SepProp :=
  LimitCell S lim ∗ FuelCell S φ ∗ TowerCell S e

def fuelTop : Nat := 4611686018427387904

theorem fuelTop_eq : fuelTop = knotFuel := rfl

/-- R0 `C_STACK_SLACK`: the bytes kept below the stack limit for the frames of a guarded entry. -/
def cStackSlack : Nat := 1048576

/-! ## Handles and the store step -/

/-- A live expression node (under `Store.WF` it decodes: `decodeE_of_view`). -/
def LiveE (st : Store) (h : Handle) : Prop := (st.viewE? h).isSome

def cacheWords : Node → List Nat
  | .e (.const ..) => [2, 3]
  | .e _ => [2]
  | .l _ => [2]
  | .n _ => [2]
  | _ => []

def StoreStep (st st' : Store) (img img' : StoreImg) : Prop :=
  Grow img img' ∧ (∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → st.nodes[h]? = none →
    ∀ w ∈ cacheWords ent.node, img'.ws.getD (h + w) 0#64 = 0#64) ∧ st'.decl = st.decl ∧
    st'.natRes = st.natRes ∧ st'.strRes = st.strRes ∧ ConLecheX86.Prove.View.StoreStepR st st'

theorem StoreStep.mk' {st st' : Store} {img img' : StoreImg} (hg : Grow img img')
    (hc : ∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → st.nodes[h]? = none →
      ∀ w ∈ cacheWords ent.node, img'.ws.getD (h + w) 0#64 = 0#64)
    (hd : st'.decl = st.decl) (hn : st'.natRes = st.natRes) (hs : st'.strRes = st.strRes)
    (hr : ConLecheX86.Prove.View.StoreStepR st st') :
    StoreStep st st' img img' :=
  ⟨hg, hc, hd, hn, hs, hr⟩

theorem StoreStep.grow {st st' : Store} {img img' : StoreImg} (hs : StoreStep st st' img img') : Grow img img' :=
  hs.1

theorem StoreStep.fresh {st st' : Store} {img img' : StoreImg} (hs : StoreStep st st' img img') :
    ∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → st.nodes[h]? = none →
      ∀ w ∈ cacheWords ent.node, img'.ws.getD (h + w) 0#64 = 0#64 :=
  hs.2.1

/-- The declaration numbers a store step keeps. -/
theorem StoreStep.decl' {st st' : Store} {img img' : StoreImg} (hs : StoreStep st st' img img') :
    st'.decl = st.decl :=
  hs.2.2.1

theorem StoreStep.natRes {st st' : Store} {img img' : StoreImg} (hs : StoreStep st st' img img') :
    st'.natRes = st.natRes :=
  hs.2.2.2.1

theorem StoreStep.strRes {st st' : Store} {img img' : StoreImg} (hs : StoreStep st st' img img') :
    st'.strRes = st.strRes :=
  hs.2.2.2.2.1

/-- The R clause a store step keeps. -/
theorem StoreStep.rbits {st st' : Store} {img img' : StoreImg} (hs : StoreStep st st' img img') :
    ConLecheX86.Prove.View.StoreStepR st st' :=
  hs.2.2.2.2.2

/-- **What a knot call keeps of the store image**: the arena's length and the three hot tables' place and size
(so `StoreAcc` carries over, `StoreAcc.of_geom`), the top only grows. Old words may change: the kept-table puts
write the cache words of old nodes (T1/T2 halves); every other word of an old node is fixed by `ArenaOK` of the
grown store. -/
def Geom (img img' : StoreImg) : Prop :=
  img'.ws.length = img.ws.length ∧ img.top ≤ img'.top ∧
    (img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
      img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg)

/-! ## The view of the reduction state -/

structure KView where
  /-- the store's other tables -/
  T : Tables
  /-- what a knot call keeps of `T`'s image (place and size: its access facts carry over) -/
  tGeom : T.Img → T.Img → Prop
  Env : Type
  envCells : BitVec 64 → BitVec 64 → Env → SepProp
  envOK : EnvV → Store → StoreImg → Env → Prop
  envAcc : BitVec 64 → BitVec 64 → Env → Prop
  /-- the kept tables and memos -/
  Kept : Type
  keptCells : BitVec 64 → BitVec 64 → Kept → SepProp
  /-- EQUAL STATE: every table of `σ` besides the store, at the store image (the T1/T2 halves are in its words) -/
  keptOK : EnvV → StoreImg → Kept → RState → Prop
  keptAcc : BitVec 64 → BitVec 64 → Kept → Prop
  /-- what a knot call keeps of the kept tables' image (place and size) -/
  keptGeom : Kept → Kept → Prop
  hOK : EnvV → Store → List (BitVec 32) → Prop
  /-- the payload words come with `T`'s view -/
  payload : ∀ {st img tv}, T.ok st img tv → PayloadOK st img.ws
  /-- a store step keeps the environment's view, the H area's meaning and the kept tables' view -/
  env_step : ∀ {fe st st' img img' en}, envOK fe st img en → StoreImgOK st img → st.Ext st' →
    StoreStep st st' img img' → envOK fe st' img' en
  h_step : ∀ {fe st st' hs}, hOK fe st hs → st.Ext st' → hOK fe st' hs
  kept_step : ∀ {fe img img' k σ st'}, keptOK fe img k σ → StoreImgOK σ.store img → σ.store.Ext st' →
    StoreStep σ.store st' img img' → keptOK fe img' k { σ with store := st' }
  tGeom_refl : ∀ tv, tGeom tv tv
  tGeom_trans : ∀ {a b c}, tGeom a b → tGeom b c → tGeom a c
  tGeom_acc : ∀ {S a b}, tGeom a b → T.acc S a → T.acc S b
  keptGeom_refl : ∀ k, keptGeom k k
  keptGeom_trans : ∀ {a b c}, keptGeom a b → keptGeom b c → keptGeom a c
  keptGeom_acc : ∀ {S B a b}, keptGeom a b → keptAcc S B a → keptAcc S B b
  envG : Env → Env → Prop := fun _ _ => True
  envG_refl : ∀ e, envG e e := by intro _; trivial
  envG_trans : ∀ {a b c}, envG a b → envG b c → envG a c := by intros; trivial

variable (V : KView)

/-- **The image of the reduction state**: the store, its other tables, the environment, the kept tables,
the H area (u32 cells at `S + 8192`). -/
structure KImg where
  img : StoreImg
  tv : V.T.Img
  env : V.Env
  kept : V.Kept
  hs : List (BitVec 32)

/-- Its cells at `S` (`r14`), `B` (`r15`). -/
def KCells (S B : BitVec 64) (x : KImg V) : SepProp :=
  StoreCells B S x.img ∗ V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ((S + 8192#64) ↦₃₂* x.hs) ∗
    V.keptCells S B x.kept

/-- **The image stands for the model state** (EQUAL STATE): the store, its other tables, the environment at the view
`fe`, the H area, every other table of `σ`. -/
def KRep (fe : EnvV) (x : KImg V) (σ : RState) : Prop :=
  StoreImgOK σ.store x.img ∧ V.T.ok σ.store x.img x.tv ∧ V.envOK fe σ.store x.img x.env ∧
    V.hOK fe σ.store x.hs ∧ V.keptOK fe x.img x.kept σ

/-- **What a knot call keeps of the image**: the store's geometry, `T`'s and the kept tables', the environment's
image and the H area unchanged (read only inside the knot). -/
def KGeom (x x' : KImg V) : Prop :=
  Geom x.img x'.img ∧ V.tGeom x.tv x'.tv ∧ x'.env = x.env ∧ x'.hs = x.hs ∧ V.keptGeom x.kept x'.kept

structure KSig (α β : Type) where
  regs : RState → α → MachineData → Prop
  res : β → RState → MachineData → Prop
  xcells : α → SepProp := fun _ => emp
  xacc : α → Prop := fun _ => True
  need : Nat := 0

/-- The ghost of a call on the knot cycle. -/
structure KArgs (α : Type) where
  S : BitVec 64
  B : BitVec 64
  fe : EnvV
  x : KImg V
  σ : RState
  /-- the value of `S_FUEL` at the call -/
  φ : Nat
  /-- the tower (`S_EAGER`) -/
  e : Bool
  /-- the stack area's lowest byte -/
  lo : BitVec 64
  /-- the stack limit word -/
  lim : BitVec 64
  /-- the function's own arguments -/
  a : α

section Contracts

variable [XHost]

/-- The access facts of the reduction state's bytes. -/
def KAcc (S B : BitVec 64) (x : KImg V) : Prop :=
  StoreAcc B S x.img ∧ V.T.acc S x.tv ∧ V.envAcc S B x.env ∧ RdOK (S + 8192#64) (4 * x.hs.length) ∧
    V.keptAcc S B x.kept

/-- **THE ONE CONTRACT FORM of a function on the knot cycle**, at rank `n`: it computes the model's `m` on the
model state the bytes stand for, or gives up (see the module doc). -/
def rmC {α β : Type} (sig : KSig α β) (m : α → EnvV → Bool → RM β) (n : Nat) : Contract (KArgs V α) where
  pre a t := KCells V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ sig.xcells a.a ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)
  args a t := t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧ sig.regs a.σ a.a t ∧
    KRep V a.fe a.x a.σ ∧ a.φ ≤ n ∧ a.φ ≤ fuelTop ∧ a.lo.toNat + cStackSlack ≤ a.lim.toNat ∧
    a.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post a t s := ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
    ⌜m a.a a.fe a.e a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ⌝ ∗
    (KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ sig.xcells a.a ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := KAcc V a.S a.B a.x ∧ sig.xacc a.a ∧ StackArea a.lo t.regs.rsp.toBitVec

theorem rmC.meets_of_le {α β : Type} {sig : KSig α β} {m : α → EnvV → Bool → RM β} {n n' : Nat} {d : Nat}
    {entry : Int64} (h : (rmC V sig m n).Meets d entry) (hn : n' ≤ n) : (rmC V sig m n').Meets d entry := by
  intro a R ra t hcall hargs hacc hstk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hargs
  exact h a R ra t hcall ⟨h1, h2, h3, h4, Nat.le_trans h5 hn, h6, h7, h8⟩ hacc hstk

end Contracts

/-! ## The return registers -/

def resH (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ LiveE σ'.store v

/-- A `Bool` answer: `rax` is 0 or 1 (`eax` written, so the high half is 0). -/
def resB (v : Bool) (_ : RState) (s : MachineData) : Prop := s.regs.rax.toBitVec.toNat = v.toNat

/-! ## The arguments of the five entries -/

/-- `whnf_core(rdi e, rsi cheap, rdx d)` and `infer(rdi e, rsi io, rdx d)`: a handle, a flag, the depth. -/
structure HFD where
  i : Handle
  f : Bool
  d : Nat

/-- `whnf(rdi e, rsi d)`: a handle, the depth. -/
structure HD where
  i : Handle
  d : Nat

/-- `defeq(rdi a, rsi b, rdx d)`, `defeq_e`: two handles, the depth. -/
structure HHD where
  a : Handle
  b : Handle
  d : Nat

/-- The registers of `HFD`, and the handle a live expression node of the model state's store. -/
def HFD.regs (σ : RState) (x : HFD) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.i ∧ t.regs.rsi.toBitVec.toNat = x.f.toNat ∧ t.regs.rdx.toBitVec.toNat = x.d ∧
    LiveE σ.store x.i

def HD.regs (σ : RState) (x : HD) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.i ∧ t.regs.rsi.toBitVec.toNat = x.d ∧ LiveE σ.store x.i

def HHD.regs (σ : RState) (x : HHD) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec.toNat = x.b ∧ t.regs.rdx.toBitVec.toNat = x.d ∧
    LiveE σ.store x.a ∧ LiveE σ.store x.b

section Entries

variable [XHost]

variable (K : EnvV → Nat → Bool → KnotH)

/-- **`whnf_core` at rank `n`**: the model's `whnfCore` slot of `K fe n e` (`rsi` = cheap_proj). -/
def whnfCoreC (n : Nat) : Contract (KArgs V HFD) :=
  rmC V { regs := HFD.regs, res := resH } (fun x fe e => (K fe n e).whnfCore x.f x.d x.i) n

/-- **`whnf` at rank `n`**: the `whnf` slot (easy cases, memo, body). -/
def whnfC (n : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := HD.regs, res := resH } (fun x fe e => (K fe n e).whnf x.d x.i) n

/-- **`infer` at rank `n`**: `rsi` = io: the `inferIO` slot when 1, the `infer` slot when 0. -/
def inferC (n : Nat) : Contract (KArgs V HFD) :=
  rmC V { regs := HFD.regs, res := resH }
    (fun x fe e => if x.f then (K fe n e).inferIO x.d x.i else (K fe n e).infer x.d x.i) n

/-- **`defeq` at rank `n`**: the `defeq` slot in the tower `S_EAGER` (identity, memo, body, put). -/
def defeqC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := resB } (fun x fe e => (K fe n e).defeq x.d x.a x.b) n

/-- **`defeq_e` at rank `n`**: the eager slot `defeqE` (the eager tower's defeq, `knotH_defeqE`), from any tower;
the tower word is as at the call afterwards (the post's `TowerCell S x.e`). -/
def defeqEC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := resB } (fun x fe e => (K fe n e).defeqE x.d x.a x.b) n

/-! ## The family -/

/-- **The five entries meet their contracts at rank `n`.** -/
structure KnotMeets (n : Nat) : Prop where
  whnfCore : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core")
  whnf : (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf")
  infer : (inferC V K n).Meets 0 (Kraken.Labels.label! "infer")
  defeq : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")
  defeqE : (defeqEC V K n).Meets 0 (Kraken.Labels.label! "defeq_e")

/-- **The family below `n`**: every entry at every rank below `n`. -/
def KnotBelow (n : Nat) : Prop := ∀ m, m < n → KnotMeets V K m

/-- **THE TYING THEOREM**: from the per-function theorems (each entry at rank `n` from the family below `n`;
`defeq_e` from `defeq` at the same rank), every entry meets its contract at every rank. -/
theorem knot_all
    (hWC : ∀ n, KnotBelow V K n → (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (hW : ∀ n, KnotBelow V K n → (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hI : ∀ n, KnotBelow V K n → (inferC V K n).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : ∀ n, KnotBelow V K n → (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq"))
    (hDE : ∀ n, (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq") →
      (defeqEC V K n).Meets 0 (Kraken.Labels.label! "defeq_e")) :
    ∀ n, KnotMeets V K n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hb : KnotBelow V K n := fun m hm => ih m hm
    have hd := hD n hb
    exact ⟨hWC n hb, hW n hb, hI n hb, hd, hDE n hd⟩

/-- The family below every rank, from the same hypotheses (what an arm's theorem at rank `n` takes). -/
theorem knot_below
    (hWC : ∀ n, KnotBelow V K n → (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (hW : ∀ n, KnotBelow V K n → (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hI : ∀ n, KnotBelow V K n → (inferC V K n).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : ∀ n, KnotBelow V K n → (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq"))
    (hDE : ∀ n, (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq") →
      (defeqEC V K n).Meets 0 (Kraken.Labels.label! "defeq_e")) (n : Nat) :
    KnotBelow V K n :=
  fun m _ => knot_all V K hWC hW hI hD hDE m

/-- **At the checker's level** (`knotFuel` = 2^62 = the `S_FUEL` that `cl_check` writes): what the declaration
level's machine side takes (the model's `knotCore mkB` runs `knotH (mkB V) knotFuel false`, i.e. `theKnot mkB V
knotFuel false`). -/
theorem knot_entry
    (hWC : ∀ n, KnotBelow V K n → (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (hW : ∀ n, KnotBelow V K n → (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hI : ∀ n, KnotBelow V K n → (inferC V K n).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : ∀ n, KnotBelow V K n → (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq"))
    (hDE : ∀ n, (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq") →
      (defeqEC V K n).Meets 0 (Kraken.Labels.label! "defeq_e")) :
    KnotMeets V K knotFuel :=
  knot_all V K hWC hW hI hD hDE knotFuel

end Entries

def theKnot (mkB : EnvV → Bodies) : EnvV → Nat → Bool → KnotH := fun fe => knotH fe (mkB fe)

/-- The eager slot is the eager tower's defeq slot at the same level (so `defeq_e` at rank `n` is `defeq` at rank
`n` with `S_EAGER = 1`). -/
theorem knotH_defeqE (fe : EnvV) (B : Bodies) (n : Nat) (e : Bool) :
    (knotH fe B n e).defeqE = (knotH fe B n true).defeq := by
  cases n <;> rfl

/-- Level 0 stops in every slot (an entry at rank 0 meets its contract by its fuel test: `S_FUEL = 0`). -/
theorem knotH_zero (fe : EnvV) (B : Bodies) (e : Bool) : knotH fe B 0 e = KnotH.exhausted := rfl

theorem knotH_succ_whnfCore (fe : EnvV) (B : Bodies) (n : Nat) (e c : Bool) (d : Nat) (i : Handle) :
    (knotH fe B (n + 1) e).whnfCore c d i = B.whnfCore e (knotH fe B n e) c d i := rfl

def KDeclKept (K : EnvV → Nat → Bool → KnotH) : Prop :=
  ∀ fe n e (σ : RState),
    (∀ c d i v σ', (K fe n e).whnfCore c d i σ = .ok (v, σ') → σ'.store.decl = σ.store.decl) ∧
    (∀ d i v σ', (K fe n e).whnf d i σ = .ok (v, σ') → σ'.store.decl = σ.store.decl) ∧
    (∀ d i v σ', (K fe n e).infer d i σ = .ok (v, σ') → σ'.store.decl = σ.store.decl) ∧
    (∀ d i v σ', (K fe n e).inferIO d i σ = .ok (v, σ') → σ'.store.decl = σ.store.decl) ∧
    (∀ d a b v σ', (K fe n e).defeq d a b σ = .ok (v, σ') → σ'.store.decl = σ.store.decl) ∧
    (∀ d a b v σ', (K fe n e).defeqE d a b σ = .ok (v, σ') → σ'.store.decl = σ.store.decl)

end ConLecheX86.Prove.F7
