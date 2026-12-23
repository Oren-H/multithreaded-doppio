import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.M4a.Model
import ConLecheX86.Prove.Store.Views
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt LpsAt CVAt declTag quotCode)
open X86WP (MemRd)

namespace ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

noncomputable section

/-! ## What the arms' loads read -/

/-- The H area holds the well-known names: slot `k.idx` (R0 `BI_N_*` = 8192 + 4 · slot) is `k`'s handle. -/
def HOK (wk : Wk) (hs : List (BitVec 32)) : Prop :=
  ∀ k : WkN, k.idx < hs.length ∧ (hs.getD k.idx 0#32).toNat = wk.get k

/-- The flag number of a name node: bits 0..4 (`NF_NUM_MASK` 31) of the byte `NF_OFF` = 20, i.e. bits 32..36 of the
node's word 2. -/
def flagNum (w : BitVec 64) : Nat := w.toNat / 2 ^ 32 % 32

def NFlagOK (wk : Wk) (n : Handle) (w : BitVec 64) : Prop :=
  (natOpNamesH wk n = true ↔ 8 ≤ flagNum w ∧ flagNum w < 15) ∧
  (natDivModNamesH wk n = true ↔ 15 ≤ flagNum w ∧ flagNum w < 23) ∧
  (byteOpNamesH wk n = true ↔ 23 ≤ flagNum w ∧ flagNum w < 26) ∧
  (ofListGateNamesH wk n = true ↔ 26 ≤ flagNum w) ∧
  (nameIs wk n .byteArraySizeName = true ↔ flagNum w = 23) ∧
  (nameIs wk n .byteArrayGetAsNatName = true ↔ flagNum w = 24)

/-- The range field of a header word. -/
def rangeOf (w : BitVec 64) : Nat := w.toNat / 2 ^ 16 % 2 ^ 16

def HdrOK {C : CoreI} (K : ColdI C) (hlb : Store → Handle → Bool) (st : Store) (h : Handle) (w : BitVec 64) : Prop :=
  (rangeOf w = 0 → K.closedH st h = some true) ∧
  (0 < rangeOf w → rangeOf w < 65535 → K.closedH st h = some false) ∧
  (rangeOf w = 65535 → K.closedH st h = some (!hlb st h)) ∧
  (K.hasFvarH st h = true ↔ w.toNat / 256 % 2 = 1) ∧
  (isLamH st h = true ↔ w.toNat % 256 = 6)

/-- The tag byte of a live node's header word says whether the node is a lambda. -/
theorem isLamH_tag {st : Store} {h : Handle} {w : BitVec 64} {ent : Entry} (hent : st.nodes[h]? = some ent)
    (ht : ConLecheX86.Prove.Store.fld w 0 8 = ConLecheX86.Prove.Store.tagOf ent.node) :
    isLamH st h = true ↔ w.toNat % 256 = 6 := by
  have h1 : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf ent.node := by
    rw [← ht]; simp [ConLecheX86.Prove.Store.fld]
  have h2 : st.node? h = some ent.node := by simp [Store.node?, hent]
  rw [h1]
  unfold isLamH Store.viewE?
  rw [h2]
  cases ent.node with
  | e v => cases v <;> simp [ConLecheX86.Prove.Store.tagOf]
  | l v => cases v <;> simp [ConLecheX86.Prove.Store.tagOf]
  | ls v => simp [ConLecheX86.Prove.Store.tagOf]
  | n v => cases v <;> simp [ConLecheX86.Prove.Store.tagOf]
  | s v => simp [ConLecheX86.Prove.Store.tagOf]
  | bs v => simp [ConLecheX86.Prove.Store.tagOf]

/-! ## The interface -/

def RecLiveOf {C : CoreI} (LiveH : DS C → Handle → Prop) (σ : DS C) : DeclH → Prop
  | .defnDecl cv v _ => ((LiveH σ cv.name ∧ ∃ w, (C.store σ.core).node? cv.name = some (.n w)) ∧
      (LiveH σ cv.type ∧ ((C.store σ.core).decodeE cv.type).isSome)) ∧ (LiveH σ v ∧ ((C.store σ.core).decodeE v).isSome)
  | .thmDecl cv v => ((LiveH σ cv.name ∧ ∃ w, (C.store σ.core).node? cv.name = some (.n w)) ∧
      (LiveH σ cv.type ∧ ((C.store σ.core).decodeE cv.type).isSome)) ∧ (LiveH σ v ∧ ((C.store σ.core).decodeE v).isSome)
  | .opaqueDecl cv v => ((LiveH σ cv.name ∧ ∃ w, (C.store σ.core).node? cv.name = some (.n w)) ∧
      (LiveH σ cv.type ∧ ((C.store σ.core).decodeE cv.type).isSome)) ∧ (LiveH σ v ∧ ((C.store σ.core).decodeE v).isSome)
  | .axiomDecl cv => (LiveH σ cv.name ∧ ∃ w, (C.store σ.core).node? cv.name = some (.n w)) ∧
      (LiveH σ cv.type ∧ ((C.store σ.core).decodeE cv.type).isSome)
  | .quotDecl _ cv => (LiveH σ cv.name ∧ ∃ w, (C.store σ.core).node? cv.name = some (.n w)) ∧
      (LiveH σ cv.type ∧ ((C.store σ.core).decodeE cv.type).isSome)
  | .indDecl .. => True

/-- **The arms' view of the machine** (see the module doc). -/
structure ArmsI [XHost] where
  C : CoreI
  K : ColdI C
  indArm : List CInfoH → Nat → AM C Unit
  front : ByteArray → ByteArray → Except Exit (DS C × List DeclH)
  /-- the layout ghost -/
  G : Type
  /-- the cells of a state laid out as `g`, at `(S, B)` = (r14, r15): all but DECL / BLOCK -/
  V : BitVec 64 → BitVec 64 → DS C → G → SepProp
  /-- the ENV_TOP word (S+1256) of a layout, and the view without it -/
  top : BitVec 64 → BitVec 64 → G → BitVec 64
  VR : BitVec 64 → BitVec 64 → DS C → G → SepProp
  v_top : ∀ S B σ g, V S B σ g = (((S + 1256#64) ↦₆₄ top S B g) ∗ VR S B σ g)
  /-- the static access facts of the work region -/
  Acc : BitVec 64 → BitVec 64 → Prop
  /-- what a guarded callee needs of the stack area's bottom in layout `g` (at the top: `lo + C_STACK_SLACK ≤` the
  `S_STACK_LIMIT` word, which `V` holds) -/
  LoOK : G → BitVec 64 → Prop
  /-- a live node of the state's store (any kind): what a load at `B + 4h` and a callee's handle argument need -/
  LiveH : DS C → Handle → Prop
  /-- how a call may move the state and its layout -/
  Grows : DS C → G → DS C → G → Prop
  grows_refl : ∀ σ g, Grows σ g σ g
  grows_trans : ∀ {a b c : DS C} {ga gb gc : G}, Grows a ga b gb → Grows b gb c gc → Grows a ga c gc
  live_grows : ∀ {σ σ' : DS C} {g g' : G} {h : Handle}, Grows σ g σ' g' → LiveH σ h → LiveH σ' h
  lo_grows : ∀ σ g σ' g' lo, Grows σ g σ' g' → LoOK g lo → LoOK g' lo
  live_lt : ∀ {σ : DS C} {h : Handle}, LiveH σ h → h < 2 ^ 32
  fv : DS C → G → EnvV
  hlb : Store → Handle → Bool
  /-- READ: the H area holds the well-known names of the view -/
  harea : ∀ S B σ g, (∃ (m : Mem 64) (R : SepProp), Satisfies (V S B σ g ∗ R) m) → ∃ (hs : List (BitVec 32)) (F : SepProp),
    V S B σ g = (((S + 8192#64) ↦₃₂* hs) ∗ F) ∧
    HOK (fv σ g).wk hs ∧ (Acc S B → RdOK (S + 8192#64) (4 * hs.length))
  hdr : ∀ S B σ g h, LiveH σ h ∧ ((C.store σ.core).decodeE h).isSome → (∃ (m : Mem 64) (R : SepProp), Satisfies (V S B σ g ∗ R) m) →
    ∃ (u : BitVec 32) (F : SepProp),
    V S B σ g = (((B + BitVec.ofNat 64 (4 * h)) ↦₃₂ u) ∗ F) ∧ HdrOK K hlb (C.store σ.core) h (u.setWidth 64) ∧
    (Acc S B → RdOK (B + BitVec.ofNat 64 (4 * h)) 4)
  /-- READ: word 2 of a live name node (the flag byte `NF_OFF` = 20 is its byte 4; the meaning under a satisfiable
  frame of the cells) -/
  nflag : ∀ S B σ g n, LiveH σ n ∧ (∃ v, (C.store σ.core).node? n = some (.n v)) → (∃ (m : Mem 64) (R : SepProp), Satisfies (V S B σ g ∗ R) m) →
    ∃ (w : BitVec 64) (F : SepProp),
    V S B σ g = (((B + BitVec.ofNat 64 (4 * n + 16)) ↦₆₄ w) ∗ F) ∧ NFlagOK (fv σ g).wk n w ∧
    (Acc S B → RdOK (B + BitVec.ofNat 64 (4 * n + 16)) 8)
  LpsL : BitVec 64 → BitVec 64 → DeclImg → BitVec 64 → List Handle → Prop
  /-- READ: the count word of such a list (check_constant_val's `movl (%rbp), %esi`), from the cells -/
  lps_cnt : ∀ S B d σ g L lps (R : SepProp), LpsL S B d L lps →
    MemRd (Satisfies ((DeclCells S d ∗ V S B σ g) ∗ R)) L .W32 (BitVec.ofNat 32 lps.length)
  lps_rd : ∀ S B d L lps, LpsL S B d L lps → Acc S B → DeclAcc S d → RdOK L 4
  lps_len : ∀ S B d L lps, LpsL S B d L lps → lps.length < 2 ^ 32
  /-- a BLOCK list of a DECL record is such a list (the arms compute `L = S_BLOCK_BASE + 8 l` from `w1 >> 32`) -/
  lps_at : ∀ S B d l lps, ConLecheX86.Prove.F9.Decl.DeclShape d → LpsAt d.bw d.top l lps →
    LpsL S B d (d.bb + BitVec.ofNat 64 (8 * l)) lps
  /-- a record is live in a state -/
  RL : DS C → DeclH → Prop
  /-- a live record decodes -/
  rl_dec : ∀ {σ : DS C} {r : DeclH}, RL σ r → ((C.store σ.core).decD r).isSome
  rl_rec : ∀ {σ : DS C} {r : DeclH}, RL σ r → RecLiveOf LiveH σ r
  /-- an install keeps every record live -/
  rl_kind : ∀ σ g σ' g' r, RL σ r → Grows σ g σ' g' → RL σ' r
  basis_stable : ∀ σ g σ' g' r, RL σ r → Grows σ g σ' g' →
    (thePartsF2 C K indArm front).kind r σ = .ok ((), σ') →
    (thePartsF2 C K indArm front).basisOk σ' r = some true → (thePartsF2 C K indArm front).basisOk σ r = some true
  /-- what the view's cells say of the state they lay out -/
  Inv : DS C → G → Prop
  /-- it is read off the cells -/
  inv_of : ∀ S B σ g (m : Mem 64) (F : SepProp), Satisfies (V S B σ g ∗ F) m → Inv σ g
  dec_grows : ∀ {σ σ' : DS C} {g g' : G} {h : Handle}, Grows σ g σ' g' →
    ((C.store σ.core).decodeE h).isSome → ((C.store σ'.core).decodeE h).isSome
  lvl_grows : ∀ {σ σ' : DS C} {g g' : G} {h : Handle}, Grows σ g σ' g' →
    ((C.store σ.core).decodeL h).isSome → ((C.store σ'.core).decodeL h).isSome
  name_grows : ∀ {σ σ' : DS C} {g g' : G} {h : Handle}, Grows σ g σ' g' →
    (∃ v, (C.store σ.core).node? h = some (.n v)) → ∃ v, (C.store σ'.core).node? h = some (.n v)
  decD_grows : ∀ {σ σ' : DS C} {g g' : G} {r : DeclH}, Grows σ g σ' g' →
    ((C.store σ.core).decD r).isSome → ((C.store σ'.core).decD r).isSome
  ns_grows : ∀ {σ σ' : DS C} {g g' : G} {hs : List Handle}, Grows σ g σ' g' →
    ((C.store σ.core).decNs hs).isSome → ((C.store σ'.core).decNs hs).isSome

variable [XHost] (A : ArmsI)

/-- The cells of a state at the declaration level: DECL / BLOCK and the view. -/
def ACells (S B : BitVec 64) (d : DeclImg) (σ : DS A.C) (g : A.G) : SepProp :=
  DeclCells S d ∗ A.V S B σ g

/-- A live NAME node. -/
abbrev LiveN (σ : DS A.C) (h : Handle) : Prop := A.LiveH σ h ∧ ∃ v, (A.C.store σ.core).node? h = some (.n v)

/-- A live EXPRESSION node (a term's header word; the walks' and the knot's argument). -/
abbrev LiveE (σ : DS A.C) (h : Handle) : Prop := A.LiveH σ h ∧ ((A.C.store σ.core).decodeE h).isSome

/-- The common data of a record is live: its name a name node, its type an expression node. -/
def CVLive (σ : DS A.C) (cv : CValH) : Prop := LiveN A σ cv.name ∧ LiveE A σ cv.type

def RecLive (σ : DS A.C) : DeclH → Prop
  | .defnDecl cv v _ => CVLive A σ cv ∧ LiveE A σ v
  | .thmDecl cv v => CVLive A σ cv ∧ LiveE A σ v
  | .opaqueDecl cv v => CVLive A σ cv ∧ LiveE A σ v
  | .axiomDecl cv => CVLive A σ cv
  | .quotDecl _ cv => CVLive A σ cv
  | .indDecl .. => True

omit [XHost] in
/-- A constant value decodes only if its lps names decode (`decCV` = name, `decNs lps`, type). -/
theorem decCV_lps {st : Store} {cv : CValH} (h : (st.decCV cv).isSome) : (st.decNs cv.lps).isSome := by
  unfold Store.decCV at h
  cases hn : st.decNs cv.lps with
  | none => cases st.decodeN cv.name <;> simp_all
  | some _ => rfl

omit [XHost] in
/-- A decoding record of a constant kind: its lps names decode (the arms: `decD_lps (A.rl_dec hRL) <case>`). -/
theorem decD_lps {st : Store} {r : DeclH} {cv : CValH} (h : (st.decD r).isSome)
    (hr : r = .axiomDecl cv ∨ (∃ v hh, r = .defnDecl cv v hh) ∨ (∃ v, r = .thmDecl cv v) ∨
      (∃ v, r = .opaqueDecl cv v) ∨ (∃ q, r = .quotDecl q cv)) : (st.decNs cv.lps).isSome := by
  apply decCV_lps
  rcases hr with rfl | ⟨v, hh, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨q, rfl⟩ <;>
    cases hc : st.decCV cv <;> simp_all [Store.decD]

/-! ## THE ONE FORM of a callee -/

/-- The ghost of a call: `S B` (r14 r15), the DECL / BLOCK image, the arms' state and its layout, the stack area's
bottom, the callee's own arguments. -/
structure AArgs (α : Type) where
  S : BitVec 64
  B : BitVec 64
  d : DeclImg
  σ : DS A.C
  g : A.G
  lo : BitVec 64
  a : α

/-- A callee's signature: how its arguments sit in the entry registers (and what it needs of them in the state),
what its return registers say of the model's answer, and the stack bytes it uses below `rsp` without a guard. -/
structure ASig (α β : Type) where
  regs : AArgs A α → MachineData → Prop
  res : β → DS A.C → MachineData → Prop
  need : Nat := 0

/-- **THE ONE CALLEE FORM**: the model's `m` on the state the cells stand for, or a give-up. -/
def amC {α β : Type} (sig : ASig A α β) (m : AArgs A α → Except Exit (β × DS A.C)) :
    Contract (AArgs A α) where
  pre x t := ACells A x.S x.B x.d x.σ x.g ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ sig.regs x t ∧
    A.LoOK x.g x.lo ∧ x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ v : β, ∃∗ p : DS A.C × A.G, ⌜m x = .ok (v, p.1) ∧ sig.res v p.1 s ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
    (ACells A x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends _ t a s := GiveUpAt t a s
  acc x t := (A.Acc x.S x.B ∧ DeclAcc x.S x.d) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! ## Return registers -/

/-- A 0/1 answer in `eax` (every check of the arms: `testl %eax, %eax`): nonzero exactly when the model's answer
is `true`. -/
def resZ {σ' : Type} (b : Bool) (_ : σ') (s : MachineData) : Prop :=
  (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32) ↔ b = true

/-- A 64-bit nonzero answer (env_find: `testq %rax, %rax`). -/
def resNZ {σ' : Type} (b : Bool) (_ : σ') (s : MachineData) : Prop :=
  (s.regs.rax.toBitVec ≠ 0#64) ↔ b = true

/-- An expression answer: `rax` is the handle (zero-extended), a live expression node in the new state (infer's). -/
def resHE (v : Handle) (σ' : DS A.C) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ LiveE A σ' v

/-- `lvl_equiv`'s answer: `eax` 1 for `some true`, 0 for `some false`, anything else (2) for `none`. -/
def res012 {σ' : Type} (v : Option Bool) (_ : σ') (s : MachineData) : Prop :=
  (s.regs.rax.toBitVec.setWidth 32 = 1#32 → v = some true) ∧ (s.regs.rax.toBitVec.setWidth 32 = 0#32 → v = some false)

/-- No answer. -/
def resU {σ' : Type} (_ : Unit) (_ : σ') (_ : MachineData) : Prop := True

/-! ## The model's step of each callee -/

/-- A check that reads the state: its `Option Bool` (`none`: give up, `Exit.exhausted`), the state unchanged. -/
def pureChk {σ : Type} (o : Option Bool) (s : σ) : Except Exit (Bool × σ) :=
  match o with
  | some b => .ok (b, s)
  | none => .error .exhausted

/-- The store of a state. -/
abbrev stO (σ : DS A.C) : Store := A.C.store σ.core

/-- The environment view of a call (the layout's, `fv`). -/
abbrev fvx {α : Type} (x : AArgs A α) : EnvV := A.fv x.σ x.g

structure CvL where
  cv : CValH
  L : BitVec 64

/-- One handle in `rdi`, live. -/
def regsH (x : AArgs A Handle) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ A.LiveH x.σ x.a

/-- A record argument: DECL record `k` decodes to `r`, its handles live. -/
structure RecK where
  k : Nat
  r : DeclH

/-- The record facts of a DECL record argument. -/
def RecOK (d : DeclImg) (σ : DS A.C) (x : RecK) : Prop :=
  x.k < d.n ∧ ConLecheX86.Prove.F9.Decl.DeclShape d ∧ RecAt d.dw d.bw d.top x.k x.r ∧ RecLive A σ x.r

/-- `rdi = k` (a u32 record index: nat_op_certify, div_mod_pin, reduce_pin). -/
def regsK (x : AArgs A RecK) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = BitVec.ofNat 64 x.a.k ∧ x.a.k < 2 ^ 32 ∧ RecOK A x.d x.σ x.a

/-- `rdi = D = S_DECL_BASE + 32 k`. -/
def regsD (x : AArgs A RecK) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.a.k) ∧ x.a.k < 2 ^ 32 ∧ RecOK A x.d x.σ x.a

/-- The stack bytes an unguarded callee of the arms may use below its `rsp` (every callee's `need` is at most this:
a callee that needs less meets the contract with this bound too). -/
def calleeNeed : Nat := 2048

/-- `CInfoH` of a definition-like record. -/
def defnCI : DeclH → Option CInfoH
  | .defnDecl cv v h => some (.defnInfo cv v h)
  | _ => none

section Callees

/-- The arguments of `all_lparams_defined(rdi L, rsi e)`: the lps list at `L`, the term. -/
structure LpsE where
  lps : List Handle
  L : BitVec 64
  e : Handle

def defeqC : Contract (AArgs A (Handle × Handle)) :=
  amC A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.1 ∧ t.regs.rsi.toBitVec.toNat = x.a.2 ∧
        t.regs.rdx.toBitVec = 0#64 ∧ LiveE A x.σ x.a.1 ∧ LiveE A x.σ x.a.2
      res := resZ, need := 0 }
    (fun x => liftC A.C (A.C.defeq (fvx A x) 0 x.a.1 x.a.2) x.σ)

def natOpC : Contract (AArgs A RecK) :=
  amC A
    { regs := fun x t => regsK A x t ∧
        ∃ cv v h, x.a.r = .defnDecl cv v h ∧ natOpNamesH (fvx A x).wk cv.name = true
      res := resU, need := calleeNeed }
    (fun x => match defnCI x.a.r with
      | some ci => liftC A.C (A.K.natOpArmH (fvx A x).wk (fvx A x) ci) x.σ
      | none => .error .exhausted)

/-- `reduce_pin(rdi k)`: `reducePinH` on the opaque record `k` (as an axiom record, with its value), whose name
is one of `reduceOpNames`. -/
def reducePinC : Contract (AArgs A RecK) :=
  amC A
    { regs := fun x t => regsK A x t ∧
        ∃ cv v, x.a.r = .opaqueDecl cv v ∧ reduceOpNamesH (fvx A x).wk cv.name = true
      res := resU, need := calleeNeed }
    (fun x => match x.a.r with
      | .opaqueDecl cv v => liftC A.C (A.K.reducePinH (fvx A x).wk (fvx A x) (.axiomInfo cv) v) x.σ
      | _ => .error .exhausted)

/-- The record an install pushes: `defn` as `defnInfo`, `thm` as `thmInfo`, `opaque` and `axiom` as `axiomInfo`. -/
def installCI : DeclH → Option CInfoH
  | .defnDecl cv v h => some (.defnInfo cv v h)
  | .thmDecl cv _ => some (.thmInfo cv)
  | .opaqueDecl cv _ => some (.axiomInfo cv)
  | .axiomDecl cv => some (.axiomInfo cv)
  | _ => none

def InstallFresh (x : AArgs A RecK) : Prop :=
  ∀ c : CInfoH, installCI x.a.r = some c → x.σ.env.declared (A.C.store x.σ.core) c.cv.name = false

def installC (tag : Nat) : Contract (AArgs A RecK) :=
  amC A { regs := fun x t => regsD A x t ∧ declTag x.a.r = tag ∧ InstallFresh A x ∧
            ((A.C.store x.σ.core).decD x.a.r).isSome
        , res := resU, need := calleeNeed }
    (fun x => match installCI x.a.r with
      | some ci => installH A.C ci x.σ
      | none => .error .exhausted)

structure QRec where
  k : Nat
  r : DeclH
  q : QuotKind
  cv : CValH

end Callees

/-! ## The arms' own helpers, in the same form -/

section Own

/-- The arguments of `check_constant_val`: the common data, its lps list's address, the three allow flags
(`rcx` bits 0, 1, 2). -/
structure CcvArgs where
  cv : CValH
  L : BitVec 64
  aO : Bool
  aR : Bool
  aS : Bool

/-- `check_constant_val`'s own unguarded stack: four pushes and a pad (40 bytes), the call's return slot. -/
def ccvNeed : Nat := 48 + calleeNeed

/-- The arguments of `value_check`: the common data, its lps list's address, the value. -/
structure VcArgs where
  cv : CValH
  L : BitVec 64
  v : Handle

/-- `value_check`'s own unguarded stack: three pushes (24 bytes), the call's return slot. -/
def vcNeed : Nat := 32 + calleeNeed

/-- `prop_check`'s own unguarded stack: one push, the call's return slot. -/
def pcNeed : Nat := 16 + calleeNeed

/-- `quot_arm`'s own unguarded stack (the arms' frame). -/
def qaNeed : Nat := 48 + calleeNeed

/-- The declaration level's views: the layout's view is the boundary view. -/
def AtDecl : Prop := ∀ σ g, A.fv σ g = view σ

/-- **The arm's own steps keep the declaration words** (`Store.decl`) — a side condition on `A`, in the style
of `AtDecl`, discharged where the core is concrete.

WHAT IT IS FOR. An install's caller owes `InstallFresh` (above), and what establishes it is
`check_constant_val`'s rejection on an already-declared name — a fact at the ENTRY state, while the install runs
some steps later. The carry needs two things: the env table does not move, which is `liftC_wk`, and the name words do not move, which is this. With both, the view's lookup is unchanged.

WHY IT IS NOT A LAW OF `Grows`. An install IS a `Grows` step and it declares a name: `GrowsW` lets `env.consts` grow and `Store.Ext` says nothing about `decl`. So "undeclared stays
undeclared" is refuted at the level of `Grows`, and the fact has to be named per step, as here. -/
def KeepsDecl : Prop :=
  (∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (σ σ' : DS A.C) (u : Unit),
      liftC A.C (checkConstantValAt A.C A.K V cv aO aR aS) σ = .ok (u, σ') →
      (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (cv : CValH) (v : Handle) (σ σ' : DS A.C) (u : Unit),
      valueM A.C A.K cv v σ = .ok (u, σ') → (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (cv : CValH) (σ σ' : DS A.C) (u : Unit),
      propMF2 A.C cv σ = .ok (u, σ') → (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (wk : Wk) (V : EnvV) (ci : CInfoH) (σ σ' : DS A.C) (u : Unit),
      liftC A.C (A.K.natOpArmH wk V ci) σ = .ok (u, σ') →
      (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (wk : Wk) (V : EnvV) (ci : CInfoH) (v : Handle) (σ σ' : DS A.C) (u : Unit),
      liftC A.C (A.K.reducePinH wk V ci v) σ = .ok (u, σ') →
      (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (wk : Wk) (V : EnvV) (ci : CInfoH) (σ σ' : DS A.C) (u : Unit),
      pinC A.C (A.K.divModPinH σ.pins σ.pst σ.inl wk V ci) σ = .ok (u, σ') →
      (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (wk : Wk) (V : EnvV) (ci : CInfoH) (σ σ' : DS A.C) (u : Unit),
      liftC A.C (A.K.byteOpArmH wk V ci) σ = .ok (u, σ') →
      (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (wk : Wk) (V : EnvV) (ci : CInfoH) (σ σ' : DS A.C) (u : Unit),
      pinC A.C (A.K.ofListGateH σ.pins σ.pst σ.inl wk V ci) σ = .ok (u, σ') →
      (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env)

end Own

end

end ConLecheX86.F2.Prove.F9.Arms
