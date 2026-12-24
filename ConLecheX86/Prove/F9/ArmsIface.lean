import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.M4a.Model

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt LpsAt CVAt declTag quotCode)
open X86WP (MemRd)

namespace ConLecheX86.Prove.F9.Arms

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
  (K.hasFvarH st h = true ↔ w.toNat / 256 % 2 = 1)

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

/-- **The arms' view of the machine**. -/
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
  /-- a live node of the state's store (any kind): what a load at `B + 8h` and a callee's handle argument need -/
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
  /-- READ: the header word of a live expression node (the meaning under a satisfiable frame of the cells) -/
  hdr : ∀ S B σ g h, LiveH σ h ∧ ((C.store σ.core).decodeE h).isSome → (∃ (m : Mem 64) (R : SepProp), Satisfies (V S B σ g ∗ R) m) →
    ∃ (w : BitVec 64) (F : SepProp),
    V S B σ g = (((B + BitVec.ofNat 64 (8 * h)) ↦₆₄ w) ∗ F) ∧ HdrOK K hlb (C.store σ.core) h w ∧
    (Acc S B → RdOK (B + BitVec.ofNat 64 (8 * h)) 8)
  /-- READ: word 2 of a live name node (the flag byte `NF_OFF` = 20 is its byte 4; the meaning under a satisfiable
  frame of the cells) -/
  nflag : ∀ S B σ g n, LiveH σ n ∧ (∃ v, (C.store σ.core).node? n = some (.n v)) → (∃ (m : Mem 64) (R : SepProp), Satisfies (V S B σ g ∗ R) m) →
    ∃ (w : BitVec 64) (F : SepProp),
    V S B σ g = (((B + BitVec.ofNat 64 (8 * n + 16)) ↦₆₄ w) ∗ F) ∧ NFlagOK (fv σ g).wk n w ∧
    (Acc S B → RdOK (B + BitVec.ofNat 64 (8 * n + 16)) 8)
  LpsL : BitVec 64 → BitVec 64 → DeclImg → BitVec 64 → List Handle → Prop
  /-- READ: the count word of such a list (check_constant_val's `movl (%rbp), %esi`), from the cells -/
  lps_cnt : ∀ S B d σ g L lps (R : SepProp), LpsL S B d L lps →
    MemRd (Satisfies ((DeclCells S d ∗ V S B σ g) ∗ R)) L .W32 (BitVec.ofNat 32 lps.length)
  lps_rd : ∀ S B d L lps, LpsL S B d L lps → Acc S B → DeclRd S d → RdOK L 4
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
    (theParts C K indArm front).kind r σ = .ok ((), σ') →
    (theParts C K indArm front).basisOk σ' r = some true → (theParts C K indArm front).basisOk σ r = some true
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

/-- The model's parts at this view: M4a's `theParts`. -/
abbrev ArmsI.P : Parts := theParts A.C A.K A.indArm A.front

/-- The cells of a state at the declaration level: DECL / BLOCK and the view. -/
def ACells (S B : BitVec 64) (d : DeclImg) (σ : DS A.C) (g : A.G) : SepProp :=
  DeclCells S d ∗ A.V S B σ g

/-- A live NAME node. -/
abbrev LiveN (σ : DS A.C) (h : Handle) : Prop := A.LiveH σ h ∧ ∃ v, (A.C.store σ.core).node? h = some (.n v)

/-- A live EXPRESSION node (a term's header word; the walks' and the knot's argument). -/
abbrev LiveE (σ : DS A.C) (h : Handle) : Prop := A.LiveH σ h ∧ ((A.C.store σ.core).decodeE h).isSome

/-- A live LEVEL node. -/
abbrev LiveL (σ : DS A.C) (h : Handle) : Prop := A.LiveH σ h ∧ ((A.C.store σ.core).decodeL h).isSome

/-- The common data of a record is live: its name a name node, its type an expression node. -/
def CVLive (σ : DS A.C) (cv : CValH) : Prop := LiveN A σ cv.name ∧ LiveE A σ cv.type

def RecLive (σ : DS A.C) : DeclH → Prop
  | .defnDecl cv v _ => CVLive A σ cv ∧ LiveE A σ v
  | .thmDecl cv v => CVLive A σ cv ∧ LiveE A σ v
  | .opaqueDecl cv v => CVLive A σ cv ∧ LiveE A σ v
  | .axiomDecl cv => CVLive A σ cv
  | .quotDecl _ cv => CVLive A σ cv
  | .indDecl .. => True

/-- A call keeps a live name node (`live_grows`, `name_grows`). -/
theorem LiveN.grows {σ σ' : DS A.C} {g g' : A.G} {h : Handle} (hg : A.Grows σ g σ' g') (hh : LiveN A σ h) :
    LiveN A σ' h := ⟨A.live_grows hg hh.1, A.name_grows hg hh.2⟩

/-- A call keeps a live expression node (`live_grows`, `dec_grows`). -/
theorem LiveE.grows {σ σ' : DS A.C} {g g' : A.G} {h : Handle} (hg : A.Grows σ g σ' g') (hh : LiveE A σ h) :
    LiveE A σ' h := ⟨A.live_grows hg hh.1, A.dec_grows hg hh.2⟩

/-- A call keeps a live level node (`live_grows`, `lvl_grows`). -/
theorem LiveL.grows {σ σ' : DS A.C} {g g' : A.G} {h : Handle} (hg : A.Grows σ g σ' g') (hh : LiveL A σ h) :
    LiveL A σ' h := ⟨A.live_grows hg hh.1, A.lvl_grows hg hh.2⟩

/-- A call keeps the common data live. -/
theorem CVLive.grows {σ σ' : DS A.C} {g g' : A.G} {cv : CValH} (hg : A.Grows σ g σ' g') (hh : CVLive A σ cv) :
    CVLive A σ' cv := ⟨LiveN.grows A hg hh.1, LiveE.grows A hg hh.2⟩

def ArmsI.toIface : ConLecheX86.Prove.F9.Decl.Iface where
  P := A.P
  G := A.G
  V := A.V
  top := A.top
  VR := A.VR
  v_top := A.v_top
  DeclAt d k r := RecAt d.dw d.bw d.top k r
  tagOf := declTag
  tag_byte _ _ _ h := ConLecheX86.Prove.F1.Decl.DeclAt.tag h
  Acc := A.Acc
  basis_stable := A.basis_stable
  Live := fun σ _ r => A.RL σ r
  live_kind := A.rl_kind
  Grows := A.Grows
  cur := fun _ => 0
  CurOK := fun _ _ => True
  cur_lt _ _ _ := Nat.two_pow_pos 32
  cur_grows _ _ _ _ _ _ _ := trivial
  cur_gate _ _ _ _ := rfl
  LoOK := A.LoOK
  lo_grows := A.lo_grows
  Inv := A.Inv
  inv_of := A.inv_of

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
  acc x t := (A.Acc x.S x.B ∧ DeclRd x.S x.d) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! ## Return registers -/

/-- A 0/1 answer in `eax` (every check of the arms: `testl %eax, %eax`): nonzero exactly when the model's answer
is `true`. -/
def resZ {σ' : Type} (b : Bool) (_ : σ') (s : MachineData) : Prop :=
  (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32) ↔ b = true

/-- A 64-bit nonzero answer (env_find: `testq %rax, %rax`). -/
def resNZ {σ' : Type} (b : Bool) (_ : σ') (s : MachineData) : Prop :=
  (s.regs.rax.toBitVec ≠ 0#64) ↔ b = true

/-- A level answer: `rax` is the handle (zero-extended), a live level node in the new state. -/
def resHL (v : Handle) (σ' : DS A.C) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ LiveL A σ' v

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

/-- One NAME handle in `rdi`, live (env_find's argument). -/
def regsHN (x : AArgs A Handle) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ LiveN A x.σ x.a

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

/-- The stack bytes an unguarded callee of the arms may use below its `rsp` (every callee's `need` is at most this:
a callee that needs less meets the contract with this bound too). -/
def calleeNeed : Nat := 2048

/-- `CInfoH` of a definition-like record. -/
def defnCI : DeclH → Option CInfoH
  | .defnDecl cv v h => some (.defnInfo cv v h)
  | _ => none

section Callees

/-- `env_find(rdi n) -> rax`: nonzero exactly when the name is declared at the view. -/
def envFindC : Contract (AArgs A Handle) :=
  amC A { regs := regsHN A, res := resNZ, need := calleeNeed }
    (fun x => .ok (((fvx A x).findV (stO A x.σ) x.a).isSome, x.σ))

/-- `ensure_sort(rdi e, rsi 0) -> rax`: `C.ensureSort`. -/
def ensureSortC : Contract (AArgs A Handle) :=
  amC A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec = 0#64 ∧ LiveE A x.σ x.a
      res := resHL A, need := calleeNeed }
    (fun x => liftC A.C (A.C.ensureSort (fvx A x) 0 x.a) x.σ)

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

end Callees

/-! ## The arms' own helpers, in the same form -/

section Own

abbrev armC (tag : Nat) := ConLecheX86.Prove.F9.Decl.kindC A.toIface (some tag)

/-- The declaration level's views: the layout's view is the boundary view. -/
def AtDecl : Prop := ∀ σ g, A.fv σ g = view σ

end Own

end ConLecheX86.Prove.F9.Arms
