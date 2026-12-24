import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.M4a.Top
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F1.DeclView
import X86WP.Heap.Store

open Kraken.X64

open X86WP.Heap X86WP.Mech
open X86WP (XHost)
open ConLecheX86.Model (Parts)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

namespace ConLecheX86.Prove.F9.Decl

def DeclShape (d : DeclImg) : Prop :=
  d.n ≤ d.cap ∧ d.dw.length = 4 * d.cap ∧ d.cap < 2 ^ 58 ∧ d.bw.length ≤ 2 ^ 32 ∧ d.top ≤ d.bw.length ∧
    d.bb.toNat + 8 * d.bw.length < 2 ^ 64 ∧ d.db.toNat + 8 * d.dw.length < 2 ^ 64

/-! ## The interface -/

/-- **The declaration level's interface**: what the theorems of `drv_fold`, `decl_step`, `decl_kind` are
stated over. -/
structure Iface where
  /-- The model's parts (M4a's `Parts`). -/
  P : Parts
  /-- The ghost of the representation: the images the view lays the state out in (ENV's records and offsets,
  the store's words, ...); not a function of the model state. -/
  G : Type
  /-- The view of a model state laid out as `g`, for `(S, B)` = (r14, r15): every cell but the DECL / BLOCK
  cells and ORDER; the ENV_TOP word (S+1256) included. -/
  V : BitVec 64 → BitVec 64 → P.St → G → SepProp
  /-- The ENV_TOP word of a layout. -/
  top : BitVec 64 → BitVec 64 → G → BitVec 64
  /-- The view without the ENV_TOP word. -/
  VR : BitVec 64 → BitVec 64 → P.St → G → SepProp
  /-- The view holds the ENV_TOP word (`decl_step` reads it at its entry). -/
  v_top : ∀ S B σ g, V S B σ g = (((S + 1256#64) ↦₆₄ top S B g) ∗ VR S B σ g)
  /-- DECL record `k` decodes to the model record `r`. -/
  DeclAt : DeclImg → Nat → P.Rec → Prop
  /-- The kind tag of a record. -/
  tagOf : P.Rec → Nat
  tag_byte : ∀ d k r, DeclAt d k r → (d.dw.getD (4 * k) 0#64).toNat % 256 = tagOf r
  /-- The static access facts of the work region. -/
  Acc : BitVec 64 → BitVec 64 → Prop
  Live : P.St → G → P.Rec → Prop
  Grows : P.St → G → P.St → G → Prop
  /-- A grown layout keeps every record live (the store only grows). -/
  live_kind : ∀ σ g σ' g' r, Live σ g r → Grows σ g σ' g' → Live σ' g' r
  basis_stable : ∀ σ g σ' g' r, Live σ g r → Grows σ g σ' g' → P.kind r σ = .ok ((), σ') →
    P.basisOk σ' r = some true → P.basisOk σ r = some true
  /-- How far the arena has been gone over for the declarations' nodes: a handle, handed down to the arms in the upper half of `rdi`. -/
  cur : P.St → Nat
  /-- The cursor is a node, and the arena is laid out up to it. -/
  CurOK : P.St → G → Prop
  cur_lt : ∀ σ g, CurOK σ g → cur σ < 2 ^ 32
  /-- A grown layout keeps it where the cursor stays. -/
  cur_grows : ∀ σ g σ' g', CurOK σ g → Grows σ g σ' g' → cur σ' = cur σ → CurOK σ' g'
  cur_gate : ∀ r σ σ', P.gateBefore r σ = .ok ((), σ') → cur σ' = cur σ
  LoOK : G → BitVec 64 → Prop
  /-- An install keeps it. -/
  lo_grows : ∀ σ g σ' g' lo, Grows σ g σ' g' → LoOK g lo → LoOK g' lo
  Inv : P.St → G → Prop
  /-- It is read off the cells: any memory that holds the view holds it. -/
  inv_of : ∀ S B σ g (m : Mem 64) (F : SepProp), m ⊨ V S B σ g ∗ F → Inv σ g
  Own : P.St → P.Rec → Prop := fun _ _ => True
  /-- A grown layout keeps it for a live record. -/
  own_grows : ∀ σ g σ' g' r, Live σ g r → Own σ r → Grows σ g σ' g' → Own σ' r := by intros; exact True.intro

variable (I : Iface)

def room : Nat := 4096

/-- **The stack area** `[lo, rsp)` of an entry `t`, owned. -/
def StackCells (lo : BitVec 64) (t : MachineData) : SepProp :=
  memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat)

/-- The cells of a model state at the declaration level: DECL / BLOCK and the view. -/
def Cells (S B : BitVec 64) (d : DeclImg) (σ : I.P.St) (g : I.G) : SepProp :=
  DeclCells S d ∗ I.V S B σ g

/-- The access facts a function of this level is handed: the region's, and the cells it reads. -/
def AccD [XHost] (S B : BitVec 64) (d : DeclImg) : Prop :=
  I.Acc S B ∧ DeclRd S d

/-- The ghost of a call on one record. -/
structure KArgs where
  S : BitVec 64
  B : BitVec 64
  d : DeclImg
  σ : I.P.St
  g : I.G
  k : Nat
  r : I.P.Rec
  /-- The lowest byte of the stack area. -/
  lo : BitVec 64

def RecArgs (need : Nat) (x : KArgs I) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec = BitVec.ofNat 64 x.k ∧
    x.k < x.d.n ∧ x.k < 2 ^ 32 ∧ DeclShape x.d ∧ I.DeclAt x.d x.k x.r ∧ I.Live x.σ x.g x.r ∧
    I.LoOK x.g x.lo ∧ x.lo.toNat + need ≤ t.regs.rsp.toBitVec.toNat

def OwnAt (d : DeclImg) (k : Nat) (σ : I.P.St) (r : I.P.Rec) : Prop := ConLecheX86.Prove.F1.Decl.ownBit (d.dw.getD (4 * k) 0#64) = 1 → I.Own σ r

theorem OwnAt.grows {d : DeclImg} {k : Nat} {σ σ' : I.P.St} {g g' : I.G} {r : I.P.Rec} (h : OwnAt I d k σ r) (hl : I.Live σ g r) (hg : I.Grows σ g σ' g') : OwnAt I d k σ' r :=
  fun hb => I.own_grows _ _ _ _ _ hl (h hb) hg

def RecArgsC (need : Nat) (x : KArgs I) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec = BitVec.ofNat 64 (x.k + 2 ^ 32 * I.cur x.σ) ∧
    x.k < x.d.n ∧ x.k < 2 ^ 32 ∧ DeclShape x.d ∧ (I.DeclAt x.d x.k x.r ∧ OwnAt I x.d x.k x.σ x.r) ∧ I.Live x.σ x.g x.r ∧
    I.LoOK x.g x.lo ∧ x.lo.toNat + need ≤ t.regs.rsp.toBitVec.toNat ∧ I.CurOK x.σ x.g

theorem rdi_low {v : BitVec 64} {k c : Nat} (h : v = BitVec.ofNat 64 (k + 2 ^ 32 * c)) (hk : k < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 v) = BitVec.ofNat 64 k := by
  rw [h]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

/-- **The kind's checks and install** (`decl_kind`'s contract with `tg = none`; each arm's with `tg = some b`,
the arm of kind tag `b`): the model's `kind r σ` returns `σ'`, the cells are those of `σ'` in a layout `g'` that
grows `g`. -/
def kindC [XHost] (tg : Option Nat) : Contract (KArgs I) where
  pre x t := Cells I x.S x.B x.d x.σ x.g ∗ StackCells x.lo t
  args x t := RecArgsC I room x t ∧ ∀ b, tg = some b → I.tagOf x.r = b
  post x t _ := ∃∗ p : I.P.St × I.G, ⌜I.P.kind x.r x.σ = .ok ((), p.1) ∧ I.Grows x.σ x.g p.1 p.2⌝ ∗
    (Cells I x.S x.B x.d p.1 p.2 ∗ StackCells x.lo t)
  ends _ t a s := GiveUpAt t a s
  acc x t := AccD I x.S x.B x.d ∧ StackArea x.lo t.regs.rsp.toBitVec

structure Gated (S B : BitVec 64) (r : I.P.Rec) (σ : I.P.St) (g : I.G) (p : (I.P.St × I.G) × (I.P.St × I.G)) :
    Prop where
  before : I.P.gateBefore r σ = .ok ((), p.1.1)
  kind : I.P.kind r p.1.1 = .ok ((), p.2.1)
  after : I.P.gateAfter p.2.1 r = none
  grow1 : I.Grows σ g p.1.1 p.1.2
  grow2 : I.Grows p.1.1 p.1.2 p.2.1 p.2.2
  grow : I.Grows σ g p.2.1 p.2.2
  top : I.top S B p.1.2 = I.top S B g
  inv : I.Inv p.1.1 p.1.2

def gateC [XHost] : Contract (KArgs I) where
  pre x t := Cells I x.S x.B x.d x.σ x.g ∗ StackCells x.lo t
  args x t := RecArgsC I (room + 16) x t
  post x t _ := ∃∗ p : (I.P.St × I.G) × (I.P.St × I.G), ⌜Gated I x.S x.B x.r x.σ x.g p⌝ ∗
    (Cells I x.S x.B x.d p.2.1 p.2.2 ∗ StackCells x.lo t)
  ends _ t a s := GiveUpAt t a s
  acc x t := AccD I x.S x.B x.d ∧ StackArea x.lo t.regs.rsp.toBitVec

def basisC [XHost] : Contract (KArgs I) where
  pre x t := Cells I x.S x.B x.d x.σ x.g ∗ StackCells x.lo t
  args x t := RecArgs I room x t
  post x t _ := Cells I x.S x.B x.d x.σ x.g ∗ StackCells x.lo t
  res x _ s := s.regs.rax.toBitVec.setWidth 32 ≠ 0#32 → I.P.basisOk x.σ x.r = some true
  ends _ t a s := GiveUpAt t a s
  acc x t := AccD I x.S x.B x.d ∧ StackArea x.lo t.regs.rsp.toBitVec

structure FArgs where
  S : BitVec 64
  B : BitVec 64
  d : DeclImg
  σ0 : I.P.St
  g0 : I.G
  σ : I.P.St
  g : I.G
  r : I.P.Rec
  lo : BitVec 64

def factsC [XHost] : Contract (FArgs I) where
  pre x t := Cells I x.S x.B x.d x.σ x.g ∗ StackCells x.lo t
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec = I.top x.S x.B x.g0 ∧
    I.P.kind x.r x.σ0 = .ok ((), x.σ) ∧ I.Grows x.σ0 x.g0 x.σ x.g ∧ I.LoOK x.g x.lo ∧
    x.lo.toNat + room ≤ t.regs.rsp.toBitVec.toNat ∧ I.Inv x.σ0 x.g0
  post x t _ := Cells I x.S x.B x.d x.σ x.g ∗ StackCells x.lo t
  res x _ s := s.regs.rax.toBitVec.setWidth 32 ≠ 0#32 → I.P.factsOk x.σ0 x.σ x.r = true
  ends _ t a s := GiveUpAt t a s
  acc x t := AccD I x.S x.B x.d ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- **One record of the fold** (decl_step's contract): the model's `declStep P r σ` returns `σ'`. Its own frame
(two pushes, a pad word, the calls' return slot: 32 bytes) and decl_gate's lie in the stack area above `room`. -/
def stepC [XHost] : Contract (KArgs I) where
  pre x t := Cells I x.S x.B x.d x.σ x.g ∗ StackCells x.lo t
  args x t := RecArgsC I (room + 48) x t
  post x t _ := ∃∗ p : I.P.St × I.G, ⌜ConLecheX86.Model.declStep I.P x.r x.σ = .ok ((), p.1) ∧
    I.Grows x.σ x.g p.1 p.2⌝ ∗ (Cells I x.S x.B x.d p.1 p.2 ∗ StackCells x.lo t)
  ends _ t a s := GiveUpAt t a s
  acc x t := AccD I x.S x.B x.d ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- The cells of ORDER (drv_fold's): S_ORDER_BASE (S+1192), S_ORDER_N (S+1200), the u32 entries. -/
def OrderCells (S ob : BitVec 64) (os : List (BitVec 32)) : SepProp :=
  ((S + 1192#64) ↦₆₄ ob) ∗ ((S + 1200#64) ↦₆₄ BitVec.ofNat 64 os.length) ∗ (ob ↦₃₂* os)

/-- The ghost of `drv_fold`: the front's state `σ0` and record list `rs`, ORDER at `ob` with entries `os`. -/
structure DArgs where
  S : BitVec 64
  B : BitVec 64
  d : DeclImg
  σ0 : I.P.St
  g0 : I.G
  ob : BitVec 64
  os : List (BitVec 32)
  rs : List I.P.Rec
  lo : BitVec 64

/-- What the names bits of the listed records say, in the state `σ`. -/
def OwnV (d : DeclImg) (os : List (BitVec 32)) (rs : List I.P.Rec) (σ : I.P.St) : Prop :=
  ∀ i (hi : i < rs.length), (os.getD i 0#32).toNat < d.n → OwnAt I d (os.getD i 0#32).toNat σ rs[i]

theorem OwnV.grows {d : DeclImg} {os : List (BitVec 32)} {rs : List I.P.Rec} {σ σ' : I.P.St} {g g' : I.G} (h : OwnV I d os rs σ) (hl : ∀ r ∈ rs, I.Live σ g r)
    (hg : I.Grows σ g σ' g') : OwnV I d os rs σ' := fun i hi hk => (h i hi hk).grows I (hl _ (List.getElem_mem hi)) hg

def RecsV (d : DeclImg) (os : List (BitVec 32)) (rs : List I.P.Rec) (σ : I.P.St) : Prop :=
  rs.length = os.length ∧
    (∀ i (hi : i < rs.length), (os.getD i 0#32).toNat < d.n → I.DeclAt d (os.getD i 0#32).toNat rs[i]) ∧ OwnV I d os rs σ

/-- **The declaration fold** (drv_fold's contract): the model's `fold P rs σ0` returns `σn`. Its own frame (three
pushes and the call's return slot: 32 bytes), decl_step's and decl_gate's lie in the stack area above `room`. -/
def foldC [XHost] : Contract (DArgs I) where
  pre x t := (Cells I x.S x.B x.d x.σ0 x.g0 ∗ OrderCells x.S x.ob x.os) ∗ StackCells x.lo t
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ DeclShape x.d ∧ x.os.length < 2 ^ 32 ∧
    RecsV I x.d x.os x.rs x.σ0 ∧ (∀ r ∈ x.rs, I.Live x.σ0 x.g0 r) ∧ I.LoOK x.g0 x.lo ∧
    x.lo.toNat + (room + 80) ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := ∃∗ p : I.P.St × I.G, ⌜ConLecheX86.Model.fold I.P x.rs x.σ0 = .ok ((), p.1)⌝ ∗
    ((Cells I x.S x.B x.d p.1 p.2 ∗ OrderCells x.S x.ob x.os) ∗ StackCells x.lo t)
  ends _ t a s := GiveUpAt t a s
  acc x t := AccD I x.S x.B x.d ∧ X86WP.RdOK x.ob (4 * x.os.length) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- The cells with DECL word `j` taken out, at the address `ea` (the form a load computes). -/
theorem cells_split (S B : BitVec 64) (d : DeclImg) (σ : I.P.St) (g : I.G) (j : Nat) (hj : j < d.dw.length)
    (ea : BitVec 64) (hea : d.db + BitVec.ofNat 64 (8 * j) = ea) :
    Cells I S B d σ g =
      (((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
        ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
        ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
        ((ea ↦₆₄ d.dw.getD j 0#64) ∗ ((d.db ↦₆₄* d.dw.take j) ∗ ((ea + 8#64) ↦₆₄* d.dw.drop (j + 1)))) ∗
        (d.bb ↦₆₄* d.bw)) ∗ I.V S B σ g := by
  simp only [Cells, DeclCells]
  rw [WordList.words_cell d.db d.dw j hj, hea]

/-! ## Lemmas the three proofs share -/

section Grants

open X86WP.Heap.SepProp

/-- The rest of the grant at a call after the frame's pad word: the pad word,
the call's return slot, the callee's grant. -/
theorem grant_pad_call (r : BitVec 64) (dg : Nat) (hd : dg + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dg) dg) := by
  rw [memRegion_split_top (n := 8) (by lia) hd, show dg + 16 - 8 = dg + 8 by lia]
  have ha : r - BitVec.ofNat 64 (dg + 16) = (r - 8#64) - BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ha, memRegion_split_top (r := r - 8#64) (n := 8) (by lia) (by lia), show dg + 8 - 8 = dg by lia]
  have hb : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hc : r - 8#64 - BitVec.ofNat 64 (dg + 8) = r - 16#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hb, hc]

/-- A grant of `dc + 32` bytes below `r` as a frame of four words (two or three pushes, a pad, the call's return
slot) and the callee's grant. -/
theorem grant_frame32 (r : BitVec 64) (dc : Nat) (hd : dc + 32 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dc + 32)) (dc + 32) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 dc) dc))) := by
  rw [show dc + 32 = (dc + 16) + 16 by lia, grant_pad_call r (dc + 16) (by lia),
    grant_pad_call (r - 16#64) dc (by lia)]
  have e1 : r - 16#64 - 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 16#64 - 16#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2]

/-- The cells of `σ'` give the post of a function whose model returns `σ'`. -/
theorem cells_post {S B : BitVec 64} {d : DeclImg} {σ' : I.P.St} {g' : I.G} {T : SepProp}
    {φ : I.P.St × I.G → Prop} (h : φ (σ', g')) :
    Cells I S B d σ' g' ∗ T ⊢ ∃∗ p : I.P.St × I.G, ⌜φ p⌝ ∗ (Cells I S B d p.1 p.2 ∗ T) :=
  fun m hm => ⟨(σ', g'), pure_intro h m hm⟩

/-- The top 32 bytes below `r` as four words (two or three pushes, a pad, a call's return slot). -/
theorem frame32 (r : BitVec 64) :
    memRegion (r - 32#64) 32 =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8)) := by
  have := grant_frame32 r 0 (by lia)
  rw [memRegion_zero, sepConj_emp] at this
  exact this

/-- The top `n` bytes of a stack area `[lo, r)` taken off: what is left is the area of the stack pointer `r - n`. -/
theorem stack_split {lo r : BitVec 64} {n : Nat} (h : lo.toNat + n ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - BitVec.ofNat 64 n).toNat - lo.toNat) ∗ memRegion (r - BitVec.ofNat 64 n) n := by
  have hr := r.isLt
  have hsub : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [hsub]
  have e : r.toNat - lo.toNat = (r.toNat - n - lo.toNat) + n := by lia
  rw [e, memRegion_split lo _ n (by lia)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

end Grants

section Shared

open X86WP.Heap.SepProp
open ConLecheX86.Prove.Exit (GiveUp)

variable [XHost]

/-- **A tail jump (taken or not, conditional or not) into a contract, as an exit of a region**: at the jump the
stack is as at the function's entry (the return cell `ra` at `rsp`, the reservation below it), the callee's `pre`
and the caller's frame `R` beside; every outcome of the callee continues to `T`. -/
theorem exit_tail {α : Type} {c : Contract α} {d : Nat} {e : Int64} (hc : c.Meets d e) {x : α} {R : SepProp}
    {ra : Int64} {s : MachineData} {M : DataMem → Prop} {T : MachineState → Prop} (hd : d ≤ 2 ^ 64)
    (hmem : ∀ m, M m → m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x s.noMem ∗ R))
    (hal : Kraken.X64.Stack.EntryAligned s) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    (hout : ∀ m st, M m → c.Outcome d x R ra { s with dmem := m } st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) e s M := by
  refine X86WP.Loop.exit_runs fun m hm => ?_
  have h1 := hmem m hm
  exact hc.use (x := x) (R := R) (ra := ra) (t := { s with dmem := m })
    ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h) (sat_split_retCell h1)⟩
    hargs hacc hstk (fun st h => Eventually.done _ (hout m st hm h))

omit [XHost] in
/-- The memory at an end: everything but the caller's frame is any heap. -/
theorem end_mem {A B C R : SepProp} {m : DataMem} (h : m ⊨ A ∗ B ∗ (C ∗ R)) : m ⊨ anyHeap ∗ R := by
  refine Satisfies.mono ?_ h
  rw [← sepConj_assoc, ← sepConj_assoc]
  exact sepConj_mono (entails_anyHeap _) (entails_refl _)

/-- A give-up end reached in a state `s` that keeps `r14 r15`, DF and `Kept` of the entry `t`. -/
theorem giveUpAt_of {t s : MachineData} {a : Int64} (ha : GiveUp a) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s) : GiveUpAt t a s :=
  ⟨ha, h14, h15, hdf, hk⟩

omit [XHost] in
/-- An outcome of a callee entered (by a tail jump) in `s` is an outcome of the caller entered in `t`, when `s` keeps
what `Ret` and `Kept` read of `t` and the two contracts' post, res and ends agree. -/
theorem outcome_tail {α β : Type} {c : Contract α} {c' : Contract β} {d : Nat} {x : α} {y : β} {R : SepProp}
    {ra : Int64} {t s : MachineData} {st : MachineState} (h : c.Outcome d x R ra s st)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hpost : c.post x s.noMem = c'.post y t.noMem)
    (hres : ∀ v, c.res x s.noMem v → c'.res y t.noMem v)
    (hends : ∀ a v, c.ends x s.noMem a v → c'.ends y t.noMem a v) : c'.Outcome d y R ra t st := by
  rcases h with ⟨hpc, ⟨hr1, hr2, hr3, hr4⟩, hk, hres'⟩ | ⟨he, hm⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr3
    refine Or.inl ⟨hpc, ⟨by rw [hr1, hsp], hr2, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4,
      b5.trans a5, b6.trans a6⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, hres _ hres'⟩
    rw [← hpost, ← hsp]; exact hr4
  · exact Or.inr ⟨hends _ _ he, hm⟩

/-- The give-up ends of a callee entered in `s` are the caller's (entered in `t`). -/
theorem ends_tail {t s : MachineData} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hk : Kept t s) (a : Int64) (v : MachineData) (h : GiveUpAt s.noMem a v) : GiveUpAt t.noMem a v :=
  h.trans h14 h15 hk

omit [XHost] in
/-- The memory after a call whose post opens one ghost value under a pure fact. -/
theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- `sat_open1` under a WP judgement. -/
theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

/-- The view's invariant, read off a memory that holds a level's cells (`Iface.inv_of` after a rearrangement). -/
theorem inv_cells {S B : BitVec 64} {d : DeclImg} {σ : I.P.St} {g : I.G} {A C R : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ (Cells I S B d σ g ∗ C) ∗ R) : I.Inv σ g := by
  refine I.inv_of S B σ g m (A ∗ DeclCells S d ∗ C ∗ R) ?_
  have e : (A ∗ (Cells I S B d σ g ∗ C) ∗ R) = (I.V S B σ g ∗ (A ∗ DeclCells S d ∗ C ∗ R)) := by
    simp only [Cells]; ac_rfl
  rw [← e]; exact hm

/-- `inv_cells` under a WP judgement: the invariant may be assumed. -/
theorem wpS_inv {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {S B : BitVec 64} {d : DeclImg} {σ : I.P.St} {g : I.G} {A C R : SepProp}
    (h : I.Inv σ g → X86WP.wpS p Q E s (Satisfies (A ∗ (Cells I S B d σ g ∗ C) ∗ R))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ (Cells I S B d σ g ∗ C) ∗ R)) :=
  fun m hm => h (inv_cells I hm) m hm

/-- `sat_open1` with one part before the opened post (the room form of a call, `wpS_callR'`). -/
theorem wpS_open1r {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (Satisfies (A ∗ (C a ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) := by
  refine fun m hm => ?_
  have hm' : m ⊨ A ∗ emp ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F) := by rw [emp_sepConj]; exact hm
  obtain ⟨a, hφ, hm''⟩ := sat_open1 hm'
  rw [emp_sepConj] at hm''
  exact h a hφ m hm''

omit [XHost] in
/-- Every part but the frame `R` is dropped into `anyHeap`. -/
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
/-- `anyHeap` absorbs a part of the frame next to it. -/
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- `xdrop hm`: close `m ⊨ anyHeap ∗ R` from `hm : m ⊨ A₁ ∗ (A₂ ∗ ... ∗ R)` (every part but the frame dropped). -/
macro "xdrop " h:term : tactic =>
  `(tactic| (have hdrop := any_frame $h; repeat (first | with_reducible exact hdrop | replace hdrop := any_absorb hdrop)))

end Shared

end ConLecheX86.Prove.F9.Decl
