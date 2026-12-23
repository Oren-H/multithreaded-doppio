import ConLecheX86.F2.Prove.UwL.Base
import ConLecheX86.F2.Prove.UwL.Model
import ConLecheX86.F2.Prove.UwL.Code

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.UwL

noncomputable section

/-- A stage: the state, its image, `S_FUEL`. -/
structure St (V : KView) where
  σ : RState
  x : KImg V
  φ : Nat

/-- What a call fixes: the limits of the store, the bodies and the machine's functions, the walk of levels and values, the rank, the bytes below `rsp`. -/
structure Env where
  L : Lim2
  C : EnvV → Bool → KnotH → WmFns
  K : EnvV → Nat → Bool → KnotH
  lr : EnvV → Handle → Handle → Array Handle → RM Handle
  n : Nat
  nu : Nat

/-- The unfolding, as the contract's parameter. -/
def Env.UW (E : Env) : Loop.UnfoldM := fun e k fe d lim i => unfoldLimHF2 E.L E.C fe e k (E.lr fe) d lim i

variable [XHost] {W : KView} (E : Env) (x : KArgs (KView.withEnv W) HDL) (R : SepProp) (ra : Int64) (t : MachineData)

/-- The contract. -/
abbrev Ct (W : KView) (E : Env) : Contract (KArgs (KView.withEnv W) HDL) := uwlC (KView.withEnv W) E.K E.UW E.n E.nu

/-- The knot below. -/
abbrev kn : KnotH := E.K x.fe E.n x.e

/-! ## What is left of the model, at the call's arguments -/

abbrev valX (lim : Option Nat) (v : Handle) (args : List Handle) := someR (valR E.L E.C x.fe x.e (kn E x) x.a.d lim x.a.i v args)
abbrev goX (lim : Option Nat) (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) :=
  someR (goR E.L E.C x.fe x.e (kn E x) (E.lr x.fe) x.a.d lim x.a.i v args raw b)
abbrev peelX (lim : Option Nat) (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat) :=
  someR (peelR (L := E.L) (C := E.C) (fe := x.fe) (eg := x.e) (k := kn E x) (lr := E.lr x.fe) (d := x.a.d) (lim := lim) (e := x.a.i) (v := v) (args := args)
    (raw := raw) b i)
abbrev lookX (lim : Option Nat) (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat) :=
  someR (lookR E.L E.C x.fe x.e (kn E x) (E.lr x.fe) x.a.d lim x.a.i v args raw b i)
abbrev instX (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat) := someR (instR (kn E x) (E.lr x.fe) x.a.d args raw b i)
abbrev mkX (args : List Handle) (a : Handle) (i : Nat) := someR (mkR (kn E x) x.a.d args a i)
abbrev tailX (a : Handle) := someR (tailR (kn E x) x.a.d a)
abbrev constX (args : List Handle) (hd n : Handle) := someR (constR E.L E.C x.fe x.e (kn E x) (E.lr x.fe) x.a.d x.a.lim x.a.i args hd n)
abbrev copyX (args : List Handle) (hd : Handle) := someR (copyR E.L E.C x.fe x.e (kn E x) x.a.d x.a.i args hd)

abbrev start : RM (Option (Handle × Nat)) := unfoldLimHF2 E.L E.C x.fe x.e (kn E x) (E.lr x.fe) x.a.d x.a.lim x.a.i

/-! ## The state facts -/

/-- **What every region is given**: the contract's facts at the entry. -/
structure Ent : Prop where
  args : (Ct W E).args x t.noMem
  acc : (Ct W E).acc x t.noMem
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  df : t.df = false
  nu : 4096 ≤ E.nu
  nu' : E.nu ≤ 65536

structure Way (g : St (KView.withEnv W)) (run : RM (Option (Handle × Nat))) (s : MachineData) : Prop where
  step : unfoldLimHF2 E.L E.C x.fe x.e (kn E x) (E.lr x.fe) x.a.d x.a.lim x.a.i x.σ = run g.σ
  rep : KRep (KView.withEnv W) x.fe g.x g.σ
  geo : KGeom (KView.withEnv W) x.x g.x
  ext : x.σ.store.Ext g.σ.store
  fuel : g.φ ≤ x.φ
  pads : KPadsKept x.σ.store g.σ.store x.x.img g.x.img
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false

/-- The entry's stage, with another `S_FUEL`. -/
def g0 (φ : Nat) : St (KView.withEnv W) := ⟨x.σ, x.x, φ⟩

/-- Mode A. -/
def InA (s : MachineData) : Prop := s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.rbx.toBitVec.toNat = x.a.i

/-- Mode W. -/
def InW (s : MachineData) : Prop := s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 - 1104#64 ∧ s.regs.rbx.toBitVec.toNat = x.a.i

/-- Mode L with `k` arguments: the frame's top is `rsp + r13`; the stack left below. -/
structure InL (k : Nat) (s : MachineData) : Prop where
  top : s.regs.rsp.toBitVec + s.regs.r13.toBitVec = t.regs.rsp.toBitVec - 40#64
  r13 : s.regs.r13.toBitVec.toNat = 80 + bufSz k
  r12 : s.regs.r12.toBitVec.toNat = k
  k1 : 1 ≤ k
  k32 : k < 2 ^ 32
  room : x.lo.toNat + (E.nu - 1144) ≤ s.regs.rsp.toBitVec.toNat
  low : s.regs.rsp.toBitVec.toNat + 80 + bufSz k + 40 = t.regs.rsp.toBitVec.toNat

/-- Mode L before the values are put in: `e` in `rbx`, the value in `rbp`, the buffer's address in `r9`. -/
def InB (v : Handle) (k : Nat) (s : MachineData) : Prop :=
  InL E x t k s ∧ s.regs.rbx.toBitVec.toNat = x.a.i ∧ s.regs.rbp.toBitVec.toNat = v ∧
    s.regs.r9.toBitVec = s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64 - BitVec.ofNat 64 (4 * k)

/-! ## The memory of the modes -/

/-- The knot's cells and words at a stage and the stack area below `b`. -/
def Knot (g : St (KView.withEnv W)) (b : BitVec 64) : SepProp :=
  KCells (KView.withEnv W) x.S x.B g.x ∗ KnotWords x.S x.lim g.φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)

def MemA (g : St (KView.withEnv W)) (b : BitVec 64) : SepProp := TailFr ra t b ∗ (Knot x g b ∗ R)

def MemW (g : St (KView.withEnv W)) (A : List Handle) (b : BitVec 64) : SepProp :=
  TailFr ra t (b + 1104#64) ∗ (Knot x g b ∗ (memRegion b (1024 - 4 * A.length) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (b + BitVec.ofNat 64 (1024 - 4 * A.length)) (A.map (BitVec.ofNat 32)) ∗ (memRegion (b + 1024#64) 80 ∗ R))))

/-- The word that holds the constant whose levels are to come. -/
def LCell (raw : Option Handle) (a : BitVec 64) : SepProp :=
  match raw with
  | none => memRegion a 8
  | some c => a ↦₆₄ BitVec.ofNat 64 c

/-- The buffer `Bf` between the padding and the 80 bytes; `r0` the frame's top, `b` the stack pointer. -/
def MemL (g : St (KView.withEnv W)) (k : Nat) (Bf : SepProp) (raw : Option Handle) (r0 b : BitVec 64) : SepProp :=
  TailFr ra t r0 ∗ (Knot x g b ∗ (memRegion b (bufSz k - 4 * k) ∗ (Bf ∗ ((memRegion (r0 - 80#64) 24 ∗ (LCell raw (r0 - 56#64) ∗ memRegion (r0 - 48#64) 48)) ∗ R))))

/-- The arguments in the buffer. -/
def Args (args : List Handle) (r0 : BitVec 64) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 (r0 - 80#64 - BitVec.ofNat 64 (4 * args.length)) (args.map (BitVec.ofNat 32))

/-! ## The cuts -/

/-- Where no value is kept, the walks that count lead to the value made at the levels. -/
def NoRaw : Prop := ∀ args hd nm us, Red.appArgsAccS x.σ.store x.a.i [] = some args → Red.appFnS x.σ.store x.a.i = some hd →
  x.σ.store.viewE? hd = some (.const nm us) → probeConstVal hd x.σ = .ok (none, x.σ) → constX E x args hd nm x.σ = copyX E x args hd x.σ

/-- `numArgs`, the head, the arguments of the side: what a walk has done at the function `cur` with `A` stored. -/
structure Walk (cur : Handle) (A : List Handle) : Prop where
  args : Red.appArgsAccS x.σ.store x.a.i [] = Red.appArgsAccS x.σ.store cur A
  hd : Red.appFnS x.σ.store x.a.i = Red.appFnS x.σ.store cur
  app : ∃ f a, x.σ.store.viewE? cur = some (.app f a)

/-- A counting walk at `cur`, `m` arguments passed. -/
structure Cnt (cur : Handle) (m : Nat) : Prop where
  num : Red.numArgsS x.σ.store x.a.i 0 = Red.numArgsS x.σ.store cur m
  hd : Red.appFnS x.σ.store x.a.i = Red.appFnS x.σ.store cur

inductive Cut (V : KView)
  | entry
  | w2 (cur : Handle) (A : List Handle)
  | wdone (hd : Handle) (args : List Handle)
  | wback
  | sl (cur : Handle) (m : Nat)
  | sldone (hd : Handle) (m : Nat)
  | ef0 (hd nm : Handle) (m : Nat)
  | efk (φ : Nat) (hd : Handle) (m : Nat)
  | wraw (hd nm : Handle) (args : List Handle)
  | wgo (g : St V) (hd v b : Handle) (args : List Handle)
  | cvk (g : St V) (lim : Option Nat) (v : Handle) (args : List Handle)
  | buf (g : St V) (lim : Option Nat) (v : Handle) (args : List Handle)
  | lam (g : St V) (lim : Option Nat) (v b : Handle) (args : List Handle)
  | cp (g : St V) (lim : Option Nat) (v b : Handle) (args : List Handle) (cur : Handle) (j : Nat)
  | lbody (g : St V) (lim : Option Nat) (v b : Handle) (args : List Handle)
  | peel (g : St V) (lim : Option Nat) (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat)
  | pend (g : St V) (lim : Option Nat) (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat)
  | look (g : St V) (lim : Option Nat) (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat) (h : Handle)
  | lookh (g : St V) (lim : Option Nat) (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat) (h : Handle)
  | lookc (g : St V) (lim : Option Nat) (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat) (rk : Nat)
  | go (g : St V) (lim : Option Nat) (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat)
  | inst (g : St V) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat)
  | insted (g : St V) (args : List Handle) (raw : Option Handle) (a : Handle) (i : Nat)
  | mk (g : St V) (args : List Handle) (raw : Option Handle) (a : Handle) (i : Nat)
  | lamfree (g : St V) (args : List Handle) (raw : Option Handle) (a : Handle)
  | tailv (g : St V) (a : Handle)
  | core (g : St V) (args : List Handle) (raw : Option Handle) (r : Handle)

structure Body (g : St (KView.withEnv W)) (run : RM (Option (Handle × Nat))) (v : Handle) (args : List Handle) (raw : Option Handle) (s : MachineData) : Prop where
  way : Way E x t g run s
  inb : InB E x t v args.length s
  live : LiveE g.σ.store v
  args : Red.appArgsAccS g.σ.store x.a.i [] = some args
  raw_ : ∀ c, raw = some c → g.σ.store.lbr x.a.i = 0 ∧ g.σ.store.lbr v = 0 ∧ Red.appFnS g.σ.store x.a.i = some c ∧
    ∃ nm us cv hint, g.σ.store.viewE? c = some (.const nm us) ∧ x.fe.base.findH g.σ.store nm = some (.defnInfo cv v hint) ∧
      x.fe.findV g.σ.store nm = some (.defnInfo cv v hint) ∧ g.σ.store.lsLen? us = some cv.lps.length

/-- The body `b` with `i` of `k` arguments consumed, its variables below `i` where the value is closed. -/
structure At (g : St (KView.withEnv W)) (v b : Handle) (i k : Nat) : Prop where
  i1 : 1 ≤ i
  ik : i ≤ k
  live : LiveE g.σ.store b
  bnd : g.σ.store.lbr v = 0 → ∃ T, g.σ.store.decodeE b = some T ∧ GdS i T

variable (W) in
/-- **The cut table.** -/
def cuts : Cuts (Cut (KView.withEnv W)) where
  lab
    | .entry => "unfold_whnf_c"
    | .w2 .. => "unfold_whnf_c__w2"
    | .wdone .. => "unfold_whnf_c__w_done"
    | .wback => "unfold_whnf_c__w_back"
    | .sl .. => "unfold_whnf_c__sl_loop"
    | .sldone .. => "unfold_whnf_c__sl_done"
    | .ef0 .. => "unfold_whnf_c__ef0"
    | .efk .. => "unfold_whnf_c__ef_k"
    | .wraw .. => "unfold_whnf_c__w_raw"
    | .wgo .. => "unfold_whnf_c__w_go"
    | .cvk .. => "unfold_whnf_c__cv_k"
    | .buf .. => "unfold_whnf_c__buf"
    | .lam .. => "unfold_whnf_c__lam"
    | .cp .. => "unfold_whnf_c__wm2f2l"
    | .lbody .. => "unfold_whnf_c__lbody"
    | .peel _ _ _ _ raw _ _ => if raw.isSome then "unfold_whnf_c__r_peel" else "unfold_whnf_c__peel"
    | .pend _ _ _ _ raw _ _ => if raw.isSome then "unfold_whnf_c__r_peel_end" else "unfold_whnf_c__peel_end"
    | .look _ _ _ _ raw _ _ _ => if raw.isSome then "unfold_whnf_c__r_look" else "unfold_whnf_c__look"
    | .lookh _ _ _ _ raw _ _ _ => if raw.isSome then "unfold_whnf_c__r_look_h" else "unfold_whnf_c__look_h"
    | .lookc _ _ _ _ raw _ _ _ => if raw.isSome then "unfold_whnf_c__r_look_c" else "unfold_whnf_c__look_c"
    | .go _ _ _ _ raw _ _ => if raw.isSome then "unfold_whnf_c__r_look_go" else "unfold_whnf_c__look_go"
    | .inst _ _ raw _ _ => if raw.isSome then "unfold_whnf_c__r_inst" else "unfold_whnf_c__inst"
    | .insted .. => "unfold_whnf_c__insted"
    | .mk .. => "unfold_whnf_c__mk"
    | .lamfree .. => "unfold_whnf_c__lam_free"
    | .tailv .. => "unfold_whnf_c__tail_v"
    | .core .. => "unfold_whnf_c__core"
  pre
    | .entry => fun s => s = t
    | .w2 cur A => fun s => Way E x t (g0 x x.φ) (start E x) s ∧ InW x t s ∧ s.regs.r12.toBitVec = 0#64 ∧ s.regs.r10.toBitVec = limW x.a.lim ∧
        s.regs.rdx.toBitVec.toNat = cur ∧ s.regs.r9.toBitVec = s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - 4 * A.length) ∧
        A.length % 2 = 0 ∧ A.length ≤ 254 ∧ Walk x cur A
    | .wdone hd args => fun s => Way E x t (g0 x x.φ) (start E x) s ∧ InW x t s ∧ s.regs.r10.toBitVec = limW x.a.lim ∧
        s.regs.rdx.toBitVec.toNat = hd ∧ s.regs.r9.toBitVec = s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - 4 * args.length) ∧
        1 ≤ args.length ∧ args.length ≤ 255 ∧ Red.appArgsAccS x.σ.store x.a.i [] = some args ∧ Red.appFnS x.σ.store x.a.i = some hd
    | .wback => fun s => Way E x t (g0 x x.φ) (start E x) s ∧ InW x t s ∧ s.regs.r10.toBitVec = limW x.a.lim ∧ NoRaw E x ∧
        ∃ f a, x.σ.store.viewE? x.a.i = some (.app f a)
    | .sl cur m => fun s => Way E x t (g0 x x.φ) (start E x) s ∧ InA x t s ∧ s.regs.r10.toBitVec = limW x.a.lim ∧ NoRaw E x ∧
        s.regs.rdx.toBitVec.toNat = cur ∧ s.regs.r12.toBitVec.toNat = m ∧ Cnt x cur m ∧ ∃ f a, x.σ.store.viewE? cur = some (.app f a)
    | .sldone hd m => fun s => Way E x t (g0 x x.φ) (start E x) s ∧ InA x t s ∧ s.regs.r10.toBitVec = limW x.a.lim ∧ NoRaw E x ∧
        s.regs.rdx.toBitVec.toNat = hd ∧ s.regs.r12.toBitVec.toNat = m ∧ Red.numArgsS x.σ.store x.a.i 0 = some m ∧ Red.appFnS x.σ.store x.a.i = some hd
    | .ef0 hd nm m => fun s => Way E x t (g0 x x.φ) (start E x) s ∧ InA x t s ∧ s.regs.r10.toBitVec = limW x.a.lim ∧ NoRaw E x ∧
        s.regs.rbp.toBitVec.toNat = hd ∧ s.regs.rdi.toBitVec.toNat = nm ∧ s.regs.r12.toBitVec.toNat = m ∧ Red.numArgsS x.σ.store x.a.i 0 = some m ∧
        Red.appFnS x.σ.store x.a.i = some hd ∧ ∃ us, x.σ.store.viewE? hd = some (.const nm us)
    | .efk φ hd m => fun s => Way E x t (g0 x φ) (start E x) s ∧ InA x t s ∧ s.regs.r10.toBitVec = limW x.a.lim ∧ NoRaw E x ∧
        s.regs.rbp.toBitVec.toNat = hd ∧ s.regs.r12.toBitVec.toNat = m ∧ Red.numArgsS x.σ.store x.a.i 0 = some m ∧ Red.appFnS x.σ.store x.a.i = some hd
    | .wraw hd nm args => fun s => Way E x t (g0 x x.φ) (start E x) s ∧ InW x t s ∧ s.regs.r10.toBitVec = limW x.a.lim ∧
        s.regs.rdx.toBitVec.toNat = hd ∧ s.regs.rbp.toBitVec.toNat = hd ∧ s.regs.rdi.toBitVec.toNat = nm ∧ s.regs.r12.toBitVec.toNat = args.length ∧
        s.regs.r9.toBitVec = s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - 4 * args.length) ∧
        1 ≤ args.length ∧ args.length ≤ 255 ∧ Red.appArgsAccS x.σ.store x.a.i [] = some args ∧ Red.appFnS x.σ.store x.a.i = some hd ∧
        (∃ us, x.σ.store.viewE? hd = some (.const nm us)) ∧ x.σ.store.declOf nm ≠ 0 ∧ probeConstVal hd x.σ = .ok (none, x.σ)
    | .wgo g hd v b args => fun s => Way E x t g (goX E x x.a.lim v args (some hd) b) s ∧ InW x t s ∧ s.regs.r10.toBitVec = limW x.a.lim ∧
        s.regs.rdx.toBitVec.toNat = hd ∧ s.regs.rbp.toBitVec.toNat = v ∧ s.regs.r12.toBitVec.toNat = args.length ∧
        s.regs.r9.toBitVec = s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - 4 * args.length) ∧
        1 ≤ args.length ∧ args.length ≤ 255 ∧ g.σ.store = x.σ.store ∧ Red.appArgsAccS x.σ.store x.a.i [] = some args ∧ Red.appFnS x.σ.store x.a.i = some hd ∧
        (∃ ty, x.σ.store.viewE? v = some (.lam ty b)) ∧ x.σ.store.lbr x.a.i = 0 ∧ x.σ.store.lbr v = 0 ∧
        ∃ nm us cv hint, x.σ.store.viewE? hd = some (.const nm us) ∧ x.fe.base.findH x.σ.store nm = some (.defnInfo cv v hint) ∧
          x.fe.findV x.σ.store nm = some (.defnInfo cv v hint) ∧ x.σ.store.lsLen? us = some cv.lps.length
    | .cvk g lim v args => fun s => Way E x t g (valX E x lim v args) s ∧ InA x t s ∧ s.regs.r10.toBitVec = limW lim ∧
        s.regs.rax.toBitVec.toNat = v ∧ s.regs.r12.toBitVec.toNat = args.length ∧ LiveE g.σ.store v ∧ Red.appArgsAccS g.σ.store x.a.i [] = some args
    | .buf g lim v args => fun s => Way E x t g (valX E x lim v args) s ∧ InA x t s ∧
        s.regs.rbp.toBitVec.toNat = v ∧ s.regs.r12.toBitVec.toNat = args.length ∧ 1 ≤ args.length ∧ LiveE g.σ.store v ∧
        Red.appArgsAccS g.σ.store x.a.i [] = some args ∧ (∃ w, g.σ.store.viewE? v = some w ∧ ∀ ty b, w ≠ .lam ty b) ∧
        s.regs.rcx.toBitVec.toNat = bufSz args.length ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        bufSz args.length ≤ s.regs.rsp.toBitVec.toNat - x.lim.toNat
    | .lam g lim v b args => fun s => Way E x t g (goX E x lim v args none b) s ∧ InA x t s ∧ s.regs.r10.toBitVec = limW lim ∧
        s.regs.rbp.toBitVec.toNat = v ∧ s.regs.r12.toBitVec.toNat = args.length ∧ 1 ≤ args.length ∧ LiveE g.σ.store v ∧
        Red.appArgsAccS g.σ.store x.a.i [] = some args ∧ ∃ ty, g.σ.store.viewE? v = some (.lam ty b)
    | .cp g lim v b args cur j => fun s => Body E x t g (goX E x lim v args none b) v args none s ∧ s.regs.r10.toBitVec = limW lim ∧
        (∃ ty, g.σ.store.viewE? v = some (.lam ty b)) ∧ s.regs.rdi.toBitVec.toNat = cur ∧ s.regs.rdx.toBitVec.toNat = j ∧ s.regs.rsi = s.regs.r9 ∧
        1 ≤ j ∧ j ≤ args.length ∧ Red.appArgsAccS g.σ.store cur (args.drop j) = some args ∧ Red.numArgsS g.σ.store cur 0 = some j
    | .lbody g lim v b args => fun s => Body E x t g (goX E x lim v args none b) v args none s ∧ s.regs.r10.toBitVec = limW lim ∧
        ∃ ty, g.σ.store.viewE? v = some (.lam ty b)
    | .peel g lim v args raw b i => fun s => Body E x t g (peelX E x lim v args raw b i) v args raw s ∧ s.regs.r10.toBitVec = limW lim ∧
        At g v b i args.length ∧ i < args.length ∧ s.regs.rdi.toBitVec.toNat = b ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 i - s.regs.r12.toBitVec ∧ ∃ ty bb, g.σ.store.viewE? b = some (.lam ty bb)
    | .pend g lim v args raw b i => fun s => Body E x t g (lookX E x lim v args raw b i) v args raw s ∧ s.regs.r10.toBitVec = limW lim ∧
        At g v b i args.length ∧ s.regs.rdi.toBitVec.toNat = b ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 i - s.regs.r12.toBitVec
    | .look g lim v args raw b i h => fun s => Body E x t g (lookX E x lim v args raw b i) v args raw s ∧ s.regs.r10.toBitVec = limW lim ∧
        At g v b i args.length ∧ s.regs.rdi.toBitVec.toNat = b ∧ s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rax.toBitVec.toNat = h ∧ LiveE g.σ.store h ∧
        (∃ f a, g.σ.store.viewE? b = some (.app f a)) ∧ Red.appFnS g.σ.store b = Red.appFnS g.σ.store h
    | .lookh g lim v args raw b i h => fun s => Body E x t g (lookX E x lim v args raw b i) v args raw s ∧ s.regs.r10.toBitVec = limW lim ∧
        At g v b i args.length ∧ s.regs.rdi.toBitVec.toNat = b ∧ s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rax.toBitVec.toNat = h ∧ LiveE g.σ.store h ∧
        (∃ f a, g.σ.store.viewE? b = some (.app f a)) ∧ Red.appFnS g.σ.store b = some h
    | .lookc g lim v args raw b i rk => fun s => Body E x t g (lookX E x lim v args raw b i) v args raw s ∧ s.regs.r10.toBitVec = limW lim ∧
        At g v b i args.length ∧ s.regs.rdi.toBitVec.toNat = b ∧ s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rcx.toBitVec.toNat = rk ∧
        coreLook x.fe lim b g.σ = .ok (decide (limWord lim < rk), g.σ)
    | .go g lim v args raw b i => fun s => Body E x t g (lookX E x lim v args raw b i) v args raw s ∧ s.regs.r10.toBitVec = limW lim ∧
        At g v b i args.length ∧ s.regs.rdi.toBitVec.toNat = b ∧ s.regs.rsi.toBitVec.toNat = i ∧ coreLook x.fe lim b g.σ = .ok (true, g.σ)
    | .inst g args raw b i => fun s => ∃ v, Body E x t g (instX E x args raw b i) v args raw s ∧ At g v b i args.length ∧
        s.regs.rdi.toBitVec.toNat = b ∧ s.regs.rsi.toBitVec.toNat = i
    | .insted g args _ a i => fun s => Way E x t g (mkX E x args a i) s ∧ InL E x t args.length s ∧ LiveE g.σ.store a ∧
        (∀ h ∈ args, LiveE g.σ.store h) ∧ 1 ≤ i ∧ i ≤ args.length ∧ s.regs.rax.toBitVec.toNat = a ∧ s.regs.rbx.toBitVec.toNat = i
    | .mk g args _ a i => fun s => Way E x t g (mkX E x args a i) s ∧ InL E x t args.length s ∧ LiveE g.σ.store a ∧
        (∀ h ∈ args, LiveE g.σ.store h) ∧ 1 ≤ i ∧ i < args.length ∧ s.regs.rax.toBitVec.toNat = a ∧
        s.regs.rbx.toBitVec = BitVec.ofNat 64 i - BitVec.ofNat 64 args.length ∧ s.regs.rbp.toBitVec = s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64
    | .lamfree g args _ a => fun s => Way E x t g (tailX E x a) s ∧ InL E x t args.length s ∧ LiveE g.σ.store a ∧ s.regs.rax.toBitVec.toNat = a
    | .tailv g a => fun s => Way E x t g (tailX E x a) s ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ LiveE g.σ.store a ∧
        s.regs.rax.toBitVec.toNat = a
    | .core g args _ r => fun s => Way E x t g (fun σ => .ok (some (r, 4096), σ)) s ∧ InL E x t args.length s ∧ LiveE g.σ.store r ∧
        s.regs.rax.toBitVec.toNat = r ∧ g.φ + 4096 ≤ x.φ
  mem
    | .entry => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Knot x (g0 x x.φ) t.regs.rsp.toBitVec ∗ R))
    | .w2 _ A => fun s => Satisfies (MemW x R ra t (g0 x x.φ) A s.regs.rsp.toBitVec)
    | .wdone _ args | .wraw _ _ args => fun s => Satisfies (MemW x R ra t (g0 x x.φ) args s.regs.rsp.toBitVec)
    | .wback => fun s => Satisfies (MemW x R ra t (g0 x x.φ) [] s.regs.rsp.toBitVec)
    | .wgo g _ _ _ args => fun s => Satisfies (MemW x R ra t g args s.regs.rsp.toBitVec)
    | .sl .. | .sldone .. | .ef0 .. => fun s => Satisfies (MemA x R ra t (g0 x x.φ) s.regs.rsp.toBitVec)
    | .efk φ _ _ => fun s => Satisfies (MemA x R ra t (g0 x φ) s.regs.rsp.toBitVec)
    | .cvk g .. | .buf g .. | .lam g .. | .tailv g .. => fun s => Satisfies (MemA x R ra t g s.regs.rsp.toBitVec)
    | .cp g _ _ _ args _ j => fun s => Satisfies (MemL x R ra t g args.length (memRegion s.regs.r9.toBitVec (4 * j) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * j)) ((args.drop j).map (BitVec.ofNat 32))) none
        (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) s.regs.rsp.toBitVec)
    | .lbody g _ _ _ args => fun s => Satisfies (MemL x R ra t g args.length (Args args (s.regs.rsp.toBitVec + s.regs.r13.toBitVec)) none
        (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) s.regs.rsp.toBitVec)
    | .peel g _ _ args raw _ _ | .pend g _ _ args raw _ _ | .look g _ _ args raw _ _ _ | .lookh g _ _ args raw _ _ _ | .lookc g _ _ args raw _ _ _
      | .go g _ _ args raw _ _ | .inst g args raw _ _ | .insted g args raw _ _ | .mk g args raw _ _ | .lamfree g args raw _ | .core g args raw _ =>
        fun s => Satisfies (MemL x R ra t g args.length (Args args (s.regs.rsp.toBitVec + s.regs.r13.toBitVec)) raw
          (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 40 * 2 ^ 40
    | .w2 _ A => fun _ => 39 * 2 ^ 40 + (256 - A.length)
    | .wdone .. => fun _ => 38 * 2 ^ 40
    | .wraw .. => fun _ => 37 * 2 ^ 40
    | .wback => fun _ => 36 * 2 ^ 40
    | .sl cur _ => fun _ => 35 * 2 ^ 40 + cur
    | .sldone .. => fun _ => 34 * 2 ^ 40
    | .ef0 .. => fun _ => 33 * 2 ^ 40
    | .efk .. => fun _ => 32 * 2 ^ 40
    | .cvk .. => fun _ => 31 * 2 ^ 40
    | .buf .. => fun _ => 30 * 2 ^ 40
    | .lam .. => fun _ => 29 * 2 ^ 40
    | .cp _ _ _ _ _ _ j => fun _ => 28 * 2 ^ 40 + j
    | .lbody .. => fun _ => 27 * 2 ^ 40
    | .wgo .. => fun _ => 26 * 2 ^ 40
    | .peel _ _ _ args _ _ i => fun _ => 25 * 2 ^ 40 + (args.length - i)
    | .pend .. => fun _ => 24 * 2 ^ 40
    | .look _ _ _ _ _ _ _ h => fun _ => 23 * 2 ^ 40 + h
    | .lookh .. => fun _ => 22 * 2 ^ 40
    | .lookc .. => fun _ => 21 * 2 ^ 40
    | .go .. => fun _ => 20 * 2 ^ 40
    | .inst .. => fun _ => 19 * 2 ^ 40
    | .insted .. => fun _ => 18 * 2 ^ 40
    | .mk _ args _ _ i => fun _ => 17 * 2 ^ 40 + (args.length - i)
    | .lamfree .. => fun _ => 16 * 2 ^ 40
    | .tailv .. => fun _ => 15 * 2 ^ 40
    | .core .. => fun _ => 14 * 2 ^ 40

end

end ConLecheX86.F2.Prove.UwL
