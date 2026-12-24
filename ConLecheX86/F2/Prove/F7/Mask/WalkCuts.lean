import ConLecheX86.F2.Prove.F7.Mask.WalkModel
import ConLecheX86.F2.Prove.F7.Mask.WalkCode
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

/-! ## The ghosts -/

/-- The model's state in the frame, its image, the fuel, the area's words. -/
structure St (V : KView) where
  σ : RState
  xi : KImg V
  φ : Nat
  ws : List (BitVec 64)

/-- The two ends of a turn that lambdas take: the head, its environment and the arguments left. -/
def lamW (p : MF) (w : MW) (r : Handle × List MV × List MV) : RM MNext := pure (.disp r.1 r.2.1 r.2.2 p { w with nx := w.nx + r.2.1.length })

/-- A kept value taken, or none kept. -/
def valueW (t : Handle) (L : List MV) (w : MW) : RM MNext := do
  match ← keptVal t with
  | some r => maskClosed r L .loop w
  | none => pure w.waits

/-- An abbreviation at the head, by what `projFnH` says of its value. -/
noncomputable def abbrW (fe : EnvV) (t : Handle) (L : List MV) (w : MW) : Option (Nat × Handle × Nat) → RM MNext
  | some (m + 1, sn, i) =>
    match L[m]? with
    | some (.clo f _ _) =>
      if m + 1 = L.length then pure w.no else do
        if (← lbrM f) = 0 then do maskFieldF2 fe (← mkProjHF2 sn i f) (L.drop (m + 1)) .loop w else pure w.no
    | _ => pure w.no
  | _ => valueW t L w

/-- A constant whose comparison starts or goes on in the loop: its record decides. -/
noncomputable def constW (fe : EnvV) (t us : Handle) (L : List MV) (w : MW) : CInfoH → RM MNext
  | .defnInfo cv v hint => maskDefnF2 fe t us cv v hint L w
  | _ => pure (.q L w)

inductive Cut (V : KView) where
  | entry
  /-- `i` open arguments are written -/
  | opens (g : St V) (i : Nat)
  /-- the head of a question place: at the application `u` under `E`, `n` variables may still be followed -/
  | standsl (g : St V) (n : Nat) (u : Handle) (E : List MV)
  | standsh (g : St V) (h : Handle)
  | disp (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF)
  | app (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF) (f a : Handle)
  | appany (g : St V) (w : MW) (f a : Handle) (E L : List MV) (p : MF) (j : Nat)
  | appput (g : St V) (w : MW) (f : Handle) (E L : List MV) (p : MF) (v : MV)
  | bvar (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF) (i : Nat)
  | lam (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF) (ty b : Handle)
  | lamenv (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF) (ty b : Handle) (j : Nat)
  | laml (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF)
  | lamend (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF)
  | proj (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF) (sn i e : Nat)
  | projn (g : St V) (w : MW) (h : Handle) (L : List MV) (p : MF) (sn i e f : Nat)
  | ask (g : St V) (w : MW) (u : Handle) (L : List MV) (p : MF)
  | closed (g : St V) (w : MW) (r : Handle) (L : List MV) (p : MF)
  | const (g : St V) (w : MW) (h : Handle) (L : List MV) (p : MF) (c us : Handle)
  | any (g : St V) (w : MW) (h : Handle) (L : List MV) (p : MF) (c us : Handle) (j : Nat)
  | constn (g : St V) (w : MW) (h : Handle) (L : List MV) (p : MF) (c us : Handle)
  | known (g : St V) (w : MW) (h : Handle) (L : List MV) (c us : Handle) (ci : CInfoH)
  | peel (g : St V) (w : MW) (h : Handle) (L : List MV) (c us v : Handle) (m u : Nat)
  | value (g : St V) (w : MW) (h : Handle) (L : List MV) (c us : Handle)
  | other (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF)
  | othere (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF) (j : Nat)
  | othera (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF)
  | otherl (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF) (j : Nat)
  | othert (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF)
  | stuck (g : St V) (w : MW) (h : Handle) (L : List MV) (p : MF)
  | stuckl (g : St V) (w : MW) (h : Handle) (L : List MV) (p : MF) (j : Nat)
  | q (g : St V) (w : MW) (L : List MV) (p : MF)
  | qlast (g : St V) (w : MW) (L : List MV) (p : MF)
  /-- the questions `Q`, the next one first; `up`: they stand from the word `k` of the frame upwards -/
  | ql (g : St V) (w : MW) (Q : List MV) (up : Bool) (k : Nat)
  /-- the open node `h` under `E` is the next question, `Q` stand behind it -/
  | qin (g : St V) (w : MW) (h : Handle) (E Q : List MV) (up : Bool) (k top : Nat)
  | no (g : St V) (w : MW)
  | yes (g : St V) (w : MW)
  | ret (g : St V) (b : Bool) (w : MW)
  | wait (g : St V) (w : MW)
  | proof (g : St V) (w : MW) (L : List MV) (p : MF)

variable [XHost] (V : KView)

/-! ## What a cut says -/

/-- What stands before the frame. -/
structure Pre0 (np lv : Nat) (x : KArgs V WA) (t s : MachineData) : Prop where
  rsp : s.regs.rsp = t.regs.rsp
  saved : Kraken.X64.SysV.SavedRegs t s
  df : s.df = false
  kept : Kept t s
  al : s.regs.rsp.toBitVec.toNat % 16 = 8
  r14 : s.regs.r14.toBitVec = x.S
  r15 : s.regs.r15.toBitVec = x.B
  regs : x.a.regs lv x.σ s
  rsi : s.regs.rsi = t.regs.rsi
  rep : KRep V x.fe x.x x.σ
  fuel : x.φ ≤ fuelTop
  lim : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  need : x.lo.toNat + walkNeed np lv ≤ s.regs.rsp.toBitVec.toNat
  acc : KAcc V x.S x.B x.x
  rd : RdOK x.a.A 16384
  wr : WrOK x.a.A 16384
  area : StackArea x.lo s.regs.rsp.toBitVec

/-- What stands in the frame. -/
structure PreF (np lv : Nat) (x : KArgs V WA) (t : MachineData) (g : St V) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat
  df : s.df = false
  kept : Kept t s
  bp : s.regs.rbp = t.regs.rbp
  e14 : s.regs.r14 = t.regs.r14
  e15 : s.regs.r15 = t.regs.r15
  r14 : s.regs.r14.toBitVec = x.S
  r15 : s.regs.r15.toBitVec = x.B
  rbp : s.regs.rbp.toBitVec = x.a.A
  al : s.regs.rsp.toBitVec.toNat % 16 = 0
  area : StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
  frd : RdOK s.regs.rsp.toBitVec 32
  fwr : WrOK s.regs.rsp.toBitVec 32
  lim : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  need : x.lo.toNat + walkNeed np lv ≤ s.regs.rsp.toBitVec.toNat + 24
  fuel : g.φ ≤ fuelTop
  fuelx : g.φ ≤ x.φ
  rep : KRep V x.fe g.xi g.σ
  acc : KAcc V x.S x.B x.x
  geom : KGeom V x.x g.xi
  ext : x.σ.store.Ext g.σ.store
  pads : KPadsKept x.σ.store g.σ.store x.x.img g.xi.img
  rd : RdOK x.a.A 16384
  wr : WrOK x.a.A 16384
  len : g.ws.length = 2048

variable {V}

/-- The area's words stand for the walk's words, and what stood before the call is kept. -/
structure WalkS (x : KArgs V WA) (lv : Nat) (g : St V) (w : MW) : Prop where
  area : AreaSt x.a.A g.ws x.a.M w lv
  nx : x.a.w.nx ≤ w.nx
  kept : AKept x.a.ws g.ws x.a.w.nx lv

/-- The head's arguments, the next one first, and the place with them. -/
structure ArgS (x : KArgs V WA) (lv : Nat) (g : St V) (w : MW) (L : List MV) (p : MF) (s : MachineData) : Prop extends WalkS x lv g w where
  r13 : s.regs.r13.toBitVec.toNat = L.length
  args : ARep x.a.M g.σ.store g.ws (frameAt lv) (5 + w.nx) L
  place : placeR (g.ws.getD (frameAt lv + 31) 0#64) p

/-- The head and its environment with them. -/
structure HeadS (x : KArgs V WA) (lv : Nat) (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF) (s : MachineData) : Prop extends ArgS x lv g w L p s where
  rbx : s.regs.rbx.toBitVec.toNat = h
  live : LiveE g.σ.store h
  lbr : g.σ.store.lbr h ≤ E.length
  env : EnvR x.a.M g.σ.store g.ws x.a.A s.regs.r12.toBitVec w.nx E

/-- A head that is read without its environment. -/
structure BareS (x : KArgs V WA) (lv : Nat) (g : St V) (w : MW) (h : Handle) (L : List MV) (p : MF) (s : MachineData) : Prop extends ArgS x lv g w L p s where
  rbx : s.regs.rbx.toBitVec.toNat = h
  live : LiveE g.σ.store h

/-- **The equation**: the whole walk is `X` from here. -/
def RunIs (x : KArgs V WA) (lv : Nat) (g : St V) (X : RM (Bool × MW)) : Prop := walkM lv x.fe x.a x.σ = X g.σ

/-- The whole walk is the turn `X` from here and what follows it. -/
def StepIs (x : KArgs V WA) (lv : Nat) (g : St V) (w : MW) (X : RM MNext) : Prop := RunIs x lv g (X >>= contW x.fe (maskPlaceF2 x.fe lv) w.steps)

/-- The dispatcher from here. -/
def DispIs (x : KArgs V WA) (lv : Nat) (g : St V) (w : MW) (h : Handle) (E L : List MV) (p : MF) : Prop :=
  RunIs x lv g (maskDispF2 x.fe (maskPlaceF2 x.fe lv) w.steps h E L p w)

/-- The walk has ended. -/
def EndIs (x : KArgs V WA) (lv : Nat) (g : St V) (b : Bool) (w : MW) : Prop := walkM lv x.fe x.a x.σ = .ok ((b, w), g.σ)

/-- An environment under which a head is looked for with `n` variables that may still be followed. -/
def EnvN (M : Nat) (st : Store) (ws : List (BitVec 64)) (A a : BitVec 64) (nx n : Nat) (E : List MV) : Prop :=
  (E = [] ∧ 1 ≤ n) ∨ ∃ top, a = A + BitVec.ofNat 64 (8 * top) ∧ top ≤ 5 + nx ∧ top ≤ n + 3 ∧ ERep M st ws top E

/-- Bit 31 of a 32-bit register: whether an open value has been met. -/
def openBit (r : BitVec 64) : Bool := r.getLsbD 31

/-- The address of the frame of a head's arguments. -/
def frameP (A : BitVec 64) (lv : Nat) : BitVec 64 := A + BitVec.ofNat 64 (8 * frameAt lv)

/-- The questions in the frame. -/
def QRep (M : Nat) (st : Store) (ws : List (BitVec 64)) (b p : Nat) (Q : List MV) (up : Bool) (k : Nat) : Prop :=
  if up then k + Q.length ≤ 31 ∧ ∀ (i : Nat) (h : i < Q.length), VRep M st ws p (ws.getD (b + (k + i)) 0#64) Q[i] else ARep M st ws b p Q

variable (V)

/-- The memory before the frame. -/
def Mem0 (x : KArgs V WA) (R : SepProp) (ra : Int64) (b : BitVec 64) : SepProp :=
  (b ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ (x.a.A ↦₆₄* x.a.ws) ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- The memory in the frame at `b`. -/
def MemF (x : KArgs V WA) (R : SepProp) (ra : Int64) (t : MachineData) (g : St V) (b : BitVec 64) : SepProp :=
  (((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (b ↦₆₄ t.regs.r13.toBitVec)) ∗
    ((KCells V x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ (x.a.A ↦₆₄* g.ws) ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

variable (W : KView)

/-- The label of a cut. -/
def Cut.lab {V : KView} : Cut V → String
  | .entry => "proj_mask_walk"
  | .opens .. => "proj_mask_walk__open"
  | .standsl .. => "proj_mask_walk__stands_l"
  | .standsh .. => "proj_mask_walk__stands_h"
  | .disp .. => "proj_mask_walk__disp"
  | .app .. => "proj_mask_walk__app"
  | .appany .. => "proj_mask_walk__app_any"
  | .appput .. => "proj_mask_walk__app_put"
  | .bvar .. => "proj_mask_walk__bvar"
  | .lam .. => "proj_mask_walk__lam"
  | .lamenv .. => "proj_mask_walk__lam_env"
  | .laml .. => "proj_mask_walk__lam_l"
  | .lamend .. => "proj_mask_walk__lam_end"
  | .proj .. => "proj_mask_walk__proj"
  | .projn .. => "proj_mask_walk__proj_n"
  | .ask .. => "proj_mask_walk__ask"
  | .closed .. => "proj_mask_walk__closed"
  | .const .. => "proj_mask_walk__const"
  | .any .. => "proj_mask_walk__any"
  | .constn .. => "proj_mask_walk__const_n"
  | .known .. => "proj_mask_walk__known"
  | .peel .. => "proj_mask_walk__peel"
  | .value .. => "proj_mask_walk__value"
  | .other .. => "proj_mask_walk__other"
  | .othere .. => "proj_mask_walk__other_e"
  | .othera .. => "proj_mask_walk__other_a"
  | .otherl .. => "proj_mask_walk__other_l"
  | .othert .. => "proj_mask_walk__other_t"
  | .stuck .. => "proj_mask_walk__stuck"
  | .stuckl .. => "proj_mask_walk__stuck_l"
  | .q .. => "proj_mask_walk__q"
  | .qlast .. => "proj_mask_walk__q_last"
  | .ql .. => "proj_mask_walk__q_l"
  | .qin .. => "proj_mask_walk__q_in"
  | .no .. => "proj_mask_walk__no"
  | .yes .. => "proj_mask_walk__yes"
  | .ret .. => "proj_mask_walk__ret"
  | .wait .. => "proj_mask_walk__wait"
  | .proof .. => "proj_mask_walk__proof"

/-- **What a cut says of the registers and the ghosts.** -/
noncomputable def Cut.pre (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (t : MachineData) : Cut (KView.withEnv W) → MachineData → Prop
  | .entry, s => Pre0 _ np lv x t s
  | .opens g i, s => PreF _ np lv x t g s ∧ WalkS x lv g x.a.w ∧ g.σ = x.σ ∧ i < x.a.m ∧ s.regs.rbx.toBitVec.toNat = x.a.t ∧ s.regs.r12 = t.regs.rsi ∧
      s.regs.r11.toBitVec = frameP x.a.A lv ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (2 ^ (32 + i)) ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (2 ^ 63 + i * 2 ^ 48) ∧
      s.regs.rdi.toBitVec = BitVec.ofNat 64 (2 ^ 48) ∧ s.regs.rdx.toBitVec.toNat = x.a.m - i ∧ s.regs.r13.toBitVec.toNat = i ∧
      (∀ j, j < i → g.ws.getD (frameAt lv + (x.a.m - 1 - j)) 0#64 = holeW j) ∧ g.ws.getD (frameAt lv + 31) 0#64 = BitVec.ofNat 64 x.a.m
  | .standsl g n u E, s => PreF _ np lv x t g s ∧ HeadS x lv g x.a.w x.a.t x.a.V [] .loop s ∧ s.regs.rdi.toBitVec.toNat = u ∧ LiveE g.σ.store u ∧
      g.σ.store.lbr u ≤ E.length ∧ (∃ f a, g.σ.store.viewE? u = some (.app f a)) ∧ EnvN x.a.M g.σ.store g.ws x.a.A s.regs.rsi.toBitVec x.a.w.nx n E ∧
      RunIs x lv g (maskHead n u E >>= headW x.fe lv x.a.t x.a.V x.a.w)
  | .standsh g h, s => PreF _ np lv x t g s ∧ HeadS x lv g x.a.w x.a.t x.a.V [] .loop s ∧ s.regs.rdi.toBitVec.toNat = h ∧ LiveE g.σ.store h ∧
      RunIs x lv g (headW x.fe lv x.a.t x.a.V x.a.w (some h))
  | .disp g w h E L p, s => PreF _ np lv x t g s ∧ HeadS x lv g w h E L p s ∧ DispIs x lv g w h E L p
  | .app g w h E L p f a, s => PreF _ np lv x t g s ∧ HeadS x lv g w h E L p s ∧ g.σ.store.viewE? h = some (.app f a) ∧ StepIs x lv g w (maskStepF2 x.fe h E L p w)
  | .appany g w f a E L p j, s => PreF _ np lv x t g s ∧ HeadS x lv g w f E L p s ∧ L.length < 31 ∧ LiveE g.σ.store a ∧ g.σ.store.lbr a ≤ E.length ∧
      j < g.σ.store.lbr a ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 a ∧ s.regs.rcx.toBitVec.toNat = g.σ.store.lbr a - j ∧
      s.regs.rsi.toBitVec = s.regs.r12.toBitVec - BitVec.ofNat 64 (8 * j) ∧ openBit s.regs.rdx.toBitVec = anyOpen (E.take j) ∧
      DispIs x lv g w f E (.clo a E (anyOpen (E.take (g.σ.store.lbr a))) :: L) p
  | .appput g w f E L p v, s => PreF _ np lv x t g s ∧ HeadS x lv g w f E L p s ∧ L.length < 31 ∧ VRep x.a.M g.σ.store g.ws (5 + w.nx) s.regs.rax.toBitVec v ∧
      DispIs x lv g w f E (v :: L) p
  | .bvar g w h E L p i, s => PreF _ np lv x t g s ∧ HeadS x lv g w h E L p s ∧ g.σ.store.viewE? h = some (.bvar i) ∧ StepIs x lv g w (maskStepF2 x.fe h E L p w)
  | .lam g w h E L p ty b, s => PreF _ np lv x t g s ∧ HeadS x lv g w h E L p s ∧ g.σ.store.viewE? h = some (.lam ty b) ∧ StepIs x lv g w (maskStepF2 x.fe h E L p w)
  | .lamenv g w h E L p ty b j, s => PreF _ np lv x t g s ∧ HeadS x lv g w h E L p s ∧ g.σ.store.viewE? h = some (.lam ty b) ∧ 1 ≤ L.length ∧
      j < g.σ.store.lbr h ∧ w.nx + g.σ.store.lbr h + 32 ≤ maskEnvCap ∧ s.regs.rdx.toBitVec.toNat = g.σ.store.lbr h - j ∧
      s.regs.rsi.toBitVec = s.regs.r12.toBitVec - BitVec.ofNat 64 (8 * (g.σ.store.lbr h - j)) ∧ s.regs.rdi.toBitVec = x.a.A + BitVec.ofNat 64 (8 * (5 + w.nx + j)) ∧
      s.regs.r11.toBitVec = frameP x.a.A lv ∧
      (∀ k v, k < j → E[g.σ.store.lbr h - 1 - k]? = some v → VRep x.a.M g.σ.store g.ws (5 + w.nx) (g.ws.getD (5 + w.nx + k) 0#64) v) ∧
      StepIs x lv g w (maskBeta L.length h (E.take (g.σ.store.lbr h)) L >>= lamW p w)
  | .laml g w h E L p, s => PreF _ np lv x t g s ∧ BareS x lv g w h L p s ∧ (∃ ty b, g.σ.store.viewE? h = some (.lam ty b)) ∧ g.σ.store.lbr h ≤ E.length ∧ 1 ≤ L.length ∧
      w.nx + E.length + L.length + 1 ≤ maskEnvCap ∧ s.regs.rdi.toBitVec = x.a.A + BitVec.ofNat 64 (8 * (5 + w.nx + E.length)) ∧
      s.regs.r11.toBitVec = frameP x.a.A lv ∧ ERep x.a.M g.σ.store g.ws (5 + w.nx + E.length) E ∧ StepIs x lv g w (maskBeta L.length h E L >>= lamW p w)
  | .lamend g w h E L p, s => PreF _ np lv x t g s ∧ BareS x lv g w h L p s ∧ g.σ.store.lbr h ≤ E.length ∧ w.nx + E.length + 1 ≤ maskEnvCap ∧
      s.regs.rdi.toBitVec = x.a.A + BitVec.ofNat 64 (8 * (5 + w.nx + E.length)) ∧ ERep x.a.M g.σ.store g.ws (5 + w.nx + E.length) E ∧
      DispIs x lv g { w with nx := w.nx + E.length } h E L p
  | .proj g w h E L p sn i e, s => PreF _ np lv x t g s ∧ HeadS x lv g w h E L p s ∧ g.σ.store.viewE? h = some (.proj sn i e) ∧
      StepIs x lv g w (maskStepF2 x.fe h E L p w)
  | .projn g w h L p sn i e f, s => PreF _ np lv x t g s ∧ BareS x lv g w h L p s ∧ g.σ.store.viewE? h = some (.proj sn i e) ∧ s.regs.rdx.toBitVec.toNat = f ∧
      LiveE g.σ.store f ∧ g.σ.store.lbr f = 0 ∧ StepIs x lv g w (mkProjHF2 sn i f >>= fun u => maskFieldF2 x.fe u L p w)
  | .ask g w u L p, s => PreF _ np lv x t g s ∧ ArgS x lv g w L p s ∧ s.regs.rax.toBitVec.toNat = u ∧ (∃ sn i e, g.σ.store.viewE? u = some (.proj sn i e)) ∧
      g.σ.store.lbr u = 0 ∧ StepIs x lv g w (maskFieldF2 x.fe u L p w)
  | .closed g w r L p, s => PreF _ np lv x t g s ∧ ArgS x lv g w L p s ∧ s.regs.rax.toBitVec.toNat = r ∧ LiveE g.σ.store r ∧ StepIs x lv g w (maskClosed r L p w)
  | .const g w h L p c us, s => PreF _ np lv x t g s ∧ BareS x lv g w h L p s ∧ g.σ.store.viewE? h = some (.const c us) ∧ StepIs x lv g w (maskConstF2 x.fe h c us L p w)
  | .any g w h L p c us j, s => PreF _ np lv x t g s ∧ BareS x lv g w h L p s ∧ g.σ.store.viewE? h = some (.const c us) ∧ s.regs.r11.toBitVec = frameP x.a.A lv ∧
      s.regs.rcx.toBitVec.toNat = j ∧ 1 ≤ j ∧ j ≤ L.length ∧ openBit s.regs.rax.toBitVec = anyOpen (L.take (L.length - j)) ∧
      StepIs x lv g w (maskConstF2 x.fe h c us L p w)
  | .constn g w h L p c us, s => PreF _ np lv x t g s ∧ BareS x lv g w h L p s ∧ g.σ.store.viewE? h = some (.const c us) ∧ s.regs.r11.toBitVec = frameP x.a.A lv ∧
      openBit s.regs.rax.toBitVec = anyOpen L ∧ StepIs x lv g w (maskConstF2 x.fe h c us L p w)
  | .known g w h L c us ci, s => PreF _ np lv x t g s ∧ BareS x lv g w h L .loop s ∧ g.σ.store.viewE? h = some (.const c us) ∧ s.regs.r11.toBitVec = frameP x.a.A lv ∧
      s.regs.rdx.toBitVec.toNat = c ∧ s.regs.r8.toBitVec = g.xi.env.eb ∧ x.fe.base.findH g.σ.store c = some ci ∧ (∀ cv mI rP isK rules, ci ≠ .recInfo cv mI rP isK rules) ∧
      StepIs x lv g w (constW x.fe h us L w ci)
  | .peel g w h L c us v m u, s => PreF _ np lv x t g s ∧ BareS x lv g w h L .loop s ∧ g.σ.store.viewE? h = some (.const c us) ∧ s.regs.r11.toBitVec = frameP x.a.A lv ∧
      s.regs.rcx.toBitVec.toNat = u ∧ s.regs.rdx.toBitVec.toNat = m ∧ (∃ ty b, g.σ.store.viewE? u = some (.lam ty b)) ∧ u + m < 2 ^ 32 ∧
      (∃ fuel, u < fuel ∧ projFnH v g.σ = projFnGo fuel m u g.σ) ∧ StepIs x lv g w (projFnH v >>= abbrW x.fe h L w)
  | .value g w h L c us, s => PreF _ np lv x t g s ∧ BareS x lv g w h L .loop s ∧ g.σ.store.viewE? h = some (.const c us) ∧ StepIs x lv g w (valueW h L w)
  | .other g w h E L p, s => PreF _ np lv x t g s ∧ HeadS x lv g w h E L p s ∧ StepIs x lv g w (maskOther h E L w)
  | .othere g w h E L p j, s => PreF _ np lv x t g s ∧ HeadS x lv g w h E L p s ∧ s.regs.r11.toBitVec = frameP x.a.A lv ∧ j < g.σ.store.lbr h ∧
      s.regs.rcx.toBitVec.toNat = g.σ.store.lbr h - j ∧ s.regs.rsi.toBitVec = s.regs.r12.toBitVec - BitVec.ofNat 64 (8 * j) ∧
      openBit s.regs.rax.toBitVec = anyOpen (E.take j) ∧ StepIs x lv g w (maskOther h E L w)
  | .othera g w h E L p, s => PreF _ np lv x t g s ∧ HeadS x lv g w h E L p s ∧ s.regs.r11.toBitVec = frameP x.a.A lv ∧
      openBit s.regs.rax.toBitVec = anyOpen (E.take (g.σ.store.lbr h)) ∧ StepIs x lv g w (maskOther h E L w)
  | .otherl g w h E L p j, s => PreF _ np lv x t g s ∧ HeadS x lv g w h E L p s ∧ s.regs.r11.toBitVec = frameP x.a.A lv ∧ s.regs.rcx.toBitVec.toNat = j ∧ 1 ≤ j ∧
      j ≤ L.length ∧ openBit s.regs.rax.toBitVec = (anyOpen (E.take (g.σ.store.lbr h)) || anyOpen (L.take (L.length - j))) ∧ StepIs x lv g w (maskOther h E L w)
  | .othert g w h E L p, s => PreF _ np lv x t g s ∧ HeadS x lv g w h E L p s ∧
      openBit s.regs.rax.toBitVec = (anyOpen (E.take (g.σ.store.lbr h)) || anyOpen L) ∧ StepIs x lv g w (maskOther h E L w)
  | .stuck g w h L p, s => PreF _ np lv x t g s ∧ BareS x lv g w h L p s ∧ StepIs x lv g w (maskStuckF2 x.fe h L p w)
  | .stuckl g w h L p j, s => PreF _ np lv x t g s ∧ BareS x lv g w h L p s ∧ s.regs.r11.toBitVec = frameP x.a.A lv ∧ s.regs.rcx.toBitVec.toNat = j ∧ 1 ≤ j ∧
      j ≤ L.length ∧ openBit s.regs.rax.toBitVec = anyOpen (L.take (L.length - j)) ∧ StepIs x lv g w (maskStuckF2 x.fe h L p w)
  | .q g w L p, s => PreF _ np lv x t g s ∧ ArgS x lv g w L p s ∧ RunIs x lv g (maskAsk (maskPlaceF2 x.fe lv) L w)
  | .qlast g w L p, s => PreF _ np lv x t g s ∧ ArgS x lv g w L p s ∧ RunIs x lv g (maskAsk (maskPlaceF2 x.fe lv) L.reverse w)
  | .ql g w Q fwd k, s => PreF _ np lv x t g s ∧ WalkS x lv g w ∧ s.regs.r13.toBitVec.toNat = Q.length ∧ QRep x.a.M g.σ.store g.ws (frameAt lv) (5 + w.nx) Q fwd k ∧
      s.regs.rbx.toBitVec = (if fwd then BitVec.ofNat 64 k else BitVec.ofNat 64 Q.length - 1#64) ∧ s.regs.r12.toBitVec = (if fwd then 1#64 else -1#64) ∧
      RunIs x lv g (maskAsk (maskPlaceF2 x.fe lv) Q w)
  | .qin g w h E Q fwd k top, s => PreF _ np lv x t g s ∧ WalkS x lv g w ∧ s.regs.r13.toBitVec.toNat = Q.length ∧
      QRep x.a.M g.σ.store g.ws (frameAt lv) (5 + w.nx) Q fwd k ∧ s.regs.rbx.toBitVec = (if fwd then BitVec.ofNat 64 k else BitVec.ofNat 64 Q.length - 1#64) ∧
      s.regs.r12.toBitVec = (if fwd then 1#64 else -1#64) ∧ s.regs.rdi.toBitVec.toNat = h ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (8 * top) ∧
      s.regs.r11.toBitVec = frameP x.a.A lv ∧ LiveE g.σ.store h ∧ g.σ.store.lbr h ≤ E.length ∧ top ≤ 5 + w.nx ∧ ERep x.a.M g.σ.store g.ws top E ∧
      RunIs x lv g (maskPlaceF2 x.fe lv h E w >>= fun r => if r.1 then maskAsk (maskPlaceF2 x.fe lv) Q r.2 else pure (false, r.2))
  | .no g w, s => PreF _ np lv x t g s ∧ (g.ws.getD 3 0#64 ≠ 0#64 ↔ w.wait = true) ∧ EndIs x lv g false w
  | .yes g w, s => PreF _ np lv x t g s ∧ WalkS x lv g w ∧ EndIs x lv g true w
  | .ret g b w, s => PreF _ np lv x t g s ∧ s.regs.rax.toBitVec = (if b then 1#64 else 0#64) ∧ x.a.ends lv b w g.ws ∧ EndIs x lv g b w
  | .wait g w, s => PreF _ np lv x t g s ∧ EndIs x lv g false { w with wait := true }
  | .proof g w L p, s => PreF _ np lv x t g s ∧ ArgS x lv g w L p s ∧ (p = .new → EndIs x lv g true w) ∧ (p = .field → EndIs x lv g false w) ∧ p ≠ .loop

/-- The measure of a cut: the steps left, and the place in the turn. -/
def Cut.meas {V : KView} (x : KArgs V WA) : Cut V → Nat
  | .entry => 2 ^ 60
  | .opens _ i => 2 ^ 59 + (x.a.m - i)
  | .standsl _ n u _ => 2 ^ 58 + (n * 2 ^ 33 + u)
  | .standsh .. => 2 ^ 57
  | .disp _ w .. => w.steps * 2 ^ 40 + 2 ^ 20
  | .app _ w .. | .bvar _ w .. | .lam _ w .. | .proj _ w .. | .const _ w .. => w.steps * 2 ^ 40 + 2 ^ 38
  | .appany g w _ a _ _ _ j => w.steps * 2 ^ 40 + (2 ^ 37 + (g.σ.store.lbr a - j))
  | .appput _ w .. => w.steps * 2 ^ 40 + 2 ^ 36
  | .lamenv g w h _ _ _ _ _ j => w.steps * 2 ^ 40 + (2 ^ 37 + (g.σ.store.lbr h - j))
  | .laml _ w _ _ L _ => w.steps * 2 ^ 40 + (2 ^ 36 + L.length)
  | .lamend _ w .. => w.steps * 2 ^ 40 + 2 ^ 35
  | .projn _ w .. => w.steps * 2 ^ 40 + 2 ^ 37
  | .any _ w _ _ _ _ _ j => w.steps * 2 ^ 40 + (2 ^ 37 + j)
  | .constn _ w .. => w.steps * 2 ^ 40 + 2 ^ 36
  | .known _ w .. => w.steps * 2 ^ 40 + 2 ^ 35
  | .peel _ w _ _ _ _ _ _ u => w.steps * 2 ^ 40 + (2 ^ 34 + u)
  | .value _ w .. => w.steps * 2 ^ 40 + 2 ^ 33
  | .ask _ w .. => w.steps * 2 ^ 40 + 2 ^ 32
  | .closed _ w .. => w.steps * 2 ^ 40 + 2 ^ 31
  | .stuck _ w .. | .other _ w .. => w.steps * 2 ^ 40 + 2 ^ 30
  | .stuckl _ w _ _ _ j => w.steps * 2 ^ 40 + (2 ^ 29 + j)
  | .othere g w h _ _ _ j => w.steps * 2 ^ 40 + (2 ^ 29 + (g.σ.store.lbr h - j))
  | .othera _ w .. => w.steps * 2 ^ 40 + 2 ^ 28
  | .otherl _ w _ _ _ _ j => w.steps * 2 ^ 40 + (2 ^ 27 + j)
  | .othert _ w .. => w.steps * 2 ^ 40 + 2 ^ 26
  | .q .. | .qlast .. => 100
  | .ql _ _ Q _ _ => 8 + 2 * Q.length
  | .qin _ _ _ _ Q _ _ _ => 9 + 2 * Q.length
  | .wait .. | .proof .. => 3
  | .no .. | .yes .. => 2
  | .ret .. => 1

/-- The memory at a cut. -/
def Cut.mem {V : KView} (x : KArgs V WA) (R : SepProp) (ra : Int64) (t : MachineData) : Cut V → BitVec 64 → SepProp
  | .entry => Mem0 V x R ra
  | .opens g _ | .standsl g .. | .standsh g .. | .disp g .. | .app g .. | .appany g .. | .appput g .. | .bvar g .. | .lam g .. | .lamenv g .. | .laml g .. | .lamend g ..
  | .proj g .. | .projn g .. | .ask g .. | .closed g .. | .const g .. | .any g .. | .constn g .. | .known g .. | .peel g .. | .value g .. | .other g .. | .othere g ..
  | .othera g .. | .otherl g .. | .othert g .. | .stuck g .. | .stuckl g .. | .q g .. | .qlast g .. | .ql g .. | .qin g .. | .no g .. | .yes g .. | .ret g .. | .wait g ..
  | .proof g .. => MemF V x R ra t g

/-- **The cut table of `proj_mask_walk`.** -/
noncomputable def cuts (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut (KView.withEnv W)) where
  lab := Cut.lab
  pre := Cut.pre W np lv x t
  mem c := fun s => Satisfies (c.mem x R ra t s.regs.rsp.toBitVec)
  meas c := fun _ => c.meas x

end ConLecheX86.F2.Prove.F7.Mask
