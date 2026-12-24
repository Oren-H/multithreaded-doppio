import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.ILPGoCuts
import ConLecheX86.Hand.Lx.Contracts
import ConLecheX86.Hand.Prove.F5c.GxFacts2
import ConLecheX86.Hand.Lx.ModelT
import ConLecheX86.Hand.Lx.ModelG
import ConLecheX86.Hand.Prove.F5c.ILPXCode2
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.Prove.F5c (LPLists ULoc StackCells StackFit LvOK WalkCells u32Of)
open ConLecheX86.F2.Prove.F5c (LPArgs LPMem LPPre LPAcc)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt IsBin any_frame any_absorb)
open ConLecheX86.F2.Prove.F5c (Callees lvlSubstC SubstArgs)
open ConLecheX86.Hand.Lx

namespace ConLecheX86.Hand.Prove.F5c.ILPX

variable [XHost]

/-- **The question's contract below the bound `N`**: `ilpAskC` for an entry whose stack pointer lies below `lo + N`. -/
def askCbX (V : Tables2) (N : Nat) : Contract (GXArgs V) :=
  { ilpAskC V with args := fun x t => (ilpAskC V).args x t ∧ t.regs.rsp.toBitVec.toNat < x.lo.toNat + N }

/-- **The walk's contract below the bound `N`**: `ilpGXC` for an entry whose stack pointer lies below `lo + N`. -/
def goCbX (V : Tables2) (N : Nat) : Contract (GXArgs V) :=
  { ilpGXC V with args := fun x t => (ilpGXC V).args x t ∧ t.regs.rsp.toBitVec.toNat < x.lo.toNat + N }

/-- The ghost state after a part of the walk: the store, its image, the other tables' image, LX's table words. -/
structure LS (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  lxws : List (BitVec 64)

/-- The entry's ghost state. -/
def LS.ofArgs {V : Tables2} (x : GXArgs V) : LS V := ⟨x.st, x.img, x.vi, x.tws⟩

/-- **The model's state of a ghost state**: its store and the image of its table words (the pool: the lists'
extra words). -/
def LS.msX {V : Tables2} (x : GXArgs V) (ls : LS V) : ILPX := { st := ls.st, lx := lxImg x.L.xb ls.lxws x.L.xws }

/-! ## LX's facts along a store step -/

omit [XHost] in
theorem viewLs_ext {st st' : Store} (hx : Ext st st') {h : Nat} {vs : List Handle} (hv : st.viewLs? h = some vs) :
    st'.viewLs? h = some vs := by
  have hn : st.node? h = some (.ls vs) := by
    cases hn : st.node? h with
    | none => simp [Store.viewLs?, hn] at hv
    | some w => cases w <;> simp_all [Store.viewLs?]
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hn' : st'.node? h = some (.ls vs) := by
    simp only [Store.node?, Option.map_eq_some_iff]; exact ⟨ent, hx.nodes _ _ he, hnode⟩
  simp [Store.viewLs?, hn']

omit [XHost] in
theorem isSome_decodeLs_ext {st st' : Store} (hx : Ext st st') {h : Handle} (hl : (st.decodeLs h).isSome) :
    (st'.decodeLs h).isSome := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hl
  rw [ConLecheX86.Link.decodeLs_ext hx hn]; rfl

omit [XHost] in
theorem LxShape.ext {st st' : Store} {pb : BitVec 64} {tws pws : List (BitVec 64)} (h : LxShape st pb tws pws)
    (hx : Ext st st') : LxShape st' pb tws pws := by
  refine ⟨h.1, fun j hj hk => ?_⟩
  obtain ⟨a, b, c, d, e, f, hs, hv, hm⟩ := h.2 j hj hk
  exact ⟨a, b, c, d, e, f, hs, viewLs_ext hx hv, hm⟩

omit [XHost] in
theorem LxDec.ext {st st' : Store} {lx : Nat → Option LxE} (h : LxDec st lx) (hx : Ext st st') : LxDec st' lx := by
  intro j e he
  rcases h j e he with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨ConLecheX86.Link.isSome_decodeE_ext hx a, ConLecheX86.Link.isSome_decodeE_ext hx b⟩
  · exact Or.inr (Or.inl ⟨isSome_decodeLs_ext hx a, isSome_decodeLs_ext hx b⟩)
  · exact Or.inr (Or.inr ⟨isSome_decodeL_extX hx a, isSome_decodeL_extX hx b⟩)

/-- What every ghost state reached from the entry `x` keeps: the images stand for the store, the store grew from
`x.st` by a store step, LX keeps its length and its shape. -/
structure LS.OK {V : Tables2} (x : GXArgs V) (S : BitVec 64) (ls : LS V) : Prop where
  img : StoreImgOK2 ls.st ls.img
  vok : V.ok ls.st ls.img ls.vi
  vacc : V.acc S ls.vi
  step : StoreStep2 x.st ls.st x.img ls.img
  ext : Ext x.st ls.st
  shape : LxShape ls.st x.L.xb ls.lxws x.L.xws
  dec : LxDec ls.st (lxImg x.L.xb ls.lxws x.L.xws)

/-- The visited handle. -/
abbrev hOf (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat

/-- The probe's key word at the visit (`r12 XOR rdi`). -/
def keyOf (t : MachineData) : BitVec 64 := t.regs.r12.toBitVec ^^^ t.regs.rdi.toBitVec

/-- The slot of a key word. -/
abbrev slotX (key : BitVec 64) : Nat := lxSlot key

/-- The offset of a key word's slot from LX's place (the text's `rcx` after the probe's arithmetic). -/
def lxOff {V : Tables2} (_x : GXArgs V) (key : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (16 * slotX key)

/-- The model's walk from a model state. -/
noncomputable abbrev goM {V : Tables2} (x : GXArgs V) (h : Handle) (s : ILPX) : Option (Handle × ILPX) :=
  gxGo (slOf x.key) x.key x.L.ksL x.L.vsL h s

/-- The model's walk at a child (the cutoff, then the walk). -/
noncomputable abbrev enterM {V : Tables2} (x : GXArgs V) (c : Handle) (s : ILPX) : Option (Handle × ILPX) :=
  gxEnter (slOf x.key) x.key x.L.ksL x.L.vsL c s

/-- The probe's answer at the entry's model state (`none`: a miss). -/
abbrev hitX {V : Tables2} (x : GXArgs V) (t : MachineData) : Option Handle :=
  lxHit (slOf x.key) x.key (lxImg x.L.xb x.tws x.L.xws) (hOf t)

/-- The frame of a visit: the key word, the slot address, the caller's r13, the four locals (`w0` = `0(%rsp)`). -/
def Pushed {V : Tables2} (x : GXArgs V) (t : MachineData) (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  Frame7 t (keyOf t) (lxOff x (keyOf t)) t.regs.r13.toBitVec w3 w2 w1 w0

/-- The store, the other tables, the lists, the limit word and LX of a ghost state. -/
def LSCells {V : Tables2} (x : GXArgs V) (t : MachineData) (ls : LS V) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗
    LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗
    LxTCells t.regs.r14.toBitVec x.lxb ls.lxws

/-- The memory at a cut inside the frame: the return cell, the frame, the stack area below it, the ghost state's
cells, the caller's frame. -/
def Mem7 {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗ StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
    (LSCells x t ls ∗ R)

/-- The frame of an application: the three pushed words alone (the key word, the slot's offset, the caller's `r13`). -/
def Pushed3 {V : Tables2} (x : GXArgs V) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ lxOff x (keyOf t)) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec)

/-- The memory at a cut of the application's arm: the return cell, the three words, the stack area below them, the ghost state's cells, the caller's frame. -/
def Mem3 {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗ StackCells x.lo (t.regs.rsp.toBitVec - 24#64) ∗ (LSCells x t ls ∗ R)

/-- The memory in the list loop: the frame (`w0` = n, `w1` = vs, `w3` = need, `w2` the loop's scratch), the buffer's u32
cells, the stack area below the buffer. -/
def MemLoop {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (n vs : Nat) (w2 : BitVec 64) (need : Nat) (cells : List (BitVec 32)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    Pushed x t (BitVec.ofNat 64 n) (BitVec.ofNat 64 vs) w2 (BitVec.ofNat 64 need) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (bufAt t need) cells) ∗ StackCells x.lo (bufAt t need) ∗
    (LSCells x t ls ∗ R)

/-- The entry's facts, at every cut (those that `inst_lparams_ask` and `inst_lparams_gx` share). -/
def Facts (V : Tables2) (N : Nat) (x : GXArgs V) (t : MachineData) : Prop :=
  t.df = false ∧ (askCbX V N).args x t ∧ (askCbX V N).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The registers at a cut past the guard, `n` bytes below the entry's stack pointer: the family registers
(`rbx rbp r12`), `r14 r15`, DF, `Kept`, the entry's facts, the guard passed. -/
def Frame (V : Tables2) (N : Nat) (x : GXArgs V) (t : MachineData) (n : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n ∧
  s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  Facts V N x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- At an arm's cut: the frame pushed (56 bytes), `r13` = the visited handle, the probe missed. -/
def Arm (V : Tables2) (N : Nat) (x : GXArgs V) (t : MachineData) (s : MachineData) : Prop :=
  Frame V N x t 56 s ∧ s.regs.r13.toBitVec = t.regs.rdi.toBitVec ∧ hitX x t = none

/-- **The registers of the list loop**, at every one of its labels: the frame's (`r13` = the frame, `rsp` = the buffer), `rsi` = the list's length, `r10` = its payload,
`r9` = the index `i` of the level at hand; and what does not change in the loop: the const node, its list `hs`, the list probe's miss, the buffer's size. -/
def LoopR (V : Tables2) (N : Nat) (x : GXArgs V) (t : MachineData) (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = bufAt t need ∧ s.regs.r13.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧
  s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  Facts V N x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ hitX x t = none ∧
  x.st.viewE? (hOf t) = some (.const n vs) ∧ x.st.hasLP vs = true ∧
  lxHit (slOf x.key) x.key (lxImg x.L.xb x.tws x.L.xws) vs = none ∧ x.st.viewLs? vs = some hs ∧
  hs.length < 2 ^ 32 ∧ need = 16 * ((4 * hs.length + 15) / 16) ∧
  x.lim.toNat + need + 56 ≤ t.regs.rsp.toBitVec.toNat ∧
  i < hs.length ∧ 4 * cells.length = need ∧
  s.regs.rsi.toBitVec = BitVec.ofNat 64 hs.length ∧ s.regs.r10.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * vs + 16) ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 i

/-- **The list loop's model**: the first levels of `hs` are put in (`lvsX`), their answers `rs` decode, the ghost state holds. -/
def LoopM {V : Tables2} (x : GXArgs V) (S : BitVec 64) (hs : List Handle) (rs : List Handle) (ls : LS V) : Prop :=
  lvsX (slOf x.key) x.key x.L.ksL x.L.vsL hs (LS.msX x (LS.ofArgs x)) = some (rs, LS.msX x ls) ∧
    (∀ r ∈ rs, (ls.st.decodeL r).isSome) ∧ LS.OK x S ls

/-- The answers in the buffer's first `i` cells. -/
abbrev got (cells : List (BitVec 32)) (i : Nat) : List Handle := (cells.take i).map (·.toNat)

inductive Cut (V : Tables2)
  | entry
  | notapp
  | appF (f a : Nat) (ls : LS V)
  | appA (f a f' : Nat) (s1 : ILPX) (ls : LS V)
  | behk (f' a' : Nat) (ls : LS V)
  | appT (f' a' : Nat) (ls : LS V)
  | aout (r : Nat) (ls : LS V)
  | const (n vs : Nat) (w0 w1 w2 w3 : BitVec 64)
  | lmiss (n vs : Nat) (w2 w3 : BitVec 64)
  | el (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64)
  | look (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64) (p j : Nat)
  | found (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64) (j : Nat)
  | put (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (r : Nat) (ls : LS V) (w2 : BitVec 64)
  | np (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64)
  | new (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64)
  | constMk (n vs vs' : Nat) (ls : LS V) (w2 w3 : BitVec 64)
  | sort (u : Nat) (w0 w1 w2 w3 : BitVec 64)
  | bin (ty b : Nat) (w0 w1 w2 w3 : BitVec 64)
  | binT (ty b : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | binB (ty b ty' : Nat) (s1 : ILPX) (ls : LS V) (w1 w2 w3 : BitVec 64)
  | fvar (idx ty : Nat) (w0 w1 w2 w3 : BitVec 64)
  | fvarT (idx ty : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | lett (ty v b : Nat) (w0 w1 w2 w3 : BitVec 64)
  | letT (ty v b : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | letV (ty v b ty' : Nat) (s1 : ILPX) (ls : LS V) (w1 w2 w3 : BitVec 64)
  | letB (ty v b ty' v' : Nat) (s1 s2 : ILPX) (ls : LS V) (w2 w3 : BitVec 64)
  | proj (sn i e : Nat) (w0 w1 w2 w3 : BitVec 64)
  | projE (sn i e : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | out (r : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)

/-- What a child's walk left at a join after it: the model's answer `r` (the register's value) from the model state
`s0` to the ghost state's, the ghost state OK, the answer decodes there. -/
def Child {V : Tables2} (x : GXArgs V) (S : BitVec 64) (c : Nat) (s0 : ILPX) (r : Nat) (ls : LS V) : Prop :=
  enterM x c s0 = some (r, LS.msX x ls) ∧ r < 2 ^ 32 ∧ LS.OK x S ls ∧ (ls.st.decodeE r).isSome

/-- The slot write at the visit's end, on a model state. -/
def putX {V : Tables2} (x : GXArgs V) (s : ILPX) (h r : Handle) : ILPX :=
  { s with lx := lxPut (slOf x.key) x.key s.lx h r }

def cuts (V : Tables2) (N : Nat) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "inst_lparams_gx"
    | .notapp => "inst_lparams_gx__notapp" | .appF .. => "inst_lparams_gx__app_f"
    | .appA .. => "inst_lparams_gx__app_a" | .behk .. => "inst_lparams_gx__nbehk" | .appT .. => "inst_lparams_gx__ntab" | .aout .. => "inst_lparams_gx__aout"
    | .const .. => "inst_lparams_gx__const"
    | .lmiss .. => "inst_lparams_gx__lmiss" | .el .. => "inst_lparams_gx__el" | .look .. => "inst_lparams_gx__el_look"
    | .found .. => "inst_lparams_gx__el_found" | .put .. => "inst_lparams_gx__el_put" | .np .. => "inst_lparams_gx__el_np" | .new .. => "inst_lparams_gx__el_new"
    | .constMk .. => "inst_lparams_gx__const_mk"
    | .sort .. => "inst_lparams_gx__sort"
    | .bin .. => "inst_lparams_gx__bin" | .binT .. => "inst_lparams_gx__bin_t" | .binB .. => "inst_lparams_gx__bin_b"
    | .fvar .. => "inst_lparams_gx__fvar" | .fvarT .. => "inst_lparams_gx__fvar_t"
    | .lett .. => "inst_lparams_gx__let" | .letT .. => "inst_lparams_gx__let_t"
    | .letV .. => "inst_lparams_gx__let_v" | .letB .. => "inst_lparams_gx__let_b"
    | .proj .. => "inst_lparams_gx__proj" | .projE .. => "inst_lparams_gx__proj_e"
    | .out .. => "inst_lparams_gx__out"
  pre
    | .entry => fun s => s = t ∧ Facts V N x t ∧ t.regs.rdx.toBitVec = keyOf t ∧ t.regs.rcx.toBitVec = lxOff x (keyOf t) ∧ hitX x t = none
    | .notapp => fun s => Frame V N x t 24 s ∧ s.regs.r13.toBitVec = t.regs.rdi.toBitVec ∧ hitX x t = none ∧ ∀ f a, x.st.viewE? (hOf t) ≠ some (.app f a)
    | .appF f a ls => fun s => Frame V N x t 24 s ∧ s.regs.r13.toBitVec = t.regs.rdi.toBitVec ∧ hitX x t = none ∧ x.st.viewE? (hOf t) = some (.app f a) ∧ f < hOf t ∧ a < hOf t ∧
        Child x t.regs.r14.toBitVec f (LS.msX x (LS.ofArgs x)) s.regs.rax.toBitVec.toNat ls
    | .appA f a f' s1 ls => fun s => Frame V N x t 24 s ∧ hitX x t = none ∧ x.st.viewE? (hOf t) = some (.app f a) ∧ f < hOf t ∧
        a < hOf t ∧ s.regs.r13.toBitVec.toNat = f' ∧ enterM x f (LS.msX x (LS.ofArgs x)) = some (f', s1) ∧ f' < 2 ^ 32 ∧ GrowsTo x.st f' s1.st ∧
        Child x t.regs.r14.toBitVec a s1 s.regs.rax.toBitVec.toNat ls ∧ Ext s1.st ls.st
    | .behk f' a' ls => fun s => Frame V N x t 24 s ∧ s.regs.r9.toBitVec = pack f' a' ∧ s.regs.rcx.toBitVec.toNat = max f' a' + 3 ∧ max f' a' + 3 ≠ ls.img.top ∧
        (5 ≤ (ls.img.us.getD (max f' a') 0#32).toNat % 256 ∧ (ls.img.us.getD (max f' a') 0#32).toNat % 256 ≤ 7) ∧
        ls.img.us.getD (max f' a' + 3 + 1) 0#32 = BitVec.ofNat 32 f' ∧ ls.img.us.getD (max f' a' + 3 + 2) 0#32 = BitVec.ofNat 32 a' ∧
        (∀ r st', ls.st.mkApp2 f' a' = some (r, st') → goM x (hOf t) (LS.msX x (LS.ofArgs x)) = some (r, putX x { LS.msX x ls with st := st' } (hOf t) r)) ∧
        (ls.st.decodeE f').isSome ∧ (ls.st.decodeE a').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .appT f' a' ls => fun s => Frame V N x t 24 s ∧ s.regs.r9.toBitVec = pack f' a' ∧ ls.st.node? (max f' a' + 3) ≠ some (.e (.app f' a')) ∧
        (∀ r st', ls.st.mkApp2 f' a' = some (r, st') → goM x (hOf t) (LS.msX x (LS.ofArgs x)) = some (r, putX x { LS.msX x ls with st := st' } (hOf t) r)) ∧
        (ls.st.decodeE f').isSome ∧ (ls.st.decodeE a').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .aout r ls => fun s => Frame V N x t 24 s ∧
        goM x (hOf t) (LS.msX x (LS.ofArgs x)) = some (r, putX x (LS.msX x ls) (hOf t) r) ∧
        s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32 ∧ LS.OK x t.regs.r14.toBitVec ls
    | .const n vs .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.const n vs)
    | .lmiss n vs .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.const n vs) ∧
        x.st.hasLP vs = true ∧ s.regs.rax.toBitVec.toNat = vs ∧
        lxHit (slOf x.key) x.key (lxImg x.L.xb x.tws x.L.xws) vs = none
    | .el n vs hs need i cells ls _ => fun s => LoopR V N x t n vs hs need i cells s ∧ LoopM x t.regs.r14.toBitVec (hs.take i) (got cells i) ls
    | .look n vs hs need i cells ls _ p j => fun s => LoopR V N x t n vs hs need i cells s ∧ LoopM x t.regs.r14.toBitVec (hs.take i) (got cells i) ls ∧
        s.regs.rax.toBitVec.toNat = hs.getD i 0 ∧ ls.st.viewL? (hs.getD i 0) = some (.param p) ∧ p < 2 ^ 32 ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 p ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 j ∧ j < x.n ∧ ∀ q, q < j → x.L.ksL.getD q 0 ≠ p
    | .found n vs hs need i cells ls _ j => fun s => LoopR V N x t n vs hs need i cells s ∧ LoopM x t.regs.r14.toBitVec (hs.take i) (got cells i) ls ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 j ∧ j < x.n ∧ LoopM x t.regs.r14.toBitVec (hs.take (i + 1)) (got cells i ++ [x.L.vsL.getD j 0]) ls
    | .put n vs hs need i cells r ls _ => fun s => LoopR V N x t n vs hs need i cells s ∧
        LoopM x t.regs.r14.toBitVec (hs.take (i + 1)) (got cells i ++ [r]) ls ∧ s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32
    | .np n vs hs need i cells ls _ => fun s => LoopR V N x t n vs hs need i cells s ∧ LoopM x t.regs.r14.toBitVec (hs.take i) (got cells i) ls ∧
        s.regs.rax.toBitVec.toNat = hs.getD i 0 ∧ ¬ ∃ p, ls.st.viewL? (hs.getD i 0) = some (.param p)
    | .new n vs hs need i cells ls _ => fun s => LoopR V N x t n vs hs need i cells s ∧ LoopM x t.regs.r14.toBitVec (hs.take i) (got cells i) ls ∧
        s.regs.rax.toBitVec.toNat = hs.getD i 0 ∧ ¬ Plain ls.st (hs.getD i 0) ∧
        lxHit (slOf x.key) x.key (lxImg x.L.xb ls.lxws x.L.xws) (hs.getD i 0) = none
    | .constMk n vs vs' ls .. => fun s => Frame V N x t 56 s ∧ hitX x t = none ∧
        x.st.viewE? (hOf t) = some (.const n vs) ∧
        lsNodeX (slOf x.key) x.key x.L.ksL x.L.vsL vs (LS.msX x (LS.ofArgs x)) = some (vs', LS.msX x ls) ∧
        vs' < 2 ^ 32 ∧ (ls.st.decodeLs vs').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .sort u .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.sort u)
    | .bin ty b .. => fun s => Arm V N x t s ∧ IsBin x.st (hOf t) ty b ∧ ty < hOf t ∧ b < hOf t
    | .binT ty b ls .. => fun s => Arm V N x t s ∧ IsBin x.st (hOf t) ty b ∧ ty < hOf t ∧ b < hOf t ∧
        Child x t.regs.r14.toBitVec ty (LS.msX x (LS.ofArgs x)) s.regs.rax.toBitVec.toNat ls
    | .binB ty b ty' s1 ls .. => fun s => Arm V N x t s ∧ IsBin x.st (hOf t) ty b ∧ ty < hOf t ∧ b < hOf t ∧
        enterM x ty (LS.msX x (LS.ofArgs x)) = some (ty', s1) ∧ ty' < 2 ^ 32 ∧ GrowsTo x.st ty' s1.st ∧
        Child x t.regs.r14.toBitVec b s1 s.regs.rax.toBitVec.toNat ls ∧ Ext s1.st ls.st
    | .fvar idx ty .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.fvar idx ty) ∧ ty < hOf t
    | .fvarT idx ty ls .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.fvar idx ty) ∧ ty < hOf t ∧
        Child x t.regs.r14.toBitVec ty (LS.msX x (LS.ofArgs x)) s.regs.rax.toBitVec.toNat ls
    | .lett ty v b .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧ ty < hOf t ∧
        v < hOf t ∧ b < hOf t
    | .letT ty v b ls .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧ ty < hOf t ∧
        v < hOf t ∧ b < hOf t ∧
        Child x t.regs.r14.toBitVec ty (LS.msX x (LS.ofArgs x)) s.regs.rax.toBitVec.toNat ls
    | .letV ty v b ty' s1 ls .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        ty < hOf t ∧ v < hOf t ∧ b < hOf t ∧ enterM x ty (LS.msX x (LS.ofArgs x)) = some (ty', s1) ∧
        ty' < 2 ^ 32 ∧ GrowsTo x.st ty' s1.st ∧ Child x t.regs.r14.toBitVec v s1 s.regs.rax.toBitVec.toNat ls ∧
        Ext s1.st ls.st
    | .letB ty v b ty' v' s1 s2 ls .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        ty < hOf t ∧ v < hOf t ∧ b < hOf t ∧ enterM x ty (LS.msX x (LS.ofArgs x)) = some (ty', s1) ∧
        enterM x v s1 = some (v', s2) ∧ ty' < 2 ^ 32 ∧ v' < 2 ^ 32 ∧
        GrowsTo x.st ty' s1.st ∧ GrowsTo s1.st v' s2.st ∧
        Child x t.regs.r14.toBitVec b s2 s.regs.rax.toBitVec.toNat ls ∧ Ext s1.st ls.st ∧ Ext s2.st ls.st
    | .proj sn i e .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.proj sn i e) ∧ e < hOf t
    | .projE sn i e ls .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.proj sn i e) ∧ e < hOf t ∧
        Child x t.regs.r14.toBitVec e (LS.msX x (LS.ofArgs x)) s.regs.rax.toBitVec.toNat ls
    | .out r ls .. => fun s => Frame V N x t 56 s ∧
        goM x (hOf t) (LS.msX x (LS.ofArgs x)) = some (r, putX x (LS.msX x ls) (hOf t) r) ∧
        s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32 ∧ LS.OK x t.regs.r14.toBitVec ls
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goCbX V N).pre x t.noMem ∗ R))
    | .notapp => fun _ => SepProp.Satisfies (Mem3 x R ra t (LS.ofArgs x))
    | .appF _ _ ls | .appA _ _ _ _ ls | .behk _ _ ls | .appT _ _ ls | .aout _ ls => fun _ => SepProp.Satisfies (Mem3 x R ra t ls)
    | .const _ _ w0 w1 w2 w3 | .sort _ w0 w1 w2 w3 | .bin _ _ w0 w1 w2 w3
    | .fvar _ _ w0 w1 w2 w3 | .lett _ _ _ w0 w1 w2 w3 | .proj _ _ _ w0 w1 w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t (LS.ofArgs x) w0 w1 w2 w3)
    | .lmiss n vs w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t (LS.ofArgs x) (BitVec.ofNat 64 n) (BitVec.ofNat 64 vs) w2 w3)
    | .binT _ _ ls w0 w1 w2 w3 | .fvarT _ _ ls w0 w1 w2 w3
    | .letT _ _ _ ls w0 w1 w2 w3 | .projE _ _ _ ls w0 w1 w2 w3 | .out _ ls w0 w1 w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t ls w0 w1 w2 w3)
    | .binB _ _ f' _ ls w1 w2 w3 | .letV _ _ _ f' _ ls w1 w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t ls (BitVec.ofNat 64 f') w1 w2 w3)
    | .letB _ _ _ ty' v' _ _ ls w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t ls (BitVec.ofNat 64 ty') (BitVec.ofNat 64 v') w2 w3)
    | .constMk n _ vs' ls w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t ls (BitVec.ofNat 64 n) (BitVec.ofNat 64 vs') w2 w3)
    | .el n vs _ need _ cells ls w2 | .look n vs _ need _ cells ls w2 _ _ | .found n vs _ need _ cells ls w2 _ | .put n vs _ need _ cells _ ls w2
    | .np n vs _ need _ cells ls w2 | .new n vs _ need _ cells ls w2 => fun _ => SepProp.Satisfies (MemLoop x R ra t ls n vs w2 need cells)
  meas
    | .entry => fun _ => 2 ^ 73 | .notapp => fun _ => 2 ^ 72 | .const .. => fun _ => 2 ^ 71 | .lmiss .. => fun _ => 2 ^ 70
    | .el _ _ _ _ i _ _ _ => fun _ => (2 ^ 33 - i) * 2 ^ 34 | .np _ _ _ _ i _ _ _ => fun _ => (2 ^ 33 - i) * 2 ^ 34 - 1
    | .new _ _ _ _ i _ _ _ => fun _ => (2 ^ 33 - i) * 2 ^ 34 - 2 | .look _ _ _ _ i _ _ _ _ j => fun _ => (2 ^ 33 - i) * 2 ^ 34 - 1 - j
    | .found _ _ _ _ i _ _ _ _ => fun _ => (2 ^ 33 - i) * 2 ^ 34 - 2 ^ 33 | .put _ _ _ _ i _ _ _ _ => fun _ => (2 ^ 33 - i) * 2 ^ 34 - 2 ^ 33 - 1
    | .constMk .. => fun _ => 30
    | .sort .. | .bin .. | .fvar .. | .lett .. | .proj .. => fun _ => 40
    | .letT .. => fun _ => 26
    | .appF .. | .binT .. | .fvarT .. | .letV .. | .projE .. => fun _ => 25
    | .behk .. => fun _ => 23 | .appT .. => fun _ => 22 | .aout .. => fun _ => 1
    | .appA .. | .binB .. | .letB .. => fun _ => 24
    | .out .. => fun _ => 1

/-- **What the regions assume**: the callees and the walk itself below the bound (the induction
hypothesis). -/
structure Hyps (V : Tables2) (dm N : Nat) : Prop where
  callees : Callees V dm
  go : ∀ N', N' < N → (askCbX V N').Meets 0 (Kraken.Labels.label! "inst_lparams_ask")

/-- The contract's pre, unfolded (a `rfl` lemma for the regions). -/
theorem askCbX_pre (V : Tables2) (N : Nat) (x : GXArgs V) (t : MachineData) :
    (askCbX V N).pre x t.noMem = (LxTCells t.regs.r14.toBitVec x.lxb x.tws ∗
      LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws) := rfl

theorem goCbX_pre (V : Tables2) (N : Nat) (x : GXArgs V) (t : MachineData) :
    (goCbX V N).pre x t.noMem = (LxTCells t.regs.r14.toBitVec x.lxb x.tws ∗
      LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws) := rfl

/-! ## The function's ends -/

/-- A give-up of the walk (the guard, a callee's give-up). -/
theorem go_exh {V : Tables2} {N : Nat} {x : GXArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (hg : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (goCbX V N).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

/-- The walk's return: the model's answer and LX image, the new images. -/
theorem go_ret {V : Tables2} {N : Nat} {x : GXArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : gxGo (slOf x.key) x.key x.L.ksL x.L.vsL t.regs.rdi.toBitVec.toNat
        { st := x.st, lx := lxImg x.L.xb x.tws x.L.xws } =
          some (st.regs.rax.toBitVec.toNat, { st := st', lx := lxImg x.L.xb ws' x.L.xws }) ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      LxShape st' x.L.xb ws' x.L.xws ∧ LxDec st' (lxImg x.L.xb ws' x.L.xws))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((LxTCells t.regs.r14.toBitVec x.lxb ws' ∗
        LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' x.gen x.ws) ∗ R)) :
    (goCbX V N).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ws' (SepProp.pure_intro hres))))

/-! ## Ghost states -/

/-- The callee's ghost value at a recursive call from the ghost state `ls`. -/
def LXArgs.at {V : Tables2} (x : GXArgs V) (ls : LS V) : GXArgs V :=
  { x with st := ls.st, img := ls.img, vi := ls.vi, tws := ls.lxws }

theorem LS.OK.ofArgs {V : Tables2} {x : GXArgs V} {S : BitVec 64} (hpre : LPPre x.toLPArgs)
    (hsh : LxShape x.st x.L.xb x.tws x.L.xws) (hdec : LxDec x.st (lxImg x.L.xb x.tws x.L.xws)) (hvacc : V.acc S x.vi) :
    LS.OK x S (LS.ofArgs x) :=
  ⟨hpre.1, hpre.2.1, hvacc, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, Ext.refl _, hsh, hdec⟩

/-- After a maker call that interned one node by the makers' model `intern2` (the other tables' image changed by
the call, LX not). -/
theorem LS.OK.ofMk {V : Tables2} {x : GXArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {v : NodeE} {r : Handle} {st' : Store} {img' : StoreImg2} {vi' : V.Img}
    (hk : ls.st.KidsOK (.e v)) (hi : ls.st.intern2 (.e v) = some (r, st')) (hok : StoreImgOK2 st' img')
    (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hg : Grow2 ls.img img')
    (hf : ∀ w ∈ cacheWords2 (.e v), Fresh02 ls.img img' r w) :
    LS.OK x S ⟨st', img', vi', ls.lxws⟩ := by
  have hwf := hls.img.wf
  have hx : Ext ls.st st' := ConLecheX86.F2.Prove.F5c.ILPGo.Facts.intern_ext hwf hi
  exact ⟨hok, hvok, hvacc,
    ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.trans hls.step hls.img hx
      (ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.of_intern hwf hk hls.img hi hg hf) hls.ext,
    Ext.trans hls.ext hx, LxShape.ext hls.shape hx, LxDec.ext hls.dec hx⟩

/-- After `lvl_subst` or `st_mk_llist` (a store step of their own). -/
theorem LS.OK.ofStep {V : Tables2} {x : GXArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hx : Ext ls.st st') (hok : StoreImgOK2 st' img')
    (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hs : StoreStep2 ls.st st' ls.img img') :
    LS.OK x S ⟨st', img', vi', ls.lxws⟩ :=
  ⟨hok, hvok, hvacc, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.trans hls.step hls.img hx hs hls.ext,
    Ext.trans hls.ext hx, LxShape.ext hls.shape hx, LxDec.ext hls.dec hx⟩

/-- After a recursive call from `ls` (the callee's post at the ghost `LXArgs.at x ls`), given that the model's walk
grew the store (`hx`). -/
theorem LS.OK.ofGo {V : Tables2} {x : GXArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)} (hx : Ext ls.st st')
    (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi') (hvacc : V.acc S vi')
    (hs : StoreStep2 ls.st st' ls.img img') (hsh : LxShape st' x.L.xb ws' x.L.xws)
    (hdec : LxDec st' (lxImg x.L.xb ws' x.L.xws)) : LS.OK x S ⟨st', img', vi', ws'⟩ :=
  ⟨hok, hvok, hvacc, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.trans hls.step hls.img hx hs hls.ext,
    Ext.trans hls.ext hx, hsh, hdec⟩

/-! ## The key word -/

omit [XHost] in
/-- The text's `movl %r12d, %edx`: the count. -/
theorem r12_lo {V : Tables2} {x : GXArgs V} {r : BitVec 64} (hr : r = keyW x.us x.n) (hus : x.us < 2 ^ 32)
    (hn : x.n < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = x.n := by
  have e : (keyW x.us x.n).setWidth 32 = BitVec.ofNat 32 x.n := ConLecheX86.Hand.Prove.F5c.GxFacts.keyW_lo hus hn
  rw [hr, e, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end ConLecheX86.Hand.Prove.F5c.ILPX
