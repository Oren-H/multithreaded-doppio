import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.ILPGoCuts
import ConLecheX86.Hand.Lx.Contracts
import ConLecheX86.Hand.Prove.F5c.GxFacts2
import ConLecheX86.Hand.Lx.ModelT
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
  rcases h j e he with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨ConLecheX86.Link.isSome_decodeE_ext hx a, ConLecheX86.Link.isSome_decodeE_ext hx b⟩
  · exact Or.inr ⟨isSome_decodeLs_ext hx a, isSome_decodeLs_ext hx b⟩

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

/-- The address of a key word's slot (the text's `rcx` after the probe's arithmetic). -/
def lxAddr {V : Tables2} (x : GXArgs V) (key : BitVec 64) : BitVec 64 := x.lxb + BitVec.ofNat 64 (16 * slotX key)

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
  Frame7 t (keyOf t) (lxAddr x (keyOf t)) t.regs.r13.toBitVec w3 w2 w1 w0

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

/-- The memory in the const arm's loop: the frame (`w0` = n, `w1` = vs, `w2` = i, `w3` = need), the buffer's u32
cells, the stack area below the buffer. -/
def MemLoop {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (n vs i need : Nat) (cells : List (BitVec 32)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    Pushed x t (BitVec.ofNat 64 n) (BitVec.ofNat 64 vs) (BitVec.ofNat 64 i) (BitVec.ofNat 64 need) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (bufAt t need) cells) ∗ StackCells x.lo (bufAt t need) ∗
    (LSCells x t ls ∗ R)

/-- The entry's facts, at every cut. -/
def Facts (V : Tables2) (N : Nat) (x : GXArgs V) (t : MachineData) : Prop :=
  t.df = false ∧ (goCbX V N).args x t ∧ (goCbX V N).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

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

inductive Cut (V : Tables2)
  | entry
  | miss (a1 a2 a3 w3 w2 w1 w0 : BitVec 64)
  | app (f a : Nat) (w0 w1 w2 w3 : BitVec 64)
  | appF (f a : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | appA (f a f' : Nat) (s1 : ILPX) (ls : LS V) (w1 w2 w3 : BitVec 64)
  | const (n vs : Nat) (w0 w1 w2 w3 : BitVec 64)
  | lmiss (n vs : Nat) (w2 w3 : BitVec 64)
  | constLoop (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V)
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
    | .entry => "inst_lparams_gx" | .miss .. => "inst_lparams_gx__miss"
    | .app .. => "inst_lparams_gx__app" | .appF .. => "inst_lparams_gx__app_f"
    | .appA .. => "inst_lparams_gx__app_a"
    | .const .. => "inst_lparams_gx__const"
    | .lmiss .. => "inst_lparams_gx__lmiss" | .constLoop .. => "inst_lparams_gx__const_loop"
    | .constMk .. => "inst_lparams_gx__const_mk"
    | .sort .. => "inst_lparams_gx__sort"
    | .bin .. => "inst_lparams_gx__bin" | .binT .. => "inst_lparams_gx__bin_t" | .binB .. => "inst_lparams_gx__bin_b"
    | .fvar .. => "inst_lparams_gx__fvar" | .fvarT .. => "inst_lparams_gx__fvar_t"
    | .lett .. => "inst_lparams_gx__let" | .letT .. => "inst_lparams_gx__let_t"
    | .letV .. => "inst_lparams_gx__let_v" | .letB .. => "inst_lparams_gx__let_b"
    | .proj .. => "inst_lparams_gx__proj" | .projE .. => "inst_lparams_gx__proj_e"
    | .out .. => "inst_lparams_gx__out"
  pre
    | .entry => fun s => s = t ∧ Facts V N x t
    | .miss .. => fun s => Frame V N x t 0 s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rdx.toBitVec = keyOf t ∧
        s.regs.rcx.toBitVec = lxAddr x (keyOf t) ∧ s.regs.r13 = t.regs.r13 ∧ hitX x t = none
    | .app f a .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧ f < hOf t ∧ a < hOf t
    | .appF f a ls .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧ f < hOf t ∧ a < hOf t ∧
        Child x t.regs.r14.toBitVec f (LS.msX x (LS.ofArgs x)) s.regs.rax.toBitVec.toNat ls
    | .appA f a f' s1 ls .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧ f < hOf t ∧
        a < hOf t ∧ enterM x f (LS.msX x (LS.ofArgs x)) = some (f', s1) ∧ f' < 2 ^ 32 ∧ GrowsTo x.st f' s1.st ∧
        Child x t.regs.r14.toBitVec a s1 s.regs.rax.toBitVec.toNat ls ∧ Ext s1.st ls.st
    | .const n vs .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.const n vs)
    | .lmiss n vs .. => fun s => Arm V N x t s ∧ x.st.viewE? (hOf t) = some (.const n vs) ∧
        x.st.hasLP vs = true ∧ s.regs.rax.toBitVec.toNat = vs ∧
        lxHit (slOf x.key) x.key (lxImg x.L.xb x.tws x.L.xws) vs = none
    | .constLoop n vs hs need i cells ls => fun s =>
        s.regs.rsp.toBitVec = bufAt t need ∧ s.regs.r13.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
        Facts V N x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ hitX x t = none ∧
        x.st.viewE? (hOf t) = some (.const n vs) ∧ x.st.hasLP vs = true ∧
        lxHit (slOf x.key) x.key (lxImg x.L.xb x.tws x.L.xws) vs = none ∧ x.st.viewLs? vs = some hs ∧
        hs.length < 2 ^ 32 ∧ need = 16 * ((4 * hs.length + 15) / 16) ∧
        x.lim.toNat + need + 56 ≤ t.regs.rsp.toBitVec.toNat ∧
        i ≤ hs.length ∧ 4 * cells.length = need ∧
        substLsWF2 x.L.ksL x.L.vsL x.st (hs.take i) = some ((cells.take i).map (·.toNat), ls.st) ∧
        (∀ c ∈ cells.take i, (ls.st.decodeL c.toNat).isSome) ∧ LS.OK x t.regs.r14.toBitVec ls ∧
        ls.lxws = x.tws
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
    | .miss a1 a2 a3 w3 w2 w1 w0 => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        Frame7 t a1 a2 a3 w3 w2 w1 w0 ∗ StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
        (LSCells x t (LS.ofArgs x) ∗ R))
    | .app _ _ w0 w1 w2 w3 | .const _ _ w0 w1 w2 w3 | .sort _ w0 w1 w2 w3 | .bin _ _ w0 w1 w2 w3
    | .fvar _ _ w0 w1 w2 w3 | .lett _ _ _ w0 w1 w2 w3 | .proj _ _ _ w0 w1 w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t (LS.ofArgs x) w0 w1 w2 w3)
    | .lmiss n vs w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t (LS.ofArgs x) (BitVec.ofNat 64 n) (BitVec.ofNat 64 vs) w2 w3)
    | .appF _ _ ls w0 w1 w2 w3 | .binT _ _ ls w0 w1 w2 w3 | .fvarT _ _ ls w0 w1 w2 w3
    | .letT _ _ _ ls w0 w1 w2 w3 | .projE _ _ _ ls w0 w1 w2 w3 | .out _ ls w0 w1 w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t ls w0 w1 w2 w3)
    | .appA _ _ f' _ ls w1 w2 w3 | .binB _ _ f' _ ls w1 w2 w3 | .letV _ _ _ f' _ ls w1 w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t ls (BitVec.ofNat 64 f') w1 w2 w3)
    | .letB _ _ _ ty' v' _ _ ls w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t ls (BitVec.ofNat 64 ty') (BitVec.ofNat 64 v') w2 w3)
    | .constMk n _ vs' ls w2 w3 => fun _ =>
        SepProp.Satisfies (Mem7 x R ra t ls (BitVec.ofNat 64 n) (BitVec.ofNat 64 vs') w2 w3)
    | .constLoop n vs _ need i cells ls => fun _ => SepProp.Satisfies (MemLoop x R ra t ls n vs i need cells)
  meas
    | .entry => fun _ => 2 ^ 36 | .miss .. => fun _ => 2 ^ 35
    | .const .. => fun _ => 2 ^ 34 | .lmiss .. => fun _ => 2 ^ 33 + 1
    | .constLoop _ _ _ _ i _ _ => fun _ => 2 ^ 33 - i | .constMk .. => fun _ => 30
    | .app .. | .sort .. | .bin .. | .fvar .. | .lett .. | .proj .. => fun _ => 40
    | .letT .. => fun _ => 26
    | .appF .. | .binT .. | .fvarT .. | .letV .. | .projE .. => fun _ => 25
    | .appA .. | .binB .. | .letB .. => fun _ => 24
    | .out .. => fun _ => 1

/-- **What the regions assume**: the callees and the walk itself below the bound (the induction
hypothesis). -/
structure Hyps (V : Tables2) (dm N : Nat) : Prop where
  callees : Callees V dm
  go : ∀ N', N' < N → (goCbX V N').Meets 0 (Kraken.Labels.label! "inst_lparams_gx")

/-- The contract's pre, unfolded (a `rfl` lemma for the regions). -/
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
