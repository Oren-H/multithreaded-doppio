import ConLecheX86.Hand.Lx.Model
import ConLecheX86.Hand.Lx.Replay
import ConLecheX86.Hand.Lx.Pool
import ConLecheX86.F2.Prove.F5c.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (u32Of ULoc LPLists StackCells StackFit WalkCells LvOK)
open ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.Hand.Lx

noncomputable section

/-! ## The table and its image -/

/-- `S_LX_BASE`: the offset of LX's base word from `S`. -/
abbrev oLxBase : BitVec 64 := 3632#64

/-- `S_OVL_N`: the offset of the overlay count from `S`. -/
abbrev oOvlN : BitVec 64 := 536#64

/-- LX's words: the table's `2^21` and the pool's `2^21`. -/
abbrev lxWordsN : Nat := 4194304

/-- The multiplier of the names pool's hash. -/
abbrev LHC : BitVec 64 := 11400714819323198485#64

/-- The multiplier of the table's hash: `0x9E3779B1` as a signed 32-bit constant, `-1640531535`. -/
abbrev LHK : BitVec 64 := 18446744072069020081#64

/-- LX's place from `S`, the same in both maps. -/
abbrev oLxTab : BitVec 64 := 301989888#64

/-- The LX slot of the key word `t`: bits 24 to 43 of `t * LHK`. -/
def lxSlot (t : BitVec 64) : Nat := (t * LHK).toNat / 2 ^ 24 % 2 ^ 20

/-- The key word of a walk: `(us << 32) | n`. -/
def keyW (us n : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ 32 * us + n)

/-- Word `k` of slot `j` of the table's words. -/
def lxW (tws : List (BitVec 64)) (j k : Nat) : BitVec 64 := tws.getD (2 * j + k) 0#64

/-- The key word of slot `j`. -/
def lxTag (tws : List (BitVec 64)) (j : Nat) : BitVec 64 := lxW tws j 0

/-- The low half of the names' address (KS) of slot `j`. -/
def lxKS (tws : List (BitVec 64)) (j : Nat) : BitVec 32 := (lxW tws j 1).setWidth 32

/-- The answer (R) of slot `j`. -/
def lxR (tws : List (BitVec 64)) (j : Nat) : BitVec 32 := ((lxW tws j 1) >>> 32).setWidth 32

/-- The pool's u32 cell of slot `j`'s names: KS's distance from the low half of the pool base `pb`, over 4. -/
def slotPa (pb : BitVec 64) (tws : List (BitVec 64)) (j : Nat) : Nat := (lxKS tws j - pb.setWidth 32).toNat / 4

def slotN (pb : BitVec 64) (tws pws : List (BitVec 64)) (j : Nat) : Nat := u32Of pws (slotPa pb tws j - 1)

/-- The entry slot `j` stands for (none when its KS is 0). -/
def slotImg (pb : BitVec 64) (tws pws : List (BitVec 64)) (j : Nat) : Option LxE :=
  if lxKS tws j = 0#32 then none else
  some ⟨((lxTag tws j).setWidth 32).toNat ^^^ slotN pb tws pws j, ((lxTag tws j) >>> 32).toNat,
    slotN pb tws pws j, namesAt pws (slotPa pb tws j) (slotN pb tws pws j), (lxR tws j).toNat, slotPa pb tws j⟩

/-- LX's image: the model's table, from the table's words and the pool's words at `pb`. -/
def lxImg (pb : BitVec 64) (tws pws : List (BitVec 64)) : Nat → Option LxE := slotImg pb tws pws

/-- The slot of the handle `h` under the key `k`. -/
def slOf (k : LxKey) (h : Handle) : Nat := lxSlot (keyW k.us k.n ^^^ BitVec.ofNat 64 h)

/-- The key of a walk: the levels' list node `us`, the count `n`, the `n` names at the pool's u32 cell `pa`. -/
def keyAt (pws : List (BitVec 64)) (us n pa : Nat) : LxKey := ⟨us, n, namesAt pws pa n, pa⟩

/-- **What the probe needs of the table** at the store `st`, the pool `pws` at `pb`: `2^21` words; a live slot's
KS lies a multiple of 4 past the pool base's low half, names a record (`RecOK`) of count `n ≥ 1` under the bump,
its levels' node `us ≠ 0` is a level list of the store of at least `n` levels, and it sits at the slot of its
key. -/
def LxShape (st : Store) (pb : BitVec 64) (tws pws : List (BitVec 64)) : Prop :=
  tws.length = lxTblWordsN ∧ ∀ j, j < 2 ^ 20 → lxKS tws j ≠ 0#32 →
    let us := ((lxTag tws j) >>> 32).toNat
    let pa := slotPa pb tws j
    let n := slotN pb tws pws j
    let h := ((lxTag tws j).setWidth 32).toNat ^^^ n
    (lxKS tws j - pb.setWidth 32).toNat % 4 = 0 ∧ 1 ≤ pa ∧ RecOK pb pws (bumpOf pws) (4 * (pa - 1)) ∧ 1 ≤ n ∧
      us ≠ 0 ∧ j = slOf ⟨us, n, [], 0⟩ h ∧ ∃ hs, st.viewLs? us = some hs ∧ n ≤ hs.length

/-- An entry's key and answer decode alike: both expressions, or both level lists, or both levels. -/
def EntDec (st : Store) (e : LxE) : Prop :=
  ((st.decodeE e.h).isSome ∧ (st.decodeE e.r).isSome) ∨ ((st.decodeLs e.h).isSome ∧ (st.decodeLs e.r).isSome) ∨ ((st.decodeL e.h).isSome ∧ (st.decodeL e.r).isSome)

/-- **What the arms need of a hit**: every live entry's answer decodes like its key. -/
def LxDec (st : Store) (lx : Nat → Option LxE) : Prop := ∀ j e, lx j = some e → EntDec st e

def EntOK (st : Store) (e : LxE) : Prop :=
  st.hasLP e.h = true ∧ e.ks.length = e.n ∧ ∃ hs, st.viewLs? e.us = some hs ∧ e.n ≤ hs.length ∧
    LvOK e.ks (hs.take e.n) st = true ∧ (((st.decodeE e.h).isSome ∧ Replays e.ks (hs.take e.n) st e.h e.r) ∨
      ((st.decodeLs e.h).isSome ∧ substLsNodeWMkF2 st e.ks (hs.take e.n) e.h = some (e.r, st)) ∨
      ((st.decodeL e.h).isSome ∧ substLWF2 st e.ks (hs.take e.n) e.h = some (e.r, st)))

/-- **The LX invariant** at the store `st`, LX's base `lxb` and words `ws`: `2^22` words, the table's shape, the
pool's invariant, and every live entry means what it says. -/
def LxOK (st : Store) (lxb : BitVec 64) (ws : List (BitVec 64)) : Prop :=
  ws.length = lxWordsN ∧ LxShape st (poolBase lxb) (tblWs ws) (poolWs ws) ∧ PoolOK (poolBase lxb) (poolWs ws) ∧
    ∀ j e, lxImg (poolBase lxb) (tblWs ws) (poolWs ws) j = some e → EntOK st e

/-! ## The places of the constants' level names (NA) -/

/-- The word offset of NA in the pool's words: 4,096 entries of two words, the window's end. -/
abbrev naOff : Nat := 2088960

/-- The key of NA's entry `i`: a constant's name, 0 for none. -/
def naKey (pws : List (BitVec 64)) (i : Nat) : BitVec 64 := pws.getD (naOff + 2 * i) 0#64

/-- The answer of NA's entry `i`: an address in the pool. -/
def naVal (pws : List (BitVec 64)) (i : Nat) : BitVec 64 := pws.getD (naOff + 2 * i + 1) 0#64

/-- What an entry `(nm, v)` of NA says of the pool `pws` at `pb`, for the constants' level names `nmOf` (by the name's handle): `v` is the address of the names of a record under
the bump, and its `m ≥ 1` names are the first `m` of `nm`'s. -/
def NaEnt (nmOf : Handle → Option (List Handle)) (pb : BitVec 64) (pws : List (BitVec 64)) (nm v : BitVec 64) : Prop :=
  ∃ L pa m, nmOf nm.toNat = some L ∧ v = pb + BitVec.ofNat 64 (4 * pa) ∧ 1 ≤ pa ∧ RecOK pb pws (bumpOf pws) (4 * (pa - 1)) ∧ recN pws (4 * (pa - 1)) = m ∧
    1 ≤ m ∧ m ≤ L.length ∧ namesAt pws pa m = L.take m

/-- The NA invariant on the pool's words: every entry with a key says what it says. -/
def NaP (nmOf : Handle → Option (List Handle)) (pb : BitVec 64) (pws : List (BitVec 64)) : Prop :=
  ∀ i, i < 4096 → naKey pws i ≠ 0#64 → NaEnt nmOf pb pws (naKey pws i) (naVal pws i)

/-- **The NA invariant** of LX's words `ws` at the base `lxb`. -/
def NaOK (nmOf : Handle → Option (List Handle)) (lxb : BitVec 64) (ws : List (BitVec 64)) : Prop := NaP nmOf (poolBase lxb) (poolWs ws)

/-- LX's cells: the base word at `S + 3632` and the window. -/
def LxCells (S lxb : BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  ((S + oLxBase) ↦₆₄ lxb) ∗ (lxb ↦₆₄* ws)

/-- LX's cells without the pool: the base word and the table. -/
def LxTCells (S lxb : BitVec 64) (tws : List (BitVec 64)) : SepProp :=
  ((S + oLxBase) ↦₆₄ lxb) ∗ TblCells lxb tws

/-! ## The contracts -/

/-- The ghost values of a call of `inst_lparams_x`: those of `inst_lparams`, LX's base and words, the overlay
count `S_OVL_N`, the levels' list node `us`. -/
structure LXArgs (V : Tables2) extends LPArgs V where
  lxb : BitVec 64
  lxws : List (BitVec 64)
  ovl : BitVec 64
  us : Nat
  /-- the installed constants' level names, by the name's handle -/
  nmOf : Handle → Option (List Handle)

/-- The ghost values of a call of `inst_lparams_gx`: those of `inst_lparams` (the lists' extra words are the
pool's), LX's base and the table's words, the levels' list node `us`, the pool's u32 cell `pa` of the names. -/
structure GXArgs (V : Tables2) extends LPArgs V where
  lxb : BitVec 64
  tws : List (BitVec 64)
  us : Nat
  pa : Nat

/-- The key of a walk. -/
def GXArgs.key {V : Tables2} (x : GXArgs V) : LxKey := keyAt x.L.xws x.us x.n x.pa

variable [XHost]

/-- The pairs of an LX call: the levels the payload of the list node `us` (the arena from `us + 4`), `n ≥ 1`. -/
def LxPairs {V : Tables2} (x : LXArgs V) : Prop :=
  x.L.vs = .arena (x.us + 4) ∧ x.st.viewLs? x.us = some x.L.vsL ∧ x.us ≠ 0 ∧ x.us < 2 ^ 32 ∧ 1 ≤ x.n ∧
    x.n < 2 ^ 32

/-- The name in `r11`: a constant's whose level names begin with the call's. -/
def LxName {V : Tables2} (x : LXArgs V) (nm : BitVec 64) : Prop :=
  nm ≠ 0#64 ∧ ∃ L, x.nmOf nm.toNat = some L ∧ x.n ≤ L.length ∧ L.take x.n = x.L.ksL.take x.n

/-- The pairs of an LX walk: the names at the pool's u32 cell `pa` (the pool lent as `x.L`'s extra words, at the
pool base), a record of count `n` under the bump of a well-formed pool; the levels the payload of the list node
`us`; `n ≥ 1`. -/
def LxPairsG {V : Tables2} (x : GXArgs V) : Prop :=
  x.L.xb = poolBase x.lxb ∧ x.L.ks = .ext x.pa ∧ x.L.vs = .arena (x.us + 4) ∧
    x.st.viewLs? x.us = some x.L.vsL ∧ PoolOK x.L.xb x.L.xws ∧ 1 ≤ x.pa ∧
    RecOK x.L.xb x.L.xws (bumpOf x.L.xws) (4 * (x.pa - 1)) ∧ recN x.L.xws (4 * (x.pa - 1)) = x.n ∧
    x.us ≠ 0 ∧ x.us < 2 ^ 32 ∧ 1 ≤ x.n ∧ x.n < 2 ^ 32

/-- The access facts of LX: the window written, the base word read; the window stands at its place from `S` (the table's probes name it by that place). -/
def LxAcc (S lxb : BitVec 64) : Prop := WrOK lxb (8 * lxWordsN) ∧ RdOK (S + oLxBase) 8 ∧ lxb = S + oLxTab

/-- **The contract of `inst_lparams_ask`** (`rdi = h`, a handle past the cutoff, zero-extended; the pins
`rbx = ks` (the names in the pool), `rbp = vs`, `r12 = (us << 32) | n`; `need` 0): the walk IS `gxGo` from the
model state whose table is LX's image, and the table it leaves is the image of the model's table after the walk.
The pool is read only. T14 is not touched. -/
def ilpAskC (V : Tables2) : Contract (GXArgs V) where
  pre x t := LxTCells t.regs.r14.toBitVec x.lxb x.tws ∗
    LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws
  args x t := LPPre x.toLPArgs ∧ LxPairsG x ∧ LxShape x.st x.L.xb x.tws x.L.xws ∧
    LxDec x.st (lxImg x.L.xb x.tws x.L.xws) ∧ x.lxb.toNat + 8 * lxWordsN ≤ 2 ^ 64 ∧
    t.regs.rbx.toBitVec = x.L.ks.addr t.regs.r15.toBitVec x.L.xb ∧
    t.regs.rbp.toBitVec = x.L.vs.addr t.regs.r15.toBitVec x.L.xb ∧ t.regs.r12.toBitVec = keyW x.us x.n ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (∃ E, x.st.decodeE t.regs.rdi.toBitVec.toNat = some E) ∧
    x.st.hasLP t.regs.rdi.toBitVec.toNat = true ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec 0
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ tws' : List (BitVec 64),
    ⌜gxGo (slOf x.key) x.key x.L.ksL x.L.vsL t.regs.rdi.toBitVec.toNat
          { st := x.st, lx := lxImg x.L.xb x.tws x.L.xws } =
        some (s.regs.rax.toBitVec.toNat, { st := st', lx := lxImg x.L.xb tws' x.L.xws }) ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      LxShape st' x.L.xb tws' x.L.xws ∧ LxDec st' (lxImg x.L.xb tws' x.L.xws)⌝ ∗
    (LxTCells t.regs.r14.toBitVec x.lxb tws' ∗
      LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' x.gen x.ws)
  ends _ t a s := GiveUpAt t a s
  acc x t := LPAcc x.toLPArgs t ∧ LxAcc t.regs.r14.toBitVec x.lxb

/-- **The contract of `inst_lparams_gx`**: `inst_lparams_ask`'s, behind its question: `rdx` = the key word, `rcx` = the entry's byte offset, and the entry does not answer `h`. -/
def ilpGXC (V : Tables2) : Contract (GXArgs V) :=
  { ilpAskC V with
    args := fun x t => (ilpAskC V).args x t ∧ t.regs.rdx.toBitVec = keyW x.us x.n ^^^ t.regs.rdi.toBitVec ∧
      t.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * slOf x.key t.regs.rdi.toBitVec.toNat) ∧
      lxHit (slOf x.key) x.key (lxImg x.L.xb x.tws x.L.xws) t.regs.rdi.toBitVec.toNat = none }

def ilpXC (V : Tables2) : Contract (LXArgs V) where
  pre x t := ((t.regs.r14.toBitVec + oOvlN) ↦₆₄ᵣ x.ovl) ∗ LxCells t.regs.r14.toBitVec x.lxb x.lxws ∗
    LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws
  args x t := LPPre x.toLPArgs ∧ x.L.Regs x.n t ∧ t.regs.rcx.toBitVec.toNat < 2 ^ 32 ∧
    (∃ E, x.st.decodeE t.regs.rcx.toBitVec.toNat = some E) ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec 48 ∧
    LxOK x.st x.lxb x.lxws ∧ x.lxb.toNat + 8 * lxWordsN ≤ 2 ^ 64 ∧
    (x.ovl = 0#64 → (LxPairs x ∧ LxName x t.regs.r11.toBitVec) ∨ x.n = 0) ∧ NaOK x.nmOf x.lxb x.lxws
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64), ∃∗ lxws' : List (BitVec 64),
    ⌜instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ LxOK st' x.lxb lxws' ∧ NaOK x.nmOf x.lxb lxws'⌝ ∗
    (((t.regs.r14.toBitVec + oOvlN) ↦₆₄ᵣ x.ovl) ∗ LxCells t.regs.r14.toBitVec x.lxb lxws' ∗
      LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' gen' ws')
  ends _ t a s := GiveUpAt t a s
  acc x t := LPAcc x.toLPArgs t ∧ LxAcc t.regs.r14.toBitVec x.lxb ∧ RdOK (t.regs.r14.toBitVec + oOvlN) 8

end

end ConLecheX86.Hand.Lx
