import ConLecheX86.Hand.Prove.Store.HotWay
import ConLecheX86.F2.Store.GenWay
import ConLecheX86.F2.Flush.RehashStmt
import ConLecheX86.F2.Flush.Rehash.Code2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.FlushCone.Prove.Cap16.RehashCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-! ## The scan's invariant -/

structure RoomOK2 (st : Store) (i : Nat) (img0 img : StoreImg2) (g0 g : GenImg) : Prop where
  count_app : img.tapp.count = enterCount st i keyApp
  count_lam : img.tlam.count = enterCount st i keyLam
  count_pi : img.tpi.count = enterCount st i keyPi
  count_gen : g.count = genEnterCount st i
  limit_app : img.tapp.limit = img0.tapp.limit
  limit_lam : img.tlam.limit = img0.tlam.limit
  limit_pi : img.tpi.limit = img0.tpi.limit
  limit_gen : g.limit = g0.limit

structure ScanInv2 (st : Store) (sb i ia : Nat) (img0 img : StoreImg2) (g0 g : GenImg) : Prop where
  tables : TablesCut2 (cutTo st i) img0 img g0 g
  room : RoomOK2 st i img0 img g0 g
  /-- The units `[2, i)` are tiled by nodes and pads (of the ENTRY image: a pad's tag byte is read there). -/
  tiled : Tiles2 st img0.us 2 i
  /-- **NEW: no node straddles the walk's handle.** -/
  below : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < i → q + e.node.units ≤ i
  arena : ArenaCut2 (cutTo st ia) ia sb img0.us img.us
  arena_ok : ArenaOK2 (cutTo st i) img.us
  payload : PayloadOK2 (cutTo st i) img.us
  /-- The node the walk stands at still stands in the image (header unit and fields). -/
  arena_at : ∀ ent, st.nodes[i]? = some ent →
    HdrOK (hdrAt img.us i) ent.node ent.hdr (st.resBit i) ∧ FieldsOK2 img.us i ent.node
  top : img.top = img0.top
  limit : img.limit = img0.limit

/-! ## The cuts -/

inductive Cut2
  | entry
  | test (img : StoreImg2) (g : GenImg) (h : Nat)
  | node (img : StoreImg2) (g : GenImg) (h : Nat)
  | pad (img : StoreImg2) (g : GenImg) (h : Nat)
  | bin (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | edisp (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | notexpr (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | l3 (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | notlevel (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | c4 (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | app (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | lam (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | pi (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | natlit (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | const (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | w3key (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | letk (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | llist (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | tstr (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node)
  | next (img : StoreImg2) (g : GenImg) (h sz : Nat)
  | vlen (img : StoreImg2) (g : GenImg) (h sz q e : Nat) (v : Node)
  | vhash4 (img : StoreImg2) (g : GenImg) (h sz q e j : Nat) (v : Node)
  | vhash (img : StoreImg2) (g : GenImg) (h sz q e j : Nat) (v : Node)
  | vhashed (img : StoreImg2) (g : GenImg) (h sz q e : Nat) (v : Node)
  | aprobe (img : StoreImg2) (g : GenImg) (h sz d : Nat) (v : Node)
  | lprobe (img : StoreImg2) (g : GenImg) (h sz d : Nat) (v : Node)
  | pprobe (img : StoreImg2) (g : GenImg) (h sz d : Nat) (v : Node)
  | gprobe (img : StoreImg2) (g : GenImg) (h sz d : Nat) (v : Node)
  | gfar (img : StoreImg2) (g : GenImg) (h sz d : Nat) (v : Node)
  | gtwo (img : StoreImg2) (g : GenImg) (h sz n i : Nat) (v : Node)
  | gfix (img : StoreImg2) (g : GenImg) (h sz n : Nat) (v : Node)
  | gfw1 (img : StoreImg2) (g : GenImg) (h sz n : Nat) (v : Node)
  | gplace (img : StoreImg2) (g : GenImg) (h sz n : Nat) (v : Node)
  | fix (img : StoreImg2) (g : GenImg) (h sz : Nat) (v : Node)
  | var (img : StoreImg2) (g : GenImg) (h sz q e : Nat) (v : Node)
  | gen (img : StoreImg2) (g : GenImg) (h sz : Nat) (v : Node)

variable [XHost]

structure Frame2 (x : Args2) (t : MachineData) (s : MachineData) : Prop where
  rsp : s.regs.rsp = t.regs.rsp - 8#64
  saved : Kraken.X64.SysV.SavedRegs t s
  df : s.df = false
  kept : Kept t s
  acc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ GenAcc x.g
  ret : RdOK (s.regs.rsp.toBitVec + 8#64) 8
  args : capRehashC2.args x s

/-- The registers at the scan head and inside a step; the walk stands at a node or a
pad of the entry image's tiling of `[2, P)`. -/
structure ScanRegs2 (x : Args2) (t : MachineData) (h : Nat) (s : MachineData) : Prop extends Frame2 x t s where
  rdi : s.regs.rdi.toBitVec.toNat = h
  r8 : s.regs.r8.toBitVec.toNat = x.P
  r9 : s.regs.r9.toBitVec.toNat = x.sb
  le : h ≤ x.P
  tiles : Tiles2 x.st x.img.us h x.P

/-- The same while a long chunk's four chains run: `r8` and `r9` are chains there, and are read again from the state block behind the loop. -/
structure ScanRegs4 (x : Args2) (t : MachineData) (h : Nat) (s : MachineData) : Prop extends Frame2 x t s where
  rdi : s.regs.rdi.toBitVec.toNat = h
  le : h ≤ x.P
  tiles : Tiles2 x.st x.img.us h x.P

/-- What the dispatch has in hand: the header UNIT, zero-extended, in `rax`, its tag byte in `rcx`.
The unit is the ENTRY arena's. -/
structure NodeRegs2 (img : StoreImg2) (h : Nat) (v : Node) (s : MachineData) : Prop where
  rax : s.regs.rax.toBitVec = hdrAt img.us h
  rcx : s.regs.rcx.toBitVec.toNat = tagOf v

def hotKey2 (img : StoreImg2) (h : Nat) : BitVec 64 := u64At img.us (h + 1)

/-- The probe of T_LAM or T_PI after `d` steps along the key's sequence of places `W`: the slot's byte offset, the count, the running product. -/
structure WayProbe2 (W : ConLecheX86.Hand.Prove.Store.HotWay.Way) (t : HotImg) (keyOf : Node → Option (BitVec 64)) (v : Node) (img : StoreImg2) (h sz d : Nat)
    (s : MachineData) : Prop where
  rax : s.regs.rax.toBitVec.toNat = 4 * W.seq t (hotKey2 img h) d
  r11 : s.regs.r11.toBitVec = t.base
  rsi : s.regs.rsi.toBitVec.toNat = sz
  rcx : BitVec.setWidth 32 s.regs.rcx.toBitVec = ConLecheX86.Hand.Prove.Store.HotSeq.left d
  r10 : s.regs.r10.toBitVec = ConLecheX86.Hand.Prove.Store.HotSeq.runKey (W.base (hotKey2 img h)) d
  key : keyOf v = some (hotKey2 img h)
  /-- the node does not stand behind its younger child -/
  apart : placeApp v ≠ h
  miss : ∀ e, e < d → t.slot (W.seq t (hotKey2 img h) e) ≠ 0

/-- The probe of T_APP after `d` steps along the key's fixed sequence of places: the slot's byte offset, the count, the
running key. -/
structure SeqProbe2 (t : HotImg) (v : Node) (img : StoreImg2) (h sz d : Nat) (s : MachineData) : Prop where
  rax : s.regs.rax.toBitVec.toNat = 4 * ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq t (hotKey2 img h) d
  r11 : s.regs.r11.toBitVec = t.base
  rsi : s.regs.rsi.toBitVec.toNat = sz
  rcx : BitVec.setWidth 32 s.regs.rcx.toBitVec = ConLecheX86.Hand.Prove.Store.HotSeq.left4 d
  r10 : s.regs.r10.toBitVec = ConLecheX86.Hand.Prove.Store.HotSeq.runKey4 (hotKey2 img h) d
  key : keyApp v = some (hotKey2 img h)
  /-- the node does not stand behind its younger child -/
  apart : placeApp v ≠ h
  miss : ∀ e, e < d → t.slot (ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq t (hotKey2 img h) e) ≠ 0

/-- The probe of T_GEN after `d` steps along the node's path of 66 homes (`GenImg.way`): the slot's byte offset and the count. -/
structure GenProbe2 (g : GenImg) (v : Node) (sz d : Nat) (s : MachineData) : Prop where
  rax : s.regs.rax.toBitVec.toNat = 8 * g.way v d
  r11 : s.regs.r11.toBitVec = g.base
  rdx : s.regs.rdx.toBitVec.toNat = hash32 v
  rsi : s.regs.rsi.toBitVec.toNat = sz
  rcx : BitVec.setWidth 32 s.regs.rcx.toBitVec = ConLecheX86.Hand.Prove.Store.HotSeq.left d
  inGen : inGen v = true
  miss : ∀ e, e < d → g.slot (g.way v e) ≠ 0#64

/-- Eight slots seen, all occupied; `n` is the next step. -/
structure GenFar0 (g : GenImg) (v : Node) (sz n : Nat) (s : MachineData) : Prop where
  rdx : s.regs.rdx.toBitVec.toNat = hash32 v
  rsi : s.regs.rsi.toBitVec.toNat = sz
  rcx : BitVec.setWidth 32 s.regs.rcx.toBitVec = ConLecheX86.Hand.Prove.Store.HotSeq.left n
  inGen : inGen v = true
  pos : 0 < n
  ends : n % 8 = 0
  lt : n < g.seqLen
  miss : ∀ e, e < n → g.slot (g.way v e) ≠ 0#64

/-- ... and a home is left. -/
structure GenFar2 (g : GenImg) (v : Node) (sz n : Nat) (s : MachineData) : Prop extends GenFar0 g v sz n s where
  far : n < 528

/-- What holds at `cap_rehash__var`, in units: the key-tag unit `q = h + 2 genOff`, the end
`e = h + sz`. -/
structure VarRegs2 (v : Node) (h sz q e : Nat) (s : MachineData) : Prop where
  rdx : s.regs.rdx.toBitVec.toNat = q
  rsi : s.regs.rsi.toBitVec.toNat = sz
  isVar : genVar v = true
  ends : e = h + sz
  off : q = h + 2 * genOff v
  hiq : q < e
  small : e ≤ 2 ^ 32

/-- What holds at the chunk-hash head, in units: the word index `j` steps by 2 from `q + 2`. -/
structure HashRegs2 (v : Node) (h sz q e j : Nat) (s : MachineData) : Prop where
  /-- the words that are left give the hash -/
  rax : KeyRest v ((j - (q + 2)) / 2) s.regs.rax.toBitVec
  rdx : s.regs.rdx.toBitVec.toNat = j
  r11 : s.regs.r11.toBitVec.toNat = e
  r10 : s.regs.r10.toBitVec = HC
  rsi : s.regs.rsi.toBitVec.toNat = sz
  ends : e = h + sz
  isVar : genVar v = true
  off : q = h + 2 * genOff v
  lo : q + 2 ≤ j
  even : (j - q) % 2 = 0
  hi : j < e
  small : e ≤ 2 ^ 32

/-- What holds at the head of a long chunk's rounds, in units: `rax`, `rcx`, `r8`, `r9` are the four chains, `r11` the unit four words before the chunk's end; a round is left. -/
structure Hash4Regs2 (v : Node) (h sz q e j : Nat) (s : MachineData) : Prop where
  chains : KeyRest4 v ((j - (q + 2)) / 2) s.regs.rax.toBitVec s.regs.rcx.toBitVec s.regs.r8.toBitVec s.regs.r9.toBitVec
  rdx : s.regs.rdx.toBitVec.toNat = j
  r11 : s.regs.r11.toBitVec.toNat = e - 8
  r10 : s.regs.r10.toBitVec = HC
  rsi : s.regs.rsi.toBitVec.toNat = sz
  ends : e = h + sz
  isVar : genVar v = true
  off : q = h + 2 * genOff v
  lo : q + 2 ≤ j
  even : (j - q) % 2 = 0
  hi : j + 8 ≤ e
  small : e ≤ 2 ^ 32

/-- What holds behind a chunk's hash, before the slot word is made of it. -/
structure HashedRegs2 (v : Node) (h sz q e : Nat) (s : MachineData) : Prop where
  rax : s.regs.rax.toBitVec = genH64 v
  rsi : s.regs.rsi.toBitVec.toNat = sz
  ends : e = h + sz
  isVar : genVar v = true
  off : q = h + 2 * genOff v
  hiq : q < e
  small : e ≤ 2 ^ 32

def cutCells2 (x : Args2) (ra : Int64) (R : SepProp) (img : StoreImg2) (g : GenImg) (s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 16 ∗
    (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∗ GenCells s.regs.r14.toBitVec g ∗
      TierCells s.regs.r14.toBitVec x.P x.sb ∗ R)

def cuts2 (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut2 where
  lab
    | .entry => "cap_rehash"
    | .test .. => "cap_rehash__test"
    | .node .. => "cap_rehash__node"
    | .pad .. => "cap_rehash__pad"
    | .bin .. => "cap_rehash__bin"
    | .edisp .. => "cap_rehash__edisp"
    | .notexpr .. => "cap_rehash__notexpr"
    | .l3 .. => "cap_rehash__l3"
    | .notlevel .. => "cap_rehash__notlevel"
    | .c4 .. => "cap_rehash__c4"
    | .app .. => "cap_rehash__app"
    | .lam .. => "cap_rehash__lam"
    | .pi .. => "cap_rehash__pi"
    | .natlit .. => "cap_rehash__natlit"
    | .const .. => "cap_rehash__const"
    | .w3key .. => "cap_rehash__w3key"
    | .letk .. => "cap_rehash__let"
    | .llist .. => "cap_rehash__llist"
    | .tstr .. => "cap_rehash__tstr"
    | .next .. => "cap_rehash__next"
    | .vlen .. => "cap_rehash__vlen"
    | .vhash4 .. => "cap_rehash__vhash4"
    | .vhash .. => "cap_rehash__vhash"
    | .vhashed .. => "cap_rehash__vhashed"
    | .aprobe .. => "cap_rehash__aprobe"
    | .lprobe .. => "cap_rehash__lprobe"
    | .pprobe .. => "cap_rehash__pprobe"
    | .gprobe .. => "cap_rehash__gprobe"
    | .gfar .. => "cap_rehash__gfar"
    | .gtwo .. => "cap_rehash__gtwo"
    | .gfix .. => "cap_rehash__gfix"
    | .gfw1 .. => "cap_rehash__gfw1"
    | .gplace .. => "cap_rehash__gplace"
    | .fix .. => "cap_rehash__fix"
    | .var .. => "cap_rehash__var"
    | .gen .. => "cap_rehash__gen"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        capRehashC2.args x s ∧ capRehashC2.acc x s ∧ Kraken.X64.Stack.EntryAligned s ∧
        StackAt 16 s.regs.rsp.toBitVec
    | .test img g h => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h h x.img img x.g g
    | .node img g h => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h h x.img img x.g g ∧ h < x.P
    | .pad img g h => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h h x.img img x.g g ∧
        x.st.nodes[h]? = none ∧ h < x.P
    | .bin img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h h x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ NodeRegs2 x.img h v s ∧ v.small = true
    | .edisp img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + 6) x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ NodeRegs2 x.img h v s ∧ tagOf v ≤ 11 ∧ v.small = false
    | .notexpr img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h h x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ NodeRegs2 x.img h v s ∧ 11 < tagOf v
    | .l3 img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + 6) x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ NodeRegs2 x.img h v s ∧ 16 ≤ tagOf v ∧ tagOf v ≤ 20
    | .notlevel img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h h x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ NodeRegs2 x.img h v s ∧ 20 < tagOf v
    | .c4 img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + 8) x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ NodeRegs2 x.img h v s ∧ tagOf v = 4
    | .app img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + 3) x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ (s.regs.rcx.toBitVec.toNat = tagOf v ∧ placeApp v ≠ h) ∧
        s.regs.rsi.toBitVec.toNat = 3 ∧ tagOf v = 5
    | .lam img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + 3) x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ (s.regs.rcx.toBitVec.toNat = tagOf v ∧ placeApp v ≠ h) ∧
        s.regs.rsi.toBitVec.toNat = 3 ∧ tagOf v = 6
    | .pi img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + 3) x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ (s.regs.rcx.toBitVec.toNat = tagOf v ∧ placeApp v ≠ h) ∧
        s.regs.rsi.toBitVec.toNat = 3 ∧ tagOf v = 7
    | .natlit img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + 6) x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ NodeRegs2 x.img h v s ∧
        s.regs.rsi.toBitVec.toNat = 6 ∧ s.regs.rdx.toBitVec = 0#64 ∧ tagOf v = 9
    | .const img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + 6) x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ NodeRegs2 x.img h v s ∧
        s.regs.rsi.toBitVec.toNat = 6 ∧ tagOf v = 4
    | .w3key img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + 6) x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ NodeRegs2 x.img h v s ∧ genKey3 v = true ∧ v.isLet = false
    | .letk img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + 6) x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ NodeRegs2 x.img h v s ∧ v.isLet = true
    | .llist img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h h x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ NodeRegs2 x.img h v s ∧ tagOf v = 21
    | .tstr img g h v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h h x.img img x.g g ∧
        x.st.node? h = some v ∧ h < x.P ∧ NodeRegs2 x.img h v s ∧ tagOf v = 28
    | .next img g h sz => fun s => ScanRegs2 x t h s ∧
        ScanInv2 x.st x.sb (h + sz) (h + sz) x.img img x.g g ∧ Tiles2 x.st x.img.us (h + sz) x.P ∧
        1 ≤ sz ∧ s.regs.rsi.toBitVec.toNat = sz ∧ h < x.P
    | .vhash img g h sz q e j v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h q x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ HashRegs2 v h sz q e j s
    | .vlen img g h sz q e v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h q x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ VarRegs2 v h sz q e s ∧ (∀ us, v ≠ .ls us)
    | .vhash4 img g h sz q e j v => fun s => ScanRegs4 x t h s ∧ ScanInv2 x.st x.sb h q x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ Hash4Regs2 v h sz q e j s
    | .vhashed img g h sz q e v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h q x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ HashedRegs2 v h sz q e s
    | .aprobe img g h sz d v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + sz) x.img img x.g g ∧
        x.st.node? h = some v ∧ v.units = sz ∧ h < x.P ∧ SeqProbe2 img.tapp v img h sz d s
    | .lprobe img g h sz d v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + sz) x.img img x.g g ∧
        x.st.node? h = some v ∧ v.units = sz ∧ h < x.P ∧ WayProbe2 .bin img.tlam keyLam v img h sz d s
    | .pprobe img g h sz d v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + sz) x.img img x.g g ∧
        x.st.node? h = some v ∧ v.units = sz ∧ h < x.P ∧ WayProbe2 .bin img.tpi keyPi v img h sz d s
    | .gprobe img g h sz d v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + sz) x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ GenProbe2 g v sz d s
    | .gfar img g h sz d v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + sz) x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ (s.regs.rax.toBitVec.toNat = 8 * g.way v d ∧ s.regs.r11.toBitVec = g.base) ∧ GenFar0 g v sz (d + 1) s
    | .gtwo img g h sz n i v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + sz) x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ GenFar2 g v sz n s ∧ genVar v = true ∧ i < (genKeyWords v).length ∧
        s.regs.rax.toBitVec = ((genKeyWords v).take i).foldl foldW (BitVec.ofNat 64 (ConLecheX86.Hand.Prove.Store.HotSeq.placeOf n)) ∧ s.regs.r10.toBitVec.toNat = h + 2 * genOff v + 2 * i
    | .gfix img g h sz n v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + sz) x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ GenFar2 g v sz n s ∧ genFixed v = true ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (ConLecheX86.Hand.Prove.Store.HotSeq.placeOf n)
    | .gfw1 img g h sz n v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + sz) x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ GenFar2 g v sz n s ∧ genFixed v = true ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (ConLecheX86.Hand.Prove.Store.HotSeq.placeOf n) + genW3 v
    | .gplace img g h sz n v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + sz) x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ GenFar2 g v sz n s ∧ s.regs.rax.toBitVec = (wayWords v).foldl foldW (BitVec.ofNat 64 (ConLecheX86.Hand.Prove.Store.HotSeq.placeOf n))
    | .fix img g h sz v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + sz) x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ FixRegs v sz s
    | .var img g h sz q e v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h q x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ VarRegs2 v h sz q e s ∧ keyLong v = false
    | .gen img g h sz v => fun s => ScanRegs2 x t h s ∧ ScanInv2 x.st x.sb h (h + sz) x.img img x.g g ∧
        (x.st.node? h = some v ∧ letBehindB x.st h v = false) ∧ v.units = sz ∧ h < x.P ∧ GenRegs v sz s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗ (capRehashC2.pre x t.noMem ∗ R))
    | .test img g _ => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .node img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .pad img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .bin img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .edisp img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .notexpr img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .l3 img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .notlevel img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .c4 img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .app img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .lam img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .pi img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .natlit img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .const img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .w3key img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .letk img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .llist img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .tstr img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .next img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .vlen img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .vhash4 img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .vhash img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .vhashed img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .aprobe img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .lprobe img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .pprobe img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .gprobe img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .gfar img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .gtwo img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .gfix img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .gfw1 img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .gplace img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .fix img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .var img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
    | .gen img g .. => fun s => SepProp.Satisfies (cutCells2 x ra R img g s)
  meas
    | .entry => fun _ => ME
    | .test _ _ h => fun _ => (x.P - h) * MW
    | .node _ _ h => fun _ => (x.P - h - 1) * MW + (MF + 5)
    | .pad _ _ h => fun _ => (x.P - h - 1) * MW + (MF + 2)
    | .bin _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 3)
    | .notexpr _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 4)
    | .notlevel _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 3)
    | .edisp _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 3)
    | .l3 _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 2)
    | .app _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 2)
    | .lam _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 2)
    | .pi _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 2)
    | .natlit _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 2)
    | .const _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 2)
    | .w3key _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 2)
    | .letk _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 2)
    | .llist _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 2)
    | .tstr _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 2)
    | .c4 _ _ h _ => fun _ => (x.P - h - 1) * MW + (MF + 1)
    | .next _ _ h sz => fun _ => (x.P - (h + sz)) * MW + 1
    | .vlen _ _ h _ _ _ _ => fun _ => (x.P - h - 1) * MW + (MF + 1)
    | .vhash4 _ _ h _ _ e j _ => fun _ => (x.P - h - 1) * MW + MH + (e - j)
    | .vhash _ _ h _ _ e j _ => fun _ => (x.P - h - 1) * MW + MH + (e - j)
    | .vhashed _ _ h _ _ _ _ => fun _ => (x.P - h - 1) * MW + MH
    | .aprobe img _ h _ d _ => fun _ => (x.P - h - 1) * MW + (ConLecheX86.Hand.Prove.Store.HotSeq.seqLen4 img.tapp - d)
    | .lprobe img _ h _ d _ => fun _ => (x.P - h - 1) * MW + (ConLecheX86.Hand.Prove.Store.HotSeq.seqLen img.tlam - d)
    | .pprobe img _ h _ d _ => fun _ => (x.P - h - 1) * MW + (ConLecheX86.Hand.Prove.Store.HotSeq.seqLen img.tpi - d)
    | .gprobe _ g h _ d _ => fun _ => (x.P - h - 1) * MW + ((65 - ConLecheX86.Hand.Prove.Store.HotSeq.placeOf d) * 2 ^ 34 + 2 * (g.seqLen - d))
    | .gfar _ g h _ d _ => fun _ => (x.P - h - 1) * MW + ((65 - ConLecheX86.Hand.Prove.Store.HotSeq.placeOf d) * 2 ^ 34 + 2 * (g.seqLen - d) - 1)
    | .gtwo _ _ h _ n i v => fun _ => (x.P - h - 1) * MW + ((65 - ConLecheX86.Hand.Prove.Store.HotSeq.placeOf n) * 2 ^ 34 + 2 ^ 33 + 1 + ((genKeyWords v).length - i))
    | .gfix _ _ h _ n _ => fun _ => (x.P - h - 1) * MW + ((65 - ConLecheX86.Hand.Prove.Store.HotSeq.placeOf n) * 2 ^ 34 + 2 ^ 33 + 2)
    | .gfw1 _ _ h _ n _ => fun _ => (x.P - h - 1) * MW + ((65 - ConLecheX86.Hand.Prove.Store.HotSeq.placeOf n) * 2 ^ 34 + 2 ^ 33 + 1)
    | .gplace _ _ h _ n _ => fun _ => (x.P - h - 1) * MW + ((65 - ConLecheX86.Hand.Prove.Store.HotSeq.placeOf n) * 2 ^ 34 + 2 ^ 33)
    | .fix _ _ h _ _ => fun _ => (x.P - h - 1) * MW + MF
    | .var _ _ h _ _ _ _ => fun _ => (x.P - h - 1) * MW + MF
    | .gen _ _ h _ _ => fun _ => (x.P - h - 1) * MW + (MH - 1)

/-! ## The new measure orderings (the step's end carries the room `+ 1`) -/

section Measure
omit [XHost]

/-- The scan head at `h + sz` is below the step's end that leads to it. -/
theorem test_lt_next {P h sz : Nat} : (P - (h + sz)) * MW < (P - (h + sz)) * MW + 1 := Nat.lt_succ_self _

/-- The step's end of a pad (one unit) is below the pad's arm. -/
theorem next_lt_pad {P h : Nat} : (P - (h + 1)) * MW + 1 < (P - h - 1) * MW + (MF + 2) := by
  have : P - (h + 1) = P - h - 1 := by omega
  rw [this]; omega

/-- The step's end of a node of at least two units is below any room inside the step. -/
theorem next_lt_room {P h sz c : Nat} (h2 : 2 ≤ sz) (hle : h + sz ≤ P) :
    (P - (h + sz)) * MW + 1 < (P - h - 1) * MW + c := by
  have hk : P - (h + sz) + 1 ≤ P - h - 1 := by omega
  have : (P - (h + sz) + 1) * MW ≤ (P - h - 1) * MW := Nat.mul_le_mul_right MW hk
  have hMW : 1 < MW := by unfold MW; omega
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

end Measure

end ConLecheX86.F2.Flush.Rehash
