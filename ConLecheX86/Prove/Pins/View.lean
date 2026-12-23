import ConLecheX86.Prove.Store.Whole
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.Pins.Tabs
import ConLecheX86.M6.PinsFused
import ConLecheX86.M6.InlineMk

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store X86WP.Heap SepProp

namespace ConLecheX86.Prove.Pins

/-! ## The pin buffer, as the machine reads it -/

/-- The bytes of a `ByteArray` as the machine's bytes. -/
def bitsOf (b : ByteArray) : List (BitVec 8) := b.data.toList.map UInt8.toBitVec

theorem bitsOf_length (b : ByteArray) : (bitsOf b).length = b.size := by
  rw [bitsOf, List.length_map, Array.length_toList]; rfl

/-! ## The pin words of `S` -/

/-- The four pin words of the state block `S`: the buffer's address `p`, its length, the number of parsed
variants, the cursor. -/
def PinWords (S p : BitVec 64) (ps : PinSt) : SepProp :=
  ((S + 1416#64) ↦₆₄ p) ∗ ((S + 1424#64) ↦₆₄ BitVec.ofNat 64 ps.buf.size) ∗
    ((S + 848#64) ↦₆₄ BitVec.ofNat 64 ps.parsed.size) ∗ ((S + 856#64) ↦₆₄ BitVec.ofNat 64 ps.next)

/-! ## A record of PNSET -/

def OpBlockOK (ws : List (BitVec 64)) (b : Nat) (pin : Handle) (prf : List Handle)
    (tps : List (Handle × Handle)) : Prop :=
  ws.getD b 0 = BitVec.ofNat 64 pin ∧ ws.getD (b + 1) 0 = BitVec.ofNat 64 prf.length ∧
    ws.getD (b + 2) 0 = BitVec.ofNat 64 tps.length ∧ prf.length ≤ 8 ∧ tps.length ≤ 4 ∧
    (∀ i (hi : i < prf.length), ws.getD (b + 4 + i) 0 = BitVec.ofNat 64 prf[i]) ∧
    (∀ i (hi : i < tps.length), ws.getD (b + 12 + i) 0 = pack tps[i].1 tps[i].2)

/-- **A record** (256 words from word `b`) holds the variant `q`: word 0 the toolchain's STRING handle, op block
`f` (field order: div mod gcd land lor xor shiftLeft shiftRight String String.ofList Char.ofNat) at word
`16 + 16 f`: the eleven blocks end at word 192. -/
def RecOK (ws : List (BitVec 64)) (b : Nat) (q : PinSetH) : Prop :=
  ws.getD b 0 = BitVec.ofNat 64 q.toolchain ∧ q.pins.length = 11 ∧ q.proofs.length = 11 ∧
    q.typePins.length = 11 ∧
    ∀ f (hf : f < 11), OpBlockOK ws (b + 16 + 16 * f) (q.pins.getD f 0) (q.proofs.getD f [])
      (q.typePins.getD f [])

/-- **The pin state stands for `ps`**: the cursor inside the buffer, at most 8 variants parsed, record `k`
holds `parsed[k]`; PNSET has its 2048 words; the buffer's size is below
2^64. -/
def PinOK (p : BitVec 64) (ps : PinSt) (recs : List (BitVec 64)) : Prop :=
  recs.length = 2048 ∧ ps.next ≤ ps.buf.size ∧ ps.parsed.size ≤ 8 ∧ (ps.buf.size < 2 ^ 64 ∧ ps.buf.size < 2 ^ 64) ∧
    ∀ k (hk : k < ps.parsed.size), RecOK recs (256 * k) ps.parsed[k]

/-! ## The scratch of the pin reader (R0 `PN_LL_OFF`, `PN_TMP_OFF`, `S_PN_SLOT`) -/

/-- The contents of the reader's scratch: PNLL (the u32 level handles of one constant entry, 4096 cells at
`W + 16384`), PNTMP (the entry slots of the blob being read, 131072 words at `W + 32768`). -/
structure Scratch where
  ll : List (BitVec 32)
  tmp : List (BitVec 64)

/-- The scratch cells. -/
def ScratchCells (W : BitVec 64) (m : Scratch) : SepProp :=
  ((W + 16384#64) ↦₃₂* m.ll) ∗ ((W + 32768#64) ↦₆₄* m.tmp)

def ScratchOK (m : Scratch) : Prop := m.ll.length = 4096 ∧ m.tmp.length = 131072

/-! ## The entry slots of a blob -/

/-- The sort code of an entry slot (R0 `PN_SORT_*`: 1 name, 2 level, 3 expression). -/
def sortOf : HVal → Nat
  | .n _ => 1 | .l _ => 2 | .e _ => 3

/-- The handle of an entry slot. -/
def hdlOf : HVal → Handle
  | .n h => h | .l h => h | .e h => h

/-- An entry slot as the machine keeps it: `handle | sort << 32`. -/
def slotOf (v : HVal) : BitVec 64 := pack (hdlOf v) (sortOf v)

/-- The first `tab.size` slots of PNTMP hold the handle table `tab` of the blob being read (each handle below
`2^32`, as a u32 slot field holds it). -/
def TmpOK (tmp : List (BitVec 64)) (tab : Array HVal) : Prop :=
  tab.size ≤ 131072 ∧ ∀ j (hj : j < tab.size), tmp.getD j 0 = slotOf tab[j] ∧ hdlOf tab[j] < 2 ^ 32

/-! ## Lines -/

/-- The bytes of whole lines, each followed by its LF. -/
def Flat (ls : Lines) : List UInt8 := ls.flatMap (· ++ [10])

/-- No line holds a LF. -/
def NoLF (ls : Lines) : Prop := ∀ l ∈ ls, (10 : UInt8) ∉ l

/-- **`P` reads exactly the lines `ls0` and gives `a`**, whatever lines follow. -/
def Reads {α : Type} (P : Lines → Option (α × Lines)) (ls0 : Lines) (a : α) : Prop :=
  ∀ ls', P (ls0 ++ ls') = some (a, ls')

/-- The bytes `L` from the cursor stand for whole lines `ls0` in their first `n` bytes. -/
def LinesAt (L : List (BitVec 8)) (n : Nat) (ls0 : Lines) : Prop :=
  n ≤ L.length ∧ F1.bytesU (L.take n) = Flat ls0 ∧ NoLF ls0

/-- The slice end: the bytes `L` from the cursor hold the sentinel LF at `m` (the slice's end, `rsi` of the
line readers) and 15 readable bytes after it; `L` fits the address space. -/
def EndInv (L : List (BitVec 8)) (m : Nat) : Prop :=
  m + 16 ≤ L.length ∧ L[m]? = some 0x0A#8 ∧ L.length < 2 ^ 64

/-! ## One entry line, without its line end (the part `pn_entry` reads) -/

/-- The entry `[` STR args `]` at the front of a line, and the rest of the line (M6's `rdEntryLine` before its
end test). -/
def rdEntry (xs : List UInt8) : Option (PEnt × List UInt8) := do
  let xs ← strip (lit "[") xs
  let (tag, xs) ← rdStr xs
  rdArgs tag xs

/-! ## The dump, on its bytes -/

/-- M6's `scanDump` on the slice's bytes (`scanDump buf lo len` reads only
`(buf.extract lo (lo + len)).toList`). -/
def scanDumpL (bs : List UInt8) : Option PDump := do
  let ls ← splitLines bs
  match ls with
  | l0 :: l1 :: ls =>
    if l0 != lit "\x7b" then none
    if l1 != lit "\"format\":\"con-leche-natop-pins/4\"," then none
    let (tc, ls) ← rdHeader none ls
    let tc ← tc
    let ops ← rdOps (ls.length + 1) ls
    pure ⟨tc, ops⟩
  | _ => none

theorem scanDump_eq (buf : ByteArray) (lo len : Nat) :
    scanDump buf lo len = scanDumpL (buf.extract lo (lo + len)).toList := rfl

/-! ## The op objects in the file's order -/

/-- The `j`-th op object's name in the file's order. -/
def opNameAt : List String :=
  ["Nat.mod", "Nat.div", "Nat.gcd", "Nat.shiftLeft", "Nat.shiftRight", "Nat.land", "Nat.lor", "Nat.xor",
   "String", "String.ofList", "Char.ofNat"]

/-- The field index of the `j`-th op object (`pn_op__field`). -/
def fieldAt : List Nat := [1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10]

/-! ## The handles of a call (bi_init's) -/

/-- The four facts every reader of the pin data needs of the store: the image stands for it, and the two inline
handles decode to the anonymous name and the zero level. -/
def StoreOK (st : Store) (w : WholeImg) (anonH lzH : Handle) : Prop :=
  WholeOK st w ∧ ConLecheX86.Link.InlineOK st anonH lzH

end ConLecheX86.Prove.Pins
