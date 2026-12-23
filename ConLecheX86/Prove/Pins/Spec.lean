import ConLecheX86.Prove.Pins.View
import ConLecheX86.Prove.Pins.ReadSpec
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Pins

variable [XHost]

/-! ## The read-only tables of the pin reader's texts (`.rodata`) -/

/-- The four tables of `pn_dump`, `pn_op`, `pn_blob`, `pn_idname` at their labels (read-only). -/
def PinTabs : SepProp :=
  ((Kraken.Labels.label! "pn_dump__lits").toBitVec ↦ᵣ Tabs.dumpLits) ∗
    ((Kraken.Labels.label! "pn_op__hoff").toBitVec ↦ᵣ Tabs.opHoff) ∗
    ((Kraken.Labels.label! "pn_op__hlen").toBitVec ↦ᵣ Tabs.opHlen) ∗
    ((Kraken.Labels.label! "pn_op__field").toBitVec ↦ᵣ Tabs.opField) ∗
    ((Kraken.Labels.label! "pn_op__lits").toBitVec ↦ᵣ Tabs.opLits) ∗
    ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ Tabs.blobLits) ∗
    ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ Tabs.idnameCls)

/-- The tables are readable. -/
def PinTabsAcc : Prop :=
  RdOK (Kraken.Labels.label! "pn_dump__lits").toBitVec 205 ∧
    RdOK (Kraken.Labels.label! "pn_op__hoff").toBitVec 22 ∧
    RdOK (Kraken.Labels.label! "pn_op__hlen").toBitVec 11 ∧
    RdOK (Kraken.Labels.label! "pn_op__field").toBitVec 11 ∧
    RdOK (Kraken.Labels.label! "pn_op__lits").toBitVec 407 ∧
    RdOK (Kraken.Labels.label! "pn_blob__lits").toBitVec 27 ∧
    RdOK (Kraken.Labels.label! "pn_idname__cls").toBitVec 256

/-! ## The memory of the dump reader's callees, besides the store -/

/-- Its ghost contents: the scratch (PNLL, PNTMP), the string slot `S_PN_SLOT` (2 words), the string reader's
buffer (its base word at `S + 1616`, R0 `S_STRBUF_BASE`, read-only; `2^28` bytes, R0 `C_STRBUF`) and the
literal word `S_LIT_RES` (`S + 704`). The class table `ps_str__cls` is fixed (`F1.PsStr.clsBytes`). -/
structure DumpG where
  scr : Scratch
  slot : List (BitVec 64)
  sbase : BitVec 64
  sbuf : List (BitVec 8)
  lr : BitVec 64

/-- The readers' `Env` of it, with the pin area's base `W`. -/
def envOf (W : BitVec 64) (g : DumpG) : Env := ⟨W, g.scr, g.slot, g.sbase, g.sbuf, g.lr⟩

/-- Its cells (`W` = the pins area, `S` = the state block). -/
def DumpCells (S W : BitVec 64) (g : DumpG) : SepProp :=
  ((S + 840#64) ↦₆₄ W) ∗ ScratchCells W g.scr ∗ ((S + 864#64) ↦₆₄* g.slot) ∗
    ((S + 1616#64) ↦₆₄ᵣ g.sbase) ∗ (g.sbase ↦ₛ g.sbuf) ∗ (F1.PsStr.clsAddr ↦ᵣ F1.PsStr.clsBytes) ∗
    LitCell S g.lr ∗ PinTabs

/-- **`pn_variant`'s form of them**: the same cells with STRBUF's base word `S + 1616` WRITABLE. `pn_variant`
never reads or writes the word; it holds it as the program's state block does (the front's `LCells`) and lends it
read-only to `pn_dump` (`Variant.d_lend`), whose contract and callees' contracts keep the read-only form. -/
def DumpCellsV (S W : BitVec 64) (g : DumpG) : SepProp :=
  ((S + 840#64) ↦₆₄ W) ∗ ScratchCells W g.scr ∗ ((S + 864#64) ↦₆₄* g.slot) ∗
    ((S + 1616#64) ↦₆₄ g.sbase) ∗ (g.sbase ↦ₛ g.sbuf) ∗ (F1.PsStr.clsAddr ↦ᵣ F1.PsStr.clsBytes) ∗
    LitCell S g.lr ∗ PinTabs

/-- They are the readers' cells and the tables. -/
theorem dumpCells_env (S W : BitVec 64) (g : DumpG) :
    DumpCells S W g = (EnvCells S (envOf W g) ∗ PinTabs) := by
  simp only [DumpCells, EnvCells, envOf, SepProp.sepConj_assoc]

/-- Its sizes. -/
def DumpOK (g : DumpG) : Prop := ScratchOK g.scr ∧ g.slot.length = 2 ∧ g.sbuf.length = 2 ^ 28

omit [XHost] in
/-- With the base's room, they are the readers' sizes. -/
theorem envOK_of_dump {W : BitVec 64} {g : DumpG} (hg : DumpOK g) (hW : W.toNat + 2 ^ 23 < 2 ^ 64) :
    EnvOK (envOf W g) :=
  ⟨hg.1, hg.2.1, hg.2.2, hW⟩

/-- What a call keeps of it: the read-only base word and the literal word at `S + 704` (the readers only read it;
`EnvKeep`, `EnvKeepB`), so the whole view can lend that cell and take it back unchanged. -/
def DumpKeep (g g' : DumpG) : Prop := g'.sbase = g.sbase ∧ g'.lr = g.lr

/-- Its access facts: the readers' (`EnvAcc`) and the tables readable. -/
def DumpAcc (S W : BitVec 64) (g : DumpG) : Prop :=
  EnvAcc S (envOf W g) ∧ PinTabsAcc

/-! ## `pn_dump` -/

/-- The ghost values of a call of `pn_dump`. -/
structure DumpArgs where
  st : Store
  w : WholeImg
  anonH : Handle
  lzH : Handle
  /-- PNBUF: the slice's bytes `D`, then the sentinel LF, then 15 readable bytes. -/
  buf : BitVec 64
  D : List (BitVec 8)
  pad : List (BitVec 8)
  /-- The record being filled (256 words). -/
  rp : BitVec 64
  rws : List (BitVec 64)
  W : BitVec 64
  g : DumpG

def pnDumpC : Contract DumpArgs where
  pre x t := (x.buf ↦ᵣ (x.D ++ 0x0A#8 :: x.pad)) ∗ (x.rp ↦₆₄* x.rws) ∗
    WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗ DumpCells t.regs.r14.toBitVec x.W x.g
  args x t := t.regs.rdi.toBitVec = x.rp ∧ t.regs.rsi.toBitVec = x.buf ∧
    t.regs.rdx.toBitVec = x.buf + BitVec.ofNat 64 x.D.length ∧ x.buf.toNat + x.D.length + 16 < 2 ^ 64 ∧
    x.pad.length = 15 ∧ x.rws.length = 256 ∧ StoreOK x.st x.w x.anonH x.lzH ∧ DumpOK x.g ∧
    x.W.toNat + 2 ^ 23 < 2 ^ 64 ∧ StoreEnvOK x.st x.w (envOf x.W x.g) ∧ x.rp.toNat + 8 * 256 ≤ 2 ^ 64
  post x t _ := ∃∗ st' : Store, ∃∗ w' : WholeImg, ∃∗ rws' : List (BitVec 64), ∃∗ g' : DumpG,
    ⌜(∃ d q, scanDumpL (F1.bytesU x.D) = some d ∧ setH x.anonH x.lzH d x.st = some (q, st') ∧
        RecOK rws' 0 q) ∧ rws'.length = 256 ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' (envOf x.W g') ∧ WGrow x.w w' ∧
      WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧ DumpOK g' ∧ DumpKeep x.g g' ∧ Store.Ext x.st st' ∧ ConLecheX86.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w'⌝ ∗
    ((x.buf ↦ᵣ (x.D ++ 0x0A#8 :: x.pad)) ∗ (x.rp ↦₆₄* rws') ∗
      WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗ DumpCells t.regs.r14.toBitVec x.W g')
  ends _ t a s := F1.GiveUpAt t a s
  acc x t := RdOK x.buf (x.D.length + 16) ∧ WrOK x.rp (8 * 256) ∧
    WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∧ DumpAcc t.regs.r14.toBitVec x.W x.g

/-! ## `pn_variant` -/

/-- The ghost values of a call of `pn_variant`. -/
structure VarArgs where
  st : Store
  w : WholeImg
  anonH : Handle
  lzH : Handle
  k : Nat
  /-- The pin state (M6's cursor), the buffer's address. -/
  ps : PinSt
  p : BitVec 64
  /-- The pins area `W` (`S_PN_BASE`), PNSET's words, PNBUF's bytes (4 MiB at `W + 2 MiB`). -/
  W : BitVec 64
  recs : List (BitVec 64)
  pb : List (BitVec 8)
  g : DumpG

/-- What `pn_variant` answers in `rax` for M6's answer `r`. -/
def VarRes (W : BitVec 64) (k : Nat) (r : Option PinSetH) (rax : BitVec 64) : Prop :=
  match r with
  | none => rax = 0#64
  | some _ => rax = W + BitVec.ofNat 64 (2048 * k)

def pnVariantC : Contract VarArgs where
  pre x t := PinWords t.regs.r14.toBitVec x.p x.ps ∗ (x.p ↦ᵣ bitsOf x.ps.buf) ∗ (x.W ↦₆₄* x.recs) ∗
    ((x.W + 2097152#64) ↦ₛ x.pb) ∗ WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗
    DumpCellsV t.regs.r14.toBitVec x.W x.g
  args x t := t.regs.rdi.toBitVec.toNat = x.k ∧ StoreOK x.st x.w x.anonH x.lzH ∧ PinOK x.p x.ps x.recs ∧
    x.pb.length = 4194304 ∧ x.W.toNat + 8388608 < 2 ^ 64 ∧ DumpOK x.g ∧ StoreEnvOK x.st x.w (envOf x.W x.g)
  post x t s := ∃∗ st' : Store, ∃∗ w' : WholeImg, ∃∗ ps' : PinSt, ∃∗ recs' : List (BitVec 64),
    ∃∗ pb' : List (BitVec 8), ∃∗ g' : DumpG,
    ⌜(∃ r, pnVariant x.anonH x.lzH x.k x.st x.ps = .ok (r, st', ps') ∧
        VarRes x.W x.k r s.regs.rax.toBitVec) ∧
      StoreOK st' w' x.anonH x.lzH ∧ StoreEnvOK st' w' (envOf x.W g') ∧ WGrow x.w w' ∧
      WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
      PinOK x.p ps' recs' ∧ pb'.length = 4194304 ∧ DumpOK g' ∧ DumpKeep x.g g'⌝ ∗
    (PinWords t.regs.r14.toBitVec x.p ps' ∗ (x.p ↦ᵣ bitsOf ps'.buf) ∗ (x.W ↦₆₄* recs') ∗
      ((x.W + 2097152#64) ↦ₛ pb') ∗ WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
      DumpCellsV t.regs.r14.toBitVec x.W g')
  ends _ t a s := F1.GiveUpAt t a s
  acc x t := RdOK x.p x.ps.buf.size ∧ WrOK x.W (8 * 2048) ∧ WrOK (x.W + 2097152#64) 4194304 ∧
    WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∧ DumpAcc t.regs.r14.toBitVec x.W x.g

/-- **`pn_variant`'s contract with the made nodes' cache words**: `pnVariantC` whose post also says that every node the call made (in `st'`, not in `x.st`)
has its cache words zero in the new image, `FreshFrom x.st st' w'.img`, and that the whole image keeps T_GEN's base and size and the bvar table's base,
`WGeo x.w w'`. Pre, args, ends and accesses are `pnVariantC`'s. -/
def pnVariantEC : Contract VarArgs :=
  { pnVariantC with
    post := fun x t s => ∃∗ st' : Store, ∃∗ w' : WholeImg, ∃∗ ps' : PinSt, ∃∗ recs' : List (BitVec 64),
      ∃∗ pb' : List (BitVec 8), ∃∗ g' : DumpG,
      ⌜(∃ r, pnVariant x.anonH x.lzH x.k x.st x.ps = .ok (r, st', ps') ∧
          VarRes x.W x.k r s.regs.rax.toBitVec) ∧
        StoreOK st' w' x.anonH x.lzH ∧ StoreEnvOK st' w' (envOf x.W g') ∧ WGrow x.w w' ∧
        WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
        PinOK x.p ps' recs' ∧ pb'.length = 4194304 ∧ DumpOK g' ∧ DumpKeep x.g g' ∧
        ConLecheX86.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w'⌝ ∗
      (PinWords t.regs.r14.toBitVec x.p ps' ∗ (x.p ↦ᵣ bitsOf ps'.buf) ∗ (x.W ↦₆₄* recs') ∗
        ((x.W + 2097152#64) ↦ₛ pb') ∗ WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
        DumpCellsV t.regs.r14.toBitVec x.W g') }

/-- **A function that meets `pnVariantEC` meets `pnVariantC`**: the same pre and args, the post without the
cache-word fact. -/
theorem pnVariantEC_meets_pnVariantC {d : Nat} {f : Int64} (h : pnVariantEC.Meets d f) :
    pnVariantC.Meets d f := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ =>
    ⟨y, SepProp.emp, ?_, hargs, hacc, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact fun _ h => h
  · rw [sepConj_emp]
    show pnVariantEC.post y t.noMem s ⊢ pnVariantC.post y t.noMem s
    simp only [pnVariantEC, pnVariantC]
    refine sepExists_elim fun st' => sepExists_elim fun w' => sepExists_elim fun ps' =>
      sepExists_elim fun recs' => sepExists_elim fun pb' => sepExists_elim fun g' => ?_
    refine Entails.sepExists_right st' (Entails.sepExists_right w' (Entails.sepExists_right ps'
      (Entails.sepExists_right recs' (Entails.sepExists_right pb' (Entails.sepExists_right g' ?_)))))
    refine pure_elim fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ => ?_
    exact SepProp.pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end ConLecheX86.Prove.Pins
