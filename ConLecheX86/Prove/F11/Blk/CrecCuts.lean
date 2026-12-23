import ConLecheX86.Prove.F11.Blk.CrecSpec
import ConLecheX86.Prove.F11.Blk.CrecDecode
import ConLecheX86.Prove.F11.Blk.CrecLaid
import ConLecheX86.Prove.F11.Blk.CrecMakeCode
import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F10.PrepWords
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.Store (pack fld)
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)
open ConLecheX86.Prove.Env.Halves (halves join32)
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.Blk.CrecAny

open ConLecheX86.Prove.F11.Blk

/-! ## ENV's cells, the area's apart -/

/-- The area's top cell: `S_ENV_TOP` (`S + 1256`, area 1) or `S_OVLREC_TOP` (`S + 544`, area 0). -/
def slotA : Bool → BitVec 64
  | true => 1256#64
  | false => 544#64

/-- ENV's cells other than the area's top cell and the area's words. -/
def EnvRest (S : BitVec 64) (e : EnvImg) : Bool → SepProp
  | true => ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)
  | false => ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗
      ((S + 1448#64) ↦₆₄ e.mb) ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)

/-- `EnvCells` with the area's top cell and words apart. -/
theorem envCells_split (S : BitVec 64) (e : EnvImg) (ar : Bool) :
    EnvCells S e = ((S + slotA ar) ↦₆₄ (aBase e ar + BitVec.ofNat 64 (8 * aTop e ar))) ∗
      (aBase e ar ↦₆₄* aWords e ar) ∗ EnvRest S e ar := by
  cases ar <;> simp only [EnvCells, EnvRest, slotA, aBase, aWords, aTop] <;> ac_rfl

/-- `EnvCells` of the image after the make, with the area's top cell and words apart. -/
theorem envCells_aSet (S : BitVec 64) (e : EnvImg) (ar : Bool) (ws' : List (BitVec 64)) (o' : Nat)
    (hl : ws'.length = (aWords e ar).length) :
    EnvCells S (aSet e ar ws' o') = ((S + slotA ar) ↦₆₄ (aBase e ar + BitVec.ofNat 64 (8 * o'))) ∗
      (aBase e ar ↦₆₄* ws') ∗ EnvRest S e ar := by
  cases ar <;> simp only [aWords] at hl <;> simp only [EnvCells, EnvRest, slotA, aBase, aSet, hl] <;> ac_rfl

/-! ## The ghost's shorthands -/

/-- The area's words. -/
abbrev wsA (x : CmE) (ar : Bool) : List (BitVec 64) := aWords x.e ar
/-- The CREC's word offset in the area. -/
abbrev oA (x : CmE) (ar : Bool) : Nat := aTop x.e ar
/-- The area's base. -/
abbrev bA (x : CmE) (ar : Bool) : BitVec 64 := aBase x.e ar
/-- The CREC's address (the area's top at entry). -/
abbrev topA (x : CmE) (ar : Bool) : BitVec 64 := aBase x.e ar + BitVec.ofNat 64 (8 * aTop x.e ar)
/-- The area's cells after the header, as they were. -/
abbrev frA (x : CmE) (ar : Bool) : List (BitVec 32) := halves ((aWords x.e ar).drop (aTop x.e ar + 6))
/-- The tail cells the text writes. -/
abbrev outA (x : CmE) (ar : Bool) (g : CmG) : List (BitVec 32) := tailOut x ar g (aTop x.e ar)
/-- The CREC's size. -/
abbrev szA (x : CmE) (ar : Bool) (g : CmG) : Nat := szOf x ar g

/-- The cells from the tail's cell `b` on, when `j` more tail cells are written (the list at `r9`). -/
def restA (x : CmE) (ar : Bool) (g : CmG) (b j : Nat) : List (BitVec 32) :=
  ((outA x ar g).drop b).take j ++ (frA x ar).drop (b + j)

/-- Header word `i` of the CREC. -/
def hdrW (x : CmE) (ar : Bool) (g : CmG) (i : Nat) : BitVec 64 :=
  (hdrOut x ar g (oA x ar) (szA x ar g)).getD i 0#64

/-- The area's old word `i` of the CREC's six. -/
def oldW (x : CmE) (ar : Bool) (i : Nat) : BitVec 64 := (wsA x ar).getD (oA x ar + i) 0#64

def hLps (x : CmE) (ar : Bool) (g : CmG) : List (BitVec 64) :=
  [hdrW x ar g 0, hdrW x ar g 1, oldW x ar 2, hdrW x ar g 3, oldW x ar 4, oldW x ar 5]

def hAll (x : CmE) (ar : Bool) (g : CmG) : List (BitVec 64) :=
  [hdrW x ar g 0, hdrW x ar g 1, hdrW x ar g 2, hdrW x ar g 3,
    (oldW x ar 4).extractLsb' 32 32 ++ BitVec.ofNat 32 (offA g (oA x ar)), oldW x ar 5]

def hCt (x : CmE) (ar : Bool) (g : CmG) : List (BitVec 64) :=
  [hdrW x ar g 0, hdrW x ar g 1, hdrW x ar g 2, hdrW x ar g 3, hdrW x ar g 4, oldW x ar 5]

/-- The whole header. -/
def hFin (x : CmE) (ar : Bool) (g : CmG) : List (BitVec 64) :=
  [hdrW x ar g 0, hdrW x ar g 1, hdrW x ar g 2, hdrW x ar g 3, hdrW x ar g 4, hdrW x ar g 5]

/-- Cells before IND's `all` list / REC's rules. -/
abbrev nL (g : CmG) : Nat := (listOut g.lw).length
/-- Cells before IND's `ctors` list. -/
abbrev nLA (g : CmG) : Nat := nL g + (listOut g.aw).length
/-- Cells before IND's table. -/
abbrev nLAC (g : CmG) : Nat := nLA g + (listOut g.cw).length
/-- Cells before REC's fire record. -/
abbrev nF (x : CmE) (g : CmG) : Nat := nL g + 4 * nRul x

/-! ## The memory after the room test -/

/-- **The memory after the test** with the header `H`, the first `b` tail cells written at `rax + 48` and the list at
`r9` (= `rax + 48 + 4 b`) with `j` more written (`s`: the registers `rax`, `r9`). -/
def areaM (x : CmE) (ar : Bool) (g : CmG) (H : List (BitVec 64)) (b j : Nat) (s : MachineData) : SepProp :=
  ((x.S + slotA ar) ↦₆₄ (topA x ar + BitVec.ofNat 64 (8 * szA x ar g))) ∗ (bA x ar ↦₆₄* (wsA x ar).take (oA x ar)) ∗
    (s.regs.rax.toBitVec ↦₆₄* H) ∗ ((s.regs.rax.toBitVec + 48#64) ↦₃₂* (outA x ar g).take b) ∗
    (s.regs.r9.toBitVec ↦₃₂* restA x ar g b j) ∗ EnvRest x.S x.e ar ∗ x.src

/-- The memory at the test: ENV's cells with the area apart, the sources. -/
def testM (x : CmE) (ar : Bool) : SepProp :=
  ((x.S + slotA ar) ↦₆₄ topA x ar) ∗ (bA x ar ↦₆₄* wsA x ar) ∗ EnvRest x.S x.e ar ∗ x.src

variable [XHost]

/-! ## The facts every cut carries -/

/-- The registers at every cut: System V's, DF, `Kept`, the entry's alignment and stack, `rsi = D`, `r14 = S`. -/
def Base (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    Kraken.X64.Stack.EntryAligned s ∧ StackOK 0 s ∧ s.regs.rsi = t.regs.rsi ∧ RdOK s.regs.rsp.toBitVec 8

/-- The call's facts: the contract's entry facts and access facts at `t`, the sources' reads, the words' decode
facts (`GOK`, for the image at the return). -/
def Fx (x : CmE) (ar : Bool) (g : CmG) (t : MachineData) : Prop :=
  (crecMakeAC ar).args x t.noMem ∧ (crecMakeAC ar).acc x t.noMem ∧ SrcOK x ar g ∧ GOK x g

/-- After the test: the CREC fits, and the area's cells after `rax` may be written. -/
def Fit (x : CmE) (ar : Bool) (g : CmG) (s : MachineData) : Prop :=
  oA x ar + szA x ar g ≤ (wsA x ar).length ∧ s.regs.rax.toBitVec = topA x ar ∧ s.regs.r10.toBitVec = bA x ar ∧
    WrOK s.regs.rax.toBitVec 48 ∧ WrOK (s.regs.rax.toBitVec + 48#64) (4 * (frA x ar).length)

/-- The cuts. -/
inductive Cut | entry | test | lps | all | ctors | pt | rules | rulese | lv | lve | pins

/-- The rank of a cut: decreasing along the text. -/
def rank : Cut → Nat
  | .entry => 15 | .test => 14 | .lps => 13 | .all => 12 | .ctors => 11 | .pt => 10 | .rules => 9
  | .rulese => 8 | .lv => 7 | .lve => 6 | .pins => 5

/-- The measure: `16 (|outA| + 1 - n) + rank`. -/
abbrev mu (x : CmE) (ar : Bool) (g : CmG) (n : Nat) (c : Cut) : Nat := 16 * ((outA x ar g).length + 1 - n) + rank c

/-- The caller's frame around the function's memory `P`. -/
def frameM (Rf : SepProp) (ra : Int64) (P : SepProp) (s : MachineData) : DataMem → Prop :=
  SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    (P ∗ Rf))

/-- **The cut table of `ib_crec_make`** at the area `ar`, for the ghost `x`, the source words `g`, the caller's frame
`Rf`, return address `ra` and entry state `t`. -/
def cuts (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_crec_make" | .test => "ib_crec_make__test" | .lps => "ib_crec_make__lps"
    | .all => "ib_crec_make__all" | .ctors => "ib_crec_make__ctors" | .pt => "ib_crec_make__pt"
    | .rules => "ib_crec_make__rules" | .rulese => "ib_crec_make__rulese" | .lv => "ib_crec_make__lv"
    | .lve => "ib_crec_make__lve" | .pins => "ib_crec_make__pins"
  pre
    | .entry => fun s => Base t s ∧ Fx x ar g t ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r14 = t.regs.r14
    | .test => fun s => Base t s ∧ Fx x ar g t ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r14 = t.regs.r14 ∧
        s.regs.r11.toBitVec.toNat = szA x ar g ∧ s.regs.r10.toBitVec = bA x ar ∧ s.regs.rax.toBitVec = topA x ar ∧
        s.regs.r8.toBitVec = x.S + slotA ar ∧
        s.regs.rcx.toBitVec.toNat = 8 * ((wsA x ar).length - oA x ar)
    | .lps => fun s => Base t s ∧ Fx x ar g t ∧ Fit x ar g s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r14 = t.regs.r14 ∧
        s.regs.r9.toBitVec = topA x ar + 48#64 ∧ s.regs.rcx.toBitVec = dwW x 2 ∧
        s.regs.r8.toBitVec.toNat = cntW g.lw + 1 ∧ s.regs.rdx.toBitVec.toNat ≤ cntW g.lw
    | .all => fun s => Base t s ∧ Fx x ar g t ∧ Fit x ar g s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r14 = t.regs.r14 ∧
        kindB x = 4 ∧ s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nL g) ∧
        s.regs.rcx.toBitVec = dwW x 4 ∧ s.regs.r8.toBitVec.toNat = cntW g.aw + 1 ∧
        s.regs.rdx.toBitVec.toNat ≤ cntW g.aw
    | .ctors => fun s => Base t s ∧ Fx x ar g t ∧ Fit x ar g s ∧ s.regs.rdi = t.regs.rdi ∧
        s.regs.r14 = t.regs.r14 ∧ kindB x = 4 ∧
        s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nLA g) ∧
        s.regs.rcx.toBitVec = dwW x 5 ∧ s.regs.r8.toBitVec.toNat = cntW g.cw + 1 ∧
        s.regs.rdx.toBitVec.toNat ≤ cntW g.cw
    | .pt => fun s => Base t s ∧ Fx x ar g t ∧ Fit x ar g s ∧ s.regs.r14 = t.regs.r14 ∧ hasTab x ar = true ∧
        s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nLAC g) ∧
        s.regs.rcx.toBitVec = dwW x 6 ∧ s.regs.r8.toBitVec.toNat = nFld g ∧ s.regs.rdx.toBitVec.toNat < nFld g
    | .rules => fun s => Base t s ∧ Fx x ar g t ∧ Fit x ar g s ∧ s.regs.r14 = t.regs.r14 ∧ kindB x = 6 ∧
        0 < nRul x ∧ s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nL g) ∧
        s.regs.rcx.toBitVec = dwW x 4 ∧ s.regs.r8.toBitVec.toNat = 2 * nRul x ∧
        s.regs.rdx.toBitVec.toNat % 2 = 0 ∧ s.regs.rdx.toBitVec.toNat < 2 * nRul x ∧
        s.regs.rdi.toBitVec = BitVec.ofNat 64 (fireOff x g (oA x ar)) <<< 32
    | .rulese => fun s => Base t s ∧ Fx x ar g t ∧ Fit x ar g s ∧ s.regs.r14 = t.regs.r14 ∧ kindB x = 6 ∧
        s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nL g) ∧
        s.regs.rdx.toBitVec.toNat = 2 * nRul x
    | .lv => fun s => Base t s ∧ Fx x ar g t ∧ Fit x ar g s ∧ s.regs.r14 = t.regs.r14 ∧ kindB x = 6 ∧
        hasFire x = true ∧ s.regs.rcx.toBitVec = dwW x 6 ∧
        s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nF x g) ∧
        s.regs.r8.toBitVec.toNat = nLev g ∧ s.regs.rdx.toBitVec.toNat < nLev g
    | .lve => fun s => Base t s ∧ Fx x ar g t ∧ Fit x ar g s ∧ s.regs.r14 = t.regs.r14 ∧ kindB x = 6 ∧
        hasFire x = true ∧ s.regs.rcx.toBitVec = dwW x 6 ∧
        s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nF x g) ∧
        s.regs.rdx.toBitVec.toNat = nLev g
    | .pins => fun s => Base t s ∧ Fx x ar g t ∧ Fit x ar g s ∧ s.regs.r14 = t.regs.r14 ∧ kindB x = 6 ∧
        hasFire x = true ∧ fireKind g = 1 ∧
        s.regs.rcx.toBitVec = dwW x 6 + BitVec.ofNat 64 (8 + 4 * rnd2 (nLev g)) ∧
        s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * (nF x g + 2 + rnd2 (nLev g))) ∧
        s.regs.r8.toBitVec.toNat = nPin g + 1 ∧ s.regs.rdx.toBitVec.toNat ≤ nPin g
  mem
    | .entry => frameM Rf ra ((crecMakeAC ar).pre x t.noMem)
    | .test => frameM Rf ra (testM x ar)
    | .lps => fun s => frameM Rf ra (areaM x ar g (hLps x ar g) 0 s.regs.rdx.toBitVec.toNat s) s
    | .all => fun s => frameM Rf ra (areaM x ar g (hAll x ar g) (nL g) s.regs.rdx.toBitVec.toNat s) s
    | .ctors => fun s => frameM Rf ra (areaM x ar g (hCt x ar g) (nLA g) s.regs.rdx.toBitVec.toNat s) s
    | .pt => fun s => frameM Rf ra (areaM x ar g (hFin x ar g) (nLAC g) (4 + s.regs.rdx.toBitVec.toNat) s) s
    | .rules => fun s => frameM Rf ra (areaM x ar g (hFin x ar g) (nL g) (2 * s.regs.rdx.toBitVec.toNat) s) s
    | .rulese => fun s => frameM Rf ra (areaM x ar g (hFin x ar g) (nL g) (4 * nRul x) s) s
    | .lv => fun s => frameM Rf ra (areaM x ar g (hFin x ar g) (nF x g) (2 + s.regs.rdx.toBitVec.toNat) s) s
    | .lve => fun s => frameM Rf ra (areaM x ar g (hFin x ar g) (nF x g) (2 + nLev g) s) s
    | .pins => fun s =>
        frameM Rf ra (areaM x ar g (hFin x ar g) (nF x g + 2 + rnd2 (nLev g)) s.regs.rdx.toBitVec.toNat s) s
  meas
    | .entry => fun _ => mu x ar g 0 .entry
    | .test => fun _ => mu x ar g 0 .test
    | .lps => fun s => mu x ar g s.regs.rdx.toBitVec.toNat .lps
    | .all => fun s => mu x ar g (nL g + s.regs.rdx.toBitVec.toNat) .all
    | .ctors => fun s => mu x ar g (nLA g + s.regs.rdx.toBitVec.toNat) .ctors
    | .pt => fun s => mu x ar g (nLAC g + 4 + s.regs.rdx.toBitVec.toNat) .pt
    | .rules => fun s => mu x ar g (nL g + 2 * s.regs.rdx.toBitVec.toNat) .rules
    | .rulese => fun _ => mu x ar g (nF x g) .rulese
    | .lv => fun s => mu x ar g (nF x g + 2 + s.regs.rdx.toBitVec.toNat) .lv
    | .lve => fun _ => mu x ar g (nF x g + 2 + nLev g) .lve
    | .pins => fun s => mu x ar g (nF x g + 2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) .pins

/-- The outcome every region reaches. -/
abbrev Out (x : CmE) (ar : Bool) (Rf : SepProp) (ra : Int64) (t : MachineData) : MachineState → Prop :=
  (crecMakeAC ar).Outcome 0 x Rf ra t

/-! ## The two ends -/

/-- **An end at `cl_exhausted`** (the area full): the contract's give-up, the caller's frame unchanged. -/
theorem exh_out {x : CmE} {ar : Bool} {Rf : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hk : Kept t st)
    (hm : st.dmem ⊨ A ∗ (C ∗ Rf)) :
    Out x ar Rf ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hk⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-! ## The memory at a return -/

omit [XHost] in
theorem hFin_eq (x : CmE) (ar : Bool) (g : CmG) : hFin x ar g = hdrOut x ar g (oA x ar) (szA x ar g) := rfl

omit [XHost] in
theorem mem_shape (A Sl : SepProp) (B : BitVec 64) (ws hd : List (BitVec 64)) (out : List (BitVec 32))
    (o sz b j : Nat) (hfit : o + sz ≤ ws.length) (hlen : out.length = 2 * (sz - 6)) (h6 : 6 ≤ sz)
    (hhd : hd.length = 6) (hbj : b + j = out.length) :
    (Sl ∗ (B ↦₆₄* ws.take o) ∗ ((B + BitVec.ofNat 64 (8 * o)) ↦₆₄* hd) ∗
      ((B + BitVec.ofNat 64 (8 * o) + 48#64) ↦₃₂* out.take b) ∗
      ((B + BitVec.ofNat 64 (8 * o) + 48#64 + BitVec.ofNat 64 (4 * b)) ↦₃₂*
        ((out.drop b).take j ++ (halves (ws.drop (o + 6))).drop (b + j))) ∗ A) =
    (Sl ∗ (B ↦₆₄* (ws.take o ++ hd ++ join32 out ++ ws.drop (o + sz))) ∗ A) := by
  have hev : out.length % 2 = 0 := by omega
  have hrest : (out.drop b).take j = out.drop b := by
    apply List.take_of_length_le; simp only [List.length_drop]; omega
  have hfr : (halves (ws.drop (o + 6))).drop (b + j) = halves (ws.drop (o + sz)) := by
    rw [hbj, hlen, ConLecheX86.Prove.Env.Halves.halves_drop, List.drop_drop]; congr 2; omega
  have hlo : (ws.take o).length = o := by simp only [List.length_take]; omega
  have hlj : (join32 out).length = sz - 6 := by
    rw [ConLecheX86.Prove.Env.Halves.length_join32 _ hev]; omega
  have e2 : BitVec.ofNat 64 (8 * 6) = 48#64 := rfl
  have e3 : B + BitVec.ofNat 64 (8 * o) + 48#64 + BitVec.ofNat 64 (4 * b) +
      BitVec.ofNat 64 (4 * (out.drop b).length) =
      B + BitVec.ofNat 64 (8 * o) + 48#64 + BitVec.ofNat 64 (8 * (sz - 6)) := by
    rw [BitVec.add_assoc _ (BitVec.ofNat 64 (4 * b)), BitVec.ofNat_add_ofNat]
    congr 2; simp only [List.length_drop]; omega
  have hsplit : ((B + BitVec.ofNat 64 (8 * o) + 48#64) ↦₃₂* out) =
      ((B + BitVec.ofNat 64 (8 * o) + 48#64) ↦₃₂* out.take b) ∗
      ((B + BitVec.ofNat 64 (8 * o) + 48#64 + BitVec.ofNat 64 (4 * b)) ↦₃₂* out.drop b) := by
    have := WordList.words32_append (B + BitVec.ofNat 64 (8 * o) + 48#64) (out.take b) (out.drop b)
    rw [List.take_append_drop] at this
    rw [this, List.length_take, Nat.min_eq_left (by omega)]
  rw [hrest, hfr, WordList.words32_append, e3]
  simp only [List.append_assoc]
  rw [WordList.words_append, WordList.words_append, WordList.words_append, hlo, hhd, hlj, e2,
    ConLecheX86.Prove.Env.Halves.words_halves (_ + _ + 48#64), ConLecheX86.Prove.Env.Halves.halves_join _ hev,
    ConLecheX86.Prove.Env.Halves.words_halves (_ + _ + 48#64 + _), hsplit]
  simp only [sepConj_assoc]

omit [XHost] in
theorem areaM_ret (x : CmE) (ar : Bool) (g : CmG) (b j : Nat) (st : MachineData)
    (hfit : oA x ar + szA x ar g ≤ (wsA x ar).length)
    (hlen : (outA x ar g).length = 2 * (szA x ar g - 6)) (h6 : 6 ≤ szA x ar g)
    (hbj : b + j = (outA x ar g).length)
    (hrax : st.regs.rax.toBitVec = topA x ar)
    (hr9 : st.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * b)) :
    areaM x ar g (hFin x ar g) b j st =
      EnvCells x.S (aSet x.e ar (crecImg x ar g (wsA x ar) (oA x ar)) (oA x ar + szA x ar g)) ∗ x.src := by
  have hev : (outA x ar g).length % 2 = 0 := by omega
  have hlW : (crecImg x ar g (wsA x ar) (oA x ar)).length = (aWords x.e ar).length := by
    have hj := ConLecheX86.Prove.Env.Halves.length_join32 _ hev
    simp only [crecImg, List.length_append, List.length_take, List.length_drop, hdrOut, List.length_cons,
      List.length_nil, hj]
    simp only [wsA, oA, szA, outA] at hfit hlen h6 hj ⊢; omega
  have htop : topA x ar + BitVec.ofNat 64 (8 * szA x ar g) =
      aBase x.e ar + BitVec.ofNat 64 (8 * (aTop x.e ar + szA x ar g)) := by
    rw [topA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  rw [envCells_aSet _ _ _ _ _ hlW]
  unfold areaM restA
  rw [hrax, hr9, hFin_eq, htop]
  simp only [sepConj_assoc]
  exact mem_shape _ _ _ _ _ _ _ _ _ _ hfit hlen h6 rfl hbj

/-- **A return with the whole CREC written** (every `retq` of the text): the contract's outcome. -/
theorem ret_out {x : CmE} {ar : Bool} {g : CmG} {Rf : SepProp} {ra : Int64} {t st : MachineData} {b j : Nat}
    (hfx : Fx x ar g t) (hfit : oA x ar + szA x ar g ≤ (wsA x ar).length) (hbj : b + j = (outA x ar g).length)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrax : st.regs.rax.toBitVec = topA x ar) (hr9 : st.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * b))
    (hrsi : st.regs.rsi = t.regs.rsi)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (areaM x ar g (hFin x ar g) b j st ∗ Rf)) :
    Out x ar Rf ra t ⟨st, ra⟩ := by
  obtain ⟨hargs, -, hsrc, hgok⟩ := hfx
  have hD := hargs.2.2.2.1
  have hroom := hargs.2.2.2.2.1
  have hcap : (wsA x ar).length < 2 ^ 32 := by
    cases ar
    · have := hroom.2.1; simp only [wsA, aWords, cOvlRecW] at this ⊢; omega
    · exact hroom.2.1
  have hb : cntW g.lw + 1 ≤ 2 * g.lw.length ∧
      (kindB x = 4 → cntW g.aw + 1 ≤ 2 * g.aw.length ∧ cntW g.cw + 1 ≤ 2 * g.cw.length ∧
        (hasTab x ar = true → 4 + nFld g ≤ 2 * g.tw.length)) ∧
      (kindB x = 6 → (hasFire x = true → 2 + nLev g ≤ 2 * g.fw.length ∧
        (fireKind g = 1 → 2 + rnd2 (nLev g) + nPin g + 1 ≤ 2 * g.fw.length))) :=
    ⟨hsrc.2.2.2.1, fun h4 => ⟨(hsrc.2.2.2.2.1 h4).2.1, (hsrc.2.2.2.2.1 h4).2.2.2.1,
        fun ht => ((hsrc.2.2.2.2.1 h4).2.2.2.2 ht).2⟩,
      fun h6 hf => ⟨((hsrc.2.2.2.2.2 h6).2 hf).2.1, ((hsrc.2.2.2.2.2 h6).2 hf).2.2⟩⟩
  have hlen : (outA x ar g).length = 2 * (szA x ar g - 6) := tailOut_length' x ar g _ hb
  have h6 : 6 ≤ szA x ar g := by simp only [szA, szOf]; omega
  have hmade := made_of_spec_laid x ar g hD hgok (wsA x ar) (oA x ar) hfit hcap
  have heq := areaM_ret x ar g b j st hfit hlen h6 hbj hrax hr9
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hrax, hrsi⟩
  apply sysv_ret_mem (by omega)
  rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_left ?_)) hm
  rw [heq]
  exact fun h hp => SepProp.sepExists_intro _ h (SepProp.sepExists_intro _ h (SepProp.pure_intro hmade h hp))

/-- **The next list**: the list at `r9` written up to `j` cells is the cells to `b + j`, and the next list starts at
`r9 + 4 j` (`r9 = rax + 48 + 4 b`). For the cut after a list (`r9 := r9 + 4 j`). -/
theorem areaM_next (x : CmE) (ar : Bool) (g : CmG) (H : List (BitVec 64)) (b j : Nat) (s s' : MachineData)
    (hfit : oA x ar + szA x ar g ≤ (wsA x ar).length) (hbj : b + j ≤ (outA x ar g).length)
    (hax : s'.regs.rax = s.regs.rax) (hr9 : s.regs.r9.toBitVec = s.regs.rax.toBitVec + 48#64 + BitVec.ofNat 64 (4 * b))
    (hr9' : s'.regs.r9.toBitVec = s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * j)) :
    areaM x ar g H b j s = areaM x ar g H (b + j) 0 s' := by
  have hl1 : ((outA x ar g).take b).length = b := by simp only [List.length_take]; omega
  have hl2 : (((outA x ar g).drop b).take j).length = j := by
    simp only [List.length_take, List.length_drop]; omega
  have hR : restA x ar g (b + j) 0 = (frA x ar).drop (b + j) := by simp [restA]
  have hL : restA x ar g b j = ((outA x ar g).drop b).take j ++ (frA x ar).drop (b + j) := rfl
  unfold areaM
  rw [hR, hL, X86WP.Heap.WordList.words32_append, hl2, List.take_add, X86WP.Heap.WordList.words32_append, hl1,
    hax, ← hr9, hr9']
  simp only [SepProp.sepConj_assoc]

end ConLecheX86.Prove.F11.Blk.CrecAny
