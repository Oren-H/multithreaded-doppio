import ConLecheX86.F2.Prove.PinsC16.DumpLemmas
import ConLecheX86.Prove.Pins.Lit
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86Text.F2
import X86WP.Rules.Window
import Kraken.X64.Parser
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.OpSpec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.Str
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86Text.Pins1b
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.OpSpec
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Repair3
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.PinsC16.Dump

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Dump
open_if_ns ConLecheX86.Prove.PinsC16.Dump
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive DumpAcc DumpArgs DumpCells DumpCellsV DumpG DumpKeep DumpOK EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes OpArgs OpRes PinTabs PinTabsAcc ReadsOp StoreEnvOK TabDec VarArgs VarRes dumpCells_env envOK_of_dump envOf opBlock pnBlobC pnDumpC pnEntryC pnIdnameC pnOpC pnVariantC pnVariantEC pnVariantEC_meets_pnVariantC
open_if_ns ConLecheX86.F2.Prove.Pins

variable [XHost]

/-! ## The frame -/

def DMem (G : Nat) (x : DumpArgs) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64)
    (rws : List (BitVec 64)) (w : WholeImg2) (g : DumpG) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 G) G ∗
    (((x.buf ↦ᵣ Bx x) ∗ (x.rp ↦₆₄* rws) ∗
      WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∗ DumpCells t.regs.r14.toBitVec x.W g) ∗ R)

/-- The registers the function keeps after its prologue. -/
def Frm (x : DumpArgs) (t : MachineData) (r : BitVec 64) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = r ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    s.regs.rbp.toBitVec = x.buf + BitVec.ofNat 64 x.D.length ∧ s.regs.r12.toBitVec = x.rp

def FrmOK (G : Nat) (x : DumpArgs) (t : MachineData) (r : BitVec 64) : Prop :=
  t.regs.rsp.toBitVec = r + 40#64 ∧ r.toNat % 16 = 0 ∧ G + 40 < 2 ^ 64 ∧
    X86WP.RdOK (r - BitVec.ofNat 64 G) G ∧ X86WP.WrOK (r - BitVec.ofNat 64 G) G ∧
    pnDumpC.args x t.noMem ∧ pnDumpC.acc x t.noMem ∧ x.rp.toNat + 8 * 256 ≤ 2 ^ 64 ∧ StackOK (G + 40) t

/-- The store and the readers' cells between the calls. -/
def SOK (x : DumpArgs) (t : MachineData) (st : Store) (w : WholeImg2) (g : DumpG) : Prop :=
  StoreOK st w x.anonH x.lzH ∧ StoreEnvOK st w (envOf x.W g) ∧ WGrow2 x.w w ∧
    WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∧ DumpOK g ∧ DumpKeep x.g g ∧
    Store.Ext x.st st ∧ F2.Compose.Bridge.FreshFrom x.st st w.img ∧ WGeo x.w w ∧
    (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st w.img.us)

/-- A callee's give-up, at the function's entry `t`. -/
theorem giveUp_lift {x : DumpArgs} {t s s' : MachineData} {r : BitVec 64} {a : Int64}
    (hF : Frm x t r s) (h : F1.GiveUpAt (callEntry s 0).noMem a s'.noMem) : F1.GiveUpAt t.noMem a s'.noMem := by
  obtain ⟨hg, h14, h15, hdf, hk⟩ := h
  refine ⟨hg, h14.trans hF.2.1, h15.trans hF.2.2.1, hdf, ?_⟩
  exact ConLecheX86.Prove.PinsC16.Dump.kept_trans hF.2.2.2.2.1 hk

/-! ## The calls -/

set_option maxHeartbeats 4000000 in
/-- **A call of `pn_lit`** at the cursor `c` with the literal at offset `o`, `n` bytes, of `pn_dump__lits`. -/
theorem step_lit {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {G dL : Nat} {x : DumpArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {r : BitVec 64}
    {rws : List (BitVec 64)} {w : WholeImg2} {g : DumpG}
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit")) (hd : 8 + dL ≤ G)
    (hO : FrmOK G x t r) (hF : Frm x t r s)
    {c o n : Nat} (hc : c ≤ x.D.length) (hon : o + n ≤ 205)
    (hdi : s.regs.rdi.toBitVec = x.buf + BitVec.ofNat 64 c)
    (hsi : s.regs.rsi.toBitVec = x.buf + BitVec.ofNat 64 x.D.length)
    (hdx : s.regs.rdx.toBitVec = ConLecheX86.Prove.PinsC16.Dump.litsA + BitVec.ofNat 64 o)
    (hcx : s.regs.rcx.toNat = n)
    (hE : ∀ a' s', F1.GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (k : ∀ s', Frm x t r s' → s'.regs.rbx = s.regs.rbx → s'.regs.r13 = s.regs.r13 →
        (Tabs.dumpLits.drop o).take n <+: x.D.drop c →
        s'.regs.rax.toBitVec = x.buf + BitVec.ofNat 64 (c + n) →
        wpS rest Q E s' (SepProp.Satisfies (DMem G x R ra t r rws w g))) :
    wpS (⸨prog| callq pn_lit⸩ ++ rest) Q E s (SepProp.Satisfies (DMem G x R ra t r rws w g)) := by
  obtain ⟨htr, hal, hG, hrG, hwG, hargs, hacc, -⟩ := hO
  obtain ⟨hrsp, h14, h15, hdf, hkept, hbp, h12⟩ := hF
  have hlen : (Bx x).length = x.D.length + 16 := by rw [bx_length, hargs.2.2.2.2.1]
  have hwinB := pointsToBytesRO_window x.buf (Bx x) c (x.D.length - c) (by rw [hlen]; omega)
  rw [bx_window x hc] at hwinB
  have hwinT := pointsToBytesRO_window ConLecheX86.Prove.PinsC16.Dump.litsA Tabs.dumpLits o n (by rw [Tabs.dumpLits_length]; omega)
  have hn32 : n < 2 ^ 32 := by omega
  have hTn : ((Tabs.dumpLits.drop o).take n).length = n := by
    rw [List.length_take, List.length_drop, Tabs.dumpLits_length]; omega
  show wpS (_ :: rest) Q E s _
  xcallHe hlit with (⟨x.buf + BitVec.ofNat 64 c, x.D.drop c, ConLecheX86.Prove.PinsC16.Dump.litsA + BitVec.ofNat 64 o,
    (Tabs.dumpLits.drop o).take n⟩ : Lit.Args) (frame := F)
  case hd => omega
  case hmem =>
    simp only [DMem, DumpCells, PinTabs, Lit.litC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hrsp, ConLecheX86.Prove.PinsC16.Dump.room_call r hd (by omega), hwinB, hwinT]
    xent
  case hal => rw [hrsp]; exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [Lit.litC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hdi, ?_, ?_, hdx, ?_, ?_⟩
    · rw [hsi, List.length_drop, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    · rw [List.length_drop]; have := hargs.2.2.2.1; omega
    · rw [hcx, hTn]
    · rw [hTn]; exact hn32
  case hacc =>
    simp only [Lit.litC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, ?_⟩
    · rw [List.length_drop]; exact hacc.1.sub c _ (by omega)
    · rw [hTn]; exact hacc.2.2.2.2.1.sub o n (by omega)
  case hstk => simp only [Reg64s.get64]; rw [hrsp]; exact ConLecheX86.Prove.PinsC16.Dump.stack_call hd (by omega) hrG hwG
  case hend =>
    intro ra' a' s' hends hm'
    exact hE a' s' (giveUp_lift ⟨hrsp, h14, h15, hdf, hkept, hbp, h12⟩ hends) (ConLecheX86.Prove.PinsC16.Dump.any_of (by xent) hm')
  case hret =>
    intro s' hres
    obtain ⟨hpre, hrax, -⟩ := hres
    refine ConLecheX86.Prove.PinsC16.Dump.wpS_ent ?_ (k (afterCall s s') ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ rfl rfl hpre ?_)
    · simp only [DMem, DumpCells, PinTabs, Lit.litC, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [hrsp, ConLecheX86.Prove.PinsC16.Dump.room_call r hd (by omega), hwinB, hwinT]
      xent
    · simp only [afterCall]; exact hrsp
    · simp only [afterCall]; exact h14
    · simp only [afterCall]; exact h15
    · simp only [afterCall]; exact hkept
    · simp only [afterCall]; exact hbp
    · simp only [afterCall]; exact h12
    · simp only [afterCall] at hrax ⊢
      rw [hrax, hTn, BitVec.ofNat_add, BitVec.add_assoc]

/-- The string readers' facts of the reader's cells. -/
theorem str_acc {x : DumpArgs} {t : MachineData} {g : DumpG} {c : Nat} (hc : c ≤ x.D.length)
    (hacc : pnDumpC.acc x t.noMem) (hlen : (Bx x).length = x.D.length + 16)
    (hga : DumpAcc t.regs.r14.toBitVec x.W g) :
    X86WP.RdOK (x.buf + BitVec.ofNat 64 c) ((Bx x).drop c).length ∧ X86WP.RdOK F1.PsStr.clsAddr 512 ∧
      X86WP.RdOK (t.regs.r14.toBitVec + 1616#64) 8 ∧ X86WP.WrOK (t.regs.r14.toBitVec + 864#64) 16 ∧
      X86WP.WrOK g.sbase g.cap ∧ X86WP.RdOK (t.regs.r14.toBitVec + 2176#64) 8 := by
  refine ⟨?_, hga.1.2.2.2.2.2.2.1, hga.1.2.2.2.2.1, hga.1.2.2.2.1, hga.1.2.2.2.2.2.1,
    X86WP.RdOK.of_wr (hacc.2.2.1.1.1.sub 2176 8 (by omega))⟩
  rw [List.length_drop, hlen]
  exact hacc.1.sub c _ (by omega)

set_option maxHeartbeats 4000000 in
/-- **A call of `pn_str`** at the cursor `c`: the string's facts (`StrAt`), the slot holds `p + 1` and the
length. -/
theorem step_str {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {G dS : Nat} {x : DumpArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {r : BitVec 64}
    {rws : List (BitVec 64)} {w : WholeImg2} {g : DumpG}
    (hstr : ConLecheX86.Prove.PinsC16.Str.pnStrC.Meets dS (Kraken.Labels.label! "pn_str")) (hd : 8 + dS ≤ G)
    (hO : FrmOK G x t r) (hF : Frm x t r s) (hg : DumpOK g) (hga : DumpAcc t.regs.r14.toBitVec x.W g)
    {c : Nat} (hc : c ≤ x.D.length)
    (hdi : s.regs.rdi.toBitVec = x.buf + BitVec.ofNat 64 c)
    (hE : ∀ a' s', F1.GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (k : ∀ s', Frm x t r s' → s'.regs.rbx = s.regs.rbx → s'.regs.r13 = s.regs.r13 →
        ConLecheX86.Prove.PinsC16.Str.StrAt ⟨⟨x.buf + BitVec.ofNat 64 c, (Bx x).drop c, t.regs.r14.toBitVec, g.slot.getD 0 0,
          g.slot.getD 1 0, g.sbase, g.sbuf⟩, g.cap⟩ s'.regs.rax.toBitVec s'.regs.rdx.toBitVec →
        wpS rest Q E s' (SepProp.Satisfies (DMem G x R ra t r rws w
          { g with slot := [x.buf + BitVec.ofNat 64 c + 1#64, s'.regs.rax.toBitVec] }))) :
    wpS (⸨prog| callq pn_str⸩ ++ rest) Q E s (SepProp.Satisfies (DMem G x R ra t r rws w g)) := by
  obtain ⟨htr, hal, hG, hrG, hwG, hargs, hacc, -⟩ := hO
  obtain ⟨hrsp, h14, h15, hdf, hkept, hbp, h12⟩ := hF
  have hlen : (Bx x).length = x.D.length + 16 := by rw [bx_length, hargs.2.2.2.2.1]
  have hsl := ConLecheX86.Prove.PinsC16.Dump.slot_eq hg
  have hsplit := ConLecheX86.Prove.PinsC16.SArr.ro_split x.buf (Bx x) (c := c) (by rw [hlen]; omega)
  show wpS (_ :: rest) Q E s _
  xcallHe hstr with (⟨⟨x.buf + BitVec.ofNat 64 c, (Bx x).drop c, t.regs.r14.toBitVec, g.slot.getD 0 0,
    g.slot.getD 1 0, g.sbase, g.sbuf⟩, g.cap⟩ : ConLecheX86.Prove.PinsC16.Str.Args) (frame := F)
  case hd => omega
  case hmem =>
    simp only [DMem, DumpCells, ConLecheX86.Prove.PinsC16.Str.pnStrC, ConLecheX86.Prove.PinsC16.Str.cells, callEntry, Reg64s.get64, Reg64s.set64]
    rw [hrsp, ConLecheX86.Prove.PinsC16.Dump.room_call r hd (by omega), hsplit]
    rw [hsl]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    xent
  case hal => rw [hrsp]; exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.Prove.PinsC16.Str.pnStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hdi, by rw [h14], lineInv_bx x hc hargs.2.2.2.2.1 (by have := hargs.2.2.2.1; omega),
      hg.2.2.1, hg.2.2.2.2, hg.2.2.2.1⟩
  case hacc =>
    simp only [ConLecheX86.Prove.PinsC16.Str.pnStrC]
    exact str_acc hc hacc hlen hga
  case hstk => simp only [Reg64s.get64]; rw [hrsp]; exact ConLecheX86.Prove.PinsC16.Dump.stack_call hd (by omega) hrG hwG
  case hend =>
    intro ra' a' s' hends hm'
    exact hE a' s' (giveUp_lift ⟨hrsp, h14, h15, hdf, hkept, hbp, h12⟩ hends) (ConLecheX86.Prove.PinsC16.Dump.any_of (by xent) hm')
  case hret =>
    intro s' hres
    refine ConLecheX86.Prove.PinsC16.Dump.wpS_ent ?_ (k (afterCall s s') ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ rfl rfl hres)
    · simp only [DMem, DumpCells, ConLecheX86.Prove.PinsC16.Str.pnStrC, ConLecheX86.Prove.PinsC16.Str.cells, callEntry, afterCall, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [hrsp, ConLecheX86.Prove.PinsC16.Dump.room_call r hd (by omega), hsplit]
      xent
    · simp only [afterCall]; exact hrsp
    · simp only [afterCall]; exact h14
    · simp only [afterCall]; exact h15
    · simp only [afterCall]; exact hkept
    · simp only [afterCall]; exact hbp
    · simp only [afterCall]; exact h12

set_option maxHeartbeats 4000000 in
/-- **A call of `pn_sarr`** at the cursor `c`: the cursor after it inside the line; the slot's words free. -/
theorem step_sarr {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {G dA : Nat} {x : DumpArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {r : BitVec 64}
    {rws : List (BitVec 64)} {w : WholeImg2} {g : DumpG}
    (hsarr : ConLecheX86.Prove.PinsC16.SArr.pnSArrC.Meets dA (Kraken.Labels.label! "pn_sarr")) (hd : 8 + dA ≤ G)
    (hO : FrmOK G x t r) (hF : Frm x t r s) (hg : DumpOK g) (hga : DumpAcc t.regs.r14.toBitVec x.W g)
    {c : Nat} (hc : c ≤ x.D.length)
    (hdi : s.regs.rdi.toBitVec = x.buf + BitVec.ofNat 64 c)
    (hE : ∀ a' s', F1.GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (k : ∀ s' w0 w1, Frm x t r s' → s'.regs.rbx = s.regs.rbx → s'.regs.r13 = s.regs.r13 →
        (∃ n, n ≤ (F1.line ((Bx x).drop c)).length ∧ s'.regs.rax.toBitVec = x.buf + BitVec.ofNat 64 (c + n)) →
        wpS rest Q E s' (SepProp.Satisfies (DMem G x R ra t r rws w { g with slot := [w0, w1] }))) :
    wpS (⸨prog| callq pn_sarr⸩ ++ rest) Q E s (SepProp.Satisfies (DMem G x R ra t r rws w g)) := by
  obtain ⟨htr, hal, hG, hrG, hwG, hargs, hacc, -⟩ := hO
  obtain ⟨hrsp, h14, h15, hdf, hkept, hbp, h12⟩ := hF
  have hlen : (Bx x).length = x.D.length + 16 := by rw [bx_length, hargs.2.2.2.2.1]
  have hsl := ConLecheX86.Prove.PinsC16.Dump.slot_eq hg
  have hsplit := ConLecheX86.Prove.PinsC16.SArr.ro_split x.buf (Bx x) (c := c) (by rw [hlen]; omega)
  show wpS (_ :: rest) Q E s _
  xcallHe hsarr with (⟨⟨x.buf + BitVec.ofNat 64 c, (Bx x).drop c, t.regs.r14.toBitVec, g.slot.getD 0 0,
    g.slot.getD 1 0, g.sbase, g.sbuf⟩, g.cap⟩ : ConLecheX86.Prove.PinsC16.Str.Args) (frame := F)
  case hd => omega
  case hmem =>
    simp only [DMem, DumpCells, ConLecheX86.Prove.PinsC16.SArr.pnSArrC, ConLecheX86.Prove.PinsC16.Str.cells, callEntry, Reg64s.get64, Reg64s.set64]
    rw [hrsp, ConLecheX86.Prove.PinsC16.Dump.room_call r hd (by omega), hsplit]
    rw [hsl]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    xent
  case hal => rw [hrsp]; exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.Prove.PinsC16.SArr.pnSArrC, ConLecheX86.Prove.PinsC16.Str.pnStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hdi, by rw [h14], lineInv_bx x hc hargs.2.2.2.2.1 (by have := hargs.2.2.2.1; omega),
      hg.2.2.1, hg.2.2.2.2, hg.2.2.2.1⟩
  case hacc =>
    simp only [ConLecheX86.Prove.PinsC16.SArr.pnSArrC, ConLecheX86.Prove.PinsC16.Str.pnStrC]
    exact str_acc hc hacc hlen hga
  case hstk => simp only [Reg64s.get64]; rw [hrsp]; exact ConLecheX86.Prove.PinsC16.Dump.stack_call hd (by omega) hrG hwG
  case hend =>
    intro ra' a' s' hends hm'
    exact hE a' s' (giveUp_lift ⟨hrsp, h14, h15, hdf, hkept, hbp, h12⟩ hends) (ConLecheX86.Prove.PinsC16.Dump.any_of (by xent) hm')
  case hret =>
    intro s' hres
    obtain ⟨n, hn, hrax⟩ := hres
    simp only [ConLecheX86.Prove.PinsC16.SArr.pnSArrC]
    refine ConLecheX86.Prove.PinsC16.Dump.wpS_ex2 (fun w0 w1 => ?_)
    refine ConLecheX86.Prove.PinsC16.Dump.wpS_ent ?_ (k (afterCall s s') w0 w1 ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ rfl rfl ⟨n, hn, ?_⟩)
    · simp only [DMem, DumpCells, ConLecheX86.Prove.PinsC16.Str.cells, callEntry, afterCall, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [hrsp, ConLecheX86.Prove.PinsC16.Dump.room_call r hd (by omega), hsplit]
      xent
    · simp only [afterCall]; exact hrsp
    · simp only [afterCall]; exact h14
    · simp only [afterCall]; exact h15
    · simp only [afterCall]; exact hkept
    · simp only [afterCall]; exact hbp
    · simp only [afterCall]; exact h12
    · change (afterCall s s').regs.rax.toBitVec = x.buf + BitVec.ofNat 64 c + BitVec.ofNat 64 n at hrax
      simp only [afterCall] at hrax ⊢
      rw [hrax, ConLecheX86.Prove.PinsC16.Dump.off_add2]

set_option maxHeartbeats 8000000 in
/-- **The toolchain**: its bytes in the slot (`pn_str`'s), `st_intern_str`, the handle into word 0 of the
record. -/
theorem step_intern {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {G dI : Nat} {x : DumpArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {r : BitVec 64}
    {rws : List (BitVec 64)} {w : WholeImg2} {g : DumpG} {st : Store}
    (hint : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets dI (Kraken.Labels.label! "st_intern_str")) (hd : 8 + dI ≤ G)
    (hO : FrmOK G x t r) (hF : Frm x t r s) (hS : SOK x t st w g) (hrl : rws.length = 256)
    (hga : DumpAcc t.regs.r14.toBitVec x.W g) {c : Nat} {str : String} (hc : c ≤ x.D.length)
    (hslot : g.slot = [x.buf + BitVec.ofNat 64 c + 1#64, BitVec.ofNat 64 str.utf8ByteSize])
    (hby : F1.bytesU ((((Bx x).drop c).drop 1).take str.utf8ByteSize) = str.toUTF8.toList)
    (hE : ∀ a' s', F1.GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (k : ∀ s' (hT : Handle) (st' : Store) (w' : WholeImg2), Frm x t r s' → s'.regs.rbx = s.regs.rdx →
        s'.regs.r13 = s.regs.r13 → st.internSC2 str = some (hT, st') → SOK x t st' w' g →
        wpS rest Q E s' (SepProp.Satisfies (DMem G x R ra t r (rws.set 0 (BitVec.ofNat 64 hT)) w' g))) :
    wpS (⸨prog|
      movq %rdx, %rbx
      leaq 864(%r14), %rax
      movq (%rax), %rdi
      movq 8(%rax), %rsi
      callq st_intern_str
      movq %rax, 0(%r12)⸩ ++ rest) Q E s (SepProp.Satisfies (DMem G x R ra t r rws w g)) := by
  obtain ⟨htr, hal, hG, hrG, hwG, hargs, hacc, -⟩ := hO
  obtain ⟨hrsp, h14, h15, hdf, hkept, hbp, h12⟩ := hF
  have hlen : (Bx x).length = x.D.length + 16 := by rw [bx_length, hargs.2.2.2.2.1]
  have hdrop : ((Bx x).drop c).drop 1 = (Bx x).drop (c + 1) := by rw [List.drop_drop]
  rw [hdrop] at hby
  have hbl := congrArg List.length hby
  rw [F1.bytesU_length, List.length_take, List.length_drop, ConLecheX86.Prove.PinsC16.Dump.toUTF8_length] at hbl
  have hsz : c + 1 + str.utf8ByteSize ≤ (Bx x).length := by omega
  have hbs : ((Bx x).drop (c + 1)).take str.utf8ByteSize = (utf8Bytes str).map UInt8.toBitVec := by
    rw [← ConLecheX86.Prove.PinsC16.Dump.bytesU_map (((Bx x).drop (c + 1)).take str.utf8ByteSize), hby, ConLecheX86.Prove.PinsC16.Dump.utf8Bytes_eq]
  have hwin := pointsToBytesRO_window x.buf (Bx x) (c + 1) str.utf8ByteSize hsz
  have ea : x.buf + BitVec.ofNat 64 (c + 1) = x.buf + BitVec.ofNat 64 c + 1#64 := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [ea] at hwin
  refine ConLecheX86.Prove.PinsC16.Str.wpS_rdw (P := DMem G x R ra t r rws w g) (a := t.regs.r14.toBitVec + 864#64) (ws := g.slot) 0
    (addr := s.regs.r14.toBitVec + 864#64) (by simp only [DMem, DumpCells]; xent) (by rw [hslot]; simp)
    (by rw [h14]; simp) (fun r0 => ?_)
  refine ConLecheX86.Prove.PinsC16.Str.wpS_rdw (P := DMem G x R ra t r rws w g) (a := t.regs.r14.toBitVec + 864#64) (ws := g.slot) 1
    (addr := s.regs.r14.toBitVec + 864#64 + 8#64) (by simp only [DMem, DumpCells]; xent) (by rw [hslot]; simp)
    (by rw [h14]) (fun r1 => ?_)
  rw [hslot] at r0 r1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at r0 r1
  have ha0 : X86WP.RdOK (s.regs.r14.toBitVec + 864#64) 16 := by rw [h14]; exact RdOK.of_wr hga.1.2.2.2.1
  show wpS (_ :: _ :: _ :: _ :: _ :: _ :: rest) Q E s _
  xstep 2
  generalize hax : (({ toBitVec := s.regs.r14.toBitVec + 864#64 } : UInt64)) = ax
  have eax : s.regs.r14.toBitVec + 864#64 = ax.toBitVec := by rw [← hax]
  rw [eax] at r0 r1 ha0
  xstep 2
  xcallHe hint with (⟨st, w.img, w.g, str, ((Bx x).drop (c + 1)).take str.utf8ByteSize⟩ : ConLecheX86.F2.Prove.Store.InternStr.Args)
    (frame := Fint)
  case hd => omega
  case hmem =>
    simp only [DMem, DumpCells, WholeCells2, ConLecheX86.F2.Prove.Store.InternStr.internStrC, callEntry, Reg64s.get64, Reg64s.set64]
    rw [hrsp, ConLecheX86.Prove.PinsC16.Dump.room_call r hd (by omega), hwin, h14, h15]
    xent
  case hal => rw [hrsp]; exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hS.1.1.img, hS.1.1.gen, hS.1.1.pay⟩, hbs, ?_⟩
    rw [List.length_take, List.length_drop, BitVec.toNat_ofNat]
    have := hargs.2.2.2.1
    omega
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, hS.2.2.2.1.2.1, ?_⟩
    · rw [h14, h15]; exact hS.2.2.2.1.1
    · rw [List.length_take, List.length_drop, ← ea]
      exact hacc.1.sub (c + 1) _ (by omega)
  case hstk => simp only [Reg64s.get64]; rw [hrsp]; exact ConLecheX86.Prove.PinsC16.Dump.stack_call hd (by omega) hrG hwG
  case hend =>
    intro ra' a' s' hends hm'
    exact hE a' s' (giveUp_lift ⟨hrsp, h14, h15, hdf, hkept, hbp, h12⟩ hends.1) (ConLecheX86.Prove.PinsC16.Dump.any_of (by xent) hm')
  case hret =>
    intro s' hres
    simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC, GenMadePost2]
    refine ConLecheX86.Prove.PinsC16.Dump.wpS_open3b (fun st' img' g' hφ => ?_)
    obtain ⟨hi, hok', hg', hp', hgr, hb, hlg, -, hpad⟩ := hφ
    have hW := whole_of_gen (v := .s str) hS.1 hS.2.1 hS.2.2.2.1 (fun _ e => by cases e)
      (fun _ e => by cases e) hi hok' hg' hp' hgr hb hlg
    refine ConLecheX86.Prove.PinsC16.Dump.wpS_ent (P' := DMem G x R ra t r rws ⟨img', g', w.bv⟩ g) ?_ ?_
    · simp only [DMem, DumpCells, WholeCells2, callEntry, Reg64s.get64, Reg64s.set64]
      rw [hrsp, ConLecheX86.Prove.PinsC16.Dump.room_call r hd (by omega), hwin, h14, h15]
      xent
    · have hwr : X86WP.WrOK s.regs.r12.toBitVec (8 * 256) := by rw [h12]; exact hacc.2.1
      have e : BitVec.ofNat 64 s'.regs.rax.toBitVec.toNat = s'.regs.rax.toBitVec := by simp
      have hw : X86WP.MemWr (SepProp.Satisfies (DMem G x R ra t r rws ⟨img', g', w.bv⟩ g))
          s.regs.r12.toBitVec .W64 s'.regs.rax.toBitVec
          (SepProp.Satisfies (DMem G x R ra t r (rws.set 0 (BitVec.ofNat 64 s'.regs.rax.toBitVec.toNat))
            ⟨img', g', w.bv⟩ g)) := by
        refine ConLecheX86.Prove.Store.MemWr.weaken (ConLecheX86.Prove.Store.MemWr.of_words64_in (a := x.rp) (off := 0) (by simp only [DMem]; xent)
          (by rw [h12]; simp) (by decide) (by rw [hrl]; try decide)) ?_
        intro m hm
        rw [e]
        exact SepProp.Satisfies.mono (by simp only [DMem]; xent) hm
      xstep 1
      exact k _ _ st' ⟨img', g', w.bv⟩ ⟨hrsp, h14, h15, rfl, hkept, hbp, h12⟩ rfl rfl hi
        ⟨hW.1, hW.2.1, Grow2.trans hS.2.2.1 hW.2.2.1, hW.2.2.2, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
          hS.2.2.2.2.2.2.1.trans (intern_extC2 (v := .s str) hS.1.1.wf hi),
          fresh_after (v := .s str) hS.2.2.2.2.2.2.2.1 hS.1 hi hW.2.2.1
            (fun _ hk => by simp [ConLecheX86.F2.Prove.F7.cacheWords2, ConLecheX86.Prove.F7.cacheWords] at hk),
          hS.2.2.2.2.2.2.2.2.1.trans (ConLecheX86.F2.Prove.Pins.WGeo.gen hb hlg),
          fun hz => ConLecheX86.Model.Store.PadsOK2.internC2_ok hS.1.1.img (by rfl) hi hgr hpad (hS.2.2.2.2.2.2.2.2.2 hz)⟩

set_option maxHeartbeats 8000000 in
theorem step_op {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {G dO : Nat} {x : DumpArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {r : BitVec 64}
    {rws : List (BitVec 64)} {w : WholeImg2} {g : DumpG} {st : Store}
    (hop : pnOpC.Meets dO (Kraken.Labels.label! "pn_op")) (hd : 8 + dO ≤ G)
    (hO : FrmOK G x t r) (hF : Frm x t r s) (hS : SOK x t st w g) (hrl : rws.length = 256)
    {c j : Nat} (hc : c ≤ x.D.length) (hj : j < 11)
    (hdi : s.regs.rdi.toBitVec = x.buf + BitVec.ofNat 64 c)
    (hsi : s.regs.rsi.toBitVec = x.buf + BitVec.ofNat 64 x.D.length)
    (hdx : s.regs.rdx.toBitVec = x.rp) (hcx : s.regs.rcx.toBitVec.toNat = j)
    (hE : ∀ a' s', F1.GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (k : ∀ s' (st' : Store) (w' : WholeImg2) (e' : Env) (rws' : List (BitVec 64)), Frm x t r s' →
        s'.regs.rbx = s.regs.rbx → s'.regs.r13 = s.regs.r13 →
        OpRes ⟨⟨x.buf + BitVec.ofNat 64 c, (Bx x).drop c, x.D.length - c, st, w, x.anonH, x.lzH,
          envOf x.W g⟩, x.rp, rws, j⟩ st' rws' s'.regs.rax.toBitVec →
        (∃ n, n ≤ x.D.length - c ∧ s'.regs.rax.toBitVec = x.buf + BitVec.ofNat 64 c + BitVec.ofNat 64 n) →
        SOK x t st' w' (ConLecheX86.Prove.PinsC16.Dump.gOf e') →
        wpS rest Q E s' (SepProp.Satisfies (DMem G x R ra t r rws' w' (ConLecheX86.Prove.PinsC16.Dump.gOf e')))) :
    wpS (⸨prog| callq pn_op⸩ ++ rest) Q E s (SepProp.Satisfies (DMem G x R ra t r rws w g)) := by
  obtain ⟨htr, hal, hG, hrG, hwG, hargs, hacc, hrp⟩ := hO
  obtain ⟨hrsp, h14, h15, hdf, hkept, hbp, h12⟩ := hF
  have hlen : (Bx x).length = x.D.length + 16 := by rw [bx_length, hargs.2.2.2.2.1]
  have hsplit := ConLecheX86.Prove.PinsC16.SArr.ro_split x.buf (Bx x) (c := c) (by rw [hlen]; omega)
  have hga : DumpAcc t.regs.r14.toBitVec x.W g := ConLecheX86.Prove.PinsC16.Dump.dumpAcc_keep (g := x.g) hS.2.2.2.2.2.1 hacc.2.2.2
  show wpS (_ :: rest) Q E s _
  xcallHe hop with (⟨⟨x.buf + BitVec.ofNat 64 c, (Bx x).drop c, x.D.length - c, st, w, x.anonH, x.lzH,
    envOf x.W g⟩, x.rp, rws, j⟩ : OpArgs) (frame := Fop)
  case hd => omega
  case hmem =>
    simp only [DMem, DumpCells, pnOpC, EnvCells, envOf, callEntry, Reg64s.get64, Reg64s.set64]
    rw [hrsp, ConLecheX86.Prove.PinsC16.Dump.room_call r hd (by omega), hsplit, h14, h15]
    xent
  case hal => rw [hrsp]; exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [pnOpC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hdi, ?_, hdx, hcx, hj, endInv_bx x hc hargs.2.2.2.2.1 (by have := hargs.2.2.2.1; omega),
      hS.1, hS.2.1, envOK_of_dump hS.2.2.2.2.1 hargs.2.2.2.2.2.2.2.2.1, hrl, hrp.1⟩
    rw [hsi, ConLecheX86.Prove.PinsC16.Dump.off_add2, Nat.add_sub_cancel' hc]
  case hacc =>
    simp only [pnOpC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hacc.1.sub c _ (by omega), hacc.2.1, ?_, ?_, hga.2⟩
    · rw [h14, h15]; exact hS.2.2.2.1
    · rw [h14]; exact hga.1
  case hstk => simp only [Reg64s.get64]; rw [hrsp]; exact ConLecheX86.Prove.PinsC16.Dump.stack_call hd (by omega) hrG hwG
  case hend =>
    intro ra' a' s' hends hm'
    exact hE a' s' (giveUp_lift ⟨hrsp, h14, h15, hdf, hkept, hbp, h12⟩ hends) (ConLecheX86.Prove.PinsC16.Dump.any_of (by xent) hm')
  case hret =>
    intro s' hres
    simp only [pnOpC]
    refine ConLecheX86.Prove.PinsC16.Dump.wpS_open4 (fun st' w' e' rws' hφ => ?_)
    obtain ⟨hres', hok', henv', hgr', hacc', hek', hkb', hX, hfr', hgeo', hpads'⟩ := hφ
    have hW : e'.W = x.W := hkb'.1
    have hacc'' : WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' := by
      simp only [callEntry, Reg64s.get64, Reg64s.set64] at hacc'
      rw [h14, h15] at hacc'; exact hacc'
    refine ConLecheX86.Prove.PinsC16.Dump.wpS_ent ?_ (k (afterCall s s') st' w' e' rws' ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ rfl rfl hres' hres
      ⟨hok', by rw [ConLecheX86.Prove.PinsC16.Dump.envOf_gOf hW]; exact henv', Grow2.trans hS.2.2.1 hgr', hacc'',
        ⟨hek'.1, hek'.2.1, hek'.2.2.1⟩, ⟨hkb'.2.1.trans hS.2.2.2.2.2.1.1, hkb'.2.2.2.1.trans hS.2.2.2.2.2.1.2.1,
          hkb'.2.2.2.2.trans hS.2.2.2.2.2.1.2.2⟩,
        hS.2.2.2.2.2.2.1.trans hX, fresh_transW hS.2.2.2.2.2.2.2.1 hS.1 hX hgr' hfr',
        hS.2.2.2.2.2.2.2.2.1.trans hgeo', fun hz => hpads' (hS.2.2.2.2.2.2.2.2.2 hz)⟩)
    · simp only [DMem, DumpCells, EnvCells, ConLecheX86.Prove.PinsC16.Dump.gOf, callEntry, Reg64s.get64, Reg64s.set64]
      rw [hrsp, ConLecheX86.Prove.PinsC16.Dump.room_call r hd (by omega), hsplit, h14, h15, hW]
      xent
    · simp only [afterCall]; exact hrsp
    · simp only [afterCall]; exact h14
    · simp only [afterCall]; exact h15
    · simp only [afterCall]; exact hkept
    · simp only [afterCall]; exact hbp
    · simp only [afterCall]; exact h12

/-! ## The cuts -/

/-- After the prologue, at a cut: the frame (`rsp` = the entry's `rsp - 40`), the cursor `rbx = buf + c`. -/
def At (G : Nat) (x : DumpArgs) (t s : MachineData) (c : Nat) : Prop :=
  Frm x t s.regs.rsp.toBitVec s ∧ FrmOK G x t s.regs.rsp.toBitVec ∧
    s.regs.rbx.toBitVec = x.buf + BitVec.ofNat 64 c ∧ c ≤ x.D.length

def HdrOK (x : DumpArgs) (t : MachineData) (c : Nat) (hdr : Lines) (tc : String) (hT : Handle) (st : Store)
    (w : WholeImg2) (g : DumpG) (rws : List (BitVec 64)) : Prop :=
  ConLecheX86.Prove.PinsC16.Dump.LS (Bx x) c hdr ∧ hdrTc none hdr = some tc ∧ x.st.internSC2 tc = some (hT, st) ∧ rws.length = 256 ∧
    rws.getD 0 0 = BitVec.ofNat 64 hT ∧ SOK x t st w g

def OpsOK (x : DumpArgs) (t : MachineData) (c j : Nat) (hdr pre : Lines) (tc : String) (hT : Handle)
    (st1 : Store) (os : List POp) (hs : List OpH) (st : Store) (w : WholeImg2) (g : DumpG)
    (rws : List (BitVec 64)) : Prop :=
  LinesAt (Bx x) c (lit "\x7b" :: fmtL :: (hdr ++ lit "\"ops\":[" :: pre)) ∧ (∀ l ∈ hdr, ConLecheX86.Prove.PinsC16.Dump.NotOps l) ∧
    hdrTc none hdr = some tc ∧ x.st.internSC2 tc = some (hT, st1) ∧ OpsPre pre os ∧
    os.mapM (opHMkF2 x.anonH x.lzH) st1 = some (hs, st) ∧ hs.length = j ∧ j < 11 ∧
    (∀ i, i < j → (hs.getD i default).op = opNameAt.getD i "") ∧ rws.length = 256 ∧
    rws.getD 0 0 = BitVec.ofNat 64 hT ∧
    (∀ i, i < j → OpBlockOK rws (opBlock (fieldAt.getD i 0)) (hs.getD i default).pin
      (hs.getD i default).proofs (hs.getD i default).typePins) ∧ SOK x t st w g

inductive Cut
  | entry
  | res (c : Nat) (hdr : Lines) (tc : String) (hT : Handle) (st : Store) (w : WholeImg2) (g : DumpG)
      (rws : List (BitVec 64))
  | resend (c : Nat) (hdr : Lines) (tc : String) (hT : Handle) (st : Store) (w : WholeImg2) (g : DumpG)
      (rws : List (BitVec 64))
  | op (c j : Nat) (hdr pre : Lines) (tc : String) (hT : Handle) (st1 : Store) (os : List POp) (hs : List OpH)
      (st : Store) (w : WholeImg2) (g : DumpG) (rws : List (BitVec 64))

def cuts2 (G : Nat) (x : DumpArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pn_dump"
    | .res .. => "pn_dump__res"
    | .resend .. => "pn_dump__resend"
    | .op .. => "pn_dump__op"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pnDumpC.args x s ∧ pnDumpC.acc x s ∧ StackOK (G + 40) s ∧
        G + 40 < 2 ^ 64 ∧ x.rp.toNat + 8 * 256 ≤ 2 ^ 64
    | .res c hdr tc hT st w g rws => fun s => At G x t s c ∧ HdrOK x t c hdr tc hT st w g rws
    | .resend c hdr tc hT st w g rws => fun s => At G x t s c ∧ HdrOK x t c hdr tc hT st w g rws
    | .op c j hdr pre tc hT st1 os hs st w g rws => fun s => At G x t s c ∧ s.regs.r13.toBitVec.toNat = j ∧
        OpsOK x t c j hdr pre tc hT st1 os hs st w g rws
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 40)) (G + 40) ∗ (pnDumpC.pre x t.noMem ∗ R))
    | .res _ _ _ _ _ w g rws => fun s => SepProp.Satisfies (DMem G x R ra t s.regs.rsp.toBitVec rws w g)
    | .resend _ _ _ _ _ w g rws => fun s => SepProp.Satisfies (DMem G x R ra t s.regs.rsp.toBitVec rws w g)
    | .op _ _ _ _ _ _ _ _ _ _ w g rws => fun s => SepProp.Satisfies (DMem G x R ra t s.regs.rsp.toBitVec rws w g)
  meas
    | .entry => fun _ => 2 ^ 66
    | .res c .. => fun _ => 13 + x.D.length - c
    | .resend .. => fun _ => 12
    | .op _ j .. => fun _ => 11 - j

/-! ## Helpers of the regions -/

theorem end_E {G : Nat} {x : DumpArgs} {R : SepProp} {ra : Int64} {t : MachineData} {n : Nat} :
    ∀ a' s', F1.GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R →
      X86WP.Runs a' s' ((cuts2 G x R ra t).Tgt (pnDumpC.Outcome (G + 40) x R ra t) n) :=
  fun _ _ hg hm => X86WP.Runs.done (Or.inl (Or.inr ⟨hg, hm⟩))

omit [XHost] in
theorem lit_at (x : DumpArgs) {o n c : Nat} (h : (Tabs.dumpLits.drop o).take n <+: x.D.drop c)
    (hc : c ≤ x.D.length) (hn : o + n ≤ 205) :
    ((Bx x).drop c).take ((Tabs.dumpLits.drop o).take n).length = (Tabs.dumpLits.drop o).take n ∧
      c + n ≤ x.D.length := by
  have hl : ((Tabs.dumpLits.drop o).take n).length = n := by
    rw [List.length_take, List.length_drop, Tabs.dumpLits_length]; omega
  have := pre_bx x h hc
  exact ⟨this.1, hl ▸ this.2⟩

omit [XHost] in
theorem nolf_le (x : DumpArgs) {c n : Nat} (hc : c ≤ x.D.length) (h : 0x0A#8 ∉ ((Bx x).drop c).take n) :
    c + n ≤ x.D.length := by
  rcases Nat.lt_or_ge (x.D.length - c) n with hlt | hge
  · exfalso; apply h
    rw [List.mem_iff_getElem?]
    refine ⟨x.D.length - c, ?_⟩
    have e := bx_lf x
    rw [List.getElem?_take, ite_eq_left hlt, List.getElem?_drop, show c + (x.D.length - c) = x.D.length by omega]
    exact e
  · omega

omit [XHost] in
theorem sarr_le (x : DumpArgs) {c n : Nat} (hc : c ≤ x.D.length) (h : n ≤ (F1.line ((Bx x).drop c)).length) :
    0x0A#8 ∉ ((Bx x).drop c).take n ∧ c + n ≤ x.D.length := by
  refine ⟨ConLecheX86.Prove.PinsC16.SArr.nolf_of_le_line h, ?_⟩
  have := ConLecheX86.Prove.PinsC16.SArr.line_le_lf (X := (Bx x).drop c) (e := x.D.length - c) (by
    rw [List.getElem?_drop, show c + (x.D.length - c) = x.D.length by omega]; exact bx_lf x)
  omega

theorem sok_slot {x : DumpArgs} {t : MachineData} {st : Store} {w : WholeImg2} {g : DumpG} (h : SOK x t st w g)
    (ws : List (BitVec 64)) (hl : ws.length = 2) : SOK x t st w { g with slot := ws } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ⟨h.2.2.2.2.1.1, hl, h.2.2.2.2.1.2.2⟩, h.2.2.2.2.2⟩

theorem ga_of {G : Nat} {x : DumpArgs} {t : MachineData} {r : BitVec 64} {st : Store} {w : WholeImg2} {g : DumpG}
    (hO : FrmOK G x t r) (hS : SOK x t st w g) : DumpAcc t.regs.r14.toBitVec x.W g :=
  ConLecheX86.Prove.PinsC16.Dump.dumpAcc_keep (g := x.g) hS.2.2.2.2.2.1 hO.2.2.2.2.2.2.1.2.2.2

theorem at_of {G : Nat} {x : DumpArgs} {t s : MachineData} {r : BitVec 64} {c : Nat} (hF : Frm x t r s)
    (hO : FrmOK G x t r) (hb : s.regs.rbx.toBitVec = x.buf + BitVec.ofNat 64 c) (hc : c ≤ x.D.length) :
    At G x t s c := by
  have h1 := hF.1
  refine ⟨?_, ?_, hb, hc⟩
  · rw [h1]; exact hF
  · rw [h1]; exact hO

theorem hlen_bx {G : Nat} {x : DumpArgs} {t : MachineData} {r : BitVec 64} (hO : FrmOK G x t r) :
    (Bx x).length = x.D.length + 16 := by
  rw [bx_length, hO.2.2.2.2.2.1.2.2.2.2.1]

set_option maxHeartbeats 8000000 in
theorem r_res {k G dL dS dA : Nat} (hk : XInfixAt ConLecheX86.Prove.PinsC16.Dump.code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hstr : ConLecheX86.Prove.PinsC16.Str.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hsarr : ConLecheX86.Prove.PinsC16.SArr.pnSArrC.Meets dA (Kraken.Labels.label! "pn_sarr"))
    (hdL : 8 + dL ≤ G) (hdS : 8 + dS ≤ G) (hdA : 8 + dA ≤ G)
    (x : DumpArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (hdr : Lines) (tc : String)
    (hT : Handle) (st : Store) (w : WholeImg2) (g : DumpG) (rws : List (BitVec 64)) :
    (cuts2 G x R ra t).Region (pnDumpC.Outcome (G + 40) x R ra t) (.res c hdr tc hT st w g rws) := by
  xenter hk
  obtain ⟨⟨hF, hO, hbx, hc⟩, hLS, htc, hint, hrl, hr0, hS⟩ := hpre
  have hsi := hF.2.2.2.2.2.1
  have hacc1 := hO.2.2.2.2.2.2.1.1
  xrun hk
  refine step_lit hlit hdL hO hF hc (o := 165) (n := 6) (by omega) hbx hsi rfl rfl end_E
    (fun s1 hF1 _ _ hp1 hax1 => ?_)
  obtain ⟨hm1, hc1⟩ := lit_at x hp1 hc (by omega)
  have hH1 : ConLecheX86.Prove.PinsC16.Dump.HCur (Bx x) (c + 6) c hdr ((Tabs.dumpLits.drop 165).take 6) :=
    ConLecheX86.Prove.PinsC16.Dump.hcur_open hLS hm1 (by decide) (by unfold ConLecheX86.Prove.PinsC16.Dump.NQ; decide +kernel)
  xrun hk
  refine step_str hstr hdS hO hF1 hS.2.2.2.2.1 (ga_of hO hS) (c := c + 6) (by omega) hax1 end_E
    (fun s2 hF2 _ _ hsa => ?_)
  obtain ⟨n1, str1, -, hn1, hlf1, hdx1, -, -⟩ := hsa
  have hc2 := nolf_le x (by omega) hlf1
  have hH2 := ConLecheX86.Prove.PinsC16.Dump.hcur_adv hH1 hlf1 (by rw [hlen_bx hO]; omega)
  xrun hk
  refine step_lit hlit hdL hO hF2 hc2 (o := 171) (n := 12) (by omega)
    (by show s2.regs.rdx.toBitVec = _; rw [hdx1, ConLecheX86.Prove.PinsC16.Dump.off_add2]) hF2.2.2.2.2.2.1 rfl rfl end_E
    (fun s3 hF3 _ _ hp3 hax3 => ?_)
  obtain ⟨hm3, hc3⟩ := lit_at x hp3 hc2 (by omega)
  have hH3 : ConLecheX86.Prove.PinsC16.Dump.HCur (Bx x) (c + 6 + n1 + 12) c hdr ((Tabs.dumpLits.drop 165).take 6) :=
    ConLecheX86.Prove.PinsC16.Dump.hcur_lit hH2 hm3 (by decide)
  xrun hk
  refine step_sarr hsarr hdA hO hF3 (sok_slot hS _ rfl).2.2.2.2.1 (ga_of hO (sok_slot hS _ rfl))
    (c := c + 6 + n1 + 12) hc3 hax3 end_E (fun s4 w0 w1 hF4 _ _ hn => ?_)
  show wpS _ _ _ _ (SepProp.Satisfies (DMem G x R ra t _ rws w { g with slot := [w0, w1] }))
  obtain ⟨n2, hn2, hax4⟩ := hn
  obtain ⟨hlf4, hc4⟩ := sarr_le x hc3 hn2
  have hH4 := ConLecheX86.Prove.PinsC16.Dump.hcur_adv hH3 hlf4 (by rw [hlen_bx hO]; omega)
  have hrd : X86WP.RdOK (s4.regs.rax.toBitVec + 1#64) 1 := by
    rw [hax4, ConLecheX86.Prove.PinsC16.Dump.off_succ]; exact hacc1.sub _ 1 (by omega)
  refine ConLecheX86.Prove.PinsC16.SArr.wpS_rd8 (a := x.buf) (L := Bx x) (c + 6 + n1 + 12 + n2 + 1)
    (addr := s4.regs.rax.toBitVec + 1#64) (by simp only [DMem]; xent) (by rw [hlen_bx hO]; omega)
    (by rw [hax4, ConLecheX86.Prove.PinsC16.Dump.off_succ]) (fun r1 => ?_)
  xrun hk
  ·
    refine step_lit hlit hdL hO hF4 hc4 (o := 183) (n := 3) (by omega) hax4 hF4.2.2.2.2.2.1 rfl rfl end_E
      (fun s5 hF5 _ _ hp5 hax5 => ?_)
    obtain ⟨hm5, hc5⟩ := lit_at x hp5 hc4 (by omega)
    have hLS5 : ConLecheX86.Prove.PinsC16.Dump.LS (Bx x) (c + 6 + n1 + 12 + n2 + 3)
        (hdr ++ [F1.bytesU (((Bx x).drop c).take (c + 6 + n1 + 12 + n2 + 2 - c))]) :=
      ConLecheX86.Prove.PinsC16.Dump.hcur_close (P := [125#8, 44#8]) hH4 (by
        have e : (Tabs.dumpLits.drop 183).take 3 = [125#8, 44#8] ++ [0x0A#8] := rfl
        rw [← e]; exact hm5) (by decide)
    xrun hk
    xcut (.res (c + 6 + n1 + 12 + n2 + 3) (hdr ++ [F1.bytesU (((Bx x).drop c).take (c + 6 + n1 + 12 + n2 + 2 - c))])
      tc hT st w { g with slot := [w0, w1] } rws)
    · exact ⟨at_of hF5 hO hax5 hc5, hLS5, ConLecheX86.Prove.PinsC16.Dump.hdrTc_keep htc _, hint, hrl, hr0, sok_slot hS _ rfl⟩
    · rw [hF5.1]; exact hm
    · omega
  ·
    refine step_lit hlit hdL hO hF4 hc4 (o := 186) (n := 2) (by omega) hax4 hF4.2.2.2.2.2.1 rfl rfl end_E
      (fun s5 hF5 _ _ hp5 hax5 => ?_)
    obtain ⟨hm5, hc5⟩ := lit_at x hp5 hc4 (by omega)
    have hLS5 : ConLecheX86.Prove.PinsC16.Dump.LS (Bx x) (c + 6 + n1 + 12 + n2 + 2)
        (hdr ++ [F1.bytesU (((Bx x).drop c).take (c + 6 + n1 + 12 + n2 + 1 - c))]) :=
      ConLecheX86.Prove.PinsC16.Dump.hcur_close (P := [125#8]) hH4 (by
        have e : (Tabs.dumpLits.drop 186).take 2 = [125#8] ++ [0x0A#8] := rfl
        rw [← e]; exact hm5) (by decide)
    xrun hk
    xcut (.resend (c + 6 + n1 + 12 + n2 + 2)
      (hdr ++ [F1.bytesU (((Bx x).drop c).take (c + 6 + n1 + 12 + n2 + 1 - c))])
      tc hT st w { g with slot := [w0, w1] } rws)
    · exact ⟨at_of hF5 hO hax5 hc5, hLS5, ConLecheX86.Prove.PinsC16.Dump.hdrTc_keep htc _, hint, hrl, hr0, sok_slot hS _ rfl⟩
    · rw [hF5.1]; exact hm
    · omega

set_option maxHeartbeats 8000000 in
theorem r_resend {k G dL : Nat} (hk : XInfixAt ConLecheX86.Prove.PinsC16.Dump.code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit")) (hdL : 8 + dL ≤ G)
    (x : DumpArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (hdr : Lines) (tc : String)
    (hT : Handle) (st : Store) (w : WholeImg2) (g : DumpG) (rws : List (BitVec 64)) :
    (cuts2 G x R ra t).Region (pnDumpC.Outcome (G + 40) x R ra t) (.resend c hdr tc hT st w g rws) := by
  xenter hk
  obtain ⟨⟨hF, hO, hbx, hc⟩, hLS, htc, hint, hrl, hr0, hS⟩ := hpre
  xrun hk
  refine step_lit hlit hdL hO hF hc (o := 188) (n := 11) (by omega) hbx hF.2.2.2.2.2.1 rfl rfl end_E
    (fun s1 hF1 _ _ hp1 hax1 => ?_)
  obtain ⟨hm1, hc1⟩ := lit_at x hp1 hc (by omega)
  have e1 : (Tabs.dumpLits.drop 188).take 11 = ([93#8, 44#8] ++ [0x0A#8]) ++
      ((Tabs.dumpLits.drop 191).take 7 ++ [0x0A#8]) := rfl
  rw [e1] at hm1
  obtain ⟨hmA, hmB⟩ := ConLecheX86.Prove.PinsC16.Dump.take_split (m := 3) (n := 8) hm1 rfl rfl
  have hL1 := ConLecheX86.Prove.PinsC16.Dump.ls_close (P := [93#8, 44#8]) hLS.2.1 hmA (by decide)
  have hL2 := ConLecheX86.Prove.PinsC16.Dump.ls_close (P := (Tabs.dumpLits.drop 191).take 7) hL1 hmB (by decide)
  have eops : F1.bytesU ((Tabs.dumpLits.drop 191).take 7) = lit "\"ops\":[" := by decide +kernel
  have hL3 : LinesAt (Bx x) (c + 11)
      (lit "\x7b" :: fmtL :: ((hdr ++ [F1.bytesU [93#8, 44#8]]) ++ lit "\"ops\":[" :: [])) := by
    rw [← eops]
    have e : c + 11 = c + [93#8, 44#8].length + 1 + ((Tabs.dumpLits.drop 191).take 7).length + 1 := rfl
    rw [e]
    simpa using hL2
  have hno : ∀ l ∈ hdr ++ [F1.bytesU [93#8, 44#8]], ConLecheX86.Prove.PinsC16.Dump.NotOps l := by
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact hLS.2.2 l h
    · rw [List.mem_singleton] at h; subst h; unfold ConLecheX86.Prove.PinsC16.Dump.NotOps; decide +kernel
  xrun hk
  xcut (.op (c + 11) 0 (hdr ++ [F1.bytesU [93#8, 44#8]]) [] tc hT st [] [] st w g rws)
  · exact ⟨at_of hF1 hO hax1 hc1, trivial, hL3, hno, ConLecheX86.Prove.PinsC16.Dump.hdrTc_keep htc _, hint, opsPre_nil, rfl, rfl, by omega,
      fun _ h => absurd h (Nat.not_lt_zero _), hrl, hr0, fun _ h => absurd h (Nat.not_lt_zero _), hS⟩
  · rw [hF1.1]; exact hm
  all_goals omega

/-! ## The op loop's helpers -/

/-- The op object's end: inside the slice (`pnOpC.res` and `OpRes` name the same `n`). -/
theorem op_end {x : DumpArgs} {c n n' : Nat} {ls0 : Lines} {rax : BitVec 64}
    (hL0 : LinesAt ((Bx x).drop c) n ls0) (hfit : x.buf.toNat + x.D.length + 16 < 2 ^ 64)
    (hlen : (Bx x).length = x.D.length + 16)
    (hrax : rax = x.buf + BitVec.ofNat 64 c + BitVec.ofNat 64 n) (hn' : n' ≤ x.D.length - c)
    (hrax' : rax = x.buf + BitVec.ofNat 64 c + BitVec.ofNat 64 n') : n = n' := by
  have e := congrArg (fun v => v - (x.buf + BitVec.ofNat 64 c)) (hrax.symm.trans hrax')
  simp only [X86WP.bv_add_sub_cancel_left] at e
  have h1 := hL0.1
  rw [List.length_drop, hlen] at h1
  exact ConLecheX86.Prove.PinsC16.Dump.ofNat_inj e (by omega) (by omega)

theorem dump_ret {G : Nat} {x : DumpArgs} {R : SepProp} {ra : Int64} {t sf : MachineData} {r : BitVec 64}
    {st' : Store} {w' : WholeImg2} {rws' : List (BitVec 64)} {g' : DumpG}
    (htr : t.regs.rsp.toBitVec = r + 40#64) (hG : G + 40 < 2 ^ 64)
    (hrsp : sf.regs.rsp.toBitVec = r + 48#64) (hdf : sf.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t sf) (hkept : Kept t sf)
    (hpost : (∃ d q, scanDumpL (F1.bytesU x.D) = some d ∧ setHMkF2 x.anonH x.lzH d x.st = some (q, st') ∧
      RecOK rws' 0 q) ∧ rws'.length = 256)
    (hS : SOK x t st' w' g') (hm : sf.dmem ⊨ DMem G x R ra t r rws' w' g') :
    pnDumpC.Outcome (G + 40) x R ra t ⟨sf, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨?_, hdf, hsaved, ?_⟩, hkept, trivial⟩
  · rw [hrsp, htr, BitVec.add_assoc]; rfl
  · apply sysv_ret_mem (by omega)
    rw [htr, ConLecheX86.Prove.PinsC16.Dump.frame_regions r hG]
    have hp : ((x.buf ↦ᵣ Bx x) ∗ (x.rp ↦₆₄* rws') ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
        DumpCells t.regs.r14.toBitVec x.W g') ⊢ pnDumpC.post x t.noMem sf.noMem :=
      Entails.sepExists_right st' (Entails.sepExists_right w' (Entails.sepExists_right rws'
        (Entails.sepExists_right g' (SepProp.pure_intro ⟨hpost.1, hpost.2, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1,
          hS.2.2.2.2.1, hS.2.2.2.2.2⟩))))
    simp only [DMem] at hm
    have h1 : sf.dmem ⊨ memRegion (r + 40#64) 8 ∗ (memRegion (r - BitVec.ofNat 64 G) G ∗ memRegion r 8 ∗
        memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8) ∗
        (((x.buf ↦ᵣ Bx x) ∗ (x.rp ↦₆₄* rws') ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
          DumpCells t.regs.r14.toBitVec x.W g') ∗ R) := by
      xsep hm
    exact Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hp))) h1

set_option maxHeartbeats 8000000 in
theorem r_op {k G dL dO : Nat} (hk : XInfixAt ConLecheX86.Prove.PinsC16.Dump.code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hop : pnOpC.Meets dO (Kraken.Labels.label! "pn_op")) (hdL : 8 + dL ≤ G) (hdO : 8 + dO ≤ G)
    (x : DumpArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c j : Nat) (hdr pre : Lines) (tc : String)
    (hT : Handle) (st1 : Store) (os : List POp) (hs : List OpH) (st : Store) (w : WholeImg2) (g : DumpG)
    (rws : List (BitVec 64)) :
    (cuts2 G x R ra t).Region (pnDumpC.Outcome (G + 40) x R ra t)
      (.op c j hdr pre tc hT st1 os hs st w g rws) := by
  xenter hk
  obtain ⟨⟨hF, hO, hbx, hc⟩, hr13, hL, hno, htc, hint, hpre, hmap, hhl, hj, hnames, hrl, hr0, hblk, hS⟩ := hpre
  have hfitD := hO.2.2.2.2.2.1.2.2.2.1
  xrun hk
  refine step_op hop hdO hO hF hS hrl hc hj hbx hF.2.2.2.2.2.1 hF.2.2.2.2.2.2 hr13 end_E
    (fun s1 st' w' e' rws' hF1 _ h131 hres hfit hS' => ?_)
  obtain ⟨n, ls0, o, oh, hL0, hR0, hon, hoh, hblk', hl', hother, hrax⟩ := hres
  change s1.regs.rax.toBitVec = x.buf + BitVec.ofNat 64 c + BitVec.ofNat 64 n at hrax
  obtain ⟨n', hn', hrax'⟩ := hfit
  have hnn := op_end hL0 hfitD (hlen_bx hO) hrax hn' hrax'
  subst hnn
  have hcn : c + n ≤ x.D.length := by omega
  have hax1 : s1.regs.rax.toBitVec = x.buf + BitVec.ofNat 64 (c + n) := by rw [hrax, ConLecheX86.Prove.PinsC16.Dump.off_add2]
  have hLn := linesAt_append hL hL0
  have hmap' := ConLecheX86.Prove.PinsC16.Dump.mapM_snoc hmap hoh
  have hoh' := opH_op hoh
  have h13 : s1.regs.r13.toBitVec.toNat = j := by rw [h131]; exact hr13
  xrun hk
  ·
    rename_i hne8
    have hj1 := ConLecheX86.Prove.PinsC16.Dump.r13_lt hne8 h13 hj
    refine step_lit hlit hdL hO hF1 hcn (o := 183) (n := 3) (by omega) hax1 hF1.2.2.2.2.2.1 rfl rfl end_E
      (fun s2 hF2 _ h132 hp2 hax2 => ?_)
    obtain ⟨hm2, hc2⟩ := lit_at x hp2 hcn (by omega)
    have hL2 := ConLecheX86.Prove.PinsC16.Dump.ls_close (P := [125#8, 44#8]) hLn (by
        have e : (Tabs.dumpLits.drop 183).take 3 = [125#8, 44#8] ++ [0x0A#8] := rfl
        rw [← e]; exact hm2) (by decide)
    have e2 : F1.bytesU [125#8, 44#8] = lit "}," := by decide +kernel
    have hL3 : LinesAt (Bx x) (c + n + 3)
        (lit "\x7b" :: fmtL :: (hdr ++ lit "\"ops\":[" :: (pre ++ ls0 ++ [lit "\x7d,"]))) := by
      rw [← e2]
      have e : c + n + 3 = c + n + [125#8, 44#8].length + 1 := rfl
      rw [e]
      simpa using hL2
    xrun hk
    xcut (.op (c + n + 3) (j + 1) hdr (pre ++ ls0 ++ [lit "},"]) tc hT st1 (os ++ [o]) (hs ++ [oh]) st' w'
      (ConLecheX86.Prove.PinsC16.Dump.gOf e') rws')
    · refine ⟨at_of hF2 hO hax2 hc2, by rw [h132]; exact ConLecheX86.Prove.PinsC16.Dump.r13_succ h13 hj1, hL3, hno, htc, hint,
        opsPre_snoc hR0 hpre, hmap', by rw [List.length_append, hhl]; rfl, by omega,
        ConLecheX86.Prove.PinsC16.Dump.names_snoc hhl hnames hoh' hon, hl', ?_, ConLecheX86.Prove.PinsC16.Dump.blocks_snoc hj hhl hblk hblk' hother, hS'⟩
      rw [hother 0 (Or.inl (by unfold opBlock; omega)), hr0]
    · rw [hF2.1]; exact hm
    all_goals omega
  ·
    rename_i heq8
    have hj1 := ConLecheX86.Prove.PinsC16.Dump.r13_eq heq8 h13 hj
    refine step_lit hlit hdL hO hF1 hcn (o := 199) (n := 6) (by omega) hax1 hF1.2.2.2.2.2.1 rfl rfl end_E
      (fun s2 hF2 _ _ hp2 hax2 => ?_)
    obtain ⟨hm2, hc2⟩ := lit_at x hp2 hcn (by omega)
    have e6 : (Tabs.dumpLits.drop 199).take 6 =
        ([125#8] ++ [0x0A#8]) ++ (([93#8] ++ [0x0A#8]) ++ ([125#8] ++ [0x0A#8])) := rfl
    rw [e6] at hm2
    obtain ⟨hmA, hmBC⟩ := ConLecheX86.Prove.PinsC16.Dump.take_split (m := 2) (n := 4) hm2 rfl rfl
    obtain ⟨hmB, hmC⟩ := ConLecheX86.Prove.PinsC16.Dump.take_split (m := 2) (n := 2) hmBC rfl rfl
    have hLa := ConLecheX86.Prove.PinsC16.Dump.ls_close (P := [125#8]) hLn hmA (by decide)
    have hLb := ConLecheX86.Prove.PinsC16.Dump.ls_close (P := [93#8]) hLa hmB (by decide)
    have hLc := ConLecheX86.Prove.PinsC16.Dump.ls_close (P := [125#8]) hLb hmC (by decide)
    have hst := hO.2.2.2.2.2.2.2.2
    have hfr : X86WP.RdOK s2.regs.rsp.toBitVec 48 := by
      have h := hst.1
      rw [hO.1] at h
      rw [hF2.1]
      refine h.within ?_
      have e : s.regs.rsp.toBitVec - (s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 (G + 40)) =
          BitVec.ofNat 64 G := by
        have := hO.2.2.1
        bv_omega
      rw [e, BitVec.toNat_ofNat]
      have := hO.2.2.1
      omega
    have hbp2 := hF2.2.2.2.2.2.1
    simp only [DMem]
    rw [← hF2.1]
    xrun hk
    ·
      xend
      exact Or.inr ⟨⟨Or.inr (Or.inr rfl), hF2.2.1, hF2.2.2.1, hF2.2.2.2.1, hF2.2.2.2.2.1⟩, ConLecheX86.Prove.PinsC16.Dump.any_of (by xent) hm⟩
    ·
      rename_i hend
      have hcD : c + n + 6 = x.D.length := by
        rw [hax2, hbp2] at hend
        have e := congrArg (fun v => v - x.buf) hend
        simp only [X86WP.bv_add_sub_cancel_left] at e
        exact ConLecheX86.Prove.PinsC16.Dump.ofNat_inj e (by omega) (by omega)
      have hLfin : LinesAt (x.D ++ 0x0A#8 :: x.pad) x.D.length
          (lit "\x7b" :: lit "\"format\":\"con-leche-natop-pins/4\"," ::
            (hdr ++ lit "\"ops\":[" :: (pre ++ ls0 ++ [lit "}", lit "]", lit "}"]))) := by
        have e1 : F1.bytesU [125#8] = lit "}" := by decide +kernel
        have e2 : F1.bytesU [93#8] = lit "]" := by decide +kernel
        rw [← e1, ← e2, ← hcD]
        have e : c + n + 6 = c + n + [125#8].length + 1 + [93#8].length + 1 + [125#8].length + 1 := rfl
        rw [e]
        simpa using hLc
      have hscan := scanDumpL_reads hLfin hno htc (ops_reads hR0 hpre)
      have hl8 : (hs ++ [oh]).length = 11 := by rw [List.length_append, hhl]; exact hj1
      have hnm := ConLecheX86.Prove.PinsC16.Dump.names_snoc hhl hnames hoh' hon
      rw [hj1] at hnm
      have hbk := ConLecheX86.Prove.PinsC16.Dump.blocks_snoc hj hhl hblk hblk' hother
      rw [hj1] at hbk
      have hset := setH_eq hint hmap' hl8 hnm
      have hrec := ConLecheX86.Prove.PinsC16.Dump.recOK_of hl8 (by rw [hother 0 (Or.inl (by unfold opBlock; omega)), hr0]) hbk
      xend
      exact dump_ret (r := s2.regs.rsp.toBitVec) (by rw [hO.1, hF2.1]) hO.2.2.1 rfl hF2.2.2.2.1
        ⟨rfl, rfl, rfl, rfl, hF2.2.1, hF2.2.2.1⟩ hF2.2.2.2.2.1 ⟨⟨_, _, hscan, hset, hrec⟩, hl'⟩ hS' hm

end ConLecheX86.F2.Prove.PinsC16.Dump
