import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.Prove.F9.PinLinkOk
import ConLecheX86.Prove.F9.BlkMember
import ConLecheX86.Prove.F9.LpsNodup
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.Prove.F9.PinRec
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinListOk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Model.Parse ConLecheX86.Link
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 HotCells HotCellsApp2 ArenaOK2 StoreCells2 HotCellsLam2 HotCellsPi2)
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl
open_if_ns ConLecheX86.F2.Prove.F9.PinsB
open ConLecheX86.Prove.F9.PinLinkOk (LAt HAt DispForm)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Exh (exh)

namespace ConLecheX86.F2.Prove.F9.PinList
open_if_ns ConLecheX86.Prove.F9.PinList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinList

/-! ## Loads inside BLOCK and H at a register (side goals of `xstep`) -/

/-! ## Names of the values the code reads -/

/-- Pin record `i`'s first slot. -/
def pb (x : LArgs) (i : Nat) : Nat := recBase (x.r0 + i)
/-- Member `i`'s rule count (the high half of its word 2). -/
def nRm (x : LArgs) (i : Nat) : Nat := hi32 x.d.bw (memb x i + 2)

/-! ## The cells -/

/-- The store's cells but the arena. -/
def SRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

/-- The cells the code and its callees read, at `S` (`r14`) and `B` (`r15`), and the rest. -/
def Main (x : LArgs) (S B : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 B x.img.us ∗ ((S + 1112#64) ↦₆₄ x.d.bb) ∗ (x.d.bb ↦₆₄* x.d.bw) ∗ ((S + 56#64) ↦₆₄ x.lim) ∗
    X86WP.Heap.pointsToWords32 (S + 8192#64) x.hs ∗ (SRest S x.img ∗ ConLecheX86.Prove.F9.PinList.DRest S x.d)

theorem lcells_main (x : LArgs) (r : BitVec 64) :
    LCells x r = Main x x.S x.B ∗ memRegion x.lo (r.toNat - x.lo.toNat) := by
  rw [lcells_def]
  simp only [Main, SRest, ConLecheX86.Prove.F9.PinList.DRest, StoreCells2, DeclCells, LimitCell, HCells]
  ac_rfl

/-- The frame of PASS 1 at `rsp`: the map part `A` (bytes 0..23), the five fixed values, the scratch part `J`
(bytes 64..87) and the four pushed registers. -/
def FrameB (x : LArgs) (rsp : BitVec 64) (t : MachineData) (A J : SepProp) : SepProp :=
  A ∗ ((rsp + 24#64) ↦₆₄ Hb x) ∗ ((rsp + 32#64) ↦₆₄ Pb x) ∗
    ((rsp + 40#64) ↦₆₄ BitVec.ofNat 64 x.n) ∗ ((rsp + 48#64) ↦₆₄ BitVec.ofNat 64 (nTv x)) ∗
    ((rsp + 56#64) ↦₆₄ BitVec.ofNat 64 (ntcv x)) ∗ J ∗ ((rsp + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((rsp + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((rsp + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((rsp + 112#64) ↦₆₄ t.regs.rbx.toBitVec)

/-- The memory at a cut of PASS 1. -/
def MB (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (rsp : BitVec 64) (A J : SepProp) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ FrameB x rsp t A J ∗ (LCells x rsp ∗ R)

/-- Member `i`'s level-parameter count, the pin's handles of the map and the member's. -/
def cvF2 (x : LArgs) (i : Nat) : Nat := u32At x.d.bw (Lv x i) 0
def lpH (x : LArgs) (i : Nat) : List Nat := (List.range (cvF2 x i)).map fun k => sl x.hs (pb x i + 4 + k)
def lrH (x : LArgs) (i : Nat) : List Nat := lpsL x.d.bw (Lv x i)

/-- The map block for member `i` (`k`, `LP`, `LR`). -/
def MapC (x : LArgs) (q : BitVec 64) (i : Nat) : SepProp :=
  (q ↦₆₄ BitVec.ofNat 64 (cvF2 x i)) ∗ ((q + 8#64) ↦₆₄ (x.S + 8192#64 + BitVec.ofNat 64 (4 * (pb x i + 4)))) ∗
    ((q + 16#64) ↦₆₄ (x.d.bb + BitVec.ofNat 64 (8 * Lv x i + 4)))

/-- The memory of a loop head is the memory PASS 2 starts from. -/
theorem mb_m2 {x : LArgs} {R : SepProp} {ra : Int64} {t : MachineData} {q : BitVec 64} {m : DataMem}
    (h : m ⊨ MB x R ra t q (memRegion q 24) (ConLecheX86.Prove.F9.PinList.J0 q)) :
    m ⊨ ∃∗ j : BitVec 64, ∃∗ lp0 : BitVec 64, ∃∗ tt : BitVec 64, M2 x R ra t q j lp0 tt := by
  simp only [MB, FrameB, ConLecheX86.Prove.F9.PinList.J0, memRegion_eight, sepExists_sepConj, sepConj_sepExists] at h
  obtain ⟨hh, ⟨v1, v2, v3, hp⟩, hk⟩ := h
  have h' : m ⊨ _ := ⟨hh, hp, hk⟩
  dsimp only at h'
  refine ConLecheX86.Prove.F9.PinList.sat_ex3 v3 v2 v1 ?_
  simp only [M2, Frame]
  xsep h'

/-! ## The cut table -/

variable [XHost]

/-- What every loop head keeps of the entry. -/
def Com (x : LArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ ntcv x + cntR (hw x) = x.n

/-- The registers of PASS 1 at member `i`. -/
def At (x : LArgs) (s : MachineData) (i : Nat) : Prop :=
  LAt s.regs.rbx.toBitVec x.d.bb (memb x i) ∧ HAt s.regs.r12.toBitVec (s.regs.r14.toBitVec + 8192#64) (pb x i) ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 i ∧ i ≤ x.n

/-- Members before `i` agree with their pins. -/
def Done1 (x : LArgs) (i : Nat) : Prop :=
  ∀ e, e < i → memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) e) (memb x e) (pb x e) = true

/-- The checks of member `i` before its kind's fields: class, name, count, `lps_nodup`, the type. -/
def headM (x : LArgs) (i : Nat) : Bool :=
  clsOf (nTv x) (ntcv x) i == sl x.hs (pb x i) && lo32 x.d.bw (memb x i + 1) == sl x.hs (pb x i + 1) &&
    cvF2 x i == sl x.hs (pb x i + 3) && nodupH (lrH x i) &&
    pinEqeM x.st (lo32 x.d.bw (memb x i + 2)) (sl x.hs (pb x i + 2)) (lpH x i) (lrH x i)

/-- A REC member's fields before its rules. -/
def recHd (x : LArgs) (i : Nat) : Bool :=
  lo32 x.d.bw (memb x i + 3) == sl x.hs (pb x i + 6) && hi32 x.d.bw (memb x i + 3) == sl x.hs (pb x i + 7) &&
    isKM x.d.bw (memb x i) == sl x.hs (pb x i + 8) && hi32 x.d.bw (memb x i + 2) == sl x.hs (pb x i + 9)

def cuts (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.F9.PinList.Cut where
  lab
    | .entry => "pin_list_ok" | .m _ => "pin_list_ok__m" | .cls _ => "pin_list_ok__cls"
    | .rl _ _ => "pin_list_ok__rl" | .links => "pin_list_ok__links" | .out => "pin_list_ok__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        pinListC.args x s ∧ pinListC.acc x s
    | .m i => fun s => Com x t s ∧ At x s i ∧ Done1 x i
    | .cls i => fun s => Com x t s ∧ At x s i ∧ Done1 x i ∧ i < x.n ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (clsOf (nTv x) (ntcv x) i)
    | .rl i j => fun s => Com x t s ∧ At x s i ∧ Done1 x i ∧ i < x.n ∧ headM x i = true ∧
        sl x.hs (pb x i) = 3 ∧ recHd x i = true ∧ j ≤ nRm x i ∧
        ∀ q, q < j → ruleOkM x.st x.d.bw x.hs (memb x i) (pb x i) (lpH x i) (lrH x i) q = true
    | .links => fun s => Pre2 x t s
    | .out => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120#64 ∧ s.regs.r14 = t.regs.r14 ∧
        s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
        s.regs.rax.toBitVec = if pinListM x.st x.d.bw x.o x.hs x.r0 x.n then 1#64 else 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pinListC.pre x t.noMem ∗ R))
    | .m _ | .cls _ | .out => fun s => SepProp.Satisfies (MB x R ra t s.regs.rsp.toBitVec
        (memRegion s.regs.rsp.toBitVec 24) (ConLecheX86.Prove.F9.PinList.J0 s.regs.rsp.toBitVec))
    | .rl i j => fun s => SepProp.Satisfies (MB x R ra t s.regs.rsp.toBitVec
        (MapC x s.regs.rsp.toBitVec i) (ConLecheX86.Prove.F9.PinList.Jj s.regs.rsp.toBitVec j))
    | .links => fun s => Mem2 x R ra t s
  meas
    | .entry => fun _ => 2 ^ 122
    | .m i => fun _ => 2 ^ 120 + (x.n - i) * 2 ^ 40 + 2 ^ 39 + 2
    | .cls i => fun _ => 2 ^ 120 + (x.n - i) * 2 ^ 40 + 2 ^ 39 + 1
    | .rl i j => fun _ => 2 ^ 120 + (x.n - i) * 2 ^ 40 + (nRm x i - j) + 1
    | .links => fun _ => 1
    | .out => fun _ => 0

omit [XHost] in
/-- The header's fields as the entry computes them. -/
theorem hdr_vals (x : LArgs) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.d.bw.getD x.o 0#64))) =
        BitVec.ofNat 64 (nTv x) ∧
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.d.bw.getD x.o 0#64))) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.d.bw.getD x.o 0#64 >>> 16))) =
        BitVec.ofNat 64 (ntcv x) ∧
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.d.bw.getD x.o 0#64))) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.d.bw.getD x.o 0#64 >>> 16))) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.d.bw.getD x.o 0#64 >>> 32))) =
        BitVec.ofNat 64 (ntcv x + cntR (hw x)) := by
  refine ⟨by rw [ConLecheX86.Prove.F9.PinList.zx16]; rfl, by rw [ConLecheX86.Prove.F9.PinList.zx16, ConLecheX86.Prove.F9.PinList.zx16_sh, BitVec.ofNat_add_ofNat]; rfl,
    by rw [ConLecheX86.Prove.F9.PinList.zx16, ConLecheX86.Prove.F9.PinList.zx16_sh, ConLecheX86.Prove.F9.PinList.zx16_sh, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]; rfl⟩

omit [XHost] in
theorem ntc_lt (x : LArgs) : ntcv x + cntR (hw x) < 2 ^ 18 := by
  simp only [ntcv, cntT, cntC, cntR]; lia

omit [XHost] in
theorem nT_le (x : LArgs) : nTv x ≤ ntcv x := by simp only [nTv, ntcv]; lia

/-- The count compare failed: `pinListM` is false. -/
theorem pinListM_cnt_ne (x : LArgs) (h : ntcv x + cntR (hw x) ≠ x.n) :
    pinListM x.st x.d.bw x.o x.hs x.r0 x.n = false := by
  have e : pinListM x.st x.d.bw x.o x.hs x.r0 x.n = ((ntcv x + cntR (hw x) == x.n &&
      (List.range x.n).all fun i => memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) i) (memb x i) (pb x i)) &&
      pass2M x.st x.d.bw x.o x.hs x.r0 x.n) := rfl
  rw [e]; simp [h]

theorem eqx_pre (g : ConLecheX86.F2.Prove.F9.PinEq.PArgs Expr) (t : MachineData) :
    (exh ConLecheX86.F2.Prove.F9.PinEq.eqeC).pre g t = ConLecheX86.F2.Prove.F9.PinEq.PCells g t.regs.rsp.toBitVec := rfl
theorem eqx_post (g : ConLecheX86.F2.Prove.F9.PinEq.PArgs Expr) (t s : MachineData) :
    (exh ConLecheX86.F2.Prove.F9.PinEq.eqeC).post g t s = ConLecheX86.F2.Prove.F9.PinEq.PCells g t.regs.rsp.toBitVec := rfl

/-- What the code needs of member `i` and its pin record. -/
structure MemF (x : LArgs) (i : Nat) : Prop where
  top : x.d.top ≤ x.d.bw.length
  wl : memb x i + 4 ≤ x.d.top
  lps : LpsAt x.d.bw x.d.top (Lv x i) (lrH x i)
  hsl : x.hs.length = 4096
  slots : pb x i + 32 ≤ 4096
  er : ∃ e, x.st.decodeE (lo32 x.d.bw (memb x i + 2)) = some e
  nr : ∃ nr, x.st.decNs (lrH x i) = some nr
  ep : ∃ e, x.st.decodeE (sl x.hs (pb x i + 2)) = some e
  np : ∃ np, x.st.decNs (pinLps x.hs (pb x i)) = some np
  pcnt : sl x.hs (pb x i + 3) ≤ 2
  recw : clsOf (nTv x) (ntcv x) i = 3 → memb x i + 4 + 2 * nRm x i ≤ x.d.top
  prec : sl x.hs (pb x i) = 3 → sl x.hs (pb x i + 9) ≤ 2

theorem memF {x : LArgs} {t : MachineData} (hA : pinListC.args x t) (hcnt : ntcv x + cntR (hw x) = x.n)
    {i : Nat} (hi : i < x.n) : MemF x i := by
  obtain ⟨-, -, -, -, -, himg, hpins, hB, hD, hR, htop, h58, hn16, -, -⟩ := hA
  obtain ⟨nT, nC, nR, h1, h2, h3, hlen, hw', hk, htopB, hms⟩ := hB
  have eR : cntR (hw x) = nR := by simp only [cntR, hw, hdrW]; rw [hw']; lia
  have eT : nTv x = nT := by simp only [nTv, cntT, hw, hdrW]; rw [hw']; lia
  have eTC : ntcv x = nT + nC := by simp only [ntcv, cntT, cntC, hw, hdrW]; rw [hw']; lia
  have hli : i < x.block.length := by lia
  have hmw := memW_eq (by lia) hms hk i (by lia)
  have hmb : memb x i = x.o + 1 + membersWords (x.block.take i) := by simp only [memb]; rw [eTC]; exact hmw
  have hmA := MembersAt.get hms i hli
  rw [← hmb] at hmA
  have hsucc := membersWords_take_succ hli
  have hle := ConLecheX86.Prove.F9.PinList.membersWords_take_le x.block (i + 1)
  have hcw : memb x i + ciWords x.block[i] ≤ x.d.top := by lia
  have hc4 : 4 ≤ ciWords x.block[i] := by
    generalize x.block[i] = c
    cases c <;> simp [ciWords]
  have hkind : ciKind x.block[i] = clsOf (nTv x) (ntcv x) i := by
    rw [hk i hli, eT, eTC]; rfl
  obtain ⟨hbi, hdc⟩ := mapM_get hD hli
  have hcv := decCI_cv hdc
  obtain ⟨hdn, hdl, hdt⟩ := decCV_iff.mp hcv
  obtain ⟨hname, hlps, htype⟩ := memberCV hmA (decodeE_lt himg.wf hdt)
  have hlr : lrH x i = x.block[i].cv.lps := lpsL_of hlps
  have hpl := recsG_length hR
  have hpi : i < x.pins.length := by lia
  have hP := pinAt_get hpins hR i hpi
  have hrg := recsG_get hR (List.getElem?_eq_getElem hpi)
  obtain ⟨nm, lps, ty, p, hnm, hty, hp, hp2, hlps', -⟩ := recG_some hrg
  have hb1 := ConLecheX86.Prove.F9.PinList.gN_lt' hnm
  have eB : cBIH = 4096 := rfl
  have eb : recBase (x.r0 + i) = 128 + 32 * (x.r0 + i) := rfl
  refine ⟨htop, by lia, by rw [hlr]; exact hlps, by rw [hpins.1]; rfl, by simp only [pb]; lia,
    ⟨_, by rw [htype]; exact hdt⟩, ⟨_, by rw [hlr]; exact hdl⟩, ⟨_, hP.type⟩, ⟨_, hP.lps⟩,
    by have e : sl x.hs (pb x i + 3) = p := hpins.raw hp
       lia, ?_, fun h => ConLecheX86.Prove.F9.PinList.pin_nr_le hpins hrg h⟩
  intro h3
  have hk3 : ciKind x.block[i] = 3 := by rw [hkind, h3]
  have key : ∀ c : CInfoH, MemberAt x.d.bw x.d.top (memb x i) c → ciKind c = 3 →
      ciWords c = 4 + 2 * nRm x i := by
    intro c hm hk
    cases c with
    | recInfo cvF2 major pre isK rulesF2 =>
      obtain ⟨-, -, h2', -⟩ := hm
      have : nRm x i = rulesF2.length := by simp only [nRm]; rw [hi32_eq]; exact h2'
      simp only [ciWords]; lia
    | _ => simp [ciKind] at hk
  have := key _ hmA hk3
  lia

/-- Member `i`'s check, split at its kind's fields. -/
theorem memberOkM_eq' (x : LArgs) (i : Nat) :
    memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) i) (memb x i) (pb x i) =
      (headM x i && fieldsOkM x.st x.d.bw x.hs (sl x.hs (pb x i)) (memb x i) (pb x i) (lpH x i) (lrH x i)) := rfl

/-- A member that fails: `pinListM` is false. -/
theorem no_of {x : LArgs} {i : Nat} (hi : i < x.n)
    (h : memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) i) (memb x i) (pb x i) = false) :
    pinListM x.st x.d.bw x.o x.hs x.r0 x.n = false := by
  have e : pinListM x.st x.d.bw x.o x.hs x.r0 x.n = ((ntcv x + cntR (hw x) == x.n &&
      (List.range x.n).all fun i => memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) i) (memb x i) (pb x i)) &&
      pass2M x.st x.d.bw x.o x.hs x.r0 x.n) := rfl
  have ha : ((List.range x.n).all fun i =>
      memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) i) (memb x i) (pb x i)) = false := by
    rw [Bool.eq_false_iff]; intro hall; rw [all_range_iff] at hall; rw [hall i hi] at h; cases h
  rw [e, ha]; simp

theorem head_false {x : LArgs} {i : Nat} (h : headM x i = false) :
    memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) i) (memb x i) (pb x i) = false := by
  rw [memberOkM_eq', h]; rfl

/-- The memory of a loop head, opened for stepping (`q` its `rsp`, the call's return cell split off). -/
theorem mb_open (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q : BitVec 64) (A J : SepProp)
    (h : x.lo.toNat + 8 ≤ q.toNat) :
    MB x R ra t q A J = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ FrameB x q t A J ∗
      ((Main x x.S x.B ∗ (memRegion x.lo ((q - BitVec.ofNat 64 8).toNat - x.lo.toNat) ∗
        memRegion (q - BitVec.ofNat 64 8) 8)) ∗ R) := by
  rw [MB, lcells_main, stack_split x.lo q 8 h]

/-- The facts PASS 2 starts from. -/
theorem facts2_of {x : LArgs} {t s : MachineData} (hA : pinListC.args x t) (hC : pinListC.acc x t)
    (hal : Kraken.X64.Stack.EntryAligned t) (hc : Com x t s) (hd : Done1 x x.n) : Facts2 x t s := by
  obtain ⟨h14, h15, -, -, -, himg, hpins, hB, hD, hR, htop, h58, hn16, hneed, hslack⟩ := hA
  obtain ⟨haB, ha1112, haBB, haH, haL, hsa⟩ := hC
  obtain ⟨hsp, hr14, hr15, hdf, hkept, hcnt⟩ := hc
  refine ⟨hsp, by rw [hr14]; exact h14, by rw [hr15]; exact h15, hdf, hkept, hcnt, ?_, hB, hD, hR, himg.wf,
    hpins, htop, h58, hn16, hneed, hslack, hsa, hal, h14, h15, haB, ha1112, haBB, haH, haL⟩
  show (ntcv x + cntR (hw x) == x.n &&
    (List.range x.n).all fun i => memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) i) (memb x i) (pb x i)) = true
  rw [Bool.and_eq_true, beq_iff_eq, all_range_iff]
  exact ⟨hcnt, hd⟩

omit [XHost] in
/-- `movl c(%b)` with `b` at word `o` of a word list: the u32 at index `c / 4` of the list there. -/
theorem rd_lat {P F : SepProp} {a b : BitVec 64} {ws : List (BitVec 64)} {o : Nat} (c : Nat)
    (hb : LAt b a o) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hc : c % 4 = 0) (hj : o + c / 4 / 2 < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) (b + BitVec.ofNat 64 c) .W32 (BitVec.ofNat 32 (u32At ws o (c / 4))) :=
  ConLecheX86.Prove.F9.PinList.MemRd.of_lat_disp rfl rfl hb h hc hj

omit [XHost] in
/-- `movl c(%b)` with `b` at slot `o` of a u32 list: slot `o + c / 4`. -/
theorem rd_hat {P F : SepProp} {a b : BitVec 64} {vs : List (BitVec 32)} {o : Nat} (c : Nat)
    (hb : HAt b a o) (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hc : c % 4 = 0) (hj : o + c / 4 < vs.length) :
    X86WP.MemRd (SepProp.Satisfies P) (b + BitVec.ofNat 64 c) .W32 (vs.getD (o + c / 4) 0#32) :=
  ConLecheX86.Prove.F9.PinLinkOk.MemRd.of_hat_disp rfl rfl hb h hc rfl hj

/-- The block `pin_list_ok__ctor` in the code. -/
theorem code_ctor {k : Nat} (hk : XInfixAt code k) : XInfixAt b3 (k + b0.length + b1.length + b2.length) := by
  unfold code at hk
  iterate 15 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

/-- The block `pin_list_ok__rec` in the code. -/
theorem code_rec {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b4 (k + b0.length + b1.length + b2.length + b3.length) := by
  unfold code at hk
  iterate 14 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

/-- The block `pin_list_ok__rlend` in the code. -/
theorem code_rlend {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b6 (k + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length) := by
  unfold code at hk
  iterate 12 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pinListX.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨h14, h15, hdi, hsi, hdx, himg, hpins, hB, hD, hR, htop, h58, hn16, hneed,
    hslack⟩, ⟨haB, ha1112, haBB, haH, haL, hsa⟩⟩ := hpre
  rw [pinListC_pre, lcells_main, ← hsp]
  rw [stack_split x.lo s.regs.rsp.toBitVec 128 (by lia), ConLecheX86.Prove.F9.PinList.frame16r]
  have hst : StackAt 128 s.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨-, hwr⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw96 : WrOK (s.regs.rsp.toBitVec - 96#64) 8 := hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw88 : WrOK (s.regs.rsp.toBitVec - 88#64) 8 := hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw80 : WrOK (s.regs.rsp.toBitVec - 80#64) 8 := hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw72 : WrOK (s.regs.rsp.toBitVec - 72#64) 8 := hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw64 : WrOK (s.regs.rsp.toBitVec - 64#64) 8 := hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hbo : x.o < x.d.bw.length := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hle, _⟩ := hB; lia
  have hlat : LAt s.regs.rdi.toBitVec x.d.bb x.o := ⟨hdi⟩
  have hrdi : RdOK s.regs.rdi.toBitVec 8 := by rw [hdi]; exact haBB.sub _ _ (by lia)
  rw [← h14, ← h15]
  simp only [Main]
  obtain ⟨hv1, hv2, hv3⟩ := hdr_vals x
  have hcl := ntc_lt x
  have hq8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 120#64).toNat := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  xstep 9
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (ConLecheX86.Prove.F9.PinList.MemRd.of_lat_w64 (BitVec.add_zero _) hlat (by xent) hbo)
    (hrdi.sub 0 8 (by decide)))) WrM.reg64 ?_
  xrun hk
  ·
    rename_i heq _
    rw [hv3, hdx] at heq
    have hcnt : ntcv x + cntR (hw x) = x.n := by
      have := congrArg BitVec.toNat heq
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)] at this
    xcut (.m 0)
    · refine ⟨⟨?_, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hcnt⟩, ⟨⟨?_⟩, ⟨?_⟩, rfl, Nat.zero_le _⟩,
        fun e he => absurd he (Nat.not_lt_zero _)⟩
      · rw [hsp]
      · show s.regs.rdi.toBitVec + 8#64 = x.d.bb + BitVec.ofNat 64 (8 * memW x.d.bw x.o (ntcv x) 0)
        rw [hdi]; simp only [memW]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · show s.regs.rsi.toBitVec = s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * recBase (x.r0 + 0))
        rw [hsi, h14, Nat.add_zero, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    · rw [mb_open _ _ _ _ _ _ _ hq8, ConLecheX86.Prove.F9.PinList.q_ret]
      simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, ConLecheX86.Prove.F9.PinList.region24, Main, Hb, Pb]
      rw [← h14, ← h15, ← hsp]
      simp only [ConLecheX86.Prove.F9.PinList.q_add _ 8 112 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 16 104 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 24 96 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 32 88 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 40 80 rfl,
        ConLecheX86.Prove.F9.PinList.q_add _ 48 72 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 56 64 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 64 56 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 72 48 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 80 40 rfl,
        ConLecheX86.Prove.F9.PinList.q_add _ 88 32 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 96 24 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 104 16 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 112 8 rfl]
      rw [hv2, hv1, hdi, hdx, hsi, ← h14, hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1] at hm
      xsep hm
    · show 2 ^ 120 + (x.n - 0) * 2 ^ 40 + 2 ^ 39 + 2 < 2 ^ 122; lia
  ·
    rename_i hne _
    rw [hv3, hdx] at hne
    have hne' : ntcv x + cntR (hw x) ≠ x.n := by
      intro he; rw [he] at hne; simp at hne
    xcut .out
    · refine ⟨?_, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, ?_⟩
      · rw [hsp]
      · show (0#64 : BitVec 64) = _
        rw [pinListM_cnt_ne x hne']; rfl
    · rw [mb_open _ _ _ _ _ _ _ hq8, ConLecheX86.Prove.F9.PinList.q_ret]
      simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, ConLecheX86.Prove.F9.PinList.region24, Main, Hb, Pb]
      rw [← h14, ← h15, ← hsp]
      simp only [ConLecheX86.Prove.F9.PinList.q_add _ 8 112 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 16 104 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 24 96 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 32 88 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 40 80 rfl,
        ConLecheX86.Prove.F9.PinList.q_add _ 48 72 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 56 64 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 64 56 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 72 48 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 80 40 rfl,
        ConLecheX86.Prove.F9.PinList.q_add _ 88 32 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 96 24 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 104 16 rfl, ConLecheX86.Prove.F9.PinList.q_add _ 112 8 rfl]
      rw [hv2, hv1, hdi, hdx, hsi, ← h14, hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1] at hm
      xsep hm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem r_m {k : Nat} (hk : XInfixAt code k) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hA : pinListC.args x t) (hC : pinListC.acc x t) (hal : Kraken.X64.Stack.EntryAligned t) (i : Nat) :
    (cuts x R ra t).Region (pinListX.Outcome 0 x R ra t) (.m i) := by
  xenter hk
  obtain ⟨⟨hsp, hr14, hr15, hdf, hkept, hcnt⟩, ⟨hbx, h12, hbp, hin⟩, hdone⟩ := hpre
  have hA' := hA
  obtain ⟨h14, h15, -, -, -, himg, hpins, hB, hD, hR, htop, h58, hn16, hneed, hslack⟩ := hA'
  have hsa : StackArea x.lo t.regs.rsp.toBitVec := hC.2.2.2.2.2
  have hst : StackAt 128 t.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd, -⟩ := hst
  have hqn := ConLecheX86.Prove.F9.PinList.rsp_q hsp (by lia)
  have hq8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hr40 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := by rw [hsp]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hr48 : RdOK (s.regs.rsp.toBitVec + 48#64) 8 := by rw [hsp]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hr56 : RdOK (s.regs.rsp.toBitVec + 56#64) 8 := by rw [hsp]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  rw [mb_open _ _ _ _ _ _ _ hq8]
  simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, Main]
  have hT := nT_le x
  have hcl := ntc_lt x
  xrun hk
  ·
    rename_i heq
    rw [hbp] at heq
    have hi : i = x.n := by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; lia
    xcut .links
    · exact facts2_of hA hC hal ⟨hsp, hr14, hr15, hdf, hkept, hcnt⟩ (hi ▸ hdone)
    · refine mb_m2 ?_
      rw [mb_open _ _ _ _ _ _ _ hq8]; simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, Main]
      xsep hm
    all_goals (try simp only [cuts]); all_goals lia
  ·
    rename_i hne hlt
    rw [hbp, ConLecheX86.Prove.F9.PinList.beq_ofNat (by lia) (by lia)] at hne
    rw [hbp, ConLecheX86.Prove.F9.PinList.ult_ofNat (by lia) (by lia)] at hlt
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hne hlt
    xcut (.cls i)
    · refine ⟨⟨hsp, hr14, hr15, hdf, hkept, hcnt⟩, ⟨hbx, h12, hbp, hin⟩, hdone, by lia, ?_⟩
      show (1#64 : BitVec 64) = BitVec.ofNat 64 (clsOf (nTv x) (ntcv x) i)
      simp only [clsOf, hlt, ↓reduceIte]
    · rw [mb_open _ _ _ _ _ _ _ hq8]; simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, Main]
      xsep hm
    all_goals (try simp only [cuts]); all_goals lia
  ·
    rename_i hne hlt1 hlt
    rw [hbp, ConLecheX86.Prove.F9.PinList.beq_ofNat (by lia) (by lia)] at hne
    rw [hbp, ConLecheX86.Prove.F9.PinList.ult_ofNat (by lia) (by lia)] at hlt1 hlt
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hne hlt1 hlt
    xcut (.cls i)
    · refine ⟨⟨hsp, hr14, hr15, hdf, hkept, hcnt⟩, ⟨hbx, h12, hbp, hin⟩, hdone, by lia, ?_⟩
      show (2#64 : BitVec 64) = BitVec.ofNat 64 (clsOf (nTv x) (ntcv x) i)
      simp only [clsOf, hlt1, hlt, ↓reduceIte]
    · rw [mb_open _ _ _ _ _ _ _ hq8]; simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, Main]
      xsep hm
    all_goals (try simp only [cuts]); all_goals lia
  ·
    rename_i hne hlt1 hlt
    rw [hbp, ConLecheX86.Prove.F9.PinList.beq_ofNat (by lia) (by lia)] at hne
    rw [hbp, ConLecheX86.Prove.F9.PinList.ult_ofNat (by lia) (by lia)] at hlt1 hlt
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hne hlt1 hlt
    xcut (.cls i)
    · refine ⟨⟨hsp, hr14, hr15, hdf, hkept, hcnt⟩, ⟨hbx, h12, hbp, hin⟩, hdone, by lia, ?_⟩
      show (3#64 : BitVec 64) = BitVec.ofNat 64 (clsOf (nTv x) (ntcv x) i)
      simp only [clsOf, hlt1, hlt, ↓reduceIte]
    · rw [mb_open _ _ _ _ _ _ _ hq8]; simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, Main]
      xsep hm
    all_goals (try simp only [cuts]); all_goals lia

theorem facts2_dmem {x : LArgs} {t s : MachineData} (h : Facts2 x t s) (m : DataMem) :
    Facts2 x t { s with dmem := m } :=
  ⟨h.rsp, h.r14, h.r15, h.df, h.kept, h.cnt, h.pass1, h.blockAt, h.dec, h.recs, h.wf, h.pins, h.tle, h.blen,
    h.n16, h.stk, h.slack, h.area, h.al, h.t14, h.t15, h.accB, h.accBB, h.accBlk, h.accH, h.accLim⟩

theorem r_links1 (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (h2 : Pass2Runs x R ra t) :
    (cuts x R ra t).Region (pinListX.Outcome 0 x R ra t) .links := by
  intro s hp m hm
  exact (h2 { s with dmem := m } (facts2_dmem hp m) hm).mono fun _ h => Or.inl h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem r_cls {k : Nat} (hk : XInfixAt code k) (hE : (exh ConLecheX86.F2.Prove.F9.PinEq.eqeC).Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (hN : LpsNodup.lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hA : pinListC.args x t) (hC : pinListC.acc x t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (i : Nat) :
    (cuts x R ra t).Region (pinListX.Outcome 0 x R ra t) (.cls i) := by
  xenter hk
  obtain ⟨⟨hsp, hr14, hr15, hdf, hkept, hcnt⟩, ⟨hbx, h12, hbp, hin⟩, hdone, hin2, hax⟩ := hpre
  have hF := memF hA hcnt hin2
  obtain ⟨er, her⟩ := hF.er
  obtain ⟨ep, hep⟩ := hF.ep
  obtain ⟨np, hnp⟩ := hF.np
  obtain ⟨nr, hnr⟩ := hF.nr
  have hA' := hA
  obtain ⟨h14, h15, -, -, -, himg, hpins, hB, hD, hR, htop, h58, hn16, hneed, hslack⟩ := hA'
  obtain ⟨haB, ha1112, haBB, haH, haL, hsa⟩ := hC
  have hst : StackAt 128 t.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd, hwr⟩ := hst
  have hqn := ConLecheX86.Prove.F9.PinList.rsp_q hsp (by lia)
  have hq8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsaq : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have e : t.regs.rsp.toBitVec - 120#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 128 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [hsp, e]; exact hsa.below (by lia)
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hr14]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hr15]; exact h15
  have hwq : WrOK s.regs.rsp.toBitVec 120 := by rw [hsp]; exact hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hrq : RdOK s.regs.rsp.toBitVec 120 := by rw [hsp]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hsp]; exact hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hHr : RdOK s.regs.r12.toBitVec 128 := by
    rw [h12.eq, h14s]; exact haH.sub _ _ (by rw [hF.hsl]; have := hF.slots; simp only [pb] at this ⊢; lia)
  have hBr : RdOK s.regs.rbx.toBitVec 32 := by
    rw [hbx.eq]; exact haBB.sub _ _ (by have := hF.wl; have := hF.top; lia)
  have hhs : x.hs.length = 4096 := hF.hsl
  have hsl32 := hF.slots
  have hwl := hF.wl
  have htp := hF.top
  have h1112 : RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by rw [h14s]; exact ha1112
  have hLlt : Lv x i < 2 ^ 32 := hi32_lt _ _
  have hLw : Lv x i + 1 ≤ x.d.bw.length := by
    have := hF.lps.1; simp only [lpsWords] at this; lia
  have hl13 : LAt (x.d.bb + BitVec.setWidth 64 (BitVec.ofNat 32 (u32At x.d.bw (memb x i) 3)) * 8#64) x.d.bb
      (Lv x i) := ⟨ConLecheX86.Prove.F9.PinList.lat_idx _ _ hLlt⟩
  have hr13 : RdOK (x.d.bb + BitVec.setWidth 64 (BitVec.ofNat 32 (u32At x.d.bw (memb x i) 3)) * 8#64) 8 := by
    rw [hl13.eq]; exact haBB.sub _ _ (by lia)
  have hu3 : u32At x.d.bw (memb x i) 3 < 2 ^ 32 := u32At_lt _ _ _
  have hcvl : cvF2 x i < 2 ^ 32 := u32At_lt _ _ _
  have hcvl' : u32At x.d.bw (Lv x i) 0 < 2 ^ 32 := hcvl
  have hlrl : (lrH x i).length = cvF2 x i := by simp [lrH, lpsL, cvF2]
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp]; exact ⟨hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  have hclt : clsOf (nTv x) (ntcv x) i < 2 ^ 32 := by simp only [clsOf]; split <;> (try split) <;> lia
  rw [mb_open _ _ _ _ _ _ _ hq8, ConLecheX86.Prove.F9.PinList.region24]
  simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, Main]
  rw [← h14s, ← h15s]
  have hsk : ∀ c, c ≤ 31 → pb x i + c < x.hs.length := by
    have hs : pb x i + 31 < x.hs.length := by lia
    intro c hc; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hc _) hs
  have hw0 : memb x i < x.d.bw.length := by lia
  have hw1 : memb x i + 1 < x.d.bw.length := by lia
  have hw2 : memb x i + 2 < x.d.bw.length := by lia
  have hw3 : memb x i + 3 < x.d.bw.length := by lia
  xstep 1
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_hat 0 h12 (by xent) rfl (hsk 0 (by decide)))
    (hHr.sub 0 4 (by decide)))) ?_
  xstep 1
  ·
    rename_i hne
    xrun hk
    rw [hax, ConLecheX86.Prove.F9.PinList.sw32_ofNat, ConLecheX86.Prove.F9.PinList.beq32 hclt, show (x.hs.getD (pb x i) 0#32).toNat = sl x.hs (pb x i) from rfl] at hne
    pl_no (head_false (by simp only [headM]; rw [hne]; rfl))
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 8 hbx (by xent) rfl hw1)
    (hBr.sub 8 4 (by decide)))) WrM.reg32 ?_
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_hat 4 h12 (by xent) rfl (hsk 1 (by decide)))
    (hHr.sub 4 4 (by decide)))) ?_
  xstep 1
  ·
    rename_i hne
    xrun hk
    rw [ConLecheX86.Prove.F9.PinList.beq32 (u32At_lt _ _ _), show (x.hs.getD (pb x i + 1) 0#32).toNat = sl x.hs (pb x i + 1) from rfl] at hne
    pl_no (head_false (by simp only [headM]; rw [show lo32 x.d.bw (memb x i + 1) = u32At x.d.bw (memb x i) 2 from rfl, hne]; simp))
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 12 hbx (by xent) rfl hw1)
    (hBr.sub 12 4 (by decide)))) WrM.reg32 ?_
  xstep 2
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 0 hl13 (by xent) rfl hLw)
    (hr13.sub 0 4 (by decide)))) WrM.reg32 ?_
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_hat 12 h12 (by xent) rfl (hsk 3 (by decide)))
    (hHr.sub 12 4 (by decide)))) ?_
  xstep 1
  ·
    rename_i hne
    xrun hk
    rw [ConLecheX86.Prove.F9.PinList.beq32 hcvl', show (x.hs.getD (pb x i + 3) 0#32).toNat = sl x.hs (pb x i + 3) from rfl] at hne
    pl_no (head_false (by simp only [headM]; rw [show cvF2 x i = u32At x.d.bw (Lv x i) 0 from rfl, hne]; simp))
  xstep 2
  · rename_i hc1 hc2 hc3
    rw [hax, ConLecheX86.Prove.F9.PinList.sw32_ofNat] at hc1
    have hc1' := ConLecheX86.Prove.F9.PinList.eq32 hclt hc1
    have hc2' := ConLecheX86.Prove.F9.PinList.eq32 (u32At_lt _ _ _) hc2
    have hc3' := ConLecheX86.Prove.F9.PinList.eq32 hcvl hc3
    have hc3n : cvF2 x i = sl x.hs (pb x i + 3) := hc3'
    have hlpl : (lpH x i).length = cvF2 x i := by simp [lpH]
    have hlp : lpH x i = pinLps x.hs (pb x i) := by simp only [lpH, pinLps]; rw [hc3n]
    have hnp' : x.st.decNs (lpH x i) = some np := by rw [hlp]; exact hnp
    have hpe : pinEqeM x.st (lo32 x.d.bw (memb x i + 2)) (sl x.hs (pb x i + 2)) (lpH x i) (lrH x i) =
        x.st.pinEqE (lo32 x.d.bw (memb x i + 2)) (ConLecheX86.F2.Prove.F9.PinEq.subE np nr ep) := by
      simp only [pinEqeM, hep, hnp', hnr]
    have e1 : BitVec.setWidth 64 (BitVec.ofNat 32 (u32At x.d.bw (Lv x i) 0)) =
        BitVec.ofNat 64 (lpH x i).length := by
      rw [PinLinkOk.setWidth_ofNat32 hcvl', hlpl]; rfl
    have e2 : s.regs.r12.toBitVec + 16#64 =
        s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * (pb x i + 4)) := by
      rw [h12.eq, show 4 * (pb x i + 4) = 4 * pb x i + 16 by lia, ← ConLecheX86.Prove.F9.PinList.ofNat_add3]
    have e3 : x.d.bb + BitVec.setWidth 64 (BitVec.ofNat 32 (u32At x.d.bw (memb x i) 3)) * 8#64 + 4#64 =
        x.d.bb + BitVec.ofNat 64 (8 * Lv x i + 4) := by
      rw [ConLecheX86.Prove.F9.PinList.lat_idx _ _ hu3, ConLecheX86.Prove.F9.PinList.ofNat_add3]; rfl
    xcallHe hN with (⟨x.d.bb, x.d.bw, Lv x i, lrH x i⟩ : LpsNodup.Args) (frame := F1)
    case hd => lia
    case hmem =>
      simp only [LpsNodup.lpsNodupC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs =>
      refine ⟨?_, ?_, fun j hj => by simp [lrH, lpsL], ?_, h58⟩
      · show x.d.bb + BitVec.setWidth 64 (BitVec.ofNat 32 (u32At x.d.bw (memb x i) 3)) * 8#64 + 4#64 =
          x.d.bb + BitVec.ofNat 64 (8 * Lv x i) + 4#64
        rw [ConLecheX86.Prove.F9.PinList.lat_idx _ _ hu3]; rfl
      · show BitVec.setWidth 64 (BitVec.ofNat 32 (u32At x.d.bw (Lv x i) 0)) = BitVec.ofNat 64 (lrH x i).length
        rw [PinLinkOk.setWidth_ofNat32 hcvl', hlrl]; rfl
      · show Lv x i + lpsWords (lrH x i).length ≤ x.d.bw.length
        have := hF.lps.1; lia
    case hacc => exact haBB
    case hstk => exact hstk0
    case hend => intro _ _ _ h _; exact h.elim
    case hret =>
      intro s1 hres1
      have hr1 : s1.regs.rax.toBitVec = if nodupH (lrH x i) then 1#64 else 0#64 := hres1.1
      simp only [LpsNodup.lpsNodupC]
      xstep 2
      ·
        rename_i hz
        xrun hk
        have hc4 : nodupH (lrH x i) = false := by
          cases hn : nodupH (lrH x i)
          · rfl
          · rw [hr1, hn] at hz; simp at hz
        pl_no (head_false (by simp only [headM]; rw [hc4]; simp))
      · rename_i hnz
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 0 hl13 (by xent) rfl hLw)
          (hr13.sub 0 4 (by decide)))) WrM.reg32 ?_
        xstep 5
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 16 hbx (by xent) rfl hw2)
          (hBr.sub 16 4 (by decide)))) WrM.reg32 ?_
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_hat 8 h12 (by xent) rfl (hsk 2 (by decide)))
          (hHr.sub 8 4 (by decide)))) WrM.reg32 ?_
        xstep 1
        have hc4 : nodupH (lrH x i) = true := by
          cases hn : nodupH (lrH x i)
          · rw [hr1, hn] at hnz; simp at hnz
          · rfl
        xcallHe hE with ({ S := s.regs.r14.toBitVec, B := s.regs.r15.toBitVec, st := x.st, us := x.img.us,
                           hs := x.hs, lb := x.d.bb, lw := x.d.bw, M := s.regs.rsp.toBitVec, aP := pb x i + 4,
                           oR := Lv x i, lp := lpH x i, lr := lrH x i, np := np, nr := nr, lo := x.lo,
                           lim := x.lim, r := lo32 x.d.bw (memb x i + 2), p := sl x.hs (pb x i + 2),
                           er := er, ep := ep } : ConLecheX86.F2.Prove.F9.PinEq.PArgs Expr) (frame := F2)
        case hd => lia
        case hmem =>
          rw [eqx_pre, ConLecheX86.F2.Prove.F9.PinEq.pcells_def]
          simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [e1, e2, e3]
          xnormt
          xent
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => first | exact hdf | rfl
        case hargs =>
          refine ⟨rfl, rfl, rfl, ?_, ?_, himg.wf2, himg.arena,
            ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnr⟩, her, hep, hslack⟩
          · show (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At x.d.bw (memb x i) 4))).toNat =
              lo32 x.d.bw (memb x i + 2)
            exact ConLecheX86.Prove.F9.PinList.sw_ofNat32_toNat (u32At_lt _ _ _)
          · show (BitVec.setWidth 64 (x.hs.getD (pb x i + 2) 0#32)).toNat = sl x.hs (pb x i + 2)
            exact ConLecheX86.Prove.F9.PinList.sw_toNat32 _
          · intro j hj; simp [lpH, sl]
          · show pb x i + 4 + (lpH x i).length ≤ x.hs.length
            have := hF.pcnt; rw [hlpl, hhs]; lia
          · rw [hhs]; lia
          · rw [hlrl, hlpl]
          · intro j hj; simp [lrH, lpsL]
          · show 2 * Lv x i + (lrH x i).length + 1 ≤ 2 * x.d.bw.length
            have := hF.lps.1; simp only [lpsWords] at this; lia
          · show x.d.bw.length < 2 ^ 60
            lia
          · exact hnp'
        case hacc =>
          refine ⟨by rw [h15s]; exact haB, by rw [h14s]; exact haH, haBB, by rw [h14s]; exact haL,
            hrq.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia), ?_⟩
          exact hsaq
        case hstk => exact hstk0
        case hend =>
          intro ra' a' s'' hend hm'
          exact X86WP.Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend.1 hr14 hr15 hkept,
            hend.2⟩, by xdrop hm'⟩))
        case hret =>
          intro s2 hres2
          have hr2 : s2.regs.rax.toBitVec = if x.st.pinEqE (lo32 x.d.bw (memb x i + 2)) (ConLecheX86.F2.Prove.F9.PinEq.subE np nr ep)
              then 1#64 else 0#64 := hres2.1
          have hr2' : s2.regs.rax.toBitVec = if pinEqeM x.st (lo32 x.d.bw (memb x i + 2)) (sl x.hs (pb x i + 2))
              (lpH x i) (lrH x i) then 1#64 else 0#64 := by rw [hpe]; exact hr2
          have hhd : pinEqeM x.st (lo32 x.d.bw (memb x i + 2)) (sl x.hs (pb x i + 2)) (lpH x i) (lrH x i) = true →
              headM x i = true := by
            intro hq; simp only [headM, Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨⟨⟨hc1', hc2'⟩, hc3'⟩, hc4⟩, hq⟩
          have hq_of : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false →
              pinEqeM x.st (lo32 x.d.bw (memb x i + 2)) (sl x.hs (pb x i + 2)) (lpH x i) (lrH x i) = true := by
            intro hnz
            cases hq : pinEqeM x.st (lo32 x.d.bw (memb x i + 2)) (sl x.hs (pb x i + 2)) (lpH x i) (lrH x i)
            · rw [hr2', hq] at hnz; simp at hnz
            · rfl
          have hcls : clsOf (nTv x) (ntcv x) i = sl x.hs (pb x i) := hc1'
          have hntT := nT_le x
          have hnr32 : nRm x i < 2 ^ 32 := hi32_lt _ _
          have hkm := ConLecheX86.Prove.F9.PinList.isKM_u32 x.d.bw (memb x i)
          have hpb1 : pb x (i + 1) = pb x i + 32 := by
            show recBase (x.r0 + (i + 1)) = recBase (x.r0 + i) + 32
            simp only [recBase]; lia
          have hmb1 : i < ntcv x → memb x (i + 1) = memb x i + 4 := by
            intro h; show memW x.d.bw x.o (ntcv x) (i + 1) = memW x.d.bw x.o (ntcv x) i + 4
            simp only [memW, if_pos h, Nat.add_zero]
          have hbx1 : i < ntcv x → LAt (s.regs.rbx.toBitVec + 32#64) x.d.bb (memb x (i + 1)) := by
            intro h; constructor
            rw [hbx.eq, hmb1 h, show 8 * (memb x i + 4) = 8 * memb x i + 32 by lia, ← ConLecheX86.Prove.F9.PinList.ofNat_add3]
          have h121 : HAt (s.regs.r12.toBitVec + 128#64) (s.regs.r14.toBitVec + 8192#64) (pb x (i + 1)) := by
            constructor
            rw [h12.eq, hpb1, show 4 * (pb x i + 32) = 4 * pb x i + 128 by lia, ← ConLecheX86.Prove.F9.PinList.ofNat_add3]
          have hbp1 : s.regs.rbp.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [hbp, ConLecheX86.Prove.F9.PinList.ofNat_succ64]
          rw [eqx_post, ConLecheX86.F2.Prove.F9.PinEq.pcells_def]
          xstep 2
          ·
            xrun hk
            have hz : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
            have hq : pinEqeM x.st (lo32 x.d.bw (memb x i + 2)) (sl x.hs (pb x i + 2)) (lpH x i) (lrH x i) =
                false := by
              cases hq : pinEqeM x.st (lo32 x.d.bw (memb x i + 2)) (sl x.hs (pb x i + 2)) (lpH x i) (lrH x i)
              · rfl
              · rw [hr2', hq] at hz; simp at hz
            pl_no (head_false (by simp only [headM]; rw [hq]; simp))
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_hat 0 h12 (by xent) rfl (hsk 0 (by decide)))
            (hHr.sub 0 4 (by decide)))) WrM.reg32 ?_
          xstep 2
          ·
            have hb := code_ctor hk
            refine X86WP.Loop.exit_goto_at hb (X86WP.Loop.label_head hb rfl) rfl ?_
            xstep 1
            refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 24 hbx (by xent) rfl hw3)
              (hBr.sub 24 4 (by decide)))) WrM.reg32 ?_
            refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_hat 24 h12 (by xent) rfl (hsk 6 (by decide)))
              (hHr.sub 24 4 (by decide)))) ?_
            xstep 1
            · xrun hk
              have hk : x.hs.getD (pb x i) 0#32 = 2#32 := by assumption
              have hk' : sl x.hs (pb x i) = 2 := ConLecheX86.Prove.F9.PinList.eqc32 (by decide) hk
              have hne : (BitVec.ofNat 32 (u32At x.d.bw (memb x i) 6) == x.hs.getD (pb x i + 6) 0#32) = false := by
                assumption
              rw [ConLecheX86.Prove.F9.PinList.beq32 (u32At_lt _ _ _)] at hne
              have hne' : (lo32 x.d.bw (memb x i + 3) == sl x.hs (pb x i + 6)) = false := hne
              pl_no (by rw [memberOkM_eq', hk']; simp only [fieldsOkM, show (2 : Nat) = 2 from rfl, ↓reduceIte]
                        rw [hne']; simp)
            refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 28 hbx (by xent) rfl hw3)
              (hBr.sub 28 4 (by decide)))) WrM.reg32 ?_
            refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_hat 28 h12 (by xent) rfl (hsk 7 (by decide)))
              (hHr.sub 28 4 (by decide)))) ?_
            xstep 1
            · xrun hk
              have hk : x.hs.getD (pb x i) 0#32 = 2#32 := by assumption
              have hk' : sl x.hs (pb x i) = 2 := ConLecheX86.Prove.F9.PinList.eqc32 (by decide) hk
              have hne : (BitVec.ofNat 32 (u32At x.d.bw (memb x i) 7) == x.hs.getD (pb x i + 7) 0#32) = false := by
                assumption
              rw [ConLecheX86.Prove.F9.PinList.beq32 (u32At_lt _ _ _)] at hne
              have hne' : (hi32 x.d.bw (memb x i + 3) == sl x.hs (pb x i + 7)) = false := hne
              pl_no (by rw [memberOkM_eq', hk']; simp only [fieldsOkM, show (2 : Nat) = 2 from rfl, ↓reduceIte]
                        rw [hne']; simp)
            refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 20 hbx (by xent) rfl hw2)
              (hBr.sub 20 4 (by decide)))) WrM.reg32 ?_
            refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_hat 32 h12 (by xent) rfl (hsk 8 (by decide)))
              (hHr.sub 32 4 (by decide)))) ?_
            xstep 1
            · xrun hk
              have hk : x.hs.getD (pb x i) 0#32 = 2#32 := by assumption
              have hk' : sl x.hs (pb x i) = 2 := ConLecheX86.Prove.F9.PinList.eqc32 (by decide) hk
              have hne : (BitVec.ofNat 32 (u32At x.d.bw (memb x i) 5) == x.hs.getD (pb x i + 8) 0#32) = false := by
                assumption
              rw [ConLecheX86.Prove.F9.PinList.beq32 (u32At_lt _ _ _)] at hne
              have hne' : (hi32 x.d.bw (memb x i + 2) == sl x.hs (pb x i + 8)) = false := hne
              pl_no (by rw [memberOkM_eq', hk']; simp only [fieldsOkM, show (2 : Nat) = 2 from rfl, ↓reduceIte]
                        rw [hne']; simp)
            xrun hk
            have hnz : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
            have hk : x.hs.getD (pb x i) 0#32 = 2#32 := by assumption
            have hk' : sl x.hs (pb x i) = 2 := ConLecheX86.Prove.F9.PinList.eqc32 (by decide) hk
            have he6 : BitVec.ofNat 32 (u32At x.d.bw (memb x i) 6) = x.hs.getD (pb x i + 6) 0#32 := by assumption
            have he7 : BitVec.ofNat 32 (u32At x.d.bw (memb x i) 7) = x.hs.getD (pb x i + 7) 0#32 := by assumption
            have he8 : BitVec.ofNat 32 (u32At x.d.bw (memb x i) 5) = x.hs.getD (pb x i + 8) 0#32 := by assumption
            have hf6 : lo32 x.d.bw (memb x i + 3) = sl x.hs (pb x i + 6) := ConLecheX86.Prove.F9.PinList.eq32 (u32At_lt _ _ _) he6
            have hf7 : hi32 x.d.bw (memb x i + 3) = sl x.hs (pb x i + 7) := ConLecheX86.Prove.F9.PinList.eq32 (u32At_lt _ _ _) he7
            have hf8 : hi32 x.d.bw (memb x i + 2) = sl x.hs (pb x i + 8) := ConLecheX86.Prove.F9.PinList.eq32 (u32At_lt _ _ _) he8
            have hint : i < ntcv x := by
              have hc2 : clsOf (nTv x) (ntcv x) i = 2 := by rw [hcls, hk']
              simp only [clsOf] at hc2; split at hc2 <;> (try split at hc2) <;> lia
            have hfo : fieldsOkM x.st x.d.bw x.hs (sl x.hs (pb x i)) (memb x i) (pb x i) (lpH x i) (lrH x i) =
                true := by
              rw [hk']; simp only [fieldsOkM, show (2 : Nat) = 2 from rfl, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
              exact ⟨⟨hf6, hf7⟩, hf8⟩
            have hd1 : Done1 x (i + 1) := by
              intro e he
              rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | he
              · exact hdone e he
              · subst he; rw [memberOkM_eq', hhd (hq_of hnz), hfo]; rfl
            xcut (.m (i + 1))
            · exact ⟨⟨hsp, hr14, hr15, by first | exact hdf | rfl, hkept, hcnt⟩,
                ⟨hbx1 hint, h121, hbp1, by lia⟩, hd1⟩
            · rw [mb_open _ _ _ _ _ _ _ hq8, ConLecheX86.Prove.F9.PinList.region24]; simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, Main]; rw [← h14s, ← h15s]
              xsep hm
            all_goals (try simp only [cuts]); all_goals lia
          xstep 2
          ·
            have hb := code_rec hk
            refine X86WP.Loop.exit_goto_at hb (X86WP.Loop.label_head hb rfl) rfl ?_
            xstep 1
            refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 24 hbx (by xent) rfl hw3)
              (hBr.sub 24 4 (by decide)))) WrM.reg32 ?_
            refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_hat 24 h12 (by xent) rfl (hsk 6 (by decide)))
              (hHr.sub 24 4 (by decide)))) ?_
            xstep 1
            · xrun hk
              have hk : x.hs.getD (pb x i) 0#32 = 3#32 := by assumption
              have hk' : sl x.hs (pb x i) = 3 := ConLecheX86.Prove.F9.PinList.eqc32 (by decide) hk
              have hne : (BitVec.ofNat 32 (u32At x.d.bw (memb x i) 6) == x.hs.getD (pb x i + 6) 0#32) = false := by
                assumption
              rw [ConLecheX86.Prove.F9.PinList.beq32 (u32At_lt _ _ _)] at hne
              have hne' : (lo32 x.d.bw (memb x i + 3) == sl x.hs (pb x i + 6)) = false := hne
              pl_no (by rw [memberOkM_eq', hk']
                        simp only [fieldsOkM, show (3 : Nat) ≠ 2 by decide, show (3 : Nat) = 3 from rfl, ↓reduceIte]
                        rw [hne']; simp)
            refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 28 hbx (by xent) rfl hw3)
              (hBr.sub 28 4 (by decide)))) WrM.reg32 ?_
            refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_hat 28 h12 (by xent) rfl (hsk 7 (by decide)))
              (hHr.sub 28 4 (by decide)))) ?_
            xstep 1
            · xrun hk
              have hk : x.hs.getD (pb x i) 0#32 = 3#32 := by assumption
              have hk' : sl x.hs (pb x i) = 3 := ConLecheX86.Prove.F9.PinList.eqc32 (by decide) hk
              have hne : (BitVec.ofNat 32 (u32At x.d.bw (memb x i) 7) == x.hs.getD (pb x i + 7) 0#32) = false := by
                assumption
              rw [ConLecheX86.Prove.F9.PinList.beq32 (u32At_lt _ _ _)] at hne
              have hne' : (hi32 x.d.bw (memb x i + 3) == sl x.hs (pb x i + 7)) = false := hne
              pl_no (by rw [memberOkM_eq', hk']
                        simp only [fieldsOkM, show (3 : Nat) ≠ 2 by decide, show (3 : Nat) = 3 from rfl, ↓reduceIte]
                        rw [hne']; simp)
            xstep 1
            refine wpS_test (RdM.mem AddrEq.base_disp (rd_lat 0 hbx (by xent) rfl hw0) (hBr.sub 0 4 (by decide))) OpRdM.imm ?_
            xstep 1
            refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_hat 32 h12 (by xent) rfl (hsk 8 (by decide)))
              (hHr.sub 32 4 (by decide)))) ?_
            xstep 1
            · xrun hk
              have hk : x.hs.getD (pb x i) 0#32 = 3#32 := by assumption
              have hk' : sl x.hs (pb x i) = 3 := ConLecheX86.Prove.F9.PinList.eqc32 (by decide) hk
              have hne : (BitVec.setWidth 32 ((0#64).replaceLow (BitVec.ofNat 8
                  (!(BitVec.ofNat 32 (u32At x.d.bw (memb x i) 0) &&& 256#32 == 0#32)).toNat)) ==
                  x.hs.getD (pb x i + 8) 0#32) = false := by assumption
              rw [ConLecheX86.Prove.F9.PinList.isk_val, ConLecheX86.Prove.F9.PinList.beq32 (by lia), ← hkm] at hne
              have hne' : (isKM x.d.bw (memb x i) == sl x.hs (pb x i + 8)) = false := hne
              pl_no (by rw [memberOkM_eq', hk']
                        simp only [fieldsOkM, show (3 : Nat) ≠ 2 by decide, show (3 : Nat) = 3 from rfl, ↓reduceIte]
                        rw [hne']; simp)
            refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 20 hbx (by xent) rfl hw2)
              (hBr.sub 20 4 (by decide)))) WrM.reg32 ?_
            refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_hat 36 h12 (by xent) rfl (hsk 9 (by decide)))
              (hHr.sub 36 4 (by decide)))) ?_
            xstep 1
            · xrun hk
              have hk : x.hs.getD (pb x i) 0#32 = 3#32 := by assumption
              have hk' : sl x.hs (pb x i) = 3 := ConLecheX86.Prove.F9.PinList.eqc32 (by decide) hk
              have hne : (BitVec.ofNat 32 (u32At x.d.bw (memb x i) 5) == x.hs.getD (pb x i + 9) 0#32) = false := by
                assumption
              rw [ConLecheX86.Prove.F9.PinList.beq32 (u32At_lt _ _ _)] at hne
              have hne' : (hi32 x.d.bw (memb x i + 2) == sl x.hs (pb x i + 9)) = false := hne
              pl_no (by rw [memberOkM_eq', hk']
                        simp only [fieldsOkM, show (3 : Nat) ≠ 2 by decide, show (3 : Nat) = 3 from rfl, ↓reduceIte]
                        rw [hne']; simp)
            xrun hk
            have hnz : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
            have hk : x.hs.getD (pb x i) 0#32 = 3#32 := by assumption
            have hk' : sl x.hs (pb x i) = 3 := ConLecheX86.Prove.F9.PinList.eqc32 (by decide) hk
            have he6 : BitVec.ofNat 32 (u32At x.d.bw (memb x i) 6) = x.hs.getD (pb x i + 6) 0#32 := by assumption
            have he7 : BitVec.ofNat 32 (u32At x.d.bw (memb x i) 7) = x.hs.getD (pb x i + 7) 0#32 := by assumption
            have hek : BitVec.setWidth 32 ((0#64).replaceLow (BitVec.ofNat 8
                (!(BitVec.ofNat 32 (u32At x.d.bw (memb x i) 0) &&& 256#32 == 0#32)).toNat)) =
                x.hs.getD (pb x i + 8) 0#32 := by assumption
            have he9 : BitVec.ofNat 32 (u32At x.d.bw (memb x i) 5) = x.hs.getD (pb x i + 9) 0#32 := by assumption
            rw [ConLecheX86.Prove.F9.PinList.isk_val] at hek
            have hf6 : lo32 x.d.bw (memb x i + 3) = sl x.hs (pb x i + 6) := ConLecheX86.Prove.F9.PinList.eq32 (u32At_lt _ _ _) he6
            have hf7 : hi32 x.d.bw (memb x i + 3) = sl x.hs (pb x i + 7) := ConLecheX86.Prove.F9.PinList.eq32 (u32At_lt _ _ _) he7
            have hfk : isKM x.d.bw (memb x i) = sl x.hs (pb x i + 8) := by
              rw [hkm]; exact ConLecheX86.Prove.F9.PinList.eq32 (by lia) hek
            have hf9 : hi32 x.d.bw (memb x i + 2) = sl x.hs (pb x i + 9) := ConLecheX86.Prove.F9.PinList.eq32 (u32At_lt _ _ _) he9
            have hrec : recHd x i = true := by
              simp only [recHd, Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨⟨hf6, hf7⟩, hfk⟩, hf9⟩
            xcut (.rl i 0)
            · exact ⟨⟨hsp, hr14, hr15, by first | exact hdf | rfl, hkept, hcnt⟩, ⟨hbx, h12, hbp, hin⟩, hdone, hin2,
                hhd (hq_of hnz), hk', hrec, Nat.zero_le _, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
            · rw [mb_open _ _ _ _ _ _ _ hq8]; simp only [FrameB, MapC, ConLecheX86.Prove.F9.PinList.Jj, Main]; rw [← h14s, ← h15s]
              rw [hlpl] at hm
              xsep hm
            all_goals (try simp only [cuts]); all_goals lia
          ·
            xrun hk
            have hnz : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
            have hk2 : (x.hs.getD (pb x i) 0#32 == 2#32) = false := by assumption
            have hk3 : (x.hs.getD (pb x i) 0#32 == 3#32) = false := by assumption
            have hk2' : sl x.hs (pb x i) ≠ 2 := ConLecheX86.Prove.F9.PinList.ne32 (by decide) hk2
            have hk3' : sl x.hs (pb x i) ≠ 3 := ConLecheX86.Prove.F9.PinList.ne32 (by decide) hk3
            have hint : i < ntcv x := by
              have hc1 := hcls
              simp only [clsOf] at hc1; split at hc1
              · lia
              · split at hc1 <;> lia
            have hfo : fieldsOkM x.st x.d.bw x.hs (sl x.hs (pb x i)) (memb x i) (pb x i) (lpH x i) (lrH x i) =
                true := by
              simp only [fieldsOkM, if_neg hk2', if_neg hk3']
            have hd1 : Done1 x (i + 1) := by
              intro e he
              rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | he
              · exact hdone e he
              · subst he; rw [memberOkM_eq', hhd (hq_of hnz), hfo]; rfl
            xcut (.m (i + 1))
            · exact ⟨⟨hsp, hr14, hr15, by first | exact hdf | rfl, hkept, hcnt⟩,
                ⟨hbx1 hint, h121, hbp1, by lia⟩, hd1⟩
            · rw [mb_open _ _ _ _ _ _ _ hq8, ConLecheX86.Prove.F9.PinList.region24]; simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, Main]; rw [← h14s, ← h15s]
              xsep hm
            all_goals (try simp only [cuts]); all_goals lia

def RlRuns (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  pinListC.args x t → pinListC.acc x t → Kraken.X64.Stack.EntryAligned t →
    ∀ i j, (cuts x R ra t).Region (pinListX.Outcome 0 x R ra t) (.rl i j)

theorem frameB_region {x : LArgs} {t : MachineData} (q : BitVec 64) :
    FrameB x q t (memRegion q 24) (ConLecheX86.Prove.F9.PinList.J0 q) ⊢ memRegion q 120 := by
  rw [region120, FrameB, ConLecheX86.Prove.F9.PinList.J0]
  xent

theorem frameB_close {x : LArgs} {t : MachineData} {q : BitVec 64} (h : x.lo.toNat + 8 ≤ q.toNat)
    (h2 : q.toNat + 120 < 2 ^ 64) :
    FrameB x q t (memRegion q 24) (ConLecheX86.Prove.F9.PinList.J0 q) ∗ (memRegion x.lo ((q - BitVec.ofNat 64 8).toNat - x.lo.toNat) ∗
      memRegion (q - BitVec.ofNat 64 8) 8) ⊢ memRegion x.lo ((q + 120#64).toNat - x.lo.toNat) := by
  have e1 : q + 120#64 - BitVec.ofNat 64 120 = q := BitVec.add_sub_cancel _ _
  have hq : (q + 120#64).toNat = q.toNat + 120 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [stack_split x.lo (q + 120#64) 120 (by lia), e1, ← stack_split x.lo q 8 h, SepProp.sepConj_comm]
  exact SepProp.sepConj_mono (SepProp.entails_refl _) (frameB_region q)

/-- A return of `pin_list_ok`. -/
theorem pl1_ret {x : LArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if pinListOk x.blk x.pins then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (LCells x t.regs.rsp.toBitVec ∗ R)) :
    pinListX.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  simp only [pinListX, exh, pinListC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem r_out {k : Nat} (hk : XInfixAt code k) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hA : pinListC.args x t) (hC : pinListC.acc x t) :
    (cuts x R ra t).Region (pinListX.Outcome 0 x R ra t) .out := by
  xenter hk
  obtain ⟨hsp, hr14, hr15, hdf, hkept, hax⟩ := hpre
  have hA' := hA
  obtain ⟨h14, h15, -, -, -, himg, hpins, hB, hD, hR, htop, h58, hn16, hneed, hslack⟩ := hA'
  have hsa : StackArea x.lo t.regs.rsp.toBitVec := hC.2.2.2.2.2
  have hst : StackAt 128 t.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd, -⟩ := hst
  have hqn := ConLecheX86.Prove.F9.PinList.rsp_q hsp (by lia)
  have hq8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hr88 : RdOK (s.regs.rsp.toBitVec + 88#64) 8 := by rw [hsp]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hr96 : RdOK (s.regs.rsp.toBitVec + 96#64) 8 := by rw [hsp]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hr104 : RdOK (s.regs.rsp.toBitVec + 104#64) 8 := by rw [hsp]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hr112 : RdOK (s.regs.rsp.toBitVec + 112#64) 8 := by rw [hsp]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hr120 : RdOK (s.regs.rsp.toBitVec + 120#64) 8 := by rw [hsp]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 := by rw [hsp, ConLecheX86.Prove.F9.PinList.q_top]
  have hq2 : s.regs.rsp.toBitVec.toNat + 120 < 2 ^ 64 := by have := t.regs.rsp.toBitVec.isLt; lia
  rw [mb_open _ _ _ _ _ _ _ hq8, hT]
  simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, Main]
  xrun hk
  xend
  refine pl1_ret ?_ hdf ⟨rfl, rfl, rfl, rfl, hr14, hr15⟩ hkept ?_ ?_
  · show s.regs.rsp.toBitVec + 128#64 = t.regs.rsp.toBitVec + 8#64
    rw [hT, BitVec.add_assoc]; rfl
  · show s.regs.rax.toBitVec = _
    rw [hax, pinListM_eq hB hpins himg.wf hR hD]
  · rw [lcells_main, hT]
    refine SepProp.Satisfies.mono ?_ hm
    refine SepProp.entails_trans ?_ (SepProp.sepConj_mono (SepProp.entails_refl _)
      (SepProp.sepConj_mono (SepProp.sepConj_mono (SepProp.entails_refl _) (frameB_close (x := x) (t := t) hq8 hq2))
        (SepProp.entails_refl _)))
    simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, Main]
    xent

/-- **`pin_list_ok`'s code meets the X form of `pinListC`**, from PASS 2's theorem and the callees'. -/
theorem pin_list_ok_meetsX_code {k : Nat} (hk : XInfixAt code k)
    (hN : LpsNodup.lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hE : (exh ConLecheX86.F2.Prove.F9.PinEq.eqeC).Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (h2 : ∀ x R ra t, Pass2Runs x R ra t) (hrl : ∀ x R ra t, RlRuns x R ra t) :
    pinListX.Meets 0 (Kraken.Labels.label! "pin_list_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  have hdf := hcall.2.1
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk x R ra t
      | .m i => r_m hk x R ra t hargs hacc hcall.1 i
      | .cls i => r_cls hk hE hN x R ra t hargs hacc hcall.1 i
      | .rl i j => hrl x R ra t hargs hacc hcall.1 i j
      | .links => r_links1 x R ra t (h2 x R ra t)
      | .out => r_out hk x R ra t hargs hacc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F9.PinList
