import ConLecheX86.F2.Prove.Walk.LrTopGen
import ConLecheX86.Hand.Prove.F7.DomMatch.Go
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK)
open ConLecheX86.F2.Prove.Walk.WmLv (zx_ofNat name_len link_word)

namespace ConLecheX86.F2.Prove.Walk.LrTop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Lr (TopArgs TopPre TopMem topC topF revTop twoTop)
open ConLecheX86.F2.Prove.Walk.LrTopWays
open ConLecheX86.F2.Store.Given (wpS_rd rd_unit rd_unit0 rd_high16 acc_unit acc_unit0)

variable [XHost] {V : Tables2} {fe : EnvV}

def nmOff (x : TopArgs V) : Nat := ConLecheX86.Prove.Store.fld (x.e.ews.getD (x.o + 1) 0#64) 32 32

/-- The address of the names. -/
def nmAt (x : TopArgs V) : BitVec 64 := x.e.eb + BitVec.ofNat 64 (8 * nmOff x + 4)

/-- The registers inside the frame before the pins. -/
def FR (x : TopArgs V) (t s : MachineData) : Prop :=
  InF t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.r9.toBitVec = nmAt x ∧ s.regs.r10.toBitVec.toNat = x.ks.length ∧
    s.regs.r11.toBitVec = lvAt x t

/-- The tests passed at the entry. -/
structure Case0 (x : TopArgs V) (t : MachineData) : Prop where
  lp : x.st.hasLP t.regs.rdi.toBitVec.toNat = true
  opn : lbrCut x.st t.regs.rdi.toBitVec.toNat 0 = false
  ovl : x.e.n = 0
  k16 : x.vs.length ≤ 65534
  rng : lbrCut x.st t.regs.rdi.toBitVec.toNat x.vs.length = true
  names : x.ks ≠ []

/-- The memory with the frame up, its words from 64 on being `Z`. -/
def frMem (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (Z : SepProp) : SepProp :=
  savedMem ra t ∗ (Z ∗ (args4 t (fp t) ∗ ((memRegion (fp t) 8 ∗ (((fp t + 8#64) ↦₆₄ lvAt x t) ∗ (memRegion (fp t + 16#64) 8 ∗ memRegion (fp t + 24#64) 8))) ∗
    (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗
      (TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws ∗ R)))))

/-- The key's part of the frame before the loop. -/
def keyZ (t : MachineData) (W : List (BitVec 64)) : SepProp :=
  memRegion (fp t + 64#64) 8 ∗ (memRegion (fp t + 72#64) 8 ∗ (((fp t + 80#64) ↦₆₄* W) ∗ memRegion (fp t + 128#64) 8))

/-- The stack below the return address, cut into the words of the frame. -/
theorem stack_words (r : BitVec 64) {dd : Nat} (h : 232 ≤ dd) (hd : dd < 2 ^ 64) : memRegion (r - BitVec.ofNat 64 dd) dd =
    memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
    (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗ (memRegion (r - 64#64) 8 ∗ (memRegion (r - 72#64) 8 ∗ (memRegion (r - 80#64) 8 ∗
    (memRegion (r - 88#64) 8 ∗ (memRegion (r - 96#64) 8 ∗ (memRegion (r - 104#64) 8 ∗ (memRegion (r - 112#64) 8 ∗ (memRegion (r - 120#64) 8 ∗
    (memRegion (r - 128#64) 8 ∗ (memRegion (r - 136#64) 8 ∗ (memRegion (r - 144#64) 8 ∗ (memRegion (r - 152#64) 8 ∗ (memRegion (r - 160#64) 8 ∗
    (memRegion (r - 168#64) 8 ∗ memRegion (r - BitVec.ofNat 64 dd) (dd - 168))))))))))))))))))))) := by
  conv => lhs; rw [show memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - BitVec.ofNat 64 dd) (dd - 0) from rfl]
  rw [rgn _ (a := 0) (n := 8) (by lia) hd, rgn _ (a := 0 + 8) (n := 8) (by lia) hd, rgn _ (a := 0 + 8 + 8) (n := 8) (by lia) hd]
  rw [show (0 + 8 + 8 + 8 : Nat) = 24 from rfl, rgn _ (a := 24) (n := 8) (by lia) hd, rgn _ (a := 24 + 8) (n := 8) (by lia) hd,
    rgn _ (a := 24 + 8 + 8) (n := 8) (by lia) hd, rgn _ (a := 24 + 8 + 8 + 8) (n := 8) (by lia) hd, rgn _ (a := 24 + 8 + 8 + 8 + 8) (n := 8) (by lia) hd]
  rw [show (24 + 8 + 8 + 8 + 8 + 8 : Nat) = 64 from rfl, rgn _ (a := 64) (n := 8) (by lia) hd, rgn _ (a := 64 + 8) (n := 8) (by lia) hd,
    rgn _ (a := 64 + 8 + 8) (n := 8) (by lia) hd, rgn _ (a := 64 + 8 + 8 + 8) (n := 8) (by lia) hd, rgn _ (a := 64 + 8 + 8 + 8 + 8) (n := 8) (by lia) hd]
  rw [show (64 + 8 + 8 + 8 + 8 + 8 : Nat) = 104 from rfl, rgn _ (a := 104) (n := 8) (by lia) hd, rgn _ (a := 104 + 8) (n := 8) (by lia) hd,
    rgn _ (a := 104 + 8 + 8) (n := 8) (by lia) hd, rgn _ (a := 104 + 8 + 8 + 8) (n := 8) (by lia) hd, rgn _ (a := 104 + 8 + 8 + 8 + 8) (n := 8) (by lia) hd]
  rw [show (104 + 8 + 8 + 8 + 8 + 8 : Nat) = 144 from rfl, rgn _ (a := 144) (n := 8) (by lia) hd, rgn _ (a := 144 + 8) (n := 8) (by lia) hd,
    rgn _ (a := 144 + 8 + 8) (n := 8) (by lia) hd]

/-! ### The same memory, word by word below the return address -/

theorem region72 (r : BitVec 64) : memRegion (r - 104#64) 72 = memRegion (r - 104#64) 8 ∗ (memRegion (r - 96#64) 8 ∗ (memRegion (r - 88#64) 8 ∗
    (memRegion (r - 80#64) 8 ∗ (memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗ (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      memRegion (r - 40#64) 8))))))) := by
  rw [memRegion_split _ 8 64 (by decide), memRegion_split _ 8 56 (by decide), memRegion_split _ 8 48 (by decide), memRegion_split _ 8 40 (by decide),
    memRegion_split _ 8 32 (by decide), memRegion_split _ 8 24 (by decide), memRegion_split _ 8 16 (by decide), memRegion_split _ 8 8 (by decide)]
  rw [show r - 104#64 + BitVec.ofNat 64 8 = r - 96#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 96#64 + BitVec.ofNat 64 8 = r - 88#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 88#64 + BitVec.ofNat 64 8 = r - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 80#64 + BitVec.ofNat 64 8 = r - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 72#64 + BitVec.ofNat 64 8 = r - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 64#64 + BitVec.ofNat 64 8 = r - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem region32 (r : BitVec 64) : memRegion (r - 168#64) 32 = memRegion (r - 168#64) 8 ∗ (memRegion (r - 160#64) 8 ∗ (memRegion (r - 152#64) 8 ∗
    memRegion (r - 144#64) 8)) := by
  rw [memRegion_split _ 8 24 (by decide), memRegion_split _ 8 16 (by decide), memRegion_split _ 8 8 (by decide)]
  rw [show r - 168#64 + BitVec.ofNat 64 8 = r - 160#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 160#64 + BitVec.ofNat 64 8 = r - 152#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 152#64 + BitVec.ofNat 64 8 = r - 144#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem two_words (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : twoMem dd x R ra t =
    ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec))))) ∗
    ((memRegion (t.regs.rsp.toBitVec - 104#64) 8 ∗ (memRegion (t.regs.rsp.toBitVec - 96#64) 8 ∗ (memRegion (t.regs.rsp.toBitVec - 88#64) 8 ∗
    (memRegion (t.regs.rsp.toBitVec - 80#64) 8 ∗ (memRegion (t.regs.rsp.toBitVec - 72#64) 8 ∗ (memRegion (t.regs.rsp.toBitVec - 64#64) 8 ∗
    (memRegion (t.regs.rsp.toBitVec - 56#64) 8 ∗ (memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8)))))))) ∗
    ((((t.regs.rsp.toBitVec - 112#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ (((t.regs.rsp.toBitVec - 120#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
    (((t.regs.rsp.toBitVec - 128#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 136#64) ↦₆₄ t.regs.rdi.toBitVec)))) ∗
    ((memRegion (t.regs.rsp.toBitVec - 168#64) 8 ∗ (memRegion (t.regs.rsp.toBitVec - 160#64) 8 ∗ (memRegion (t.regs.rsp.toBitVec - 152#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 144#64) 8))) ∗
    (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗
      (TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws ∗ R))))) := by
  unfold twoMem savedMem argsMem
  rw [region72, region32]

theorem fp_add (t : MachineData) : fp t + 8#64 = t.regs.rsp.toBitVec - 160#64 ∧ fp t + 16#64 = t.regs.rsp.toBitVec - 152#64 ∧
    fp t + 24#64 = t.regs.rsp.toBitVec - 144#64 ∧ fp t + 32#64 = t.regs.rsp.toBitVec - 136#64 ∧ fp t + 40#64 = t.regs.rsp.toBitVec - 128#64 ∧
    fp t + 48#64 = t.regs.rsp.toBitVec - 120#64 ∧ fp t + 56#64 = t.regs.rsp.toBitVec - 112#64 ∧ fp t + 64#64 = t.regs.rsp.toBitVec - 104#64 ∧
    fp t + 72#64 = t.regs.rsp.toBitVec - 96#64 ∧ fp t + 80#64 = t.regs.rsp.toBitVec - 88#64 ∧ fp t + 128#64 = t.regs.rsp.toBitVec - 40#64 := by
  unfold fp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem fr_words (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (Z : BitVec 64 → SepProp) : frMem dd x R ra t (Z (fp t + 64#64)) =
    ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec))))) ∗
    (Z (t.regs.rsp.toBitVec - 104#64) ∗
    ((((t.regs.rsp.toBitVec - 136#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (((t.regs.rsp.toBitVec - 128#64) ↦₆₄ t.regs.rsi.toBitVec) ∗
    (((t.regs.rsp.toBitVec - 120#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 112#64) ↦₆₄ t.regs.rcx.toBitVec)))) ∗
    ((memRegion (t.regs.rsp.toBitVec - 168#64) 8 ∗ (((t.regs.rsp.toBitVec - 160#64) ↦₆₄ lvAt x t) ∗ (memRegion (t.regs.rsp.toBitVec - 152#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 144#64) 8))) ∗
    (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗
      (TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws ∗ R))))) := by
  obtain ⟨a8, a16, a24, a32, a40, a48, a56, a64, -⟩ := fp_add t
  unfold frMem savedMem args4
  rw [a8, a16, a24, a32, a40, a48, a56, a64]
  rfl

/-- The six key words before the loop: `L` in the low half of the first. -/
def key0 (v : BitVec 32) : List (BitVec 64) := [putW 0#64 0 .W32 v, 0#64, 0#64, 0#64, 0#64, 0#64]

omit [XHost] in
theorem key0_cells {L k : Nat} (v : BitVec 32) (hk : k ≤ 11) (hv : v.toNat = L) (f : Nat → Nat) :
    ConLecheX86.Hand.Kept.LrTab.KeyCells L k f 0 (key0 v) := by
  refine ⟨rfl, fun c hc => ?_⟩
  have e : key0 v = ConLecheX86.Hand.Lx.PoolIntern.wr32 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64] (4 * 0) v := rfl
  rw [e, ConLecheX86.Hand.Lx.PoolIntern.u32Of_wr32 _ _ _ _ (by decide)]
  have h0 : ∀ c, c < 12 → ConLecheX86.Prove.F5c.u32Of [0#64, 0#64, 0#64, 0#64, 0#64, 0#64] c = 0 := by decide
  by_cases hz : c = 0
  · rw [ite_eq_left hz, ite_eq_left hz]; exact hv
  · rw [ite_eq_right hz, ite_eq_right hz, h0 c hc]
    split <;> simp

/-- The key's part, by its address. -/
def keyAt (W : List (BitVec 64)) (a : BitVec 64) : SepProp :=
  memRegion a 8 ∗ (memRegion (a + 8#64) 8 ∗ (((a + 16#64) ↦₆₄* W) ∗ memRegion (a + 64#64) 8))

theorem keyZ_at (t : MachineData) (W : List (BitVec 64)) : keyZ t W = keyAt W (fp t + 64#64) := by
  unfold keyZ keyAt
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem keyAt_words (r : BitVec 64) (c0 c1 c2 c3 c4 c5 : BitVec 64) : keyAt [c0, c1, c2, c3, c4, c5] (r - 104#64) =
    memRegion (r - 104#64) 8 ∗ (memRegion (r - 96#64) 8 ∗ ((((r - 88#64) ↦₆₄ c0) ∗ (((r - 80#64) ↦₆₄ c1) ∗ (((r - 72#64) ↦₆₄ c2) ∗ (((r - 64#64) ↦₆₄ c3) ∗
      (((r - 56#64) ↦₆₄ c4) ∗ ((r - 48#64) ↦₆₄ c5)))))) ∗ memRegion (r - 40#64) 8)) := by
  unfold keyAt
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show r - 104#64 + 8#64 = r - 96#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 104#64 + 16#64 = r - 88#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 104#64 + 24#64 = r - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 104#64 + 32#64 = r - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 104#64 + 40#64 = r - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 104#64 + 48#64 = r - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 104#64 + 56#64 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 104#64 + 64#64 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The cuts of the entry's part. -/
inductive ECut
  | entry
  | nokeep

/-- The ends of the entry's part. -/
inductive EEnd (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop
  | rev (pc : st.pc = Kraken.Labels.label! "inst_lr__rev") (same : Same t st.data) (lp : x.st.hasLP t.regs.rdi.toBitVec.toNat = false)
      (mem : Satisfies (jmpMem dd x R ra t) st.data.dmem)
  | lv (pc : st.pc = Kraken.Labels.label! "inst_lr__lv") (same : Same t st.data) (rcx : st.data.regs.rcx = t.regs.rcx)
      (lp : x.st.hasLP t.regs.rdi.toBitVec.toNat = true) (cl : lbrCut x.st t.regs.rdi.toBitVec.toNat 0 = true)
      (mem : Satisfies (jmpMem dd x R ra t) st.data.dmem)
  | two (pc : st.pc = Kraken.Labels.label! "inst_lr__two") (inf : InF t st.data) (lp : x.st.hasLP t.regs.rdi.toBitVec.toNat = true)
      (opn : lbrCut x.st t.regs.rdi.toBitVec.toNat 0 = false) (why : x.e.n ≠ 0 ∨ 65534 < x.vs.length ∨ lbrCut x.st t.regs.rdi.toBitVec.toNat x.vs.length = false ∨ x.ks = [])
      (mem : Satisfies (twoMem dd x R ra t) st.data.dmem)
  | cp (W : List (BitVec 64)) (pc : st.pc = Kraken.Labels.label! "inst_lr__cp") (fr : FR x t st.data) (rdx : st.data.regs.rdx = t.regs.rdx)
      (r8 : st.data.regs.r8.toBitVec = 0#64 - t.regs.rdx.toBitVec) (c0 : Case0 x t) (k11 : x.vs.length ≤ 11)
      (key : ConLecheX86.Hand.Kept.LrTab.KeyCells x.L x.vs.length (fun j => (x.vs.getD j 0).toNat) 0 W)
      (mem : Satisfies (frMem dd x R ra t (keyZ t W)) st.data.dmem)
  | miss (pc : st.pc = Kraken.Labels.label! "inst_lr__miss") (fr : FR x t st.data) (rdx : st.data.regs.rdx = t.regs.rdx) (c0 : Case0 x t)
      (mem : Satisfies (frMem dd x R ra t (((fp t + 64#64) ↦₆₄ 0#64) ∗ memRegion (fp t + 72#64) 64)) st.data.dmem)

def ecuts (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ECut where
  lab | .entry => "inst_lr" | .nokeep => "inst_lr__nokeep"
  pre
    | .entry => fun s => s = t
    | .nokeep => fun s => FR x t s ∧ s.regs.rdx = t.regs.rdx ∧ Case0 x t
  mem
    | .entry => fun _ => Satisfies (jmpMem dd x R ra t)
    | .nokeep => fun _ => Satisfies (frMem dd x R ra t (memRegion (fp t + 64#64) 72))
  meas | .entry => fun _ => 1 | .nokeep => fun _ => 0

/-- The counter set to 0 before the loop over the pairs, at `inst_lr__miss`. -/
def zcuts (P : SepProp) (x : TopArgs V) (t : MachineData) : Cuts Unit where
  lab _ := "inst_lr__miss"
  pre _ := fun s => FR x t s ∧ s.regs.rdx = t.regs.rdx
  mem _ := fun _ => Satisfies P
  meas _ := fun _ => 0

section regions

variable {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) {dm dd : Nat} (x : TopArgs V) (R : SepProp)
  (ra : Int64) (t : MachineData) (G : TopG V dm dd x t)
include hk G

omit G in
theorem r_miss (P : SepProp) (i : Unit) : (zcuts P x t).Region (fun st => st.pc = Kraken.Labels.label! "inst_lr__idl" ∧ FR x t st.data ∧
    st.data.regs.r8.toBitVec = 0#64 ∧ st.data.regs.rdx = t.regs.rdx ∧ Satisfies P st.data.dmem) i := by
  xenter hk
  obtain ⟨⟨⟨hsp, h14, h15, hdf⟩, hdi, hsi, h9, h10, h11⟩, hdx⟩ := hpre
  xrun hk stops ["inst_lr__idl"]
  xend
  exact ⟨rfl, ⟨⟨hsp, h14, h15, hdf⟩, hdi, hsi, h9, h10, h11⟩, rfl, hdx, hm⟩

theorem r_nokeep : (ecuts dd x R ra t).Region (EEnd dd x R ra t) .nokeep := by
  xenter hk
  obtain ⟨⟨⟨hsp, h14, h15, hdf⟩, hdi, hsi, h9, h10, h11⟩, hdx, hc0⟩ := hpre
  obtain ⟨n1, n2, n3, n4⟩ := G.nums
  have hdd := G.dd64
  have hsav : fp t = s.regs.rsp.toBitVec := hsp.symm
  have hfr : WrOK (s.regs.rsp.toBitVec + 64#64) 8 := by
    have := StackOK.wr G.stk hdd (j := 104) (n := 8) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec + 64#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  unfold frMem
  rw [memRegion_split (fp t + 64#64) 8 64 (by decide), BitVec.add_assoc, hsav]
  xrun hk stops ["inst_lr__miss"]
  xend
  refine .miss rfl ⟨⟨hsp, h14, h15, hdf⟩, hdi, hsi, h9, h10, h11⟩ hdx hc0 ?_
  show Satisfies _ m
  unfold frMem
  rw [hsav]
  xsep hm

set_option maxHeartbeats 8000000 in
theorem r_entry (hdf0 : t.df = false) : (ecuts dd x R ra t).Region (EEnd dd x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hP, hrcx, hrdx, htop, hrdi, hE, -⟩ := id G.args
  obtain ⟨n1, n2, n3, n4⟩ := G.nums
  obtain ⟨hsa, hva, hwa, hra, hlx, hea⟩ := id G.acc
  simp only [MachineData.noMem] at hrcx hrdx htop hrdi hE hsa hva hra hlx
  have hdd := G.dd64
  have hdf := hdf0
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hEw : WrOK x.e.eb (8 * x.e.ews.length) := hea.1
  obtain ⟨v, hv, -, -, hspan⟩ := ConLecheX86.F2.Prove.Walk.GoM.node_at hP.ok hE
  have hnd : x.st.node? s.regs.rdi.toBitVec.toNat = some (.e v) := node?_of_viewE hv
  have hdl : s.regs.rdi.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (.e v); lia
  obtain ⟨hcn, hus, hL7, ⟨w, hwn⟩, hcn32, hus32, husd, hL32⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hP.ok hP.view
  obtain ⟨hcnt, hfitl, hoffl, hnames, ho6⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.crec_lps hP.rec_ hP.et
  obtain ⟨usL, hvl, -, hn32, htopl, -, hcell, hall⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.ls_facts hP.ok husd
  rw [hP.lvls] at hvl
  obtain rfl := Option.some.inj hvl
  have hcnl := name_len hP.ok hwn
  have ho32 : x.o < 2 ^ 32 := by rw [← hP.link]; exact Nat.mod_lt _ (by decide)
  have hof32 : nmOff x < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hMem := stack_words s.regs.rsp.toBitVec n1 hdd
  unfold jmpMem
  rw [hMem]
  generalize hC : memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) = C
  simp only [TopMem, StoreCells2, EnvCells]
  have hsw : WrOK (s.regs.rsp.toBitVec - 168#64) 176 := StackOK.wr G.stk hdd (j := 168) (n := 176) (by lia) (by lia)
  have hsr := RdOK.of_wr hsw
  have hback : ∀ m' : DataMem, m' ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd) ∗
      (TopMem x s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws ∗ R)) →
      Satisfies (jmpMem dd x R ra s) m' := fun _ h => h
  rw [hMem, hC] at hback
  simp only [TopMem, StoreCells2, EnvCells] at hback
  have hsaved : Kraken.X64.SysV.SavedRegs s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have eL2 : BitVec.setWidth 64 (x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 x.cn := by
    rw [hrcx, hcn]; exact zx_ofNat hcn32
  have eL3 : BitVec.setWidth 64 (x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 x.usn := by
    rw [hrcx, hus]; exact zx_ofNat hus32
  have tcn : (BitVec.ofNat 64 x.cn).toNat = x.cn := by rw [BitVec.toNat_ofNat]; lia
  have to : (BitVec.ofNat 64 x.o).toNat = x.o := by rw [BitVec.toNat_ofNat]; lia
  have tof : (BitVec.ofNat 64 (nmOff x)).toNat = nmOff x := by rw [BitVec.toNat_ofNat]; lia
  have ecn : BitVec.setWidth 64 (x.img.us.getD ((BitVec.ofNat 64 x.cn).toNat + 4) 0#32) = BitVec.ofNat 64 x.o := by
    rw [tcn, link_word hP.link]; exact zx_ofNat ho32
  have hrc2 : s.regs.rcx.toBitVec.toNat + 3 < x.img.us.length := by rw [hrcx]; lia
  have hBr := hB
  have hul32 : x.img.us.length ≤ 2 ^ 32 := hP.ok.arena.len ▸ hP.ok.wf2.cap_le
  have a1 := acc_unit0 (i := s.regs.rdi.toBitVec) 4 hBr (by lia) (by lia)
  have a2 : RdOK (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 2#64) 2 := acc_unit 2 2 hBr (by lia) (by lia)
  have a3 : RdOK (s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64 + 8#64) 4 := acc_unit 8 4 hBr (by lia) (by lia)
  have a4 : RdOK (s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64 + 12#64) 4 := acc_unit 12 4 hBr (by lia) (by lia)
  xnorm
  refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := s.regs.rcx.toBitVec) (us := x.img.us) 8 2 (by xent) rfl (by lia)) (fun g3 => ?_)
  refine wpS_rd (rd_high16 (B := s.regs.r15.toBitVec) (i := s.regs.rdi.toBitVec) (us := x.img.us) (by xent) hdl) (fun g2 => ?_)
  refine wpS_rd (rd_unit0 (B := s.regs.r15.toBitVec) (i := s.regs.rdi.toBitVec) (us := x.img.us) (by xent) hdl) (fun g1 => ?_)
  xstep 6
  ·
    rename_i hb
    xend
    exact .rev rfl ⟨rfl, rfl, rfl, rfl, hsaved, hdf⟩ ((ConLecheX86.F2.Prove.F9.Lp.rd_lp2 hP.ok.arena hnd).mp hb) (hback _ hm)
  ·
    rename_i hb hz
    xend
    exact .lv rfl ⟨rfl, rfl, rfl, rfl, hsaved, hdf⟩ rfl (ConLecheX86.F2.Prove.Walk.Lr.lp_set hP.ok hnd hb)
      (ConLecheX86.F2.Prove.Walk.GoM.cut_of_jbe (r := 0#64) hP.ok hE (by decide) rfl (by rw [hz]; decide)) (hback _ hm)
  rename_i hb hz
  have hlp := ConLecheX86.F2.Prove.Walk.Lr.lp_set hP.ok hnd hb
  have hopn : lbrCut x.st s.regs.rdi.toBitVec.toNat 0 = false :=
    ConLecheX86.F2.Prove.Walk.GoM.nocut_of_jbe (r := 0#64) hP.ok hE (by decide) rfl (by
      have h1 := beq_eq_false_iff_ne.1 hz
      simp only [BitVec.ult, decide_eq_true_eq]
      refine Nat.pos_of_ne_zero fun h0 => h1 (BitVec.eq_of_toNat_eq h0))
  clear hback hMem hmem
  rw [eL2]
  have hx1 : (BitVec.ofNat 64 x.cn).toNat + 4 < x.img.us.length := by rw [tcn]; lia
  xnorm
  refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := BitVec.ofNat 64 x.cn) (us := x.img.us) 16 4 (by xent) rfl hx1) (fun g5 => ?_)
  xstep 3
  rw [ecn]
  have hx2 : (BitVec.ofNat 64 x.o).toNat + 1 < x.e.ews.length := by rw [to]; lia
  xstep 1
  have hofz : BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.ews.getD ((BitVec.ofNat 64 x.o).toNat + 1) 0#64 >>> 32)) = BitVec.ofNat 64 (nmOff x) := by
    rw [to]
    apply BitVec.eq_of_toNat_eq
    simp only [nmOff, ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [hofz]
  have hx3 : (BitVec.ofNat 64 (nmOff x)).toNat < x.e.ews.length := by rw [tof]; exact hoffl
  xnorm
  refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := s.regs.rcx.toBitVec) (us := x.img.us) 12 3 (by xent) rfl hrc2) (fun g4 => ?_)
  xstep 17
  rotate_left 2
  refine wpS_rd (rd_high16 (B := s.regs.r15.toBitVec) (i := s.regs.rdi.toBitVec) (us := x.img.us) (by xent) hdl) (fun g6 => ?_)
  xrun hk stops ["inst_lr__rev", "inst_lr__lv", "inst_lr__two", "inst_lr__cp", "inst_lr__nokeep"]
  rotate_right 2
  all_goals
    have hcnt' : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.ews.getD ((BitVec.ofNat 64 (nmOff x) * 8#64).toNat / 8) 0#64))).toNat = x.ks.length := by
      have h8 : (BitVec.ofNat 64 (nmOff x) * 8#64).toNat / 8 = nmOff x := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
      have h0 : ConLecheX86.Prove.Env.u32At x.e.ews (nmOff x) 0 = x.ks.length := hcnt
      have h1 : ConLecheX86.Prove.Env.u32At x.e.ews (nmOff x) 0 = (x.e.ews.getD (nmOff x) 0#64).toNat % 2 ^ 32 := by
        simp only [ConLecheX86.Prove.Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
        rfl
      rw [h8, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ← h1, h0]
      exact Nat.mod_eq_of_lt (by rw [← h0, h1]; lia)
    have h9 : x.e.eb + BitVec.ofNat 64 (nmOff x) * 8#64 + 4#64 = nmAt x := by
      unfold nmAt
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    have h11 : s.regs.r15.toBitVec + BitVec.setWidth 64 (x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32) * 4#64 + 16#64 = lvAt x s := by
      rw [eL3]
      unfold lvAt
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    generalize hcv : BitVec.setWidth 32 (x.e.ews.getD ((BitVec.ofNat 64 (nmOff x) * 8#64).toNat / 8) 0#64) = cv at hcnt' ⊢
    have hInF : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 168#64 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df →
      InF s s' := fun s' a b c d => ⟨a, b, c, d.trans hdf⟩
  ·
    rename_i hov
    xend
    refine .two rfl (hInF _ rfl rfl rfl rfl) hlp hopn (Or.inl fun h0 => ?_) ?_
    · rw [h0] at hov; exact absurd hov (by decide)
    · show Satisfies _ m
      rw [two_words]
      simp only [TopMem, StoreCells2, EnvCells, hC]
      xsep hm
  ·
    rename_i hov hbig
    xend
    refine .two rfl (hInF _ rfl rfl rfl rfl) hlp hopn (Or.inr (Or.inl ?_)) ?_
    · simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hbig; lia
    · show Satisfies _ m
      rw [two_words]
      simp only [TopMem, StoreCells2, EnvCells, hC]
      xsep hm
  ·
    rename_i hov hbig hrg
    have hk16 : s.regs.rdx.toBitVec.toNat < satLbr := by
      have : satLbr = 65535 := rfl
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hbig; lia
    xend
    refine .two rfl (hInF _ rfl rfl rfl rfl) hlp hopn (Or.inr (Or.inr (Or.inl ?_))) ?_
    · rw [ConLecheX86.Hand.Prove.F7.DomMatch.Go.cut_test hP.ok hv _ hk16, hrdx] at hrg
      simpa using hrg
    · show Satisfies _ m
      rw [two_words]
      simp only [TopMem, StoreCells2, EnvCells, hC]
      xsep hm
  ·
    rename_i hov hbig hrg hn0
    xend
    refine .two rfl (hInF _ rfl rfl rfl rfl) hlp hopn (Or.inr (Or.inr (Or.inr ?_))) ?_
    · have h0 : cv = 0#32 := by rw [← hcv]; exact hn0
      rw [h0] at hcnt'
      exact List.eq_nil_of_length_eq_zero hcnt'.symm
    · show Satisfies _ m
      rw [two_words]
      simp only [TopMem, StoreCells2, EnvCells, hC]
      xsep hm
  ·
    rename_i hov hbig hrg _ hn0 h11k
    have hc0 : Case0 x s := by
      refine ⟨hlp, hopn, ?_, ?_, ?_, fun h0 => ?_⟩
      · have := congrArg BitVec.toNat hov
        have hen := hP.en
        simp only [BitVec.toNat_ofNat] at this; lia
      · simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hbig; lia
      · have hk16 : s.regs.rdx.toBitVec.toNat < satLbr := by
          have : satLbr = 65535 := rfl
          simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hbig; lia
        rw [ConLecheX86.Hand.Prove.F7.DomMatch.Go.cut_test hP.ok hv _ hk16, hrdx] at hrg
        simpa using hrg
      · rw [h0] at hcnt'
        have h1 : cv = 0#32 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, List.length_nil, BitVec.toNat_ofNat] at hcnt' ⊢
          have := cv.isLt; lia
        rw [hcv, h1] at hn0; exact absurd hn0 (by decide)
    xcut .nokeep
    · exact ⟨⟨hInF _ rfl rfl rfl rfl, rfl, rfl, h9, hcnt', h11⟩, rfl, hc0⟩
    · show Satisfies (frMem dd x R ra s ((fun a => memRegion a 72) (fp s + 64#64))) _
      rw [fr_words dd x R ra s (fun a => memRegion a 72)]
      simp only [region72]
      simp only [TopMem, StoreCells2, EnvCells, hC]
      rw [h11] at hm
      xsep hm
  ·
    rename_i hov hbig hrg _ hn0 h11k
    have hc0 : Case0 x s := by
      refine ⟨hlp, hopn, ?_, ?_, ?_, fun h0 => ?_⟩
      · have := congrArg BitVec.toNat hov
        have hen := hP.en
        simp only [BitVec.toNat_ofNat] at this; lia
      · simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hbig; lia
      · have hk16 : s.regs.rdx.toBitVec.toNat < satLbr := by
          have : satLbr = 65535 := rfl
          simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hbig; lia
        rw [ConLecheX86.Hand.Prove.F7.DomMatch.Go.cut_test hP.ok hv _ hk16, hrdx] at hrg
        simpa using hrg
      · rw [h0] at hcnt'
        have h1 : cv = 0#32 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, List.length_nil, BitVec.toNat_ofNat] at hcnt' ⊢
          have := cv.isLt; lia
        rw [hcv, h1] at hn0; exact absurd hn0 (by decide)
    have hk11 : x.vs.length ≤ 11 := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h11k; lia
    xend
    refine .cp (key0 (BitVec.setWidth 32 s.regs.rcx.toBitVec)) rfl ⟨hInF _ rfl rfl rfl rfl, rfl, rfl, h9, hcnt', h11⟩ rfl ?_ hc0 hk11 ?_ ?_
    · show -s.regs.rdx.toBitVec = 0#64 - s.regs.rdx.toBitVec
      rw [BitVec.zero_sub]
    · refine key0_cells _ hk11 ?_ _
      simp only [BitVec.toNat_setWidth]
      lia
    · show Satisfies _ m
      rw [keyZ_at, fr_words dd x R ra s (keyAt (key0 (BitVec.setWidth 32 s.regs.rcx.toBitVec))), key0, keyAt_words]
      simp only [TopMem, StoreCells2, EnvCells, hC]
      rw [h11] at hm
      xsep hm

end regions

end ConLecheX86.F2.Prove.Walk.LrTop
