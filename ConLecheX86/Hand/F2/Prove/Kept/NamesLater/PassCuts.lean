import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.PassC
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.PassCode
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstKeep
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.Replay
import ConLecheX86.F2.Prove.F9.LpMark

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Lpu (RCells tOff tWords)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells d2Off sOff sWords)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2.Top (RInv2)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

variable [XHost]

/-- A root is a node with an own header. -/
theorem root_live {x : PLArgs} (h : PLOK x) {r : Nat} (hd : (x.st.decodeE r).isSome = true) :
    r < 2 ^ 32 ∧ r < x.us.length ∧ x.us.length ≤ 2 ^ 32 ∧ ((x.us.getD r 0#32 &&& 512#32 = 0#32) ↔ x.st.hasLP r = false) := by
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hd
  have hn : x.st.node? r = some (.e w) := ConLecheX86.Link.node?_of_viewE hw
  have hl := ConLecheX86.F2.Prove.F9.Lp.rd_live2 h.ok.wf h.ok.arena hn
  have h1 := hl.2.1
  have h2 := hl.2.2.1
  have h3 := hl.2.2.2
  simp only [Handle] at *
  exact ⟨by lia, by lia, h3, ConLecheX86.F2.Prove.F9.Lp.rd_lp2 h.ok.arena hn⟩

/-- What holds from the entry on. -/
structure PFix (x : PLArgs) (t : MachineData) : Prop where
  r14 : t.regs.r14.toBitVec = x.S
  r15 : t.regs.r15.toBitVec = x.B
  ok : PLOK x
  dx : t.regs.rdx.toBitVec.toNat = x.t
  cx : t.regs.rcx.toBitVec.toNat = x.v'
  r8 : t.regs.r8.toBitVec.toNat ≤ 1
  room : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat
  acc : LAcc x.toLArgs t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The return address can be read. -/
theorem PFix.ret {x : PLArgs} {t : MachineData} (h : PFix x t) : RdOK t.regs.rsp.toBitVec 8 := by
  have harea := h.acc.2.2.2.2.2.2.2
  have hroom := h.room
  have hl := t.regs.rsp.toBitVec.isLt
  refine (harea.guard (slack := 8) (by lia)).1.within ?_
  rw [show t.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - BitVec.ofNat 64 8) = 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  decide

/-- What a state keeps of the entry's. -/
structure PIn (x : PLArgs) (t s : MachineData) : Prop where
  fix : PFix x t
  rsp : s.regs.rsp = t.regs.rsp
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false

inductive PCut
  | entry
  | bit (q : FrLater.Img)
  | v (q : FrLater.Img) (m : BitVec 64)
  | put (q : FrLater.Img) (m : BitVec 64)
  | full (q : FrLater.Img)
  | zero (v : Tabs) (q : FrLater.Img)

/-- The memory at a cut. -/
def PMem (x : PLArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Tabs) (q : FrLater.Img) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (LCells x.toLArgs v q t.regs.rsp.toBitVec ∗ R)

/-- The table of the cuts. -/
def pcuts (x : PLArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts PCut where
  lab
    | .entry => "names_pass" | .bit .. => "names_pass__bit" | .v .. => "names_pass__v" | .put .. => "names_pass__put" | .full .. => "names_pass__full" | .zero .. => "names_pass__zero"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ PFix x t
    | .bit q => fun s => PIn x t s ∧ (s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8) ∧ QOK x q
    | .v q m => fun s => PIn x t s ∧ s.regs.rcx.toBitVec = t.regs.rcx.toBitVec ∧ s.regs.rax.toBitVec = m ∧ m.toNat < FrLater.CAP ∧ t.regs.r8.toBitVec.toNat = 1 ∧ QOK x { q with n := m }
    | .put q m => fun s => PIn x t s ∧ s.regs.rax.toBitVec = m ∧ t.regs.r8.toBitVec.toNat = 1 ∧ QOK x { q with n := m }
    | .full q => fun s => PIn x t s ∧ QOK x q
    | .zero v q => fun s => PIn x t s ∧ VOK x v ∧ QOK x q
  mem
    | .entry => fun _ => Satisfies (PMem x R ra t x.v x.q)
    | .bit q | .v q _ | .put q _ | .full q => fun _ => Satisfies (PMem x R ra t x.v q)
    | .zero v q => fun _ => Satisfies (PMem x R ra t v q)
  meas
    | .entry => fun _ => 5 | .bit .. => fun _ => 4 | .v .. => fun _ => 3 | .put .. => fun _ => 2 | .full .. => fun _ => 1 | .zero .. => fun _ => 0

/-- **A return.** -/
theorem pn_ret {x : PLArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {v : Tabs} {q : FrLater.Img} (b : Bool) (h1 : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (h2 : s.df = false)
    (h3 : Kraken.X64.SysV.SavedRegs t s) (h4 : VOK x v ∧ QOK x q) (h5 : b = true → t.regs.r8.toBitVec.toNat = 1) (h6 : s.regs.rax.toBitVec.toNat = 8 * b.toNat)
    (hm : s.dmem ⊨ PMem x R ra t v q) : passLaterC.Outcome 0 x R ra t ⟨s, ra⟩ := by
  refine .inl ⟨rfl, ⟨h1, h2, h3, ?_⟩, Kept.intro, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ ra.toBitVec) (sepConj_mono_left ?_)) hm
  exact fun h hp => ⟨b, v, q, (pure_intro ⟨h4, h5, h6⟩) h hp⟩

/-- The memory at a cut but the return address, the arena's units, the list. -/
def PRest (x : PLArgs) (R : SepProp) (t : MachineData) (v : Tabs) : SepProp :=
  ((x.S + 56#64) ↦₆₄ x.lim) ∗ (RCells (x.S + rOff) v.D v.dw v.ws ∗ (R2Cells (x.S + rOff) v.D2 v.dw2 v.ws2 ∗ (memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R)))

omit [XHost] in
theorem pmem_split (x : PLArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Tabs) (q : FrLater.Img) :
    PMem x R ra t v q = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ (((x.S + 58265664#64) ↦₆₄ q.n) ∗ (((x.S + 58265672#64) ↦₆₄ q.sum) ∗
      (((x.S + 58265680#64) ↦₆₄ q.cnt) ∗ ((X86WP.Heap.pointsToWords32 (x.S + 58720320#64) q.ws) ∗ PRest x R t v))))) := by
  unfold PMem LCells PRest FrLater.cells
  have key : ∀ r B L C1 C2 N A C W M Q : SepProp, r ∗ ((B ∗ (L ∗ (C1 ∗ (C2 ∗ ((N ∗ (A ∗ (C ∗ W))) ∗ M))))) ∗ Q) = r ∗ (B ∗ (N ∗ (A ∗ (C ∗ (W ∗ (L ∗ (C1 ∗ (C2 ∗ (M ∗ Q))))))))) := by
    intros; ac_rfl
  exact key _ _ _ _ _ _ _ _ _ _ _

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
