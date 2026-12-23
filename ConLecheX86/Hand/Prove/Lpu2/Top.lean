import ConLecheX86Text.Version14
import ConLecheX86.Hand.Prove.Lpu.TopSpec
import ConLecheX86.Hand.Prove.Lpu.Call
import ConLecheX86.Hand.Prove.Lpu.SubsetC
import ConLecheX86.Hand.Prove.Lpu2.Call
import ConLecheX86.Hand.Prove.Lpu2.SubsetC
import ConLecheX86.Hand.Prove.Lpu2.TopCode
import ConLecheX86.Hand.Lp.Used2Grow
import ConLecheX86.F2.Prove.F9.LpCall
import ConLecheX86.F2.Prove.F9.LpOut
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)
open ConLecheX86.Prove.F9.Lp (PsOK names lpKind LpP LpKind lpAns)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN lpGoC LpCells LArgs wpS_callLp)
open ConLecheX86.Hand.Lp (usedN usedN_spec allLP_of_usedN LpInvU DictOK Claim Claim2 LpInv2)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells UArgsOK UPost lpuSetC tOff tWords wpS_callU)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)

namespace ConLecheX86.Hand.Prove.Lpu2.Top

/-! ## The contract -/

/-- The ghost values of a call: `allLPN`'s, the first dictionary `D` (words `dw`) with its table `ws`, and the second
dictionary `D2` (words `dw2`) with the side table `ws2`. -/
structure TArgs2 where
  n : NArgs
  D : List Handle
  dw : List (BitVec 32)
  ws : List (BitVec 64)
  D2 : List Handle
  dw2 : List (BitVec 32)
  ws2 : List (BitVec 64)

/-- The facts of the second dictionary and the side table: the words hold `D2`, the side table has its words, the
side table's invariant over the first dictionary `D` and `D2`. -/
def RInv2 (st : Store) (D D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) : Prop :=
  DictOK D2 dw2 ∧ ws2.length = sWords ∧ LpInv2 st (usedN st) D D2 ws2

/-- The cells of a call: `allLPU`'s and the second dictionary's and the side table's at `S + rOff`. -/
def TCells2 (x : NArgs) (S B L : BitVec 64) (gen : BitVec 32) (aws : List (BitVec 64)) (D : List Handle)
    (dw : List (BitVec 32)) (ws : List (BitVec 64)) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) (rsp : BitVec 64) : SepProp :=
  TCells x S B L gen aws D dw ws rsp ∗ R2Cells (S + rOff) D2 dw2 ws2

variable [XHost]

/-- **The contract of `all_lparams_defined` with the used-name masks over two dictionaries**, System V,
reservation 0. The arguments add to `allLPU`'s the facts of the second dictionary and the side table (`RInv2`), the
side table inside the address space, and a stack limit 48 bytes above the area's lowest byte (`lpu2_go`'s list
frame needs 16 bytes more than `allLPN`'s 32). The access adds the second dictionary's 260 bytes and the side
table's words as writable. -/
def allLPU2 : Contract TArgs2 where
  pre x t := TCells2 x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec x.n.gen x.n.aws x.D x.dw x.ws
    x.D2 x.dw2 x.ws2 t.regs.rsp.toBitVec
  args x t := allLPN.args x.n t ∧ RInv x.n.st x.D x.dw x.ws ∧
    (t.regs.r14.toBitVec + rOff).toNat + tOff.toNat + 8 * tWords ≤ 2 ^ 64 ∧
    RInv2 x.n.st x.D x.D2 x.dw2 x.ws2 ∧ (t.regs.r14.toBitVec + rOff).toNat + sOff.toNat + 8 * sWords ≤ 2 ^ 64 ∧
    x.n.lo.toNat + 48 ≤ x.n.lim.toNat
  post x t _ := ∃∗ gen' : BitVec 32, ∃∗ aws' : List (BitVec 64), ∃∗ D' : List Handle,
    ∃∗ dw' : List (BitVec 32), ∃∗ ws' : List (BitVec 64), ∃∗ D2' : List Handle, ∃∗ dw2' : List (BitVec 32),
    ∃∗ ws2' : List (BitVec 64),
    ⌜(aws'.length = aWords ∧ StampsLe gen' aws' ∧ ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.n.gen x.n.aws gen' aws') ∧
      x.D <+: D' ∧ x.D2 <+: D2' ∧ RInv x.n.st D' dw' ws' ∧ RInv2 x.n.st D' D2' dw2' ws2'⌝ ∗
    TCells2 x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec gen' aws' D' dw' ws' D2' dw2' ws2'
      t.regs.rsp.toBitVec
  res x t s := allLPN.res x.n t s
  ends x t a s := allLPN.ends x.n t a s
  acc x t := allLPN.acc x.n t ∧ WrOK (t.regs.r14.toBitVec + rOff) 260 ∧
    WrOK (t.regs.r14.toBitVec + rOff + tOff) (8 * tWords) ∧ WrOK (t.regs.r14.toBitVec + rOff + d2Off) 260 ∧
    WrOK (t.regs.r14.toBitVec + rOff + sOff) (8 * sWords)

/-! ## The return -/

theorem u2_post_intro {x : TArgs2} {t : MachineData} (gen' : BitVec 32) (aws' : List (BitVec 64))
    (D' : List Handle) (dw' : List (BitVec 32)) (ws' : List (BitVec 64)) (D2' : List Handle)
    (dw2' : List (BitVec 32)) (ws2' : List (BitVec 64))
    (hφ : aws'.length = aWords ∧ StampsLe gen' aws' ∧
      ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.n.gen x.n.aws gen' aws')
    (hD : x.D <+: D') (hD2 : x.D2 <+: D2') (hR : RInv x.n.st D' dw' ws') (hR2 : RInv2 x.n.st D' D2' dw2' ws2') :
    (NCells x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec gen' aws' t.regs.rsp.toBitVec ∗
      RCells (t.regs.r14.toBitVec + rOff) D' dw' ws') ∗ R2Cells (t.regs.r14.toBitVec + rOff) D2' dw2' ws2' ⊢
      allLPU2.post x t t :=
  fun h hp => ⟨gen', aws', D', dw', ws', D2', dw2', ws2', (pure_intro ⟨hφ, hD, hD2, hR, hR2⟩) h hp⟩

/-- **A return of `all_lparams_defined`**: what the outcome asks, from the cells at the return. -/
theorem u_ret2 {x : TArgs2} {R : SepProp} {ra : Int64} {t st : MachineData} (gen' : BitVec 32)
    (aws' : List (BitVec 64)) (D' : List Handle) (dw' : List (BitVec 32)) (ws' : List (BitVec 64))
    (D2' : List Handle) (dw2' : List (BitVec 32)) (ws2' : List (BitVec 64)) (b : Bool)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : aws'.length = aWords ∧ StampsLe gen' aws' ∧
      ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.n.gen x.n.aws gen' aws')
    (hD : x.D <+: D') (hD2 : x.D2 <+: D2') (hR : RInv x.n.st D' dw' ws') (hR2 : RInv2 x.n.st D' D2' dw2' ws2')
    (hans : allLPDefinedH x.n.st (names x.n.pv) t.regs.rsi.toBitVec.toNat = some b)
    (hres : st.regs.rax.toBitVec.toNat = b.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (NCells x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec gen' aws' t.regs.rsp.toBitVec ∗
        (RCells (t.regs.r14.toBitVec + rOff) D' dw' ws' ∗
          (R2Cells (t.regs.r14.toBitVec + rOff) D2' dw2' ws2' ∗ R)))) :
    allLPU2.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hans, hres⟩⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (entails_trans ?_ (sepConj_mono (pointsTo64_memRegion _ ra.toBitVec)
    (sepConj_mono_left
      (u2_post_intro (t := t.noMem) gen' aws' D' dw' ws' D2' dw2' ws2' hφ hD hD2 hR hR2)))) hm
  xent

/-! ## The cut table -/

/-- The answer function `lp_go` is run with: the memo-free answer at the list's names. -/
def ansN (x : NArgs) : Handle → Option Bool := lpAns x.st (names x.pv)

/-- The callee-saved registers that stay in their registers past the pushes (`rbx` and `r12` are on the stack). -/
def Saved4 (t s : MachineData) : Prop :=
  s.regs.rbp = t.regs.rbp ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15

/-- What holds at `all_lparams_defined__other`: three words pushed, `rbx` the region, `r12` the list, the first
dictionary's contents `D`, `dw`, `ws` after `lpu_go_set`, the handle's `hasLP` bit set. -/
def OPre (x : TArgs2) (t s : MachineData) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) :
    Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ Saved4 t s ∧
    s.regs.rbx.toBitVec = t.regs.r14.toBitVec + rOff ∧ s.regs.r12 = t.regs.rdi ∧ s.df = false ∧ Kept t s ∧
    allLPU2.args x t ∧ allLPU2.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8 ∧
    x.D <+: D ∧ RInv x.n.st D dw ws ∧ x.n.st.hasLP t.regs.rsi.toBitVec.toNat = true

/-- The memory at `all_lparams_defined__other`: the return cell, the two saved words, the pad holding the handle,
`allLPN`'s cells below the three words, the first dictionary at `D`, `dw`, `ws`, the second as at the call. -/
def OMem (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) (D : List Handle) (dw : List (BitVec 32))
    (ws : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rsi.toBitVec) ∗
    (NCells x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec x.n.gen x.n.aws
        (t.regs.rsp.toBitVec - 24#64) ∗
      (RCells (t.regs.r14.toBitVec + rOff) D dw ws ∗ (R2Cells (t.regs.r14.toBitVec + rOff) x.D2 x.dw2 x.ws2 ∗ R)))

def Mid2 (x : TArgs2) (t s : MachineData) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64))
    (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ Saved4 t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi.toBitVec.toNat = t.regs.rsi.toBitVec.toNat ∧ allLPU2.args x t ∧
    allLPU2.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8 ∧
    x.D <+: D ∧ RInv x.n.st D dw ws ∧ x.D2 <+: D2 ∧ RInv2 x.n.st D D2 dw2 ws2

def MidMem2 (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (aws : List (BitVec 64))
    (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
    (NCells x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec g aws (t.regs.rsp.toBitVec - 24#64) ∗
      (RCells (t.regs.r14.toBitVec + rOff) D dw ws ∗ (R2Cells (t.regs.r14.toBitVec + rOff) D2 dw2 ws2 ∗ R)))

inductive TCut2
  | entry
  | other (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64))
  | base (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) (D2 : List Handle)
      (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64))
  | go (g : BitVec 32) (aws : List (BitVec 64)) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64))
      (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64))

def topCuts2 (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts TCut2 where
  lab
    | .entry => "all_lparams_defined"
    | .other .. => "all_lparams_defined__other"
    | .base .. => "all_lparams_defined__base"
    | .go .. => "all_lparams_defined__go"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ allLPU2.args x t ∧ allLPU2.acc x t ∧
        t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8
    | .other D dw ws => fun s => OPre x t s D dw ws
    | .base D dw ws D2 dw2 ws2 => fun s => Mid2 x t s D dw ws D2 dw2 ws2
    | .go g aws D dw ws D2 dw2 ws2 => fun s => Mid2 x t s D dw ws D2 dw2 ws2 ∧
        aws.length = aWords ∧ MemoOK (LpP (ansN x.n)) lpKind g aws ∧ StampsLe g aws ∧
        ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.n.gen x.n.aws g aws
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (allLPU2.pre x t.noMem ∗ R))
    | .other D dw ws => fun _ => SepProp.Satisfies (OMem x R ra t D dw ws)
    | .base D dw ws D2 dw2 ws2 => fun _ => SepProp.Satisfies (MidMem2 x R ra t x.n.gen x.n.aws D dw ws D2 dw2 ws2)
    | .go g aws D dw ws D2 dw2 ws2 => fun _ => SepProp.Satisfies (MidMem2 x R ra t g aws D dw ws D2 dw2 ws2)
  meas
    | .entry => fun _ => 3
    | .other .. => fun _ => 2
    | .base .. => fun _ => 1
    | .go .. => fun _ => 0

/-! ## Memory lemmas -/

omit [XHost] in
/-- The result register after a call, as a lemma: the kernel then compares no state records. -/
theorem afterCall_noMem_rax (s s' : MachineData) : (afterCall s s').noMem.regs.rax = s'.regs.rax := rfl

omit [XHost] in
/-- The second result register after a call. -/
theorem afterCall_noMem_rdx (s s' : MachineData) : (afterCall s s').noMem.regs.rdx = s'.regs.rdx := rfl

omit [XHost] in
theorem anyAbs {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem split3 {lo r : BitVec 64} (hlo : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e24 : (r - 24#64).toNat = r.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 24) hlo, e24]
  have s1 := memRegion_split (r - 24#64) 8 16 (by omega)
  have s2 := memRegion_split (r - 24#64 + BitVec.ofNat 64 8) 8 8 (by omega)
  have e1 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e2 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have e0 : r - BitVec.ofNat 64 24 = r - 24#64 := rfl
  rw [e1, e2] at s2
  rw [e1, s2] at s1
  rw [e0, s1]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 16#64) 8)]

omit [XHost] in
/-- The memory at the call of `lp_go`: the callee's cells and the frame. -/
theorem go_mem {x : NArgs} {S B L r a1 a2 a3 c bx b12 : BitVec 64} {g : BitVec 32} {aws : List (BitVec 64)}
    {h : Handle} {R : SepProp} :
    (a1 ↦₆₄ c) ∗ (a2 ↦₆₄ bx) ∗ (a3 ↦₆₄ b12) ∗ memRegion r 8 ∗ (NCells x S B L g aws r ∗ R) ⊢
    LpCells ⟨S, B, x.st, x.us, L, x.pv, x.A, aws, g, x.lo, x.lim, h⟩ aws r ∗
      ((a1 ↦₆₄ c) ∗ (a2 ↦₆₄ bx) ∗ (a3 ↦₆₄ b12) ∗ memRegion r 8 ∗ ((S + 928#64) ↦₆₄ x.A) ∗ R) := by
  simp only [LpCells, NCells]
  xent

omit [XHost] in
/-- The memory at the return of `all_lparams_defined` (after the pops): the callee's cells and the frame back into
the cells at the entry's `rsp` = `r + 24`. -/
theorem ret_mem {x : NArgs} {S B L r c bx b12 : BitVec 64} {g : BitVec 32} {aws0 aws : List (BitVec 64)}
    {h : Handle} {R : SepProp} (hlo : x.lo.toNat + 24 ≤ (r + 24#64).toNat) :
    LpCells ⟨S, B, x.st, x.us, L, x.pv, x.A, aws0, g, x.lo, x.lim, h⟩ aws r ∗
      (((r + 24#64) ↦₆₄ c) ∗ ((r + 16#64) ↦₆₄ bx) ∗ ((r + 8#64) ↦₆₄ b12) ∗ memRegion r 8 ∗
        ((S + 928#64) ↦₆₄ x.A) ∗ R) ⊢
    ((r + 24#64) ↦₆₄ c) ∗ (NCells x S B L g aws (r + 24#64) ∗ R) := by
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _))))) ?_
  have e8 : r + 24#64 - 8#64 = r + 16#64 := by bv_omega
  have e16 : r + 24#64 - 16#64 = r + 8#64 := by bv_omega
  have e24 : r + 24#64 - 24#64 = r := by bv_omega
  simp only [LpCells, NCells]
  rw [split3 hlo, e8, e16, e24]
  xent

omit [XHost] in
/-- The stack area below the three pushed words, split for the return cell of a call. -/
theorem split_call {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo ((r - 24#64).toNat - lo.toNat) =
      memRegion (r - 32#64) 8 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e24 : (r - 24#64).toNat = r.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e32 : (r - 32#64).toNat = r.toNat - 32 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ea : r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 := by bv_omega
  rw [memRegion_split_below (lo := lo) (r := r - 24#64) (n := 8) (by omega), ea, e24, e32]
  congr 2

omit [XHost] in
/-- The stack area below a frame's base `r`, split for the return cell of a call. -/
theorem split_call0 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (lo := lo) (r := r) (n := 8) h, e8]

omit [XHost] in
/-- The pad's cell given up as a region of 8 bytes. -/
theorem padW {X Y : SepProp} {a v : BitVec 64} : X ∗ ((a ↦₆₄ v) ∗ Y) ⊢ X ∗ (memRegion a 8 ∗ Y) :=
  SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.entails_refl _))

omit [XHost] in
/-- The memory at the return after a leaf call below the three pushed words: the three words and the call's
return cell back into the stack area of `allLPN`'s cells at the entry's `rsp` = `r`. -/
theorem ret_cells {x : NArgs} {S B L r v0 v1 v2 v3 : BitVec 64} {g : BitVec 32} {aws : List (BitVec 64)}
    {X : SepProp} (hlo : x.lo.toNat + 32 ≤ r.toNat) :
    (r ↦₆₄ v0) ∗ ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗ memRegion (r - 32#64) 8 ∗
      ((X86WP.Heap.pointsToWords32 B x.us) ∗ ConLecheX86.Prove.F9.pointsToWords32RO L x.pv ∗
        ((S + 56#64) ↦₆₄ x.lim) ∗ ((S + 532#64) ↦₃₂ g) ∗ ((S + 928#64) ↦₆₄ x.A) ∗ (x.A ↦₆₄* aws) ∗
        memRegion x.lo ((r - 32#64).toNat - x.lo.toNat) ∗ X) ⊢
    (r ↦₆₄ v0) ∗ (NCells x S B L g aws r ∗ X) := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))))) ?_
  simp only [NCells]
  rw [split3 (lo := x.lo) (r := r) (by omega), split_call (lo := x.lo) (r := r) (by omega)]
  xent

/-! ## The regions -/

set_option maxHeartbeats 1000000 in
theorem t_go {k : Nat} (hk : XInfixAt TopCode.codeTop k)
    (hlp : ∀ ans, (lpGoC ans).Meets 0 (Kraken.Labels.label! "lp_go"))
    (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (aws : List (BitVec 64))
    (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) :
    (topCuts2 x R ra t).Region (allLPU2.Outcome 0 x R ra t) (.go g aws D dw ws D2 dw2 ws2) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved4, hdf, hkept, hdiT, hsiT, hargs, hacc, hal16, hretT, hDp, hRinv, hD2p, hRinv2⟩, hl, hmo,
    hsg, hlive⟩ := hpre
  obtain ⟨hargsN, hRinv0, hRb, hRinv20, hRb2, hlo48⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  obtain ⟨hbp, h13, h14, h15⟩ := id hsaved4
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; bv_omega
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; bv_omega
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; bv_omega
  simp only [MidMem2]
  rw [← hsp, e1, e2, e0]
  simp only [NCells]
  rw [← h14, ← h15, ← hdiT]
  rw [← h14] at hrL hwG hr928
  rw [← h15] at hrB
  rw [← hdiT] at hrP
  obtain ⟨ve, hvE⟩ := Option.isSome_iff_exists.mp hve
  have hkind := ConLecheX86.Prove.F9.Lp.kind_of_viewE ⟨ve, hvE⟩
  have hRd : RdOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by omega)).1
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
    exact this
  have hR8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hRd.within (by bv_omega)
  have hR16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hRd.within (by bv_omega)
  have hR24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← e0]; exact hretT
  xrun hk
  generalize Flags.add (6291456#64) x.n.A = fl
  generalize hAb : x.n.A + 6291456#64 = Ab
  refine wpS_callLp (ans := ansN x.n) (Rq := fun _ _ => True)
    (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
      ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗ (RCells (s.regs.r14.toBitVec + rOff) D dw ws ∗
        (R2Cells (s.regs.r14.toBitVec + rOff) D2 dw2 ws2 ∗ R))) ?_ (hlp _)
    ⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.n.st, x.n.us, s.regs.rdi.toBitVec, x.n.pv, x.n.A, aws, g, x.n.lo,
      x.n.lim, t.regs.rsi.toBitVec.toNat⟩ aws ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_
  · xtgt
  ·
    xnormt
    refine SepProp.entails_trans ?_ go_mem
    simp only [NCells]
    xent
  · xnormt <;> rfl
  · xnormt <;> rfl
  · xnormt <;> exact hAb.symm
  · xnormt <;> rfl
  · xnormt <;> exact hsiT
  · exact hwf
  · exact har
  · exact hkind
  · exact hps
  · exact ConLecheX86.Prove.F9.Lp.lpAns_spec hwf.toWF
  · exact hl
  · exact hmo
  · exact hsg
  · exact hslack
  · exact hA
  · exact fun _ => trivial
  · exact hrB
  · exact hrP
  · exact hrL
  · exact hwG
  · exact hwA
  · xnormt
    omega
  · xnormt
    have := hsa.below (n := 32) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
    exact this
  · xnormt
    omega
  · xnormt <;> exact hdf
  ·
    intro s2 b aws' hb hrax2 hl' hm' hs' hlive'
    xnorm_at hrax2
    xrun hk
    xend
    have hm2 := SepProp.Satisfies.mono (ret_mem (x := x.n) (S := s.regs.r14.toBitVec) (B := s.regs.r15.toBitVec)
      (L := s.regs.rdi.toBitVec) (r := s.regs.rsp.toBitVec) (by rw [← e0]; omega)) hm
    rw [← e0, h14, h15, hdiT] at hm2
    refine u_ret2 g aws' D dw ws D2 dw2 ws2 b ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
      ⟨hl', hs', fun k hk hne => (hlive k hk hne).trans (hlive' k hk hne)⟩ hDp hD2p hRinv hRinv2
      (by rw [ConLecheX86.Prove.F9.Lp.allLPDefinedH_eq hwf.toWF ⟨ve, hvE⟩]; exact hb) ?_ hm2
    · xnormt
      rw [e0]
      bv_omega
    · xnormt <;> rfl
    · xnormt <;> rfl
    · xnormt <;> exact hbp
    · xnormt <;> rfl
    · xnormt <;> exact h13
    · xnormt <;> exact h14
    · xnormt <;> exact h15
    · xnormt <;> exact hkept.1
    · xnormt <;> exact hkept.2.1
    · xnormt <;> exact hkept.2.2.1
    · xnormt <;> exact hkept.2.2.2
    · xnormt
      rw [hrax2]
      cases b <;> rfl
  ·
    intro ra' a' s' hg hcl hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨GiveUpAt.trans hg ?_ ?_ ⟨?_, ?_, ?_, ?_⟩, hcl⟩,
      anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs hm'))))))⟩))
    · xnormt <;> exact h14
    · xnormt <;> exact h15
    · xnormt <;> exact hkept.1
    · xnormt <;> exact hkept.2.1
    · xnormt <;> exact hkept.2.2.1
    · xnormt <;> exact hkept.2.2.2

set_option maxHeartbeats 1000000 in
theorem t_base {k : Nat} (hk : XInfixAt TopCode.codeTop k) (hw : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) (D : List Handle) (dw : List (BitVec 32))
    (ws : List (BitVec 64)) (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) :
    (topCuts2 x R ra t).Region (allLPU2.Outcome 0 x R ra t) (.base D dw ws D2 dw2 ws2) := by
  xenter hk
  obtain ⟨hsp, hsaved4, hdf, hkept, hdiT, hsiT, hargs, hacc, hal16, hretT, hDp, hRinv, hD2p, hRinv2⟩ := hpre
  obtain ⟨hargsN, hRinv0, hRb, hRinv20, hRb2, hlo48⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  obtain ⟨hbp, h13, h14, h15⟩ := id hsaved4
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hc32 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 := by rw [hsp]; bv_omega
  have h32n : (t.regs.rsp.toBitVec - 32#64).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [MidMem2, NCells]
  rw [← h14, ← h15]
  rw [← h14] at hrL hwG hr928
  rw [← h15] at hrB
  xrun hk
  ·
    rename_i hc
    have hnc : x.n.gen.toNat + 1 < 2 ^ 32 := by simp only [decide_eq_false_iff_not] at hc; omega
    have hb := memo_bump hst hnc
    xcut (.go (x.n.gen + 1#32) x.n.aws D dw ws D2 dw2 ws2)
    · exact ⟨⟨hsp, hsaved4, hdf, hkept, hdiT, hsiT, hargs, hacc, hal16, hretT, hDp, hRinv, hD2p, hRinv2⟩, hml,
        hb.1 _ _ (by decide), hb.2.1, fun j hj _ => LiveFrom.bump hj hst hnc⟩
    · simp only [MidMem2, NCells]
      rw [← h14, ← h15]
      xsep hm
  ·
    have hwr := memo_wrap hml
    rw [split_call (lo := x.n.lo) (r := t.regs.rsp.toBitVec) (by omega)]
    xcallHe hw with (⟨x.n.aws, x.n.A, x.n.gen + 1#32⟩ : WrapArgs) (frame := Fw)
    case Fw =>
      exact (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.n.us) ∗
        ConLecheX86.Prove.F9.pointsToWords32RO t.regs.rdi.toBitVec x.n.pv ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.n.lim) ∗
        memRegion x.n.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.n.lo.toNat) ∗
        (RCells (s.regs.r14.toBitVec + rOff) D dw ws ∗ (R2Cells (s.regs.r14.toBitVec + rOff) D2 dw2 ws2 ∗ R))
    case hd => omega
    case hmem =>
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hc32, memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; rw [hsp]; bv_omega
    case hdf => exact hdf
    case hargs => exact ⟨hml, hA⟩
    case hacc =>
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hwA, hwG, hr928⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hc32]
      exact (hsa.below (n := 32) (by omega)).guard (by rw [h32n]; omega)
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨-, hdi', hsi', -, -, -, -⟩ := hres
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hc32, memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hdi' hsi'
      xcut (.go 1#32 (clearStamps x.n.aws) D dw ws D2 dw2 ws2)
      · exact ⟨⟨hsp, hsaved4, rfl, hkept, hdi'.trans hdiT, by rw [hsi']; exact hsiT, hargs, hacc, hal16, hretT,
          hDp, hRinv, hD2p, hRinv2⟩, (length_clearStamps _).trans hml, hwr.1 _ _ (by decide), hwr.2.1,
          fun j hj _ => LiveFrom.wrap hj hml⟩
      · simp only [MidMem2, NCells]
        rw [← h14, ← h15, split_call (lo := x.n.lo) (r := t.regs.rsp.toBitVec) (by omega)]
        xsep hm

set_option maxHeartbeats 1000000 in
theorem t_other {k : Nat} (hk : XInfixAt TopCode.codeTop k)
    (hgo2 : lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go"))
    (hsub2 : Sub.lpu2SubsetC.Meets 0 (Kraken.Labels.label! "lpu2_subset"))
    (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) (D : List Handle) (dw : List (BitVec 32))
    (ws : List (BitVec 64)) :
    (topCuts2 x R ra t).Region (allLPU2.Outcome 0 x R ra t) (.other D dw ws) := by
  xenter hk
  obtain ⟨hsp, hsaved4, hrbx, hr12, hdf, hkept, hargs, hacc, hal16, hretT, hDp, hRinv, hlpT⟩ := hpre
  obtain ⟨hargsN, hRinv0, hRb, hRinv20, hRb2, hlo48⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  obtain ⟨hbp, h13, h14, h15⟩ := id hsaved4
  obtain ⟨ve, hvE⟩ := Option.isSome_iff_exists.mp hve
  obtain ⟨wv, hwv, hkind⟩ := ConLecheX86.Prove.F9.Lp.kind_of_viewE ⟨ve, hvE⟩
  obtain ⟨Uf, hUf⟩ : ∃ Uf : Handle → Option (List Handle), Uf = usedN x.n.st := ⟨_, rfl⟩
  have hUs : ConLecheX86.Hand.Lp.UsedSpec x.n.st Uf := by rw [hUf]; exact usedN_spec hwf.toWF
  have hI : LpInvU x.n.st Uf D ws := by rw [hUf]; exact hRinv.2.2
  have hI2 : LpInv2 x.n.st Uf D x.D2 x.ws2 := by rw [hUf]; exact hRinv20.2.2.prefix1 hDp hRinv.2.2.nodup
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; bv_omega
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; bv_omega
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; bv_omega
  have e3 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; bv_omega
  have hsa8 : StackArea x.n.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
    exact this
  have hRd : RdOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by omega)).1
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
    exact this
  have hR8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hRd.within (by bv_omega)
  have hR16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hRd.within (by bv_omega)
  have hR24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← e0]; exact hretT
  have hrP' : RdOK s.regs.r12.toBitVec (4 * x.n.pv.length) := by rw [hr12]; exact hrP
  simp only [OMem]
  rw [← hsp, e1, e2, e0, ← hrbx]
  simp only [NCells]
  rw [← h14, ← h15]
  rw [← hrbx] at hwR hwT hwD2 hwS hRb2
  rw [← h14] at hrL hwG hr928
  rw [← h15] at hrB
  xrun hk
  refine wpS_callU2 (Rq := fun _ _ => True)
    (F := (s.regs.rsp.toBitVec ↦₆₄ t.regs.rsi.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
      ConLecheX86.Prove.F9.pointsToWords32RO t.regs.rdi.toBitVec x.n.pv ∗
      ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.n.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗
      (x.n.A ↦₆₄* x.n.aws) ∗ R)
    ?_ hgo2
    ⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.n.st, x.n.us, s.regs.rbx.toBitVec, Uf, D, dw, ws, x.D2, x.dw2,
      x.ws2, x.n.lo, x.n.lim, t.regs.rsi.toBitVec.toNat⟩
    ?_ ?_ trivial hrB hrL (RdOK.of_wr hwR) (RdOK.of_wr hwT) hwD2 hwS ?_ ?_ ?_ ?_ ?_ ?_
  · xtgt
  ·
    simp only [U2Cells]
    xent
  ·
    exact ⟨rfl, rfl, rfl, rfl, hwf, har, ⟨wv, hwv, hkind⟩, hlpT, hUs, hI, hRinv.1, hRinv.2.1, hI2, hRinv20.1,
      hRinv20.2.1, hlo48, hRb2⟩
  ·
    show x.n.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat
    omega
  ·
    exact hsa8
  ·
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    omega
  · exact hdf
  ·
    intro s3 D2' dw2' ws2' hpost
    obtain ⟨hD2p, hdict2', hlen2', hinv2'0, hclaim⟩ := hpost
    dsimp only at hD2p hinv2'0 hclaim
    have hinv2' : LpInv2 x.n.st (usedN x.n.st) D D2' ws2' := by rw [← hUf]; exact hinv2'0
    rw [afterCall_noMem_rax, afterCall_noMem_rdx] at hclaim
    xrun hk
    ·
      rename_i _ hmsb
      have hmsb' : s3.regs.rdx.toBitVec.getMsbD 0 = false := by
        rw [← BitVec.msb_eq_getMsbD_zero]; exact hmsb
      obtain ⟨N0, N1, N2, -, ha, hb2, -, -, -⟩ := hclaim hmsb'
      simp only [U2Cells, RCells, R2Cells, d2Off]
      rw [split_call0 (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by omega)]
      xcallHe hsub2 with (⟨s.regs.rbx.toBitVec, dw, D, dw2', D2', x.n.pv, s3.regs.rax.toBitVec,
          s3.regs.rdx.toBitVec⟩ : Sub.Args) (frame := Fs)
      case Fs =>
        exact (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.n.us) ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.n.lim) ∗
          ((s.regs.rbx.toBitVec + 256#64) ↦₃₂ BitVec.ofNat 32 D.length) ∗ ((s.regs.rbx.toBitVec + tOff) ↦₆₄* ws) ∗
          ((s.regs.rbx.toBitVec + c2Off) ↦₃₂ BitVec.ofNat 32 D2'.length) ∗
          ((s.regs.rbx.toBitVec + sOff) ↦₆₄* ws2') ∗
          memRegion x.n.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.n.lo.toNat) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.rsi.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.n.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗
          (x.n.A ↦₆₄* x.n.aws) ∗ R
      case hd => omega
      case hmem =>
        simp only [Sub.lpu2SubsetC, Sub.DCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hr12, memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; omega
      case hdf => rfl
      case hargs =>
        exact ⟨rfl, rfl, rfl, ⟨hI.length_le, hI.nodup, hRinv.1⟩, ⟨hinv2'.length_le, hinv2'.nodup, hdict2'⟩, hps,
          Sub.bits_lt_of_mask ha, Sub.bits_lt_of_mask hb2⟩
      case hacc =>
        simp only [Sub.lpu2SubsetC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨(RdOK.of_wr hwR).within (by simp), (RdOK.of_wr hwD2).within (by simp), hrP'⟩
      case hstk =>
        simp only [Reg64s.get64]
        exact hsa8.guard (slack := 0) (by rw [← e3]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s4 hres
        obtain ⟨⟨b, hb, hrax⟩, -⟩ := hres
        rw [afterCall_noMem_rax] at hrax
        dsimp only at hb
        obtain ⟨N, hN, hiff⟩ := Sub.maskIn2_iff_subset hclaim hmsb' (names x.n.pv)
        rw [hUf] at hN
        have h1 : b = true ↔ ∀ n ∈ N, n ∈ names x.n.pv := hb.trans hiff
        have hans : allLPDefinedH x.n.st (names x.n.pv) t.regs.rsi.toBitVec.toNat = some b := by
          rw [allLP_of_usedN hvE hN]
          congr 1
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_iff, h1]
          simp only [List.contains_iff_mem]
        simp only [Sub.lpu2SubsetC, Sub.DCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hr12, memRegion_zero, SepProp.emp_sepConj]
        xrun hk
        xend
        refine u_ret2 x.n.gen x.n.aws D dw ws D2' dw2' ws2' b ?_ rfl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ Kept.intro
          ⟨hml, hst, fun j _ _ => LiveFrom.refl j _ _⟩ hDp hD2p hRinv ⟨hdict2', hlen2', hinv2'⟩ hans hrax ?_
        · xnormt
          rw [e0]
          bv_omega
        · xnormt <;> rfl
        · xnormt <;> exact hbp
        · xnormt <;> rfl
        · xnormt <;> exact h13
        · xnormt <;> exact h14
        · xnormt <;> exact h15
        · refine Satisfies.mono (ret_cells (x := x.n) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.r12.toBitVec)
            (v3 := t.regs.rsi.toBitVec) (by omega)) ?_
          rw [← hsp, e1, e2, e3, e0, ← hrbx, ← h14, ← h15]
          simp only [RCells, R2Cells, d2Off]
          xsep hm
    ·
      xcut (.base D dw ws D2' dw2' ws2')
      · exact ⟨hsp, ⟨hbp, h13, h14, h15⟩, rfl, Kept.intro, hr12, rfl, hargs, hacc, hal16, hretT, hDp, hRinv,
          hD2p, ⟨hdict2', hlen2', hinv2'⟩⟩
      · have hm2 := SepProp.Satisfies.mono padW hm
        simp only [MidMem2, NCells, U2Cells] at hm2 ⊢
        rw [← hsp, e1, e2, e0, ← hrbx, ← h14, ← h15]
        xsep hm2
  ·
    intro ra' a' s' hg hcl hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨GiveUpAt.trans hg ?_ ?_ Kept.intro, hcl⟩,
      anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs hm')))))))⟩))
    · xnormt <;> exact h14
    · xnormt <;> exact h15

set_option maxHeartbeats 1000000 in
theorem t_entry {k : Nat} (hk : XInfixAt TopCode.codeTop k)
    (hset : lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set"))
    (hsub : Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset"))
    (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) :
    (topCuts2 x R ra t).Region (allLPU2.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargs, hacc, hal16, hretT⟩ := hpre
  have hspb : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hregs]
  have h14 : s.regs.r14 = t.regs.r14 := by rw [hregs]
  have h15 : s.regs.r15 = t.regs.r15 := by rw [hregs]
  have hdi : s.regs.rdi = t.regs.rdi := by rw [hregs]
  have hsi : s.regs.rsi = t.regs.rsi := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hargsN, hRinv0, hRb, hRinv20, hRb2, hlo48⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  obtain ⟨ve, hvE⟩ := Option.isSome_iff_exists.mp hve
  have hnode := ConLecheX86.Prove.F9.Lp.node_of_viewE hvE
  have hlive := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hnode
  have he32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by simp only [Handle] at *; omega
  rw [show allLPU2.pre x t.noMem = TCells2 x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec x.n.gen
    x.n.aws x.D x.dw x.ws x.D2 x.dw2 x.ws2 t.regs.rsp.toBitVec from rfl]
  simp only [TCells2, TCells, NCells]
  rw [← h14, ← h15, ← hdi, ← hspb]
  rw [← h14] at hrL hwG hr928 hwR hwT hRb
  rw [← h15] at hrB
  rw [← hdi] at hrP
  rw [← hspb] at hsa hlo hal16
  rw [split3 (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by omega)]
  have hW : WrOK (s.regs.rsp.toBitVec - 24#64) 32 := (StackArea.guard (slack := 24) hsa (by omega)).2
  have hsiN : s.regs.rsi.toBitVec.toNat = t.regs.rsi.toBitVec.toNat := by rw [hsi]
  have hz : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = s.regs.rsi.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  have hlp : (x.n.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 512#32 = 0#32) ↔
      x.n.st.hasLP t.regs.rsi.toBitVec.toNat = false := by
    rw [hsiN]; exact ConLecheX86.F2.Prove.F9.Lp.rd_lp2 har hnode
  have hh : s.regs.rsi.toBitVec.toNat < x.n.us.length := by
    rw [hsiN]; simp only [Handle] at hlive; omega
  obtain ⟨hbx, hbp, h12, h13, -, -⟩ := id hsaved
  have hal16t : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hspb]; exact hal16
  have hs24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hs32 : s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
  have hc8 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
  have h32n : (s.regs.rsp.toBitVec - 32#64).toNat = s.regs.rsp.toBitVec.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  xstep 2
  rw [hz]
  xrun hk
  ·
    rename_i _ hc
    have hlpT : x.n.st.hasLP t.regs.rsi.toBitVec.toNat = true := by
      cases h : x.n.st.hasLP t.regs.rsi.toBitVec.toNat
      · have h1 := hlp.mpr h
        have h2 : ¬ (x.n.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 512#32 = 0#32) := by simpa using hc
        exact absurd h1 h2
      · rfl
    obtain ⟨wv, hwv, hkind⟩ := ConLecheX86.Prove.F9.Lp.kind_of_viewE ⟨ve, hvE⟩
    obtain ⟨Uf, hUf⟩ : ∃ Uf : Handle → Option (List Handle), Uf = usedN x.n.st := ⟨_, rfl⟩
    have hUs : ConLecheX86.Hand.Lp.UsedSpec x.n.st Uf := by rw [hUf]; exact usedN_spec hwf.toWF
    have hI0 : LpInvU x.n.st Uf x.D x.ws := by rw [hUf]; exact hRinv0.2.2
    generalize Flags.sub (s.regs.rsp.toBitVec - 16#64) 8#64 = fl
    have hRbe : s.regs.r14.toBitVec + rOff = s.regs.r14.toBitVec + 276824064#64 := rfl
    rw [hRbe] at hwR hwT hRb ⊢
    generalize hRbE : s.regs.r14.toBitVec + 276824064#64 = Rb at hwR hwT hRb ⊢
    refine wpS_callU (Rq := fun y _ => y.st.hasLP y.h = true ∧ True)
      (F := ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ConLecheX86.Prove.F9.pointsToWords32RO s.regs.rdi.toBitVec x.n.pv ∗
        ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.n.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗
        (x.n.A ↦₆₄* x.n.aws) ∗ R2Cells Rb x.D2 x.dw2 x.ws2 ∗ R)
      ?_ hset
      ⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.n.st, x.n.us, Rb, Uf, x.D,
        x.dw, x.ws, x.n.lo, x.n.lim, t.regs.rsi.toBitVec.toNat⟩
      ?_ ?_ ⟨hlpT, trivial⟩ hrB hrL hwR hwT ?_ ?_ ?_ hdf ?_ ?_
    · xtgt
    ·
      simp only [UCells]
      xent
    ·
      refine ⟨rfl, rfl, rfl, hsiN, hwf, har, ⟨wv, hwv, hkind⟩, hUs, hI0, hRinv0.1,
        hRinv0.2.1, hslack, hRb⟩
    ·
      show x.n.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat
      omega
    ·
      show StackArea x.n.lo (s.regs.rsp.toBitVec - 24#64 - 8#64)
      rw [hs32]
      exact hsa.below (n := 32) (by omega)
    ·
      show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      omega
    ·
      intro s' D' dw' ws' hpost
      obtain ⟨hDp, hdict', hlen', hinv0', hclaim⟩ := hpost
      dsimp only at hinv0'
      have hinv' : LpInvU x.n.st (usedN x.n.st) D' ws' := by rw [← hUf]; exact hinv0'
      xrun hk
      ·
        xcut (.other D' dw' ws')
        · exact ⟨by rw [hspb], ⟨hbp, h13, h14, h15⟩, by rw [← hRbE, h14], hdi, rfl, Kept.intro, hargs, hacc,
            hal16t, hretT, hDp, ⟨hdict', hlen', hinv'⟩, hlpT⟩
        · simp only [OMem, NCells, UCells] at hm ⊢
          rw [← hRbE] at hm
          rw [← h14, ← h15, ← hdi, ← hspb, ← hbx, ← h12, ← hsi, hRbe]
          xsep hm
      ·
        rename_i _ hmsb
        have hmsb' : s'.regs.rax.toBitVec.getMsbD 0 = false := by rw [← BitVec.msb_eq_getMsbD_zero]; exact hmsb
        rw [afterCall_noMem_rax] at hclaim
        dsimp only at hclaim
        rw [hUf] at hclaim
        obtain ⟨N, hN, hmN, hND⟩ := hclaim hmsb'
        simp only [UCells, RCells]
        rw [split_call (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by omega)]
        xcallHe hsub with (⟨Rb, dw', D', x.n.pv, s'.regs.rax.toBitVec⟩ : Lpu.Sub.Args)
          (frame := Fs)
        case Fs =>
          exact (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.n.us) ∗
            ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.n.lim) ∗ ((Rb + tOff) ↦₆₄* ws') ∗
            memRegion x.n.lo ((s.regs.rsp.toBitVec - 32#64).toNat - x.n.lo.toNat) ∗
            ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
            ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.n.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗
            (x.n.A ↦₆₄* x.n.aws) ∗ R2Cells Rb x.D2 x.dw2 x.ws2 ∗ R
        case hd => omega
        case hmem =>
          simp only [Lpu.Sub.lpuSubsetC, Lpu.Sub.DCells, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          rw [hc8, memRegion_zero, SepProp.emp_sepConj]
          xent
        case hal => xnormt; omega
        case hdf => rfl
        case hargs =>
          exact ⟨rfl, rfl, ⟨hinv'.length_le, hinv'.nodup, hdict'⟩, hps⟩
        case hacc =>
          simp only [Lpu.Sub.lpuSubsetC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨by xacc, hrP⟩
        case hstk =>
          simp only [Reg64s.get64]
          rw [hc8]
          exact (hsa.below (n := 32) (by omega)).guard (by rw [h32n]; omega)
        case hend => intro _ _ _ h; exact h.elim
        case hret =>
          intro s2 hres
          obtain ⟨⟨b, hb, hrax⟩, -⟩ := hres
          rw [afterCall_noMem_rax] at hrax
          dsimp only at hb
          have h1 : b = true ↔ ∀ n ∈ N, n ∈ names x.n.pv := hb.trans (Lpu.Sub.maskIn_iff_subset hmN hND)
          have hans : allLPDefinedH x.n.st (names x.n.pv) t.regs.rsi.toBitVec.toNat = some b := by
            rw [allLP_of_usedN hvE hN]
            congr 1
            apply Bool.eq_iff_iff.mpr
            rw [decide_eq_true_iff, h1]
            simp only [List.contains_iff_mem]
          simp only [Lpu.Sub.lpuSubsetC, Lpu.Sub.DCells, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          rw [hc8, memRegion_zero, SepProp.emp_sepConj]
          xrun hk
          xend
          refine u_ret2 x.n.gen x.n.aws D' dw' ws' x.D2 x.dw2 x.ws2 b ?_ rfl ⟨hbx, hbp, h12, h13, h14, h15⟩
            Kept.intro ⟨hml, hst, fun j _ _ => LiveFrom.refl j _ _⟩ hDp (List.prefix_refl _)
            ⟨hdict', hlen', hinv'⟩
            ⟨hRinv20.1, hRinv20.2.1, hRinv20.2.2.prefix1 hDp hinv'.nodup⟩ hans hrax ?_
          · rw [← hspb]
          · have hm2 := Satisfies.mono (SepProp.sepConj_mono_right <| SepProp.sepConj_mono_right <|
              SepProp.sepConj_mono_right <| SepProp.sepConj_mono_right <| SepProp.sepConj_mono_right <|
              SepProp.sepConj_mono_right <| SepProp.sepConj_mono (pointsTo64_memRegion _ _) <|
              SepProp.sepConj_mono (pointsTo64_memRegion _ _) <|
              SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)) hm
            rw [← hRbE] at hm2
            simp only [NCells, RCells]
            rw [← h14, ← h15, ← hdi, ← hspb, split3 (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by omega),
              split_call (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by omega), hRbe]
            xsep hm2
    ·
      intro ra' a' s' hg hcl hm'
      refine Runs.done (Or.inl (Or.inr ⟨⟨GiveUpAt.trans hg ?_ ?_ Kept.intro, hcl⟩,
        anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs hm'))))))))⟩))
      · xnormt <;> exact h14
      · xnormt <;> exact h15
  ·
    rename_i hc
    xend
    refine u_ret2 x.n.gen x.n.aws x.D x.dw x.ws x.D2 x.dw2 x.ws2 true ?_ hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨hml, hst, fun j _ _ => LiveFrom.refl j _ _⟩ (List.prefix_refl _) (List.prefix_refl _) hRinv0 hRinv20
      (by rw [ConLecheX86.Prove.F9.Lp.allLPDefinedH_eq hwf.toWF ⟨ve, hvE⟩]
          exact ConLecheX86.Prove.F9.Lp.lpAns_cut_e hnode (hlp.1 hc)) rfl ?_
    · rw [← hspb]
    · simp only [NCells]
      rw [← h14, ← h15, ← hdi, ← hspb, split3 (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by omega)]
      xsep hm

/-! ## The function meets `allLPU2` -/

/-- **`all_lparams_defined` meets `allLPU2`** at every placement `k` of its code, given the contracts of
`walk_wrap`, of `lp_go` at every answer function, of `lpu_go_set`, `lpu_subset`, `lpu2_go` and `lpu2_subset`. -/
theorem allLPU2_meets_code {k : Nat} (hk : XInfixAt TopCode.codeTop k)
    (hw : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hlp : ∀ ans, (lpGoC ans).Meets 0 (Kraken.Labels.label! "lp_go"))
    (hset : lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set"))
    (hsub : Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset"))
    (hgo2 : lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go"))
    (hsub2 : Sub.lpu2SubsetC.Meets 0 (Kraken.Labels.label! "lpu2_subset")) :
    allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (topCuts2 x R ra t).runs_label (fun
    | .entry => t_entry hk hset hsub x R ra t
    | .other D dw ws => t_other hk hgo2 hsub2 x R ra t D dw ws
    | .base D dw ws D2 dw2 ws2 => t_base hk hw x R ra t D dw ws D2 dw2 ws2
    | .go g aws D dw ws D2 dw2 ws2 => t_go hk hlp x R ra t g aws D dw ws D2 dw2 ws2)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal, hstk.ret (by decide)⟩ hmem

/-- **`all_lparams_defined` meets `allLPU2`** at every placement `k` of the reader's text of its file, given the
same callee contracts. -/
theorem allLPU2_meets_of {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.all_lparams_defined k)
    (hw : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hlp : ∀ ans, (lpGoC ans).Meets 0 (Kraken.Labels.label! "lp_go"))
    (hset : lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set"))
    (hsub : Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset"))
    (hgo2 : lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go"))
    (hsub2 : Sub.lpu2SubsetC.Meets 0 (Kraken.Labels.label! "lpu2_subset")) :
    allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined") := by
  rw [TopCode.code_eq_text] at hk
  exact allLPU2_meets_code hk.append_left.append_left hw hlp hset hsub hgo2 hsub2

end ConLecheX86.Hand.Prove.Lpu2.Top
