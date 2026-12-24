import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.F2.Prove.F9.ArmsCode2
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmX193R
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.ArmsByteR
import ConLecheX86.Hand.F2.Prove.F9.ArmsReadR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.Hand.F2.Prove.F9.FlagC
import ConLecheX86.Hand.F2.Prove.F9.NamesPassC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of kindC KArgs RecArgs room Cells StackCells AccD DeclShape)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt DeclAt CVAt LpsAt declTag)
open ConLecheX86.Prove.F9.ArmX (withTbl withRO_outcome withTbl_pre)
open ConLecheX86.F2.Prove.F9.ArmX (armXCR)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells TblX TblAcc)
open ConLecheX86.F2.Prove.F9.PinsC (natOpXCR divModXCR amXCR natOpSigR natOpMR divModSigR divModMR)

namespace ConLecheX86.F2.Prove.F9.Arms.DTO
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

/-- `movzbl 20(..)` then `andl $31`: the flag number of the name node's word 2. -/
theorem flag_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 32)) &&& 31#32).toNat = flagNum w := by
  simp only [flagNum, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  rw [show (31 : Nat) % 2 ^ 32 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  lia

/-- A narrow load inside a 64-bit cell, at an address given by an equation, with the value as a shift. -/
theorem rd64at {P F : SepProp} {a ea v : BitVec 64} (off : Nat) (w : Width) (h : P ⊢ (a ↦₆₄ v) ∗ F)
    (hoff : off + w.bytes ≤ 8) (hea : a + BitVec.ofNat 64 off = ea) :
    MemRd (Satisfies P) ea w ((v >>> (8 * off)).setWidth w.bits) := by
  subst hea
  have := MemRd.of_pts64_at (off := off) h hoff
  rwa [wordOfBytes_bytesW64 _ _ _ hoff] at this

/-- A load whose fact the proof supplies: `xstep` takes it from the context (by `assumption`). -/
theorem wpS_rd [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} (a : BitVec 64) (w : Width) (v : w.type) (hr : MemRd (Satisfies P) a w v)
    (h : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := h hr

/-- A WP judgement over the memories of `P` may use one of them (a satisfiable frame of the cells). -/
theorem wpS_mem [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} (h : ∀ m, Satisfies P m → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) :=
  fun m hm => h m hm m hm

/-- `andl $31` then `cmpl $c`: the flag number against `c`. -/
theorem flag_ult (w : BitVec 64) (c : BitVec 32) :
    BitVec.ult (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 32)) &&& 31#32) c = true ↔ flagNum w < c.toNat := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, flag_toNat]

theorem flag_ge {w : BitVec 64} {c : BitVec 32}
    (h : BitVec.ult (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 32)) &&& 31#32) c = false) :
    c.toNat ≤ flagNum w := by
  refine Nat.le_of_not_lt (fun h' => ?_)
  rw [(flag_ult w c).mpr h'] at h
  exact Bool.noConfusion h

theorem flag_lt' {w : BitVec 64} {c : BitVec 32}
    (h : BitVec.ult (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 32)) &&& 31#32) c = true) :
    flagNum w < c.toNat := (flag_ult w c).mp h

/-! ## The model side -/

/-- `liftC` changes only the core's state. -/
theorem liftC_ok {C : CoreI} {α : Type} {m : WM C.CS α} {σ σ' : DS C} {a : α}
    (h : liftC C m σ = .ok (a, σ')) : ∃ c', σ' = { σ with core := c' } := by
  unfold liftC at h
  split at h
  · rename_i a' c' _
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨c', h.2.symm⟩
  · cases h

theorem liftC_wk {C : CoreI} {α : Type} {m : WM C.CS α} {σ σ' : DS C} {a : α}
    (h : liftC C m σ = .ok (a, σ')) : σ'.wk = σ.wk ∧ σ'.env = σ.env ∧ σ'.pins = σ.pins := by
  obtain ⟨c', rfl⟩ := liftC_ok h
  exact ⟨rfl, rfl, rfl⟩

/-- `pinC` changes only the core's state and the pin state. -/
theorem pinC_wk {C : CoreI} {m : WM C.CS Pins.PinSt} {σ σ' : DS C} {a : Unit}
    (h : pinC C m σ = .ok (a, σ')) : σ'.wk = σ.wk ∧ σ'.env = σ.env ∧ σ'.pins = σ.pins := by
  unfold pinC at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- The DEF arm's model, step by step. -/
theorem defnM_of {C : CoreI} {K : ColdI C} {cv : CValH} {v : Handle} {h : ReducibilityHint}
    {σ σ1 σ2 σ3 σ4 σ5 σ6 σ7 : DS C}
    (h1 : checkConstantValMR C K cv true false false σ = .ok ((), σ1))
    (h2 : valueMR C K cv v σ1 = .ok ((), σ2))
    (h3 : (if natOpNamesH σ2.wk cv.name then
        liftC C (K.natOpArmH σ2.wk (EnvV.ofT σ2.env σ2.wk) (.defnInfo cv v h)) σ2 else .ok ((), σ2)) = .ok ((), σ3))
    (h4 : (if byteOpNamesH σ3.wk cv.name then
        liftC C (K.byteOpArmH σ3.wk (EnvV.ofT σ2.env σ2.wk) (.defnInfo cv v h)) σ3 else .ok ((), σ3)) = .ok ((), σ4))
    (h5 : (if natDivModNamesH σ4.wk cv.name then
        pinC C (K.divModPinH σ4.pins σ4.pst σ4.inl σ4.wk (EnvV.ofT σ2.env σ2.wk) (.defnInfo cv v h)) σ4
        else .ok ((), σ4)) =
          .ok ((), σ5))
    (h6 : (if ofListGateNamesH σ5.wk cv.name then
        pinC C (K.ofListGateH σ5.pins σ5.pst σ5.inl σ5.wk (EnvV.ofT σ2.env σ2.wk) (.defnInfo cv v h)) σ5
        else .ok ((), σ5)) =
          .ok ((), σ6))
    (h7 : installH C (.defnInfo cv v h) σ6 = .ok ((), σ7)) :
    defnMR C K cv v h σ = .ok ((), σ7) := by
  unfold defnMR
  simp only [h1, h2, h3, h4, h5, h6, h7]

/-- What the flag number excludes, as the values of the four name tests. -/
theorem flag_off {wk : Wk} {n : Handle} {w : BitVec 64} (h : NFlagOK wk n w) :
    (¬ (8 ≤ flagNum w ∧ flagNum w < 15) → natOpNamesH wk n = false) ∧
    (¬ (15 ≤ flagNum w ∧ flagNum w < 23) → natDivModNamesH wk n = false) ∧
    (¬ (23 ≤ flagNum w ∧ flagNum w < 26) → byteOpNamesH wk n = false) ∧
    (¬ 26 ≤ flagNum w → ofListGateNamesH wk n = false) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_⟩ <;> apply Bool.eq_false_iff.2 <;> intro he
  · exact hn (h1.1 he)
  · exact hn (h2.1 he)
  · exact hn (h3.1 he)
  · exact hn (h4.1 he)

/-- The flag number less 23, as the text computes it. -/
theorem flag_sub {w : BitVec 64} (h : 23 ≤ flagNum w) :
    ((BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 32)) &&& 31#32) - 23#32).toNat = flagNum w - 23 := by
  have h32 : flagNum w < 32 := Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_sub, flag_toNat]
  simp only [BitVec.toNat_ofNat]
  lia

/-- The OPQ arm's model, step by step. -/
theorem opaqueM_of {C : CoreI} {K : ColdI C} {cv : CValH} {v : Handle} {σ σ1 σ2 σ3 σ4 : DS C}
    (h1 : checkConstantValMR C K cv false true false σ = .ok ((), σ1))
    (h2 : valueMR C K cv v σ1 = .ok ((), σ2))
    (h3 : (if reduceOpNamesH σ2.wk cv.name then
        liftC C (K.reducePinH σ2.wk (EnvV.ofT σ2.env σ2.wk) (.axiomInfo cv) v) σ2 else .ok ((), σ2)) = .ok ((), σ3))
    (h4 : installH C (.axiomInfo cv) σ3 = .ok ((), σ4)) :
    opaqueMR C K cv v σ = .ok ((), σ4) := by
  unfold opaqueMR
  simp only [h1, h2, h3, h4]

theorem reduceOp_iff (wk : Wk) (h : Handle) :
    reduceOpNamesH wk h = true ↔ h = wk.get .reduceNatName ∨ h = wk.get .reduceBoolName := by
  simp [reduceOpNamesH, nameIn, nameIs, WkN.reduceOpNames]

/-! ## The frame: four pushes and a pad below the return cell, the callees' return slot below them -/

theorem region48 (r : BitVec 64) :
    memRegion (r - 48#64) 48 = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (48 : Nat) = 8 + (8 + (8 + (8 + (8 + 8)))) from rfl,
    memRegion_split _ 8 _ (by decide), memRegion_split _ 8 _ (by decide), memRegion_split _ 8 _ (by decide),
    memRegion_split _ 8 _ (by decide), memRegion_split _ 8 8 (by decide)]
  have e1 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

variable [XHost] (A : ArmsIR)

/-- The post of an arm, opened (`kindC`'s, by `rfl`). -/
theorem post_eq {tag : Nat} (x : KArgs A.toIface) (t st : MachineData) :
    (armCR A tag).post x t st = (∃∗ p : DS A.C × A.G, ⌜A.P.kind x.r x.σ = .ok ((), p.1) ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
      (ACellsR A x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) := rfl

/-- **A return** of an arm: the model's `kind r σ = .ok ((), σ')` and a grown layout, the cells of the new state and
the stack area as at the entry, the frame `R`. -/
theorem kind_ret {tag : Nat} {x : KArgs A.toIface} {R : SepProp} {ra : Int64} {t st : MachineData}
    {σ' : DS A.C} {g' : A.G}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : A.P.kind x.r x.σ = .ok ((), σ')) (hg : A.Grows x.σ x.g σ' g')
    (hmem : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((ACellsR A x.S x.B x.d σ' g' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (armCR A tag).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono ?_ hmem
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj]
  refine sepConj_mono_left ?_
  rw [post_eq]
  refine entails_trans ?_ (sepExists_intro (σ', g'))
  exact pure_intro ⟨hm, hg⟩

theorem kind_retX {tag : Nat} {x : KArgs A.toIface} {R : SepProp} {ra : Int64} {t st : MachineData}
    {σ' : DS A.C} {g' : A.G}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : A.P.kind x.r x.σ = .ok ((), σ')) (hg : A.Grows x.σ x.g σ' g')
    (hmem : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((ACellsR A x.S x.B x.d σ' g' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
        (NatOpTblCells ∗ R))) :
    (armXCR A tag).Outcome 0 x R ra t ⟨st, ra⟩ :=
  withRO_outcome (kind_ret A (R := NatOpTblCells ∗ R) hrsp hdf hsaved hkept hm hg hmem)

theorem pre_eq {tag : Nat} (x : KArgs A.toIface) (t : MachineData) :
    (armCR A tag).pre x t = (DeclCells x.S x.d ∗ A.V x.S x.B x.σ x.g) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) := rfl

/-- The pre of an arm that holds the lent table (`armXC`), opened: `pre_eq`'s cells with `nat_op_tbl`'s. -/
theorem preX_eq {tag : Nat} (x : KArgs A.toIface) (t : MachineData) :
    (armXCR A tag).pre x t = ((DeclCells x.S x.d ∗ A.V x.S x.B x.σ x.g) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ NatOpTblCells := rfl

/-! ## `check_defn_val` -/

namespace Defn

set_option hygiene false in
macro "defn_tail " p:term ", " hlv:term ", " hlo:term ", " hfr:term ", " hdd:term ", " mdl:term ", " gr:term : tactic => `(tactic| (
  xcallHe hI with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, ($p).1, ($p).2, lo, ⟨kk, .defnDecl cv v hh⟩⟩ :
      AArgsR A RecK) (frame := F5)
  case hd => decide
  case hmem =>
    simp only [installCR, amCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; bv_omega
  case hdf => rfl
  case hargs =>
    simp only [installCR, amCR, regsDR, RecOKR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨trivial, trivial, ⟨⟨trivial, hk32, hkn, hshape0, hrec0, $hlv⟩, rfl, $hfr, $hdd⟩, $hlo,
      by simp only [calleeNeed]; omega⟩
  case hacc =>
    simp only [installCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s5 _
    simp only [installCR, amCR]
    refine wpS_open2 (fun u5 p5 hp => ?_)
    obtain ⟨hm5, -, hg5⟩ := hp
    obtain ⟨⟩ := u5
    xrun hk
    xend
    refine kind_retX A (x := ⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, σ, g, kk, .defnDecl cv v hh, lo⟩)
      (σ' := p5.1) (g' := p5.2) ?hrsp ?hdf ?hsv ?hkp ?hmdl ?hgr ?hmem
    case hrsp => show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    case hdf => rfl
    case hsv => exact hsaved
    case hkp => exact hkept
    case hmdl => exact $mdl
    case hgr => exact $gr
    case hmem =>
      rw [← hsp, stack_split lo s.regs.rsp.toBitVec 48 (by omega), region48]
      have h1 := Satisfies.mono (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))
        (show m ⊨ (((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s0.regs.rax.toBitVec) ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec)) ∗
          (memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (ACellsR A s.regs.r14.toBitVec s.regs.r15.toBitVec d p5.1 p5.2 ∗
            memRegion lo ((s.regs.rsp.toBitVec - 48#64).toNat - lo.toNat)) ∗ (NatOpTblCells ∗ R)) from by (try simp only [TblX, ACellsR, DeclCells] at hm); simp only [ACellsR, DeclCells]; xsep hm)
      simp only [ACellsR, DeclCells] at h1 ⊢
      xsep h1))

def code : Program := ConLecheX86.F2.Prove.F9.Arms.Code.b_check_defn_val ++
  ConLecheX86.F2.Prove.F9.Arms.Code.b_check_defn_val__divmod ++
  ConLecheX86.F2.Prove.F9.Arms.Code.b_check_defn_val__byteop ++
  ConLecheX86.F2.Prove.F9.Arms.Code.b_check_defn_val__oflist ++
  ConLecheX86.F2.Prove.F9.Arms.Code.b_check_defn_val__install

inductive Cut | entry

def cuts (x : KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "check_defn_val"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (armXCR A 2).args x s ∧ (armXCR A 2).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((armXCR A 2).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hN : (namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass"))
    (hC : (ccvCK A).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hV : (vcK A).Meets 0 (Kraken.Labels.label! "value_check"))
    (hO : (natOpXCR A).Meets 0 (Kraken.Labels.label! "nat_op_certify"))
    (hBy : (byteOpCR A A.K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify"))
    (hD : (divModXCR A).Meets 0 (Kraken.Labels.label! "div_mod_pin"))
    (hG : (ofListCR A).Meets 0 (Kraken.Labels.label! "of_list_gate"))
    (hI : (installCR A 2).Meets 0 (Kraken.Labels.label! "env_install_defn"))
    (x : KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts A x R ra t).Region ((armXCR A 2).Outcome 0 x R ra t) .entry := by
  rcases x with ⟨S, B, d, σ, g, kk, r, lo⟩
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi, hkn, hk32, hshape, ⟨hrec, hown⟩, hRL, hlo, hneed, hcurOK⟩, htag⟩,
    ⟨⟨⟨hacc, hdacc⟩, hsa⟩, hta⟩⟩ := hpre
  have hlive := rl_liveR A hRL
  have htg : declTag r = 2 := htag 2 rfl
  cases r <;> simp only [declTag] at htg <;> (try lia)
  rename_i cv v hh
  have hdn : ((A.C.store σ.core).decNs cv.lps).isSome :=
    decD_lps (A.rl_dec hRL) (Or.inr (Or.inl ⟨v, hh, rfl⟩))
  dsimp only at hdi hkn hk32 hshape hneed hsa hdacc hacc hrec hlive hlo
  subst h14 h15
  change RecAt d.dw d.bw d.top kk (.defnDecl cv v hh) at hrec
  change RecLiveR A σ (.defnDecl cv v hh) at hlive
  change A.LoOK g lo at hlo
  change A.Acc _ _ at hacc
  have hrec0 := hrec
  obtain ⟨hw0, ⟨hname, hlps, hty⟩, hval, hw3⟩ := hrec
  obtain ⟨⟨hlvn, hlvt⟩, hlvv, hdv⟩ := hlive
  rw [preX_eq]
  simp only [DeclCells] at ⊢
  change lo.toNat + 4096 ≤ s.regs.rsp.toBitVec.toNat at hneed
  rw [← hsp]
  rw [stack_split lo s.regs.rsp.toBitVec 48 (by lia), region48]
  have hshape0 := hshape
  obtain ⟨hncap, hdwl, hcap⟩ := hshape
  obtain ⟨hwS, hwD, hwB⟩ := hdacc
  have hst : StackAt 48 s.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd48, hwr48⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw40 : WrOK (s.regs.rsp.toBitVec - 40#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hnm := A.live_lt hlvn.1
  have hvl := A.live_lt hlvv
  have htl := A.live_lt hlvt.1
  have hz : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 kk := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hsh : BitVec.ofNat 64 kk <<< 5 = BitVec.ofNat 64 (32 * kk) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; lia
  xstep 10
  rw [hz, hsh]
  xrun hk
  have hk4 : 4 * kk + 3 < d.dw.length := by lia
  have e0w : (BitVec.ofNat 64 (32 * kk)).toNat / 8 = 4 * kk := by
    simp only [BitVec.toNat_ofNat]; lia
  have e8 : (BitVec.ofNat 64 (32 * kk) + 8#64).toNat / 8 = 4 * kk + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e16 : (BitVec.ofNat 64 (32 * kk) + 16#64).toNat / 8 = 4 * kk + 2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e12a : ((BitVec.ofNat 64 (32 * kk)).toNat + 12) / 8 = 4 * kk + 1 := by
    simp only [BitVec.toNat_ofNat]; lia
  have e12b : ((BitVec.ofNat 64 (32 * kk)).toNat + 12) % 8 = 4 := by
    simp only [BitVec.toNat_ofNat]; lia
  have e20a : ((BitVec.ofNat 64 (32 * kk)).toNat + 20) / 8 = 4 * kk + 2 := by
    simp only [BitVec.toNat_ofNat]; lia
  have e20b : ((BitVec.ofNat 64 (32 * kk)).toNat + 20) % 8 = 4 := by
    simp only [BitVec.toNat_ofNat]; lia
  simp only [e0w, e8, e16, e12a, e12b, e20a, e20b]
  have hL : d.bb + BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64 >>> (8 * 4))) <<< 3 =
      d.bb + BitVec.ofNat 64 (8 * ((d.dw.getD (4 * kk + 1) 0#64).toNat / 2 ^ 32)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h1 := hi32_toNat (d.dw.getD (4 * kk + 1) 0#64)
    have h2 := (d.dw.getD (4 * kk + 1) 0#64).isLt
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at h1 ⊢
    rw [Nat.mod_eq_of_lt (a := (d.dw.getD (4 * kk + 1) 0#64 >>> (8 * 4)).toNat % 2 ^ 32) (by lia), h1]
    lia
  rw [hL]
  have hnameW : (BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64))).toNat = cv.name := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]; exact hname
  have htyW : (BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 2) 0#64))).toNat = cv.type := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]; exact hty
  have hvalW : (BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 2) 0#64 >>> (8 * 4)))).toNat = v := by
    have := hi32_toNat (d.dw.getD (4 * kk + 2) 0#64)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia), this]; exact hval
  have hlpsL := A.lps_at s.regs.r14.toBitVec s.regs.r15.toBitVec d _ cv.lps ⟨hncap, hdwl, hcap⟩ hlps
  have h48 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa48 : StackArea lo (s.regs.rsp.toBitVec - 48#64) := hsa.below (n := 48) (by lia)
  have hn48 : lo.toNat + 4048 ≤ (s.regs.rsp.toBitVec - 48#64).toNat := by
    have := s.regs.rsp.toBitVec.isLt; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  have hstk48 : StackAt 0 (s.regs.rsp.toBitVec - 48#64) := hsa48.guard (by lia)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have hcurL : σ.cur < 2 ^ 32 := A.cur_lt hcurOK
  have hcurW : (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.rdi.toBitVec >>> 32))).toNat = σ.cur := rdi_high hdi hk32 hcurL
  have hbitW := ownB_word hw0 (by have := hintCode_lt3 hh; lia)
  refine wpS_mem (fun mb hmb => ?_)
  have hinvb : A.Inv σ g := A.inv_of _ _ _ _ _ _ (Satisfies.mono (by xent) hmb)
  have hbitD : ownB (d.dw.getD (4 * kk) 0#64) = true → A.K.allLPDefinedH (stOR A σ) cv.lps cv.type = some true ∧ A.K.allLPDefinedH (stOR A σ) cv.lps v = some true :=
    fun e => A.own_lp hinvb hRL (hown (of_decide_eq_true e)) (Or.inl ⟨hh, rfl⟩)
  xcallHe hN with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, σ, g, lo, ⟨ownB (d.dw.getD (4 * kk) 0#64), .defnDecl cv v hh, cv, v, d.bb + BitVec.ofNat 64 (8 * ((d.dw.getD (4 * kk + 1) 0#64).toNat / 2 ^ 32))⟩⟩ :
      AArgsR A PassA) (frame := F9)
  case hd => decide
  case hmem =>
    simp only [namesPassCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [namesPassCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨trivial, trivial, ⟨trivial, hcurW, htyW, hvalW, hlpsL, Or.inl ⟨hh, rfl⟩, hRL, hcurOK, hbitW, hbitD⟩, hlo,
      by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [namesPassCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s0 _
  simp only [namesPassCR]
  refine wpS_open1c (fun p0 hp => ?_)
  obtain ⟨hp0, hr0, hg0, hcur0⟩ := hp
  obtain ⟨σ0, g0⟩ := p0
  dsimp only at hp0 hr0 hg0 hcur0
  obtain ⟨kn, hr0, hkt, hkv⟩ : ∃ kn : Bool, s0.regs.rax.toBitVec = BitVec.ofNat 64 (8 * kn.toNat) ∧
      (kn = true → A.K.allLPDefinedH (stOR A σ0) cv.lps cv.type = some true) ∧ (kn = true → A.K.allLPDefinedH (stOR A σ0) cv.lps v = some true) := by
    rcases hr0 with ⟨h, h1, h2⟩ | h
    · exact ⟨true, h, fun _ => h1, fun _ => h2⟩
    · exact ⟨false, h, (fun e => by cases e), (fun e => by cases e)⟩
  have hkind : A.P.kind (.defnDecl cv v hh) σ = defnMR A.C A.K cv v hh σ0 := by rw [hp0]; rfl
  refine wpS_mem (fun mi hmi => ?_)
  have hinv0 : A.Inv σ0 g0 := A.inv_of _ _ _ _ _ _ (Satisfies.mono (by simp only [ACellsR]; xent) hmi)
  have hlo0 := A.lo_grows _ _ _ _ _ hg0 hlo
  have hlvt0 := ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg0 hlvt
  have hlvv0 := A.live_grows hg0 hlvv
  have hdv0 := A.dec_grows hg0 hdv
  have hlvn0 := ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg0 hlvn
  have hdn0 := A.ns_grows hg0 hdn
  simp only [ACellsR, DeclCells]
  xrun hk
  xcallHe hC with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, σ0, g0, lo,
    ⟨cv, d.bb + BitVec.ofNat 64 (8 * ((d.dw.getD (4 * kk + 1) 0#64).toNat / 2 ^ 32)), true, false, false⟩⟩ :
      AArgsR A CcvArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ccvCK, amCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [ccvCK, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48, e16]
    exact ⟨trivial, trivial, ⟨hnameW, trivial, htyW, ⟨kn, by rw [hr0]; cases kn <;> rfl, hkt⟩, hlpsL, ⟨hlvn0, hlvt0⟩, hdn0⟩, hlo0,
      by simp only [ccvNeed, calleeNeed]; lia⟩
  case hacc =>
    simp only [ccvCK, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 _
  simp only [ccvCK, amCR]
  refine wpS_open2 (fun u1 p1 hp => ?_)
  obtain ⟨hm1, -, hg1⟩ := hp
  have hlo1 := A.lo_grows _ _ _ _ _ hg1 hlo0
  have hlvt1 := ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg1 hlvt0
  have hlvv1 := A.live_grows hg1 hlvv0
  have hdv1 := A.dec_grows hg1 hdv0
  have hlvn1 := ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg1 hlvn0
  simp only [ACellsR, DeclCells]
  xrun hk
  refine wpS_mem (fun mi hmi => ?_)
  have hinvP : A.Inv p1.1 p1.2 := A.inv_of _ _ _ _ _ _ (Satisfies.mono (by xent) hmi)
  xcallHe hV with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, p1.1, p1.2, lo, ⟨cv,
      d.bb + BitVec.ofNat 64 (8 * ((d.dw.getD (4 * kk + 1) 0#64).toNat / 2 ^ 32)), v⟩⟩ :
        AArgsR A VcArgs) (frame := F2)
  case hd => decide
  case hmem =>
    simp only [vcK, amCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [vcK, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    rw [e16, e20a, e20b]
    exact ⟨trivial, trivial, ⟨trivial, htyW, hvalW, ⟨kn, by rw [hr0]; cases kn <;> rfl, fun e => A.lp_grows hinv0 hinvP hg1 hdn0 hdv0 (hkv e)⟩, hlpsL, hlvt1, ⟨hlvv1, hdv1⟩⟩, hlo1,
      by simp only [vcKNeed, calleeNeed]; lia⟩
  case hacc =>
    simp only [vcK, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 _
  simp only [vcK, amCR]
  refine wpS_open2 (fun u2 p2 hp => ?_)
  obtain ⟨hm2, -, hg2⟩ := hp
  have hlo2 := A.lo_grows _ _ _ _ _ hg2 hlo1
  have hlvn2 := ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg2 hlvn1
  have hlvt2 := ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg2 hlvt1
  have hlvv2 := A.live_grows hg2 hlvv1
  have hdv2 := A.dec_grows hg2 hdv1
  refine wpS_mem (fun mm hmm => ?_)
  obtain ⟨wf, Ff, hVf, hNF, hRdf⟩ := A.nflag s.regs.r14.toBitVec s.regs.r15.toBitVec p2.1 p2.2 cv.name hlvn2
    ⟨mm, _, Satisfies.mono (by simp only [ACellsR]; xent) hmm⟩
  have hz12 : BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64)) = BitVec.ofNat 64 cv.name :=
    BitVec.eq_of_toNat_eq (by rw [hnameW, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by lia)).symm)
  have hea : s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * cv.name + 16) + BitVec.ofNat 64 4 =
      s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64)) * 4#64 + 20#64 := by
    rw [hz12]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrdf : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64)) *
      4#64 + 20#64) 1 := hea ▸ (hRdf hacc).within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xnorm
  refine wpS_rd _ .W8 _ (rd64at (F := ?Fr) (v := wf) 4 .W8 ?hP (by decide) hea) (fun hr => ?_)
  case hP => simp only [ACellsR]; rw [hVf]; xent
  have hwk2 : (A.fv p2.1 p2.2).wk = p2.1.wk := by rw [hfv]; rfl
  rw [hwk2] at hNF
  have hzk : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 kk)) = BitVec.ofNat 64 kk :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia)
  obtain ⟨⟩ := u1
  obtain ⟨⟩ := u2
  have hm1' : checkConstantValMR A.C A.K cv true false false σ0 = .ok ((), p1.1) := by
    show liftC A.C (checkConstantValAtR A.C A.K (view σ0) cv true false false) σ0 = _
    rw [← hfv σ0 g0]; exact hm1
  xrun hk
  ·
    have hf8 := flag_ge ‹BitVec.ult _ 8#32 = false›
    have hf15 := flag_lt' ‹BitVec.ult _ 15#32 = true›
    simp only [BitVec.toNat_ofNat] at hf8 hf15
    have hyes : natOpNamesH p2.1.wk cv.name = true := hNF.1.2 ⟨by lia, by lia⟩
    obtain ⟨-, fd, fb, fg⟩ := flag_off hNF
    have hnd := fd (by lia)
    have hnb := fb (by lia)
    have hng := fg (by lia)
    xcallHe hO with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, p2.1, p2.2, lo, ⟨kk, .defnDecl cv v hh⟩⟩ :
        AArgsR A RecK) (frame := F3)
    case hd => decide
    case hmem =>
      simp only [natOpXCR, amXCR, natOpSigR, TblX, ACellsR, DeclCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [h48, memRegion_zero]; xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [natOpXCR, amXCR, natOpSigR, regsKR, RecOKR, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, h48, hzk]
      exact ⟨trivial, trivial, ⟨⟨trivial, hk32, hkn, hshape0, hrec0, ⟨⟨hlvn2, hlvt2⟩, hlvv2, hdv2⟩⟩,
        cv, v, hh, rfl, by simp only [fvxR, hwk2]; exact hyes⟩, hlo2, by simp only [calleeNeed]; lia⟩
    case hacc =>
      simp only [natOpXCR, amXCR, TblAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨⟨hacc, hwS, hwD, hwB⟩, hta, hsa48⟩
    case hstk => simp only [Reg64s.get64, h48]; exact hstk48
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s3 _
    simp only [natOpXCR, amXCR, natOpMR]
    refine wpS_open2 (fun u3 p3 hp => ?_)
    obtain ⟨hm3, -, hg3⟩ := hp
    obtain ⟨⟩ := u3
    have hm3' : liftC A.C (A.K.natOpArmH p2.1.wk (EnvV.ofT p2.1.env p2.1.wk) (.defnInfo cv v hh)) p2.1 =
        .ok ((), p3.1) := by
      show liftC A.C (A.K.natOpArmH (view p2.1).wk (view p2.1) (.defnInfo cv v hh)) p2.1 = _
      rw [← hfv p2.1 p2.2]; exact hm3
    have hwk3 := (liftC_wk hm3').1
    have hlo3 := A.lo_grows _ _ _ _ _ hg3 hlo2
    xrun hk
    defn_tail p3, ⟨⟨ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg3 hlvn2, ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg3 hlvt2⟩, A.live_grows hg3 hlvv2, A.dec_grows hg3 hdv2⟩, hlo3,
      (installFresh_of_ccvR hm1' rfl
        ((hkd.2.2.2.1 _ _ _ _ _ _ hm3').2.trans ((hkd.2.1 _ _ _ _ _ hm2).2.trans (hkd.1 _ _ _ _ _ _ _ _ hm1').2))
        ((hkd.2.2.2.1 _ _ _ _ _ _ hm3').1.trans ((hkd.2.1 _ _ _ _ _ hm2).1.trans (hkd.1 _ _ _ _ _ _ _ _ hm1').1))
        (fun c hci => by simp only [installCI] at hci; cases hci; rfl)),
      A.decD_grows (A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 hg3))) (A.rl_dec hRL),
      hkind.trans
        (defnM_of (σ3 := p3.1) (σ4 := p3.1) (σ5 := p3.1) (σ6 := p3.1) hm1' hm2 (by rw [hyes]; exact hm3')
          (by rw [hwk3, hnb]; rfl) (by rw [hwk3, hnd]; rfl) (by rw [hwk3, hng]; rfl) hm5),
      A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 (A.grows_trans hg3 hg5)))
  ·
    have hf := flag_lt' ‹BitVec.ult _ 8#32 = true›
    simp only [BitVec.toNat_ofNat] at hf
    obtain ⟨fo, fd, fb, fg⟩ := flag_off hNF
    have hno := fo (by lia)
    have hnd := fd (by lia)
    have hnb := fb (by lia)
    have hng := fg (by lia)
    defn_tail p2, ⟨⟨hlvn2, hlvt2⟩, hlvv2, hdv2⟩, hlo2,
      (installFresh_of_ccvR hm1' rfl
        ((hkd.2.1 _ _ _ _ _ hm2).2.trans ((hkd.1 _ _ _ _ _ _ _ _ hm1').2))
        ((hkd.2.1 _ _ _ _ _ hm2).1.trans ((hkd.1 _ _ _ _ _ _ _ _ hm1').1))
        (fun c hci => by simp only [installCI] at hci; cases hci; rfl)),
      A.decD_grows (A.grows_trans hg0 (A.grows_trans hg1 hg2)) (A.rl_dec hRL),
      hkind.trans
        (defnM_of (σ3 := p2.1) (σ4 := p2.1) (σ5 := p2.1) (σ6 := p2.1) hm1' hm2 (by rw [hno]; rfl) (by rw [hnb]; rfl)
          (by rw [hnd]; rfl) (by rw [hng]; rfl) hm5),
      A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 hg5))
  ·
    have hf15 := flag_ge ‹BitVec.ult _ 15#32 = false›
    have hf23 := flag_lt' ‹BitVec.ult _ 23#32 = true›
    simp only [BitVec.toNat_ofNat] at hf15 hf23
    have hyes : natDivModNamesH p2.1.wk cv.name = true := hNF.2.1.2 ⟨by lia, by lia⟩
    obtain ⟨fo, -, fb, fg⟩ := flag_off hNF
    have hno := fo (by lia)
    have hnb := fb (by lia)
    have hng := fg (by lia)
    xcallHe hD with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, p2.1, p2.2, lo, ⟨kk, .defnDecl cv v hh⟩⟩ :
        AArgsR A RecK) (frame := F4)
    case hd => decide
    case hmem =>
      simp only [divModXCR, amXCR, divModSigR, TblX, ACellsR, DeclCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [h48, memRegion_zero]; xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [divModXCR, amXCR, divModSigR, regsKR, RecOKR, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, h48, hzk]
      exact ⟨trivial, trivial, ⟨⟨trivial, hk32, hkn, hshape0, hrec0, ⟨⟨hlvn2, hlvt2⟩, hlvv2, hdv2⟩⟩,
        cv, v, hh, rfl, by simp only [fvxR, hwk2]; exact hyes⟩, hlo2, by simp only [calleeNeed]; lia⟩
    case hacc =>
      simp only [divModXCR, amXCR, TblAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨⟨hacc, hwS, hwD, hwB⟩, hta, hsa48⟩
    case hstk => simp only [Reg64s.get64, h48]; exact hstk48
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s4 _
    simp only [divModXCR, amXCR, divModMR]
    refine wpS_open2 (fun u4 p4 hp => ?_)
    obtain ⟨hm4, -, hg4⟩ := hp
    obtain ⟨⟩ := u4
    have hm4' : pinC A.C (A.K.divModPinH p2.1.pins p2.1.pst p2.1.inl p2.1.wk (EnvV.ofT p2.1.env p2.1.wk)
        (.defnInfo cv v hh)) p2.1 = .ok ((), p4.1) := by
      show pinC A.C (A.K.divModPinH p2.1.pins p2.1.pst p2.1.inl (view p2.1).wk (view p2.1) (.defnInfo cv v hh))
        p2.1 = _
      rw [← hfv p2.1 p2.2]; exact hm4
    have hwk4 := (pinC_wk hm4').1
    have hlo4 := A.lo_grows _ _ _ _ _ hg4 hlo2
    xrun hk
    defn_tail p4, ⟨⟨ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg4 hlvn2, ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg4 hlvt2⟩, A.live_grows hg4 hlvv2, A.dec_grows hg4 hdv2⟩, hlo4,
      (installFresh_of_ccvR hm1' rfl
        ((hkd.2.2.2.2.2.1 _ _ _ _ _ _ hm4').2.trans ((hkd.2.1 _ _ _ _ _ hm2).2.trans (hkd.1 _ _ _ _ _ _ _ _ hm1').2))
        ((hkd.2.2.2.2.2.1 _ _ _ _ _ _ hm4').1.trans ((hkd.2.1 _ _ _ _ _ hm2).1.trans (hkd.1 _ _ _ _ _ _ _ _ hm1').1))
        (fun c hci => by simp only [installCI] at hci; cases hci; rfl)),
      A.decD_grows (A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 hg4))) (A.rl_dec hRL),
      hkind.trans
        (defnM_of (σ3 := p2.1) (σ4 := p2.1) (σ5 := p4.1) (σ6 := p4.1) hm1' hm2 (by rw [hno]; rfl) (by rw [hnb]; rfl)
          (by rw [hyes]; exact hm4') (by rw [hwk4, hng]; rfl) hm5),
      A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 (A.grows_trans hg4 hg5)))
  ·
    have hf23 := flag_ge ‹BitVec.ult _ 23#32 = false›
    simp only [BitVec.toNat_ofNat] at hf23
    have hsub := flag_sub (w := wf) (by lia)
    have hf26 : flagNum wf < 26 := by
      have h : BitVec.ult ((BitVec.setWidth 32 (BitVec.setWidth 8 (wf >>> 32)) &&& 31#32) - 23#32) 3#32 = true := ‹_›
      rw [BitVec.ult_iff_lt, BitVec.lt_def, hsub] at h
      simp only [BitVec.toNat_ofNat] at h
      lia
    have hyes : byteOpNamesH p2.1.wk cv.name = true := hNF.2.2.1.2 ⟨by lia, by lia⟩
    have hnm := byte_name hNF (by lia) hf26
    obtain ⟨fo, fd, -, fg⟩ := flag_off hNF
    have hno := fo (by lia)
    have hnd := fd (by lia)
    have hng := fg (by lia)
    have hsi : BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 8 (wf >>> 32)) &&& 31#32) - 23#32) =
        BitVec.ofNat 64 (flagNum wf - 23) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, hsub, BitVec.toNat_ofNat]
    xcallHe hBy with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, p2.1, p2.2, lo,
        ⟨⟨kk, .defnDecl cv v hh⟩, flagNum wf - 23⟩⟩ : AArgsR A (RecK × Nat)) (frame := F6)
    case hd => decide
    case hmem =>
      simp only [byteOpCR, amCR, byteOpSigR, ACellsR, DeclCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [h48, memRegion_zero]; xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [byteOpCR, amCR, byteOpSigR, RecOKR, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, h48, hzk]
      exact ⟨trivial, trivial, ⟨trivial, hk32, ⟨hkn, hshape0, hrec0, ⟨⟨hlvn2, hlvt2⟩, hlvv2, hdv2⟩⟩, hsi, by lia,
        cv, v, hh, rfl, by simp only [fvxR, hwk2]; exact hnm⟩, hlo2, by simp only [calleeNeed]; lia⟩
    case hacc =>
      simp only [byteOpCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
    case hstk => simp only [Reg64s.get64, h48]; exact hstk48
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s4 _
    simp only [byteOpCR, amCR, byteOpMR]
    refine wpS_open2 (fun u4 p4 hp => ?_)
    obtain ⟨hm4, -, hg4⟩ := hp
    obtain ⟨⟩ := u4
    have hm4' : liftC A.C (A.K.byteOpArmH p2.1.wk (EnvV.ofT p2.1.env p2.1.wk) (.defnInfo cv v hh)) p2.1 =
        .ok ((), p4.1) := by
      show liftC A.C (A.K.byteOpArmH (view p2.1).wk (view p2.1) (.defnInfo cv v hh)) p2.1 = _
      rw [← hfv p2.1 p2.2]; exact hm4
    have hwk4 := (liftC_wk hm4').1
    have hlo4 := A.lo_grows _ _ _ _ _ hg4 hlo2
    xrun hk
    defn_tail p4, ⟨⟨ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg4 hlvn2, ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg4 hlvt2⟩, A.live_grows hg4 hlvv2, A.dec_grows hg4 hdv2⟩, hlo4,
      (installFresh_of_ccvR hm1' rfl
        ((hkd.2.2.2.2.2.2.1 _ _ _ _ _ _ hm4').2.trans ((hkd.2.1 _ _ _ _ _ hm2).2.trans (hkd.1 _ _ _ _ _ _ _ _ hm1').2))
        ((hkd.2.2.2.2.2.2.1 _ _ _ _ _ _ hm4').1.trans ((hkd.2.1 _ _ _ _ _ hm2).1.trans (hkd.1 _ _ _ _ _ _ _ _ hm1').1))
        (fun c hci => by simp only [installCI] at hci; cases hci; rfl)),
      A.decD_grows (A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 hg4))) (A.rl_dec hRL),
      hkind.trans
        (defnM_of (σ3 := p2.1) (σ4 := p4.1) (σ5 := p4.1) (σ6 := p4.1) hm1' hm2 (by rw [hno]; rfl)
          (by rw [hyes]; exact hm4') (by rw [hwk4, hnd]; rfl) (by rw [hwk4, hng]; rfl) hm5),
      A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 (A.grows_trans hg4 hg5)))
  ·
    have hf23 := flag_ge ‹BitVec.ult _ 23#32 = false›
    simp only [BitVec.toNat_ofNat] at hf23
    have hsub := flag_sub (w := wf) (by lia)
    have hf26 : 26 ≤ flagNum wf := by
      have h : BitVec.ult ((BitVec.setWidth 32 (BitVec.setWidth 8 (wf >>> 32)) &&& 31#32) - 23#32) 3#32 = false := ‹_›
      refine Nat.le_of_not_lt (fun hlt => ?_)
      have h' : BitVec.ult ((BitVec.setWidth 32 (BitVec.setWidth 8 (wf >>> 32)) &&& 31#32) - 23#32) 3#32 = true := by
        rw [BitVec.ult_iff_lt, BitVec.lt_def, hsub]
        simp only [BitVec.toNat_ofNat]
        lia
      rw [h'] at h
      exact Bool.noConfusion h
    have hyes : ofListGateNamesH p2.1.wk cv.name = true := hNF.2.2.2.1.2 hf26
    obtain ⟨fo, fd, fb, -⟩ := flag_off hNF
    have hno := fo (by lia)
    have hnd := fd (by lia)
    have hnb := fb (by lia)
    xcallHe hG with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, p2.1, p2.2, lo, ⟨kk, .defnDecl cv v hh⟩⟩ :
        AArgsR A RecK) (frame := F7)
    case hd => decide
    case hmem =>
      simp only [ofListCR, amCR, ofListSigR, ACellsR, DeclCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [h48, memRegion_zero]; xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [ofListCR, amCR, ofListSigR, regsKR, RecOKR, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, h48, hzk]
      exact ⟨trivial, trivial, ⟨⟨trivial, hk32, hkn, hshape0, hrec0, ⟨⟨hlvn2, hlvt2⟩, hlvv2, hdv2⟩⟩,
        cv, v, hh, rfl, by simp only [fvxR, hwk2]; exact hyes⟩, hlo2, by simp only [calleeNeed]; lia⟩
    case hacc =>
      simp only [ofListCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
    case hstk => simp only [Reg64s.get64, h48]; exact hstk48
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s4 _
    simp only [ofListCR, amCR, ofListMR]
    refine wpS_open2 (fun u4 p4 hp => ?_)
    obtain ⟨hm4, -, hg4⟩ := hp
    obtain ⟨⟩ := u4
    have hm4' : pinC A.C (A.K.ofListGateH p2.1.pins p2.1.pst p2.1.inl p2.1.wk (EnvV.ofT p2.1.env p2.1.wk)
        (.defnInfo cv v hh)) p2.1 = .ok ((), p4.1) := by
      show pinC A.C (A.K.ofListGateH p2.1.pins p2.1.pst p2.1.inl (view p2.1).wk (view p2.1) (.defnInfo cv v hh))
        p2.1 = _
      rw [← hfv p2.1 p2.2]; exact hm4
    have hlo4 := A.lo_grows _ _ _ _ _ hg4 hlo2
    xrun hk
    defn_tail p4, ⟨⟨ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg4 hlvn2, ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg4 hlvt2⟩, A.live_grows hg4 hlvv2, A.dec_grows hg4 hdv2⟩, hlo4,
      (installFresh_of_ccvR hm1' rfl
        ((hkd.2.2.2.2.2.2.2 _ _ _ _ _ _ hm4').2.trans ((hkd.2.1 _ _ _ _ _ hm2).2.trans (hkd.1 _ _ _ _ _ _ _ _ hm1').2))
        ((hkd.2.2.2.2.2.2.2 _ _ _ _ _ _ hm4').1.trans ((hkd.2.1 _ _ _ _ _ hm2).1.trans (hkd.1 _ _ _ _ _ _ _ _ hm1').1))
        (fun c hci => by simp only [installCI] at hci; cases hci; rfl)),
      A.decD_grows (A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 hg4))) (A.rl_dec hRL),
      hkind.trans
        (defnM_of (σ3 := p2.1) (σ4 := p2.1) (σ5 := p2.1) (σ6 := p4.1) hm1' hm2 (by rw [hno]; rfl) (by rw [hnb]; rfl)
          (by rw [hnd]; rfl) (by rw [hyes]; exact hm4') hm5),
      A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 (A.grows_trans hg4 hg5)))

end Defn

/-! ## `check_opaque_val` -/

namespace Opq

set_option hygiene false in
macro "opq_tail " p:term ", " hlv:term ", " hlo:term ", " hfr:term ", " hdd:term ", " mdl:term ", " gr:term : tactic => `(tactic| (
  xcallHe hI with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, ($p).1, ($p).2, lo, ⟨kk, .opaqueDecl cv v⟩⟩ :
      AArgsR A RecK) (frame := F5)
  case hd => decide
  case hmem =>
    simp only [installCR, amCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; bv_omega
  case hdf => rfl
  case hargs =>
    simp only [installCR, amCR, regsDR, RecOKR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨trivial, trivial, ⟨⟨trivial, hk32, hkn, hshape0, hrec0, $hlv⟩, rfl, $hfr, $hdd⟩, $hlo,
      by simp only [calleeNeed]; omega⟩
  case hacc =>
    simp only [installCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s5 _
    simp only [installCR, amCR]
    refine wpS_open2 (fun u5 p5 hp => ?_)
    obtain ⟨hm5, -, hg5⟩ := hp
    obtain ⟨⟩ := u5
    xrun hk
    xend
    refine kind_ret A (x := ⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, σ, g, kk, .opaqueDecl cv v, lo⟩)
      (σ' := p5.1) (g' := p5.2) ?hrsp ?hdf ?hsv ?hkp ?hmdl ?hgr ?hmem
    case hrsp => show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    case hdf => rfl
    case hsv => exact hsaved
    case hkp => exact hkept
    case hmdl => exact $mdl
    case hgr => exact $gr
    case hmem =>
      rw [← hsp, stack_split lo s.regs.rsp.toBitVec 48 (by omega), region48]
      have h1 := Satisfies.mono (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))
        (show m ⊨ (((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s0.regs.rax.toBitVec) ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec)) ∗
          (memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (ACellsR A s.regs.r14.toBitVec s.regs.r15.toBitVec d p5.1 p5.2 ∗
            memRegion lo ((s.regs.rsp.toBitVec - 48#64).toNat - lo.toNat)) ∗ R) from by (try simp only [TblX, ACellsR, DeclCells] at hm); simp only [ACellsR, DeclCells]; xsep hm)
      simp only [ACellsR, DeclCells] at h1 ⊢
      xsep h1))

set_option hygiene false in
macro "opq_pin " hyes:term : tactic => `(tactic| (
  xcallHe hR with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, p2.1, p2.2, lo, ⟨kk, .opaqueDecl cv v⟩⟩ :
      AArgsR A RecK) (frame := F3)
  case hd => decide
  case hmem =>
    simp only [reducePinCR, amCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; bv_omega
  case hdf => rfl
  case hargs =>
    simp only [reducePinCR, amCR, regsKR, RecOKR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48, hzk]
    exact ⟨trivial, trivial, ⟨⟨trivial, hk32, hkn, hshape0, hrec0, ⟨⟨hlvn2, hlvt2⟩, hlvv2, hdv2⟩⟩,
      cv, v, rfl, by simp only [fvxR, hwk2]; exact $hyes⟩, hlo2, by simp only [calleeNeed]; omega⟩
  case hacc =>
    simp only [reducePinCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s3 _
    simp only [reducePinCR, amCR]
    refine wpS_open2 (fun u3 p3 hp => ?_)
    obtain ⟨hm3, -, hg3⟩ := hp
    obtain ⟨⟩ := u3
    have hm3' : liftC A.C (A.K.reducePinH p2.1.wk (EnvV.ofT p2.1.env p2.1.wk) (.axiomInfo cv) v) p2.1 =
        .ok ((), p3.1) := by
      show liftC A.C (A.K.reducePinH (view p2.1).wk (view p2.1) (.axiomInfo cv) v) p2.1 = _
      rw [← hfv p2.1 p2.2]; exact hm3
    have hlo3 := A.lo_grows _ _ _ _ _ hg3 hlo2
    xrun hk
    opq_tail p3, ⟨⟨ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg3 hlvn2, ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg3 hlvt2⟩, A.live_grows hg3 hlvv2, A.dec_grows hg3 hdv2⟩, hlo3,
      (installFresh_of_ccvR hm1' rfl
        ((hkd.2.2.2.2.1 _ _ _ _ _ _ _ hm3').2.trans ((hkd.2.1 _ _ _ _ _ hm2).2.trans (hkd.1 _ _ _ _ _ _ _ _ hm1').2))
        ((hkd.2.2.2.2.1 _ _ _ _ _ _ _ hm3').1.trans ((hkd.2.1 _ _ _ _ _ hm2).1.trans (hkd.1 _ _ _ _ _ _ _ _ hm1').1))
        (fun c hci => by simp only [installCI] at hci; cases hci; rfl)),
      A.decD_grows (A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 hg3))) (A.rl_dec hRL),
      hkind.trans (opaqueM_of (σ3 := p3.1) hm1' hm2 (by rw [ite_cond_eq_true _ _ (eq_true $hyes)]; exact hm3') hm5),
      A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 (A.grows_trans hg3 hg5)))))

def code : Program := ConLecheX86.F2.Prove.F9.Arms.Code.b_check_opaque_val ++ ConLecheX86.F2.Prove.F9.Arms.Code.b_check_opaque_val__pin ++ ConLecheX86.F2.Prove.F9.Arms.Code.b_check_opaque_val__install

inductive Cut | entry

def cuts (x : KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "check_opaque_val"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (armCR A 4).args x s ∧ (armCR A 4).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((armCR A 4).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hN : (namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass"))
    (hC : (ccvCK A).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hV : (vcK A).Meets 0 (Kraken.Labels.label! "value_check"))
    (hR : (reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin"))
    (hI : (installCR A 4).Meets 0 (Kraken.Labels.label! "env_install_opaque"))
    (x : KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts A x R ra t).Region ((armCR A 4).Outcome 0 x R ra t) .entry := by
  rcases x with ⟨S, B, d, σ, g, kk, r, lo⟩
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi, hkn, hk32, hshape, ⟨hrec, hown⟩, hRL, hlo, hneed, hcurOK⟩, htag⟩,
    ⟨⟨hacc, hdacc⟩, hsa⟩⟩ := hpre
  have hlive := rl_liveR A hRL
  have htg : declTag r = 4 := htag 4 rfl
  cases r <;> simp only [declTag] at htg <;> (try lia)
  rename_i cv v
  have hdn : ((A.C.store σ.core).decNs cv.lps).isSome :=
    decD_lps (A.rl_dec hRL) (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))))
  dsimp only at hdi hkn hk32 hshape hneed hsa hdacc hacc hrec hlive hlo
  subst h14 h15
  change RecAt d.dw d.bw d.top kk (.opaqueDecl cv v) at hrec
  change RecLiveR A σ (.opaqueDecl cv v) at hlive
  change A.LoOK g lo at hlo
  change A.Acc _ _ at hacc
  have hrec0 := hrec
  obtain ⟨hw0, ⟨hname, hlps, hty⟩, hval, hw3⟩ := hrec
  obtain ⟨⟨hlvn, hlvt⟩, hlvv, hdv⟩ := hlive
  rw [pre_eq]
  simp only [DeclCells] at ⊢
  change lo.toNat + 4096 ≤ s.regs.rsp.toBitVec.toNat at hneed
  rw [← hsp]
  rw [stack_split lo s.regs.rsp.toBitVec 48 (by lia), region48]
  have hshape0 := hshape
  obtain ⟨hncap, hdwl, hcap⟩ := hshape
  obtain ⟨hwS, hwD, hwB⟩ := hdacc
  have hst : StackAt 48 s.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd48, hwr48⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw40 : WrOK (s.regs.rsp.toBitVec - 40#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hnm := A.live_lt hlvn.1
  have hvl := A.live_lt hlvv
  have htl := A.live_lt hlvt.1
  have hz : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 kk := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hsh : BitVec.ofNat 64 kk <<< 5 = BitVec.ofNat 64 (32 * kk) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; lia
  xstep 10
  rw [hz, hsh]
  xrun hk
  have hk4 : 4 * kk + 3 < d.dw.length := by lia
  have e0w : (BitVec.ofNat 64 (32 * kk)).toNat / 8 = 4 * kk := by
    simp only [BitVec.toNat_ofNat]; lia
  have e8 : (BitVec.ofNat 64 (32 * kk) + 8#64).toNat / 8 = 4 * kk + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e16 : (BitVec.ofNat 64 (32 * kk) + 16#64).toNat / 8 = 4 * kk + 2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e12a : ((BitVec.ofNat 64 (32 * kk)).toNat + 12) / 8 = 4 * kk + 1 := by
    simp only [BitVec.toNat_ofNat]; lia
  have e12b : ((BitVec.ofNat 64 (32 * kk)).toNat + 12) % 8 = 4 := by
    simp only [BitVec.toNat_ofNat]; lia
  have e20a : ((BitVec.ofNat 64 (32 * kk)).toNat + 20) / 8 = 4 * kk + 2 := by
    simp only [BitVec.toNat_ofNat]; lia
  have e20b : ((BitVec.ofNat 64 (32 * kk)).toNat + 20) % 8 = 4 := by
    simp only [BitVec.toNat_ofNat]; lia
  simp only [e0w, e8, e16, e12a, e12b, e20a, e20b]
  have hL : d.bb + BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64 >>> (8 * 4))) <<< 3 =
      d.bb + BitVec.ofNat 64 (8 * ((d.dw.getD (4 * kk + 1) 0#64).toNat / 2 ^ 32)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h1 := hi32_toNat (d.dw.getD (4 * kk + 1) 0#64)
    have h2 := (d.dw.getD (4 * kk + 1) 0#64).isLt
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at h1 ⊢
    rw [Nat.mod_eq_of_lt (a := (d.dw.getD (4 * kk + 1) 0#64 >>> (8 * 4)).toNat % 2 ^ 32) (by lia), h1]
    lia
  rw [hL]
  have hnameW : (BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64))).toNat = cv.name := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]; exact hname
  have htyW : (BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 2) 0#64))).toNat = cv.type := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]; exact hty
  have hvalW : (BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 2) 0#64 >>> (8 * 4)))).toNat = v := by
    have := hi32_toNat (d.dw.getD (4 * kk + 2) 0#64)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia), this]; exact hval
  have hlpsL := A.lps_at s.regs.r14.toBitVec s.regs.r15.toBitVec d _ cv.lps ⟨hncap, hdwl, hcap⟩ hlps
  have h48 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa48 : StackArea lo (s.regs.rsp.toBitVec - 48#64) := hsa.below (n := 48) (by lia)
  have hn48 : lo.toNat + 4048 ≤ (s.regs.rsp.toBitVec - 48#64).toNat := by
    have := s.regs.rsp.toBitVec.isLt; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  have hstk48 : StackAt 0 (s.regs.rsp.toBitVec - 48#64) := hsa48.guard (by lia)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have hcurL : σ.cur < 2 ^ 32 := A.cur_lt hcurOK
  have hcurW : (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.rdi.toBitVec >>> 32))).toNat = σ.cur := rdi_high hdi hk32 hcurL
  have hbitW := ownB_word hw0 (by decide)
  refine wpS_mem (fun mb hmb => ?_)
  have hinvb : A.Inv σ g := A.inv_of _ _ _ _ _ _ (Satisfies.mono (by xent) hmb)
  have hbitD : ownB (d.dw.getD (4 * kk) 0#64) = true → A.K.allLPDefinedH (stOR A σ) cv.lps cv.type = some true ∧ A.K.allLPDefinedH (stOR A σ) cv.lps v = some true :=
    fun e => A.own_lp hinvb hRL (hown (of_decide_eq_true e)) (Or.inr (Or.inr rfl))
  xcallHe hN with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, σ, g, lo, ⟨ownB (d.dw.getD (4 * kk) 0#64), .opaqueDecl cv v, cv, v, d.bb + BitVec.ofNat 64 (8 * ((d.dw.getD (4 * kk + 1) 0#64).toNat / 2 ^ 32))⟩⟩ :
      AArgsR A PassA) (frame := F9)
  case hd => decide
  case hmem =>
    simp only [namesPassCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [namesPassCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨trivial, trivial, ⟨trivial, hcurW, htyW, hvalW, hlpsL, Or.inr (Or.inr rfl), hRL, hcurOK, hbitW, hbitD⟩, hlo,
      by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [namesPassCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s0 _
  simp only [namesPassCR]
  refine wpS_open1c (fun p0 hp => ?_)
  obtain ⟨hp0, hr0, hg0, hcur0⟩ := hp
  obtain ⟨σ0, g0⟩ := p0
  dsimp only at hp0 hr0 hg0 hcur0
  obtain ⟨kn, hr0, hkt, hkv⟩ : ∃ kn : Bool, s0.regs.rax.toBitVec = BitVec.ofNat 64 (8 * kn.toNat) ∧
      (kn = true → A.K.allLPDefinedH (stOR A σ0) cv.lps cv.type = some true) ∧ (kn = true → A.K.allLPDefinedH (stOR A σ0) cv.lps v = some true) := by
    rcases hr0 with ⟨h, h1, h2⟩ | h
    · exact ⟨true, h, fun _ => h1, fun _ => h2⟩
    · exact ⟨false, h, (fun e => by cases e), (fun e => by cases e)⟩
  have hkind : A.P.kind (.opaqueDecl cv v) σ = opaqueMR A.C A.K cv v σ0 := by rw [hp0]; rfl
  refine wpS_mem (fun mi hmi => ?_)
  have hinv0 : A.Inv σ0 g0 := A.inv_of _ _ _ _ _ _ (Satisfies.mono (by simp only [ACellsR]; xent) hmi)
  have hlo0 := A.lo_grows _ _ _ _ _ hg0 hlo
  have hlvt0 := ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg0 hlvt
  have hlvv0 := A.live_grows hg0 hlvv
  have hdv0 := A.dec_grows hg0 hdv
  have hlvn0 := ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg0 hlvn
  have hdn0 := A.ns_grows hg0 hdn
  simp only [ACellsR, DeclCells]
  xrun hk
  xcallHe hC with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, σ0, g0, lo,
    ⟨cv, d.bb + BitVec.ofNat 64 (8 * ((d.dw.getD (4 * kk + 1) 0#64).toNat / 2 ^ 32)), false, true, false⟩⟩ :
      AArgsR A CcvArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ccvCK, amCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [ccvCK, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48, e16]
    exact ⟨trivial, trivial, ⟨hnameW, trivial, htyW, ⟨kn, by rw [hr0]; cases kn <;> rfl, hkt⟩, hlpsL, ⟨hlvn0, hlvt0⟩, hdn0⟩, hlo0,
      by simp only [ccvNeed, calleeNeed]; lia⟩
  case hacc =>
    simp only [ccvCK, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 _
  simp only [ccvCK, amCR]
  refine wpS_open2 (fun u1 p1 hp => ?_)
  obtain ⟨hm1, -, hg1⟩ := hp
  have hlo1 := A.lo_grows _ _ _ _ _ hg1 hlo0
  have hlvt1 := ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg1 hlvt0
  have hlvv1 := A.live_grows hg1 hlvv0
  have hdv1 := A.dec_grows hg1 hdv0
  have hlvn1 := ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg1 hlvn0
  simp only [ACellsR, DeclCells]
  xrun hk
  refine wpS_mem (fun mi hmi => ?_)
  have hinvP : A.Inv p1.1 p1.2 := A.inv_of _ _ _ _ _ _ (Satisfies.mono (by xent) hmi)
  xcallHe hV with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, p1.1, p1.2, lo, ⟨cv,
      d.bb + BitVec.ofNat 64 (8 * ((d.dw.getD (4 * kk + 1) 0#64).toNat / 2 ^ 32)), v⟩⟩ :
        AArgsR A VcArgs) (frame := F2)
  case hd => decide
  case hmem =>
    simp only [vcK, amCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [vcK, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    rw [e16, e20a, e20b]
    exact ⟨trivial, trivial, ⟨trivial, htyW, hvalW, ⟨kn, by rw [hr0]; cases kn <;> rfl, fun e => A.lp_grows hinv0 hinvP hg1 hdn0 hdv0 (hkv e)⟩, hlpsL, hlvt1, ⟨hlvv1, hdv1⟩⟩, hlo1,
      by simp only [vcKNeed, calleeNeed]; lia⟩
  case hacc =>
    simp only [vcK, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 _
  simp only [vcK, amCR]
  refine wpS_open2 (fun u2 p2 hp => ?_)
  obtain ⟨hm2, -, hg2⟩ := hp
  have hlo2 := A.lo_grows _ _ _ _ _ hg2 hlo1
  have hlvn2 := ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg2 hlvn1
  have hlvt2 := ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg2 hlvt1
  have hlvv2 := A.live_grows hg2 hlvv1
  have hdv2 := A.dec_grows hg2 hdv1
  obtain ⟨⟩ := u1
  obtain ⟨⟩ := u2
  have hm1' : checkConstantValMR A.C A.K cv false true false σ0 = .ok ((), p1.1) := by
    show liftC A.C (checkConstantValAtR A.C A.K (view σ0) cv false true false) σ0 = _
    rw [← hfv σ0 g0]; exact hm1
  have hzk : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 kk)) = BitVec.ofNat 64 kk :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia)
  have hwk2 : (A.fv p2.1 p2.2).wk = p2.1.wk := by rw [hfv]; rfl
  refine wpS_mem (fun mm hmm => ?_)
  obtain ⟨hs, FV, hVh, hHOK, hHrd⟩ := A.harea s.regs.r14.toBitVec s.regs.r15.toBitVec p2.1 p2.2
    ⟨mm, _, Satisfies.mono (by simp only [ACellsR]; xent) hmm⟩
  rw [hwk2] at hHOK
  have hl57 := hHOK .reduceNatName
  have hl58 := hHOK .reduceBoolName
  simp only [WkN.idx] at hl57 hl58
  obtain ⟨hl57, hv57⟩ := hl57
  obtain ⟨hl58, hv58⟩ := hl58
  have hrd57 : RdOK (s.regs.r14.toBitVec + 8420#64) 4 := (hHrd hacc).within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hrd58 : RdOK (s.regs.r14.toBitVec + 8424#64) 4 := (hHrd hacc).within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  simp only [ACellsR]
  rw [hVh]
  have hname' : (BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64)).toNat = cv.name := by
    rw [BitVec.toNat_setWidth]; exact hname
  xrun hk
  ·
    have hyes : reduceOpNamesH p2.1.wk cv.name = true := by
      rw [reduceOp_iff]; left
      have := congrArg BitVec.toNat ‹BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64) = hs.getD 57 0#32›
      rw [hname'] at this; exact this.trans hv57
    rw [← hVh]
    opq_pin hyes
  ·
    have hno : reduceOpNamesH p2.1.wk cv.name = false := by
      cases e : reduceOpNamesH p2.1.wk cv.name
      · rfl
      · rcases (reduceOp_iff _ _).mp e with h | h
        · have h' : BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64) = hs.getD 57 0#32 :=
            BitVec.eq_of_toNat_eq (by rw [hname', hv57]; exact h)
          have := ‹(BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64) == hs.getD 57 0#32) = false›
          rw [h', beq_self_eq_true] at this; exact Bool.noConfusion this
        · have h' : BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64) = hs.getD 58 0#32 :=
            BitVec.eq_of_toNat_eq (by rw [hname', hv58]; exact h)
          have := ‹(BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64) == hs.getD 58 0#32) = false›
          rw [h', beq_self_eq_true] at this; exact Bool.noConfusion this
    rw [← hVh]
    opq_tail p2, ⟨⟨hlvn2, hlvt2⟩, hlvv2, hdv2⟩, hlo2,
      (installFresh_of_ccvR hm1' rfl
        ((hkd.2.1 _ _ _ _ _ hm2).2.trans ((hkd.1 _ _ _ _ _ _ _ _ hm1').2))
        ((hkd.2.1 _ _ _ _ _ hm2).1.trans ((hkd.1 _ _ _ _ _ _ _ _ hm1').1))
        (fun c hci => by simp only [installCI] at hci; cases hci; rfl)),
      A.decD_grows (A.grows_trans hg0 (A.grows_trans hg1 hg2)) (A.rl_dec hRL),
      hkind.trans (opaqueM_of (σ3 := p2.1) hm1' hm2 (by rw [hno]; rfl) hm5),
      A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 hg5))
  ·
    have hyes : reduceOpNamesH p2.1.wk cv.name = true := by
      rw [reduceOp_iff]; right
      have := congrArg BitVec.toNat ‹BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64) = hs.getD 58 0#32›
      rw [hname'] at this; exact this.trans hv58
    rw [← hVh]
    opq_pin hyes

end Opq

theorem checkOpaqueVal_meets_code {k : Nat} (hk : XInfixAt Opq.code k) (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hN : (namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass"))
    (hC : (ccvCK A).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hV : (vcK A).Meets 0 (Kraken.Labels.label! "value_check"))
    (hR : (reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin"))
    (hI : (installCR A 4).Meets 0 (Kraken.Labels.label! "env_install_opaque")) :
    (armCR A 4).Meets 0 (Kraken.Labels.label! "check_opaque_val") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (Opq.cuts A x R ra t).runs_label (fun | .entry => Opq.r_entry A hk hfv hkd hN hC hV hR hI x R ra t) .entry
    rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`check_opaque_val`, the pinned text**, placed anywhere. -/
theorem check_opaque_val_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hN : (namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass"))
    (hC : (ccvCK A).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hV : (vcK A).Meets 0 (Kraken.Labels.label! "value_check"))
    (hR : (reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin"))
    (hI : (installCR A 4).Meets 0 (Kraken.Labels.label! "env_install_opaque")) :
    (armCR A 4).Meets 0 (Kraken.Labels.label! "check_opaque_val") :=
  let ⟨_, hk'⟩ := ConLecheX86.F2.Prove.F9.Arms.Code.fnOpaque_infix hk
  checkOpaqueVal_meets_code A hk' hfv hkd hN hC hV hR hI

theorem checkDefnVal_meets_code {k : Nat} (hk : XInfixAt Defn.code k) (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hN : (namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass"))
    (hC : (ccvCK A).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hV : (vcK A).Meets 0 (Kraken.Labels.label! "value_check"))
    (hO : (natOpXCR A).Meets 0 (Kraken.Labels.label! "nat_op_certify"))
    (hBy : (byteOpCR A A.K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify"))
    (hD : (divModXCR A).Meets 0 (Kraken.Labels.label! "div_mod_pin"))
    (hG : (ofListCR A).Meets 0 (Kraken.Labels.label! "of_list_gate"))
    (hI : (installCR A 2).Meets 0 (Kraken.Labels.label! "env_install_defn")) :
    (armXCR A 2).Meets 0 (Kraken.Labels.label! "check_defn_val") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (Defn.cuts A x R ra t).runs_label (fun | .entry => Defn.r_entry A hk hfv hkd hN hC hV hO hBy hD hG hI x R ra t) .entry
    rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`check_defn_val`, the pinned text**, placed anywhere. -/
theorem check_defn_val_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hN : (namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass"))
    (hC : (ccvCK A).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hV : (vcK A).Meets 0 (Kraken.Labels.label! "value_check"))
    (hO : (natOpXCR A).Meets 0 (Kraken.Labels.label! "nat_op_certify"))
    (hBy : (byteOpCR A A.K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify"))
    (hD : (divModXCR A).Meets 0 (Kraken.Labels.label! "div_mod_pin"))
    (hG : (ofListCR A).Meets 0 (Kraken.Labels.label! "of_list_gate"))
    (hI : (installCR A 2).Meets 0 (Kraken.Labels.label! "env_install_defn")) :
    (armXCR A 2).Meets 0 (Kraken.Labels.label! "check_defn_val") :=
  let ⟨_, hk'⟩ := ConLecheX86.F2.Prove.F9.Arms.Code.fnDefn_infix hk
  checkDefnVal_meets_code A hk' hfv hkd hN hC hV hO hBy hD hG hI

end ConLecheX86.F2.Prove.F9.Arms.DTO
