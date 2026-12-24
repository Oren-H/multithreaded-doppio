import ConLecheX86.Hand.F2.Prove.F9.NamesConstsC
import ConLecheX86.Hand.F2.Prove.F9.NamesFirstC
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F9.ArmsCode2
import ConLecheX86.F2.Prove.F9.ValueCheck2
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

namespace ConLecheX86.F2.Prove.F9.Arms.CheckConstantVal
open_if_ns ConLecheX86.Prove.F9.Arms.CheckConstantVal ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

/-- `check_constant_val`'s blocks. -/
def code : Program := Code.b_check_constant_val ++ Code.b_check_constant_val__red ++
  Code.b_check_constant_val__red1 ++ Code.b_check_constant_val__sorry ++ Code.b_check_constant_val__lit ++
  Code.b_check_constant_val__fv ++ Code.b_check_constant_val__names ++ Code.b_check_constant_val__both ++ Code.b_check_constant_val__range

/-! ## The model side: the twelve steps compose to `checkConstantValAt` -/

theorem ccvAt_of {C : CoreI} {K : ColdI C} {V : EnvV} {cv : CValH} {aO aR aS : Bool} {c c1 c2 c3 : C.CS}
    {ty u : Handle}
    (h1 : (V.findV (C.store c) cv.name).isSome = false)
    (h2 : (natOpNameH V.wk cv.name && !aO) = false)
    (h3 : (reduceOpNamesH V.wk cv.name && !aR) = false)
    (h4 : (sorryAxNameAtH V.wk cv.name && !aS) = false)
    (h5 : K.litShapeOkH (C.store c) V.wk cv = some true)
    (h6 : K.nodupH cv.lps = true)
    (h7 : K.closedH (C.store c) cv.type = some true)
    (h8 : K.hasFvarH (C.store c) cv.type = false)
    (h9 : K.allLPDefinedH (C.store c) cv.lps cv.type = some true)
    (h10 : resolveAtR C K V cv.type c = .ok ((), c1))
    (h11 : C.infer V 0 cv.type c1 = .ok (ty, c2))
    (h12 : C.ensureSort V 0 ty c2 = .ok (u, c3)) :
    checkConstantValAtR C K V cv aO aR aS c = .ok ((), c3) := by
  delta checkConstantValAtR
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.false_eq_true, ite_false, Bool.not_true]

/-! ## The stack frame: 48 bytes -/

theorem region48 (r : BitVec 64) :
    memRegion (r - 48#64) 48 = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (48 : Nat) = 8 + (8 + (8 + (8 + (8 + 8)))) from rfl, memRegion_split _ 8 _ (by decide),
    memRegion_split _ 8 _ (by decide), memRegion_split _ 8 _ (by decide), memRegion_split _ 8 _ (by decide),
    memRegion_split _ 8 8 (by decide)]
  have e1 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

/-- The stack bound at a call of the body (`rsp - 48`) from the entry's `lo + 48 + n ≤ rsp`. -/
theorem need48 {lo r : BitVec 64} {n : Nat} (h : lo.toNat + (48 + n) ≤ r.toNat) :
    lo.toNat + n ≤ (r - 48#64).toNat := by
  have := r.isLt; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia

/-- A handle below `2^32` survives `movl`. -/
theorem zext32 {w : BitVec 64} {h : Nat} (hw : w.toNat = h) (hh : h < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = h := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hw]
  have h1 : h % 2 ^ 32 = h := Nat.mod_eq_of_lt hh
  rw [h1]; exact Nat.mod_eq_of_lt (by lia)

/-! ## The flag byte and the allow bits -/

theorem natOpNameH_eq (wk : Wk) (h : Handle) : natOpNameH wk h =
    (natOpNamesH wk h || natDivModNamesH wk h || byteOpNamesH wk h || ofListGateNamesH wk h) := rfl

/-- `movzbl 20(..)` then `andl $31`: the flag number of the name node's word 2. -/
theorem flag_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 32)) &&& 31#32).toNat = flagNum w := by
  simp only [flagNum, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  rw [show (31 : Nat) % 2 ^ 32 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  lia

theorem flag_lt {w : BitVec 64} (h : BitVec.ult (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 32)) &&& 31#32) 8#32 = true) :
    flagNum w < 8 := by
  have h' := BitVec.lt_def.mp (BitVec.ult_iff_lt.mp h)
  rw [flag_toNat] at h'; simpa using h'

/-- A flag number below 8: neither an operator name nor a div/mod name. -/
theorem not_natOp {wk : Wk} {n : Handle} {w : BitVec 64} (hNF : NFlagOK wk n w) (h : flagNum w < 8) :
    natOpNameH wk n = false := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hNF
  have e1 : natOpNamesH wk n = false := Bool.eq_false_iff.2 fun e => by have := h1.1 e; lia
  have e2 : natDivModNamesH wk n = false := Bool.eq_false_iff.2 fun e => by have := h2.1 e; lia
  have e3 : byteOpNamesH wk n = false := Bool.eq_false_iff.2 fun e => by have := h3.1 e; lia
  have e4 : ofListGateNamesH wk n = false := Bool.eq_false_iff.2 fun e => by have := h4.1 e; lia
  rw [natOpNameH_eq, e1, e2, e3, e4]
  rfl

/-- The flags in `ecx`: bit 0 `aO`, bit 1 `aR`, bit 2 `aS`, bit 3 `k` (every level name of the type is declared). -/
theorem rcx_bits {r : BitVec 64} {aO aR aS k : Bool} (hcx : r.toNat = aO.toNat + 2 * aR.toNat + 4 * aS.toNat + 8 * k.toNat) :
    ((BitVec.setWidth 32 r &&& 1#32) = 0#32 ↔ aO = false) ∧ ((BitVec.setWidth 32 r &&& 2#32) = 0#32 ↔ aR = false) ∧
      ((BitVec.setWidth 32 r &&& 4#32) = 0#32 ↔ aS = false) := by
  have e : r = BitVec.ofNat 64 r.toNat := by simp
  rw [e, hcx]
  cases aO <;> cases aR <;> cases aS <;> cases k <;> decide

theorem rcx_bit3 {r : BitVec 64} {aO aR aS k : Bool} (hcx : r.toNat = aO.toNat + 2 * aR.toNat + 4 * aS.toNat + 8 * k.toNat) :
    (BitVec.setWidth 32 r &&& 8#32) = 0#32 ↔ k = false := by
  have e : r = BitVec.ofNat 64 r.toNat := by simp
  rw [e, hcx]
  cases aO <;> cases aR <;> cases aS <;> cases k <;> decide

theorem reduceOpNamesH_eq (wk : Wk) (h : Handle) :
    reduceOpNamesH wk h = (h == wk.get .reduceNatName || (h == wk.get .reduceBoolName || false)) := rfl

theorem sorryAxNameAtH_eq (wk : Wk) (h : Handle) : sorryAxNameAtH wk h = (h == wk.get .sorryAxName) := rfl

/-- `cmpl <slot>, %ebx` unequal: the name is not the slot's name. -/
theorem name_ne {r : BitVec 64} {v : BitVec 32} {n h : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) (hv : v.toNat = h)
    (hne : (BitVec.setWidth 32 r == v) = false) : (n == h) = false := by
  cases e : (n == h)
  · rfl
  · have e' : n = h := beq_iff_eq.mp e
    have : BitVec.setWidth 32 r = v := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, hr, hv, Nat.mod_eq_of_lt hn, e']
    rw [this] at hne; simp at hne

/-! ## The header word's range field and free-variable bit -/

theorem and_256 (x : Nat) : x &&& 256 = x / 256 % 2 * 256 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mul_two_pow,
    show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy i 8 with h | h | h
  · have : decide (8 ≤ i) = false := by simp; lia
    rw [this]; simp; lia
  · subst h; simp
  · have : decide (i - 8 < 1) = false := by simp; lia
    rw [this]; simp; lia

theorem fv_zero {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 256#32 = 0#32) : w.toNat / 256 % 2 = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (256#32).toNat = 256 from rfl, and_256] at this
  simp at this
  lia

/-! ## Loads -/

/-- A load whose fact the proof supplies: `xstep` takes it from the context (by `assumption`). -/
theorem wpS_rd [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} (a : BitVec 64) (w : Width) (v : w.type) (hr : MemRd (Satisfies P) a w v)
    (h : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := h hr

/-- A WP judgement under a memory assertion may assume the assertion satisfiable. -/
theorem wpS_sat [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} (h : (∃ m : Mem 64, Satisfies P m) → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) :=
  fun m hm => h ⟨m, hm⟩ m hm

/-- A load fact at an equal address. -/
theorem MemRd_addr {M : DataMem → Prop} {a a' : BitVec 64} {w : Width} {v : w.type} (hr : MemRd M a w v)
    (e : a = a') : MemRd M a' w v := e ▸ hr

/-! ## The machine side -/

variable [XHost] (T : CcvI)

/-- **`check_constant_val`** with one flag more in `rcx`, bit 3: it says that every level name of the type is declared (then neither `names_consts` nor
`all_lparams_defined` is asked). -/
def ccvWK : Contract (T.WArgs CcvArgs) :=
  T.amW
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.cv.name ∧
        t.regs.rsi.toBitVec = x.a.L ∧ t.regs.rdx.toBitVec.toNat = x.a.cv.type ∧
        (∃ k : Bool, t.regs.rcx.toBitVec.toNat = x.a.aO.toNat + 2 * x.a.aR.toNat + 4 * x.a.aS.toNat + 8 * k.toNat ∧
          (k = true → T.K.allLPDefinedH (T.stW x.σ) x.a.cv.lps x.a.cv.type = some true)) ∧
        T.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ T.CVLiveW x.σ x.a.cv ∧ ((T.stW x.σ).decNs x.a.cv.lps).isSome
      res := resU, need := ccvNeed }
    (fun x => liftC T.C (checkConstantValAtR T.C T.K (T.fvw x) x.a.cv x.a.aO x.a.aR x.a.aS) x.σ)

/-- Without the flag it is the contract of the callers that know nothing. -/
theorem ccvWR_ofK {d : Nat} {l : Int64} (h : (ccvWK T).Meets d l) : T.ccvWR.Meets d l := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hrest⟩, hargs'⟩ := hargs
  exact h x R ra t hcall ⟨h14, h15, ⟨hdi, hsi, hdx, ⟨false, by rw [hcx]; rfl, fun e => nomatch e⟩, hrest⟩, hargs'⟩ hacc hstk

inductive Cut [XHost] (T : CcvI) where
  | entry
  | red (g : T.G)
  | sry (g : T.G)
  | lit (g : T.G)
  | fv (g : T.G)
  | names (c : T.C.CS) (g : T.G)
  | both (c : T.C.CS) (g : T.G)

/-- The registers and the facts at a cut of the body (after the prologue), in layout `g`. -/
def Body (x : T.WArgs CcvArgs) (t s : MachineData) (g : T.G) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧
  s.regs.rbx.toBitVec.toNat = x.a.cv.name ∧ s.regs.rbp.toBitVec = x.a.L ∧
  s.regs.r12.toBitVec.toNat = x.a.cv.type ∧
  (∃ k : Bool, s.regs.r13.toBitVec.toNat = x.a.aO.toNat + 2 * x.a.aR.toNat + 4 * x.a.aS.toNat + 8 * k.toNat ∧
    (k = true → T.K.allLPDefinedH (T.stW x.σ) x.a.cv.lps x.a.cv.type = some true)) ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  T.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ T.CVLiveW x.σ x.a.cv ∧ T.LoOK g x.lo ∧
  x.lo.toNat + ccvNeed ≤ t.regs.rsp.toBitVec.toNat ∧
  T.Acc x.S x.B x.d ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  T.Grows x.σ x.g x.σ g ∧ T.fv x.σ g = T.fv x.σ x.g ∧ ((T.stW x.σ).decNs x.a.cv.lps).isSome

/-- The memory at a cut of the body: the return cell, the four saved registers, the pad, the call slot, the cells
of the entry's state in layout `g`, the stack area below the frame, the frame `R`. -/
def BMem (x : T.WArgs CcvArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : T.G) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
    (T.W x.S x.B x.d x.σ g ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat)) ∗ R

/-- The body's facts from the entry's, at a state `s'` after the prologue (layout `g`). -/
theorem body_entry {x : T.WArgs CcvArgs} {t s s' : MachineData} {g : T.G}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B)
    (hdi : s.regs.rdi.toBitVec.toNat = x.a.cv.name) (hsi : s.regs.rsi.toBitVec = x.a.L)
    (hdx : s.regs.rdx.toBitVec.toNat = x.a.cv.type)
    (hcx : ∃ k : Bool, s.regs.rcx.toBitVec.toNat = x.a.aO.toNat + 2 * x.a.aR.toNat + 4 * x.a.aS.toNat + 8 * k.toNat ∧
      (k = true → T.K.allLPDefinedH (T.stW x.σ) x.a.cv.lps x.a.cv.type = some true))
    (hL : T.LpsL x.S x.B x.d x.a.L x.a.cv.lps) (hcvl : T.CVLiveW x.σ x.a.cv) (hlo : T.LoOK x.g x.lo)
    (hneed : x.lo.toNat + (48 + 2048) ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : T.Acc x.S x.B x.d) (hsa : StackArea x.lo s.regs.rsp.toBitVec)
    (hg : T.Grows x.σ x.g x.σ g) (hfv : T.fv x.σ g = T.fv x.σ x.g)
    (hdn : ((T.stW x.σ).decNs x.a.cv.lps).isSome)
    (e_sp : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64)
    (e_bx : s'.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec))
    (e_bp : s'.regs.rbp = s.regs.rsi)
    (e_12 : s'.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))
    (e_13 : s'.regs.r13.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec))
    (e14 : s'.regs.r14 = s.regs.r14) (e15 : s'.regs.r15 = s.regs.r15) (edf : s'.df = false) (ek : Kept t s') :
    Body T x t s' g := by
  have hn := T.live_lt hcvl.1.1
  have ht := T.live_lt hcvl.2.1
  obtain ⟨k, hcx, hkn⟩ := hcx
  have hb : x.a.aO.toNat + 2 * x.a.aR.toNat + 4 * x.a.aS.toNat + 8 * k.toNat < 2 ^ 32 := by
    have := Bool.toNat_le x.a.aO; have := Bool.toNat_le x.a.aR; have := Bool.toNat_le x.a.aS; have := Bool.toNat_le k; lia
  refine ⟨by rw [e_sp, hsp], by rw [e_bx]; exact zext32 hdi hn, by rw [e_bp]; exact hsi,
    by rw [e_12]; exact zext32 hdx ht, ⟨k, by rw [e_13]; exact zext32 hcx hb, hkn⟩, e14.trans hsaved.2.2.2.2.1,
    e15.trans hsaved.2.2.2.2.2, edf, ek, by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15,
    by rw [← hsp]; exact hal, hL, hcvl, T.lo_grows _ _ _ _ _ hg hlo,
    by rw [← hsp]; simp only [ccvNeed, calleeNeed]; lia, hacc, by rw [← hsp]; exact hsa, hg, hfv, hdn⟩

theorem amW_ret {α β : Type} {sig : T.WSig α β} {m : T.WArgs α → Except Exit (β × DS T.C)} {x : T.WArgs α}
    {R : SepProp} {ra : Int64} {t st : MachineData} {v : β} {σ' : DS T.C} {g' : T.G}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : m x = .ok (v, σ')) (hres : sig.res v σ' st.noMem) (hg : T.Grows x.σ x.g σ' g')
    (hmem : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((T.W x.S x.B x.d σ' g' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (T.amW sig m).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono ?_ hmem
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj]
  refine sepConj_mono_left ?_
  simp only [CcvI.amW]
  refine entails_trans ?_ (sepExists_intro v)
  refine entails_trans ?_ (sepExists_intro (σ', g'))
  exact pure_intro ⟨hm, hres, hg⟩

omit [XHost] in
theorem liftC_eq {C : CoreI} {α : Type} {m : WM C.CS α} {σ : DS C} {a : α} {c : C.CS} (h : m σ.core = .ok (a, c)) :
    liftC C m σ = .ok (a, { σ with core := c }) := by
  unfold liftC; rw [h]

/-- The body's facts at a later state of the body (the saved registers and the frame unchanged, the layout grown). -/
theorem body_step {x : T.WArgs CcvArgs} {t s s' : MachineData} {g g' : T.G} (hb : Body T x t s g)
    (e_sp : s'.regs.rsp = s.regs.rsp) (e_bx : s'.regs.rbx = s.regs.rbx) (e_bp : s'.regs.rbp = s.regs.rbp)
    (e12 : s'.regs.r12 = s.regs.r12) (e13 : s'.regs.r13 = s.regs.r13) (e14 : s'.regs.r14 = s.regs.r14)
    (e15 : s'.regs.r15 = s.regs.r15) (edf : s'.df = false) (ek : Kept t s') (hg : T.Grows x.σ g x.σ g') :
    Body T x t s' g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := hb
  refine ⟨by rw [e_sp]; exact h1, by rw [e_bx]; exact h2, by rw [e_bp]; exact h3, by rw [e12]; exact h4,
    by rw [e13]; exact h5, e14.trans h6, e15.trans h7, edf, ek, h10, h11, h12, h13, h14,
    T.lo_grows _ _ _ _ _ hg h15, h16, h17, h18, T.grows_trans h19 hg, ?_, h21⟩
  rw [← h20]; exact T.fv_core x.σ g x.σ.core g' hg

/-- The model's steps 1..4 passed (at the call's view). -/
def F14 (x : T.WArgs CcvArgs) (n : Nat) : Prop :=
  ((T.fvw x).findV (T.stW x.σ) x.a.cv.name).isSome = false ∧
  (1 ≤ n → (natOpNameH (T.fvw x).wk x.a.cv.name && !x.a.aO) = false) ∧
  (2 ≤ n → (reduceOpNamesH (T.fvw x).wk x.a.cv.name && !x.a.aR) = false) ∧
  (3 ≤ n → (sorryAxNameAtH (T.fvw x).wk x.a.cv.name && !x.a.aS) = false)

/-- The model's steps 5..7 passed. -/
def F57 (x : T.WArgs CcvArgs) : Prop :=
  T.K.litShapeOkH (T.stW x.σ) (T.fvw x).wk x.a.cv = some true ∧ T.K.nodupH x.a.cv.lps = true ∧
  T.K.closedH (T.stW x.σ) x.a.cv.type = some true

/-- At `check_constant_val__both`: the names and the constants of the type are answered, the core's state is `c`; what the inference
and the sort still have to say for the whole check to accept. -/
def Both (x : T.WArgs CcvArgs) (c : T.C.CS) (g : T.G) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.r12.toBitVec.toNat = x.a.cv.type ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  T.LiveEW { x.σ with core := c } x.a.cv.type ∧ T.LoOK g x.lo ∧ x.lo.toNat + ccvNeed ≤ t.regs.rsp.toBitVec.toNat ∧
  T.Acc x.S x.B x.d ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  T.Grows x.σ x.g { x.σ with core := c } g ∧ T.fv { x.σ with core := c } g = T.fv x.σ x.g ∧
  ∀ ty c7 u c8, T.C.infer (T.fvw x) 0 x.a.cv.type c = .ok (ty, c7) → T.C.ensureSort (T.fvw x) 0 ty c7 = .ok (u, c8) →
    checkConstantValAtR T.C T.K (T.fvw x) x.a.cv x.a.aO x.a.aR x.a.aS x.σ.core = .ok ((), c8)

/-- At `check_constant_val__names`: the names of the type are answered, the core's state is `c`; what the constants, the inference and the
sort still have to say for the whole check to accept. -/
def Names (x : T.WArgs CcvArgs) (c : T.C.CS) (g : T.G) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.r12.toBitVec.toNat = x.a.cv.type ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  T.LiveEW { x.σ with core := c } x.a.cv.type ∧ T.LoOK g x.lo ∧ x.lo.toNat + ccvNeed ≤ t.regs.rsp.toBitVec.toNat ∧
  T.Acc x.S x.B x.d ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  T.Grows x.σ x.g { x.σ with core := c } g ∧ T.fv { x.σ with core := c } g = T.fv x.σ x.g ∧
  ∀ c6, liftC T.C (resolveAtR T.C T.K (T.fvw x) x.a.cv.type) { x.σ with core := c } = .ok ((), { x.σ with core := c6 }) →
    ∀ ty c7 u c8, T.C.infer (T.fvw x) 0 x.a.cv.type c6 = .ok (ty, c7) → T.C.ensureSort (T.fvw x) 0 ty c7 = .ok (u, c8) →
      checkConstantValAtR T.C T.K (T.fvw x) x.a.cv x.a.aO x.a.aR x.a.aS x.σ.core = .ok ((), c8)

/-- The memory there: `BMem` with the core's state `c`. -/
def BothMem (x : T.WArgs CcvArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : T.C.CS) (g : T.G) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
    (T.W x.S x.B x.d { x.σ with core := c } g ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat)) ∗ R

def cuts (x : T.WArgs CcvArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "check_constant_val"
    | .red _ => "check_constant_val__red"
    | .sry _ => "check_constant_val__sorry"
    | .lit _ => "check_constant_val__lit"
    | .fv _ => "check_constant_val__fv"
    | .names .. => "check_constant_val__names"
    | .both .. => "check_constant_val__both"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ccvWK T).args x s ∧ (ccvWK T).acc x s
    | .red g => fun s => Body T x t s g ∧ F14 T x 1
    | .sry g => fun s => Body T x t s g ∧ F14 T x 2
    | .lit g => fun s => Body T x t s g ∧ F14 T x 3
    | .fv g => fun s => Body T x t s g ∧ F14 T x 3 ∧ F57 T x ∧
        (T.K.hasFvarH (T.stW x.σ) x.a.cv.type = true ↔ s.regs.rax.toBitVec.toNat / 256 % 2 = 1)
    | .names c g => fun s => Names T x c g t s
    | .both c g => fun s => Both T x c g t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ccvWK T).pre x t.noMem ∗ R))
    | .red g => fun _ => SepProp.Satisfies (BMem T x R ra t g)
    | .sry g => fun _ => SepProp.Satisfies (BMem T x R ra t g)
    | .lit g => fun _ => SepProp.Satisfies (BMem T x R ra t g)
    | .fv g => fun _ => SepProp.Satisfies (BMem T x R ra t g)
    | .names c g => fun _ => SepProp.Satisfies (BothMem T x R ra t c g)
    | .both c g => fun _ => SepProp.Satisfies (BothMem T x R ra t c g)
  meas
    | .entry => fun _ => 6
    | .red _ => fun _ => 5
    | .sry _ => fun _ => 4
    | .lit _ => fun _ => 3
    | .fv _ => fun _ => 2
    | .names .. => fun _ => 1
    | .both .. => fun _ => 0

theorem fv_same {σ : DS T.C} {g g' : T.G} (h : T.Grows σ g σ g') : T.fv σ g' = T.fv σ g :=
  T.fv_core σ g σ.core g' h

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hF : T.envFindW.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : T.WArgs CcvArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T x R ra t).Region ((ccvWK T).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hL, hcvl, hdn⟩, hlo, hneed⟩,
    ⟨hacc, hsa⟩⟩ := hpre
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  simp only [ccvWK, CcvI.amW, MachineData.noMem] at hneed ⊢
  simp only [ccvNeed, calleeNeed] at hneed
  rw [← hsp]
  rw [stack_split x.lo s.regs.rsp.toBitVec 48 (by lia), region48]
  have hst : StackAt 48 s.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd48, hwr48⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw40 : WrOK (s.regs.rsp.toBitVec - 40#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw48 : WrOK (s.regs.rsp.toBitVec - 48#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hn := T.live_lt hcvl.1.1
  have hsa48 : StackArea x.lo (s.regs.rsp.toBitVec - 48#64) := hsa.below (n := 48) (by lia)
  have hn48 := need48 hneed
  have hstk48 : StackAt 0 (s.regs.rsp.toBitVec - 48#64) := hsa48.guard (by lia)
  have h48 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xrun hk
  xcallHe hF with (⟨x.S, x.B, x.d, x.σ, x.g, x.lo, x.a.cv.name⟩ : T.WArgs Handle) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [CcvI.envFindW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [CcvI.envFindW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨h14, h15, ⟨zext32 hdi hn, hcvl.1⟩, hlo, by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [CcvI.envFindW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨hacc, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 hres1
  simp only [CcvI.envFindW, CcvI.amW]
  refine wpS_open2 (fun b p1 hp => ?_)
  obtain ⟨σ1, g1⟩ := p1
  obtain ⟨hm1, hr1, hg1⟩ := hp
  simp only [Except.ok.injEq, Prod.mk.injEq] at hm1
  obtain ⟨hb1, rfl⟩ := hm1
  have hfv1 : T.fv x.σ g1 = T.fv x.σ x.g := fv_same T hg1
  refine wpS_sat (fun hsatm => ?_)
  obtain ⟨mm, hmm⟩ := hsatm
  obtain ⟨wf, hNF, hRdf, hRdW⟩ :=
    T.nflag x.S x.B x.d x.σ g1 x.a.cv.name hcvl.1 ⟨mm, _, Satisfies.mono (by xent) hmm⟩
  have hz : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 x.a.cv.name :=
    BitVec.eq_of_toNat_eq (by rw [zext32 hdi hn, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by lia)).symm)
  have hea : x.B + BitVec.ofNat 64 (4 * x.a.cv.name + 16) + BitVec.ofNat 64 4 =
      s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64 + 20#64 := by
    rw [hz, h15]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrdf : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64 +
      20#64) 1 := hea ▸ (hRdf hacc).within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' rfl hkept, by xdrop hm⟩
  refine wpS_rd _ .W8 _ (MemRd_addr (hRdW _ ?Fr ?hP) hea) (fun hr => ?_)
  case hP => xent
  have hfind : s1.regs.rax.toBitVec = 0#64 → ((T.fvw x).findV (T.stW x.σ) x.a.cv.name).isSome = false := by
    intro h0
    cases b
    · exact hb1
    · exact absurd h0 (hr1.mpr rfl)
  have hwk1 : (T.fvw x).wk = (T.fv x.σ g1).wk := by rw [hfv1]
  have hB := fun (s' : MachineData) => body_entry T (s' := s') hsp hsaved hal h14 h15 hdi hsi hdx hcx hL hcvl hlo
    hneed hacc hsa hg1 hfv1 hdn
  xrun hk
  ·
    have h0 : s1.regs.rax.toBitVec = 0#64 := ‹_›
    have hlt : BitVec.ult (BitVec.setWidth 32 (BitVec.setWidth 8 (wf >>> 32)) &&& 31#32) 8#32 = true := ‹_›
    xcut (.red g1)
    · refine ⟨hB _ rfl rfl rfl rfl rfl rfl rfl rfl hkept, hfind h0, fun _ => ?_, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
      rw [hwk1, not_natOp hNF (flag_lt hlt), Bool.false_and]
    · simp only [BMem]
      rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
      xsep hm
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' rfl hkept, by xdrop hm⟩
  ·
    have h0 : s1.regs.rax.toBitVec = 0#64 := ‹_›
    have hbit : (BitVec.setWidth 32 s.regs.rcx.toBitVec &&& 1#32 == 0#32) = false := ‹_›
    have haO : x.a.aO = true := by
      cases e : x.a.aO
      · exact absurd ((rcx_bits hcx.choose_spec.1).1.mpr e) (by simpa using hbit)
      · rfl
    xcut (.red g1)
    · refine ⟨hB _ rfl rfl rfl rfl rfl rfl rfl rfl hkept, hfind h0, fun _ => ?_, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
      rw [haO, Bool.not_true, Bool.and_false]
    · simp only [BMem]
      rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_red {k : Nat} (hk : XInfixAt code k) (x : T.WArgs CcvArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : T.G) : (cuts T x R ra t).Region ((ccvWK T).Outcome 0 x R ra t) (.red g) := by
  xenter hk
  obtain ⟨hbody, hF⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hal, hL, hcvl, hlo, hneed, hacc, hsa, hg,
    hfv, hdn⟩ := id hbody
  obtain ⟨hs, hHOK, hHrd, hHW⟩ :=
    T.harea x.S x.B x.d x.σ g ⟨m, _, Satisfies.mono (by (try simp only [BMem]); xent) hmem⟩
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hl58 : 58 < hs.length := (hHOK .reduceBoolName).1
  have hl57 : 57 < hs.length := (hHOK .reduceNatName).1
  have hv57 : (hs.getD 57 0#32).toNat = (T.fvw x).wk.get .reduceNatName := by
    have := (hHOK .reduceNatName).2; rw [hfv] at this; exact this
  have hv58 : (hs.getD 58 0#32).toNat = (T.fvw x).wk.get .reduceBoolName := by
    have := (hHOK .reduceBoolName).2; rw [hfv] at this; exact this
  have hn := T.live_lt hcvl.1.1
  have hP : BMem T x R ra t g ⊢ T.W x.S x.B x.d x.σ g ∗ ?Fh := by
    simp only [BMem]; xent
  have hr57 := hHW _ _ 57 (s.regs.r14.toBitVec + 8420#64) hP hl57 (by decide) (by rw [hS'])
  have hr58 := hHW _ _ 58 (s.regs.r14.toBitVec + 8424#64) hP hl58 (by decide) (by rw [hS'])
  have hrd57 : RdOK (s.regs.r14.toBitVec + 8420#64) 4 := (hHrd hacc).within (by rw [hS']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hrd58 : RdOK (s.regs.r14.toBitVec + 8424#64) 4 := (hHrd hacc).within (by rw [hS']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hbits := rcx_bits h13.choose_spec.1
  refine wpS_rd _ .W32 _ hr57 (fun _ => ?_)
  xrun hk
  ·
    have hne57 : (BitVec.setWidth 32 s.regs.rbx.toBitVec == hs.getD 57 0#32) = false := ‹_›
    refine wpS_rd _ .W32 _ hr58 (fun _ => ?_)
    xrun hk
    ·
      have hne58 : (BitVec.setWidth 32 s.regs.rbx.toBitVec == hs.getD 58 0#32) = false := ‹_›
      xcut (.sry g)
      · refine ⟨hbody, hF.1, fun _ => hF.2.1 (by lia), fun _ => ?_, fun h => absurd h (by decide)⟩
        rw [reduceOpNamesH_eq, name_ne hbx hn hv57 hne57, name_ne hbx hn hv58 hne58]; rfl
      · exact hm
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.reject h14 h15 hdf hkept, by xdrop hm⟩
    ·
      have hbit : (BitVec.setWidth 32 s.regs.r13.toBitVec &&& 2#32 == 0#32) = false := ‹_›
      have haR : x.a.aR = true := by
        cases e : x.a.aR
        · exact absurd (hbits.2.1.mpr e) (by simpa using hbit)
        · rfl
      xcut (.sry g)
      · refine ⟨hbody, hF.1, fun _ => hF.2.1 (by lia), fun _ => ?_, fun h => absurd h (by decide)⟩
        rw [haR, Bool.not_true, Bool.and_false]
      · exact hm
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14 h15 hdf hkept, by xdrop hm⟩
  ·
    have hbit : (BitVec.setWidth 32 s.regs.r13.toBitVec &&& 2#32 == 0#32) = false := ‹_›
    have haR : x.a.aR = true := by
      cases e : x.a.aR
      · exact absurd (hbits.2.1.mpr e) (by simpa using hbit)
      · rfl
    xcut (.sry g)
    · refine ⟨hbody, hF.1, fun _ => hF.2.1 (by lia), fun _ => ?_, fun h => absurd h (by decide)⟩
      rw [haR, Bool.not_true, Bool.and_false]
    · exact hm

set_option maxHeartbeats 4000000 in
theorem r_sry {k : Nat} (hk : XInfixAt code k) (x : T.WArgs CcvArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : T.G) : (cuts T x R ra t).Region ((ccvWK T).Outcome 0 x R ra t) (.sry g) := by
  xenter hk
  obtain ⟨hbody, hF⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hal, hL, hcvl, hlo, hneed, hacc, hsa, hg,
    hfv, hdn⟩ := id hbody
  obtain ⟨hs, hHOK, hHrd, hHW⟩ :=
    T.harea x.S x.B x.d x.σ g ⟨m, _, Satisfies.mono (by (try simp only [BMem]); xent) hmem⟩
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hl24 : 24 < hs.length := (hHOK .sorryAxName).1
  have hv24 : (hs.getD 24 0#32).toNat = (T.fvw x).wk.get .sorryAxName := by
    have := (hHOK .sorryAxName).2; rw [hfv] at this; exact this
  have hn := T.live_lt hcvl.1.1
  have hP : BMem T x R ra t g ⊢ T.W x.S x.B x.d x.σ g ∗ ?Fh := by
    simp only [BMem]; xent
  have hr24 := hHW _ _ 24 (s.regs.r14.toBitVec + 8288#64) hP hl24 (by decide) (by rw [hS'])
  have hrd24 : RdOK (s.regs.r14.toBitVec + 8288#64) 4 := (hHrd hacc).within (by rw [hS']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hbits := rcx_bits h13.choose_spec.1
  refine wpS_rd _ .W32 _ hr24 (fun _ => ?_)
  xrun hk
  ·
    have hne : (BitVec.setWidth 32 s.regs.rbx.toBitVec == hs.getD 24 0#32) = false := ‹_›
    xcut (.lit g)
    · refine ⟨hbody, hF.1, fun _ => hF.2.1 (by lia), fun _ => hF.2.2.1 (by lia), fun _ => ?_⟩
      rw [sorryAxNameAtH_eq, name_ne hbx hn hv24 hne]; rfl
    · exact hm
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14 h15 hdf hkept, by xdrop hm⟩
  ·
    have hbit : (BitVec.setWidth 32 s.regs.r13.toBitVec &&& 4#32 == 0#32) = false := ‹_›
    have haS : x.a.aS = true := by
      cases e : x.a.aS
      · exact absurd (hbits.2.2.mpr e) (by simpa using hbit)
      · rfl
    xcut (.lit g)
    · refine ⟨hbody, hF.1, fun _ => hF.2.1 (by lia), fun _ => hF.2.2.1 (by lia), fun _ => ?_⟩
      rw [haS, Bool.not_true, Bool.and_false]
    · exact hm

set_option maxHeartbeats 4000000 in
theorem r_lit {k : Nat} (hk : XInfixAt code k)
    (hLS : T.litShapeW.Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : T.lpsNodupW.Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : T.hlbW.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (x : T.WArgs CcvArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : T.G) : (cuts T x R ra t).Region ((ccvWK T).Outcome 0 x R ra t) (.lit g) := by
  xenter hk
  obtain ⟨hbody, hF⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hal, hL, hcvl, hlo, hneed, hacc, hsa, hg,
    hfv, hdn⟩ := id hbody
  have hn := T.live_lt hcvl.1.1
  have ht := T.live_lt hcvl.2.1
  simp only [ccvNeed, calleeNeed] at hneed
  have hsa48 : StackArea x.lo (t.regs.rsp.toBitVec - 48#64) := hsa.below (n := 48) (by lia)
  have hn48 := need48 hneed
  have hstk48 : StackAt 0 (t.regs.rsp.toBitVec - 48#64) := hsa48.guard (by lia)
  have h48 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h48' : t.regs.rsp.toBitVec - 40#64 - 8 = t.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  xrun hk
  xcallHe hLS with (⟨x.S, x.B, x.d, x.σ, g, x.lo, ⟨x.a.cv, x.a.L⟩⟩ : T.WArgs CvL) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [BMem, CcvI.litShapeW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [CcvI.litShapeW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨hS', hB', ⟨zext32 hbx hn, hbp, zext32 h12 ht, hL, hcvl, hdn⟩, hlo, by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [CcvI.litShapeW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨hacc, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 hres2
  simp only [CcvI.litShapeW, CcvI.amW]
  refine wpS_open2 (fun b2 p2 hp => ?_)
  obtain ⟨σ2, g2⟩ := p2
  obtain ⟨hm2, hr2, hg2⟩ := hp
  obtain ⟨hlit, rfl⟩ := pureChk_ok hm2
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by rw [show s.regs.rsp.toBitVec - 8#64 = _ from h48]; exact hsa48
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by rw [show s.regs.rsp.toBitVec - 8#64 = _ from h48]; exact hstk48
  have hn8 : x.lo.toNat + 2048 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by rw [show s.regs.rsp.toBitVec - 8#64 = _ from h48]; exact hn48
  have hlen := T.lps_len _ _ _ _ _ hL
  have hrdL : RdOK s.regs.rbp.toBitVec 4 := hbp ▸ T.lps_rd _ _ _ _ _ hL hacc
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
  have hz2 : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := ‹_›
  have hb2 : b2 = true := hr2.mp (fun e => by
    have e' : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := e
    simp [e'] at hz2)
  subst hb2
  have hlitT : T.K.litShapeOkH (T.stW x.σ) (T.fvw x).wk x.a.cv = some true := by
    have e : (T.fvw x).wk = (T.fv x.σ g).wk := by rw [hfv]
    rw [e]; exact hlit
  refine wpS_rd _ .W32 _ (MemRd_addr (T.lps_cnt x.S x.B x.d x.σ g2 x.a.L x.a.cv.lps _ ?Fc hL ?hPc) hbp.symm)
    (fun _ => ?_)
  case hPc => xent
  xrun hk
  xcallHe hND with (⟨x.S, x.B, x.d, x.σ, g2, x.lo, ⟨x.a.cv, x.a.L⟩⟩ : T.WArgs CvL) (frame := F2)
  case hd => decide
  case hmem =>
    simp only [CcvI.lpsNodupW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [CcvI.lpsNodupW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hS', hB', ⟨by rw [hbp], ?_, hL, hcvl⟩, T.lo_grows _ _ _ _ _ hg2 hlo, by simp only [calleeNeed]; lia⟩
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  case hacc =>
    simp only [CcvI.lpsNodupW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hacc, hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s3 hres3
  simp only [CcvI.lpsNodupW, CcvI.amW]
  refine wpS_open2 (fun b3 p3 hp => ?_)
  obtain ⟨σ3, g3⟩ := p3
  obtain ⟨hm3, hr3, hg3⟩ := hp
  simp only [Except.ok.injEq, Prod.mk.injEq] at hm3
  obtain ⟨hb3, rfl⟩ := hm3
  refine wpS_sat (fun hsatm => ?_)
  obtain ⟨mm, hmm⟩ := hsatm
  obtain ⟨w3, hH3, hRd3, hW3⟩ :=
    T.hdr x.S x.B x.d x.σ g3 x.a.cv.type hcvl.2 ⟨mm, _, Satisfies.mono (by xent) hmm⟩
  have hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 x.a.cv.type :=
    BitVec.eq_of_toNat_eq (by rw [h12, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by lia)).symm)
  have hea3 : x.B + BitVec.ofNat 64 (4 * x.a.cv.type) = s.regs.r15.toBitVec + s.regs.r12.toBitVec * 4#64 := by
    rw [hr12, hB']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrd3 : RdOK (s.regs.r15.toBitVec + s.regs.r12.toBitVec * 4#64) 4 := hea3 ▸ hRd3 hacc
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14 h15 rfl hkept, by xdrop hm⟩
  have hz3 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := ‹_›
  have hnd : T.K.nodupH x.a.cv.lps = true := by
    rw [hb3]; exact hr3.mp (fun e => by
      have e' : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := e
      simp [e'] at hz3)
  refine wpS_rd _ .W32 _ (MemRd_addr (hW3 _ ?Q3 ?hP3) hea3) (fun _ => ?_)
  case hP3 => xent
  have h48v : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xrun hk
  ·
    have hr0 := ValueCheck.range_zero32 (u := w3) ‹_›
    xcut (.fv g3)
    · exact ⟨body_step T hbody rfl rfl rfl rfl rfl rfl rfl rfl hkept (T.grows_trans hg2 hg3), hF,
        ⟨hlitT, hnd, hH3.1 hr0⟩, hH3.2.2.2.1⟩
    · simp only [BMem]
      rw [h48v] at hm
      xsep hm
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14 h15 rfl hkept, by xdrop hm⟩
  have hsat := ValueCheck.range_sat32 (u := w3) ‹_›
  xcallHe hH with (⟨x.S, x.B, x.d, x.σ, g3, x.lo, x.a.cv.type⟩ : T.WArgs Handle) (frame := F3)
  case hd => decide
  case hmem =>
    simp only [CcvI.hlbW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [CcvI.hlbW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hS', hB', ⟨trivial, trivial, zext32 h12 ht, hcvl.2⟩, T.lo_grows _ _ _ _ _ (T.grows_trans hg2 hg3) hlo,
      by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [CcvI.hlbW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hacc, hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s4 hres4
  simp only [CcvI.hlbW, CcvI.amW]
  refine wpS_open2 (fun b4 p4 hp => ?_)
  obtain ⟨σ4, g4⟩ := p4
  obtain ⟨hm4, hr4, hg4⟩ := hp
  simp only [Except.ok.injEq, Prod.mk.injEq] at hm4
  obtain ⟨hb4, rfl⟩ := hm4
  refine wpS_sat (fun hsatm => ?_)
  obtain ⟨mm, hmm⟩ := hsatm
  obtain ⟨w4, hH4, hRd4, hW4⟩ :=
    T.hdr x.S x.B x.d x.σ g4 x.a.cv.type hcvl.2 ⟨mm, _, Satisfies.mono (by xent) hmm⟩
  have hrd4 : RdOK (s.regs.r15.toBitVec + s.regs.r12.toBitVec * 4#64) 4 := hea3 ▸ hRd4 hacc
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14 h15 rfl hkept, by xdrop hm⟩
  have hz4 : BitVec.setWidth 32 s4.regs.rax.toBitVec = 0#32 := ‹_›
  have hhlb : T.hlb (T.stW x.σ) x.a.cv.type = false := by
    rw [hb4]
    cases b4
    · rfl
    · exact absurd hz4 (hr4.mpr rfl)
  refine wpS_rd _ .W32 _ (MemRd_addr (hW4 _ ?Q4 ?hP4) hea3) (fun _ => ?_)
  case hP4 => xent
  xrun hk
  xcut (.fv g4)
  · refine ⟨body_step T hbody rfl rfl rfl rfl rfl rfl rfl rfl hkept
      (T.grows_trans hg2 (T.grows_trans hg3 hg4)), hF, ⟨hlitT, hnd, ?_⟩, hH4.2.2.2.1⟩
    rw [hH3.2.2.1 hsat, hhlb]; rfl
  · simp only [BMem]
    rw [h48v] at hm
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_fv {k : Nat} (hk : XInfixAt code k)
    (hFi : T.namesFirstWR.Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : T.namesConstsWR.Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : T.allLPW.Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (x : T.WArgs CcvArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : T.G) : (cuts T x R ra t).Region ((ccvWK T).Outcome 0 x R ra t) (.fv g) := by
  xenter hk
  obtain ⟨hbody, hF, h57, hfvb⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hal, hL, hcvl, hlo, hneed, hacc, hsa, hg,
    hfv, hdn⟩ := id hbody
  have hn := T.live_lt hcvl.1.1
  have ht := T.live_lt hcvl.2.1
  simp only [ccvNeed, calleeNeed] at hneed
  have hsa48 : StackArea x.lo (t.regs.rsp.toBitVec - 48#64) := hsa.below (n := 48) (by lia)
  have hn48 := need48 hneed
  have hstk48 : StackAt 0 (t.regs.rsp.toBitVec - 48#64) := hsa48.guard (by lia)
  have h48 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [show s.regs.rsp.toBitVec - 8#64 = _ from h48]; exact hsa48
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by
    rw [show s.regs.rsp.toBitVec - 8#64 = _ from h48]; exact hstk48
  have hn8 : x.lo.toNat + 2048 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by
    rw [show s.regs.rsp.toBitVec - 8#64 = _ from h48]; exact hn48
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14 h15 hdf hkept, by xdrop hm⟩
  all_goals
    have hfv0 : T.K.hasFvarH (T.stW x.σ) x.a.cv.type = false := by
      have h0 := fv_zero (w := s.regs.rax.toBitVec) ‹_›
      cases e : T.K.hasFvarH (T.stW x.σ) x.a.cv.type
      · rfl
      · have := hfvb.mp e; lia
  all_goals
    have hval : ∀ {c6 : T.C.CS}, T.K.allLPDefinedH (T.stW x.σ) x.a.cv.lps x.a.cv.type = some true →
        resolveAtR T.C T.K (T.fvw x) x.a.cv.type x.σ.core = .ok ((), c6) → ∀ ty c7 u c8, T.C.infer (T.fvw x) 0 x.a.cv.type c6 = .ok (ty, c7) →
        T.C.ensureSort (T.fvw x) 0 ty c7 = .ok (u, c8) → checkConstantValAtR T.C T.K (T.fvw x) x.a.cv x.a.aO x.a.aR x.a.aS x.σ.core = .ok ((), c8) :=
      fun h9 h10 _ _ _ _ h11 h12 => ccvAt_of hF.1 (hF.2.1 (by lia)) (hF.2.2.1 (by lia)) (hF.2.2.2 (by lia)) h57.1 h57.2.1 h57.2.2 hfv0 h9 h10 h11 h12
  case ht =>
    obtain ⟨kn, hr13, hkn⟩ := h13
    have hz : (BitVec.setWidth 32 s.regs.r13.toBitVec &&& 8#32 == 0#32) = false := ‹_›
    have hk1 : kn = true := by
      cases kn with
      | true => rfl
      | false => rw [(rcx_bit3 hr13).mpr rfl] at hz; exact absurd hz (by decide)
    xcut (.names x.σ.core g)
    · exact ⟨hsp, h12, h14, h15, hdf, hkept, hS, hB, hal, hcvl.2, hlo, by simp only [ccvNeed, calleeNeed]; lia, hacc, hsa, hg, hfv,
        fun c6 h10 => hval (hkn hk1) (liftC_ok h10).1⟩
    · simp only [BMem] at hm
      simp only [BothMem]
      xsep hm
  xcallHe hFi with (⟨x.S, x.B, x.d, x.σ, g, x.lo, ⟨x.a.cv.lps, x.a.L, x.a.cv.type⟩⟩ : T.WArgs LpsE) (frame := Ff)
  case hd => decide
  case hmem =>
    simp only [BMem, CcvI.namesFirstWR, CcvI.allLPW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [CcvI.namesFirstWR, CcvI.allLPW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨hS', hB', ⟨hbp, zext32 h12 ht, hL, hcvl.2⟩, hlo, by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [CcvI.namesFirstWR, CcvI.allLPW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨hacc, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro sf _
  simp only [CcvI.namesFirstWR]
  refine wpS_open2 (fun r g1 hp => ?_)
  obtain ⟨hsay, hrf, hgf⟩ := hp
  have hlo1 := T.lo_grows _ _ _ _ _ hgf hlo
  have hg1 := T.grows_trans hg hgf
  have hfv1 : T.fv x.σ g1 = T.fv x.σ x.g := (fv_same T hgf).trans hfv
  xrun hk
  ·
    have hr1 := firstW_yes hrf ‹BitVec.setWidth 32 sf.regs.rax.toBitVec = 1#32›
    xcut (.names x.σ.core g1)
    · exact ⟨hsp, h12, h14, h15, rfl, hkept, hS, hB, hal, hcvl.2, hlo1, by simp only [ccvNeed, calleeNeed]; lia, hacc, hsa, hg1, hfv1,
        fun c6 h10 => hval (hsay _ hr1) (liftC_ok h10).1⟩
    · simp only [BothMem]
      rw [show s.regs.rsp.toBitVec - 8#64 = _ from h48] at hm
      xsep hm
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14 h15 rfl hkept, by xdrop hm⟩
  xcallHe hN with (⟨x.S, x.B, x.d, x.σ, g1, x.lo, ⟨x.a.cv.lps, x.a.L, x.a.cv.type⟩⟩ : T.WArgs LpsE) (frame := F0)
  case hd => decide
  case hmem =>
    simp only [CcvI.namesConstsWR, CcvI.allLPW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [CcvI.namesConstsWR, CcvI.allLPW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨hS', hB', ⟨hbp, zext32 h12 ht, hL, hcvl.2⟩, hlo1, by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [CcvI.namesConstsWR, CcvI.allLPW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨hacc, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s4 hres4
  simp only [CcvI.namesConstsWR]
  refine wpS_open2 (fun b4 p4 hp => ?_)
  obtain ⟨σ4, g4⟩ := p4
  obtain ⟨hnc, hr4, hg4⟩ := hp
  obtain ⟨c5, rfl⟩ := hnc.core
  replace hnc : NcSays T.C T.K (T.fvw x) x.a.cv.lps x.a.cv.type x.σ b4 { x.σ with core := c5 } := by
    rw [show T.fvw x = T.fv x.σ g1 from hfv1.symm]; exact hnc
  have hfv4 : T.fv { x.σ with core := c5 } g4 = T.fv x.σ x.g := (T.fv_core x.σ g1 c5 g4 hg4).trans hfv1
  have hlv4 : T.LiveEW { x.σ with core := c5 } x.a.cv.type := ⟨T.live_grows hg4 hcvl.2.1, T.dec_grows hg4 hcvl.2.2⟩
  xrun hk
  ·
    have hz4 : (BitVec.setWidth 32 s4.regs.rax.toBitVec == 0#32) = false := ‹_›
    have hb4 : b4 = true := hr4.mp (fun e => by
      have e' : BitVec.setWidth 32 s4.regs.rax.toBitVec = 0#32 := e
      simp [e'] at hz4)
    obtain ⟨hal4, hrs4⟩ := hnc.yes hb4
    xcut (.both c5 g4)
    · exact ⟨hsp, h12, h14, h15, rfl, hkept, hS, hB, hal, hlv4, T.lo_grows _ _ _ _ _ hg4 hlo1, by simp only [ccvNeed, calleeNeed]; lia, hacc, hsa,
        T.grows_trans hg1 hg4, hfv4, hval hal4 (liftC_ok hrs4).1⟩
    · simp only [BothMem]
      rw [show s.regs.rsp.toBitVec - 8#64 = _ from h48] at hm
      xsep hm
  have hb4 : b4 = false := by
    have hz4 : BitVec.setWidth 32 s4.regs.rax.toBitVec = 0#32 := ‹_›
    cases b4 with
    | false => rfl
    | true => exact absurd hz4 (hr4.mpr rfl)
  obtain ⟨hnA, hnR⟩ := hnc.no hb4
  xcallHe hA with (⟨x.S, x.B, x.d, { x.σ with core := c5 }, g4, x.lo, ⟨x.a.cv.lps, x.a.L, x.a.cv.type⟩⟩ : T.WArgs LpsE) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [CcvI.allLPW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [CcvI.allLPW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hS', hB', ⟨hbp, zext32 h12 ht, hL, hlv4⟩, T.lo_grows _ _ _ _ _ hg4 hlo1, by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [CcvI.allLPW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hacc, hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s5 hres5
  simp only [CcvI.allLPW, CcvI.amW]
  refine wpS_open2 (fun b5 p5 hp => ?_)
  obtain ⟨σ5, g5⟩ := p5
  obtain ⟨hm5, hr5, hg5⟩ := hp
  obtain ⟨hal5, rfl⟩ := pureChk_ok hm5
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14 h15 rfl hkept, by xdrop hm⟩
  have hz5 : (BitVec.setWidth 32 s5.regs.rax.toBitVec == 0#32) = false := ‹_›
  have hb5 : b5 = true := hr5.mp (fun e => by
    have e' : BitVec.setWidth 32 s5.regs.rax.toBitVec = 0#32 := e
    simp [e'] at hz5)
  subst hb5
  have hfv5 : T.fv { x.σ with core := c5 } g5 = T.fv x.σ x.g := (fv_same T hg5).trans hfv4
  have hlv5 : T.LiveEW { x.σ with core := c5 } x.a.cv.type := ⟨T.live_grows hg5 hlv4.1, T.dec_grows hg5 hlv4.2⟩
  xrun hk
  xcut (.names c5 g5)
  · exact ⟨hsp, h12, h14, h15, rfl, hkept, hS, hB, hal, hlv5, T.lo_grows _ _ _ _ _ (T.grows_trans hg4 hg5) hlo1, by simp only [ccvNeed, calleeNeed]; lia, hacc, hsa,
      T.grows_trans hg1 (T.grows_trans hg4 hg5), hfv5, fun c6 h10 => hval (hnA.symm.trans hal5) (by rw [hnR] at h10; exact (liftC_ok h10).1)⟩
  · try simp only [callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero] at hm
    simp only [BothMem]
    rw [show s.regs.rsp.toBitVec - 8#64 = _ from h48] at hm
    xsep hm

set_option maxHeartbeats 4000000 in
/-- `check_constant_val__names`: the constants of the type. -/
theorem r_names {k : Nat} (hk : XInfixAt code k)
    (hR : T.resolveWR.Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (x : T.WArgs CcvArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (c5 : T.C.CS) (g5 : T.G) : (cuts T x R ra t).Region ((ccvWK T).Outcome 0 x R ra t) (.names c5 g5) := by
  xenter hk
  obtain ⟨hsp, h12, h14, h15, hdf, hkept, hS, hB, hal, hlv5, hlo, hneed, hacc, hsa, hg, hfv5, hval⟩ := hpre
  have ht := T.live_lt hlv5.1
  simp only [ccvNeed, calleeNeed] at hneed
  have hsa48 : StackArea x.lo (t.regs.rsp.toBitVec - 48#64) := hsa.below (n := 48) (by lia)
  have hn48 := need48 hneed
  have hstk48 : StackAt 0 (t.regs.rsp.toBitVec - 48#64) := hsa48.guard (by lia)
  have h48 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  simp only [BothMem]
  xrun hk
  xcallHe hR with (⟨x.S, x.B, x.d, { x.σ with core := c5 }, g5, x.lo, x.a.cv.type⟩ : T.WArgs Handle) (frame := F6)
  case hd => decide
  case hmem =>
    simp only [CcvI.resolveWR, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [CcvI.resolveWR, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨hS', hB', ⟨zext32 h12 ht, hlv5⟩, hlo, by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [CcvI.resolveWR, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨hacc, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s6 hres6
  simp only [CcvI.resolveWR, CcvI.amW]
  refine wpS_open2 (fun u6 p6 hp => ?_)
  obtain ⟨σ6, g6⟩ := p6
  obtain ⟨hm6, -, hg6⟩ := hp
  rw [show T.fvw _ = T.fvw x from hfv5] at hm6
  obtain ⟨hres6c, hσ6⟩ := liftC_ok hm6
  obtain ⟨c6, rfl⟩ : ∃ c, σ6 = { x.σ with core := c } := ⟨_, hσ6⟩
  have hfv6 : T.fv { x.σ with core := c6 } g6 = T.fv x.σ x.g := (T.fv_core { x.σ with core := c5 } g5 c6 g6 hg6).trans hfv5
  have hlv6 : T.LiveEW { x.σ with core := c6 } x.a.cv.type := ⟨T.live_grows hg6 hlv5.1, T.dec_grows hg6 hlv5.2⟩
  xrun hk
  xcut (.both c6 g6)
  · exact ⟨hsp, h12, h14, h15, rfl, hkept, hS, hB, hal, hlv6, T.lo_grows _ _ _ _ _ hg6 hlo, by simp only [ccvNeed, calleeNeed]; lia, hacc, hsa,
      T.grows_trans hg hg6, hfv6, hval c6 hm6⟩
  · simp only [callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero] at hm
    simp only [BothMem]
    rw [h48] at hm
    xsep hm

set_option maxHeartbeats 4000000 in
/-- `check_constant_val__both`: the inference and the sort, the epilogue. -/
theorem r_both {k : Nat} (hk : XInfixAt code k)
    (hI : T.inferW.Meets 0 (Kraken.Labels.label! "infer"))
    (hE : T.ensureSortW.Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (x : T.WArgs CcvArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (c6 : T.C.CS) (g6 : T.G) : (cuts T x R ra t).Region ((ccvWK T).Outcome 0 x R ra t) (.both c6 g6) := by
  xenter hk
  obtain ⟨hsp, h12, h14, h15, hdf, hkept, hS, hB, hal, hlv6, hlo, hneed, hacc, hsa, hg, hfv6, hval0⟩ := hpre
  have ht := T.live_lt hlv6.1
  simp only [ccvNeed, calleeNeed] at hneed
  have hsa48 : StackArea x.lo (t.regs.rsp.toBitVec - 48#64) := hsa.below (n := 48) (by lia)
  have hn48 := need48 hneed
  have hstk48 : StackAt 0 (t.regs.rsp.toBitVec - 48#64) := hsa48.guard (by lia)
  have h48 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [show s.regs.rsp.toBitVec - 8#64 = _ from h48]; exact hsa48
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by
    rw [show s.regs.rsp.toBitVec - 8#64 = _ from h48]; exact hstk48
  have hn8 : x.lo.toNat + 2048 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by
    rw [show s.regs.rsp.toBitVec - 8#64 = _ from h48]; exact hn48
  xrun hk
  xcallHe hI with (⟨x.S, x.B, x.d, { x.σ with core := c6 }, g6, x.lo, x.a.cv.type⟩ : T.WArgs Handle) (frame := F7)
  case hd => decide
  case hmem =>
    simp only [BothMem, CcvI.inferW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [CcvI.inferW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hS', hB', ⟨zext32 h12 ht, ?_, ?_, hlv6⟩, hlo, by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
    all_goals first | trivial | rfl | simp
  case hacc =>
    simp only [CcvI.inferW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hacc, hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s7 hres7
  simp only [CcvI.inferW, CcvI.amW]
  refine wpS_open2 (fun ty p7 hp => ?_)
  obtain ⟨σ7, g7⟩ := p7
  obtain ⟨hm7, hr7, hg7⟩ := hp
  obtain ⟨hinf, hσ7⟩ := liftC_ok hm7
  obtain ⟨c7, rfl⟩ : ∃ c, σ7 = { { x.σ with core := c6 } with core := c } := ⟨_, hσ7⟩
  have hfv7 : T.fv { { x.σ with core := c6 } with core := c7 } g7 = T.fv x.σ x.g :=
    (T.fv_core { x.σ with core := c6 } g6 c7 g7 hg7).trans hfv6
  have hty := T.live_lt hr7.2.1
  xrun hk
  xcallHe hE with (⟨x.S, x.B, x.d, { { x.σ with core := c6 } with core := c7 }, g7, x.lo, ty⟩ : T.WArgs Handle)
    (frame := F8)
  case hd => decide
  case hmem =>
    simp only [CcvI.ensureSortW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [CcvI.ensureSortW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hS', hB', ⟨zext32 hr7.1 hty, ?_, hr7.2⟩,
      T.lo_grows _ _ _ _ _ hg7 hlo, by simp only [calleeNeed]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
    all_goals first | trivial | rfl | simp
  case hacc =>
    simp only [CcvI.ensureSortW, CcvI.amW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hacc, hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s8 hres8
  simp only [CcvI.ensureSortW, CcvI.amW]
  refine wpS_open2 (fun u p8 hp => ?_)
  obtain ⟨σ8, g8⟩ := p8
  obtain ⟨hm8, -, hg8⟩ := hp
  obtain ⟨hens, hσ8⟩ := liftC_ok hm8
  obtain ⟨c8, rfl⟩ : ∃ c, σ8 = { { { x.σ with core := c6 } with core := c7 } with core := c } := ⟨_, hσ8⟩
  have hspR : s.regs.rsp = ⟨t.regs.rsp.toBitVec - 40#64⟩ := by
    rw [← hsp]
  rw [hspR]
  obtain ⟨hrd40, -⟩ := hsa.guard (slack := 40) (by lia)
  have hq0 : RdOK t.regs.rsp.toBitVec 8 := hrd40.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hq8 : RdOK (t.regs.rsp.toBitVec - 8#64) 8 := hrd40.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hq16 : RdOK (t.regs.rsp.toBitVec - 16#64) 8 := hrd40.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hq24 : RdOK (t.regs.rsp.toBitVec - 24#64) 8 := hrd40.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hq32 : RdOK (t.regs.rsp.toBitVec - 32#64) 8 := hrd40.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hccv : checkConstantValAtR T.C T.K (T.fvw x) x.a.cv x.a.aO x.a.aR x.a.aS x.σ.core = .ok ((), c8) := by
    refine hval0 ty c7 u c8 ?_ ?_
    · rw [show T.fvw x = T.fv { x.σ with core := c6 } g6 from hfv6.symm]; exact hinf
    · rw [show T.fvw x = T.fv { { x.σ with core := c6 } with core := c7 } g7 from hfv7.symm]; exact hens
  xrun hk
  xend
  refine amW_ret T (x := x) (v := ()) (σ' := { { { x.σ with core := c6 } with core := c7 } with core := c8 })
    (g' := g8) rfl rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ trivial
    (T.grows_trans hg (T.grows_trans hg7 hg8)) ?_
  · exact liftC_eq hccv
  · rw [stack_split x.lo t.regs.rsp.toBitVec 48 (by lia), region48]
    exact Satisfies.mono (by xent) hm

/-- `names_consts` over the tier's layout, from its contract over the arms' cells. -/
theorem namesConstsW_ofR (A : ArmsIR) (hFL : FvLiftR A) {d : Nat} {l : Int64} (h : (namesConstsCR A).Meets d l) :
    (CcvI.namesConstsWR (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofWR A hFL x) R ra t

/-- **`check_constant_val` meets `ccvWK T`** (M4a's `checkConstantValAt` at the layout's view, on the core's state)
on every host that holds its code, at every placement, over the abstract cells `T`: RELATIVE to the contracts of its
eight callees. -/
theorem ccvW_meets_code {k : Nat} (hk : XInfixAt code k)
    (hF : T.envFindW.Meets 0 (Kraken.Labels.label! "env_find"))
    (hLS : T.litShapeW.Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : T.lpsNodupW.Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : T.hlbW.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hFi : T.namesFirstWR.Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : T.namesConstsWR.Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : T.allLPW.Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : T.resolveWR.Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : T.inferW.Meets 0 (Kraken.Labels.label! "infer"))
    (hE : T.ensureSortW.Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ccvWK T).Meets 0 (Kraken.Labels.label! "check_constant_val") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T x R ra t).runs_label (fun
      | .entry => r_entry T hk hF x R ra t
      | .red g => r_red T hk x R ra t g
      | .sry g => r_sry T hk x R ra t g
      | .lit g => r_lit T hk hLS hND hH x R ra t g
      | .fv g => r_fv T hk hFi hN hA x R ra t g
      | .names c g => r_names T hk hR x R ra t c g
      | .both c g => r_both T hk hI hE x R ra t c g) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- At the declaration level: `ccvCK A` from `ccvWK` over the arms' cells. -/
theorem ccvCK_of_WK (A : ArmsIR) (hFL : FvLiftR A) {d : Nat} {l : Int64} (h : (ccvWK (A.toCcv hFL)).Meets d l) : (ccvCK A).Meets d l :=
  fun x R ra t => h (toWR A hFL x) R ra t

end ConLecheX86.F2.Prove.F9.Arms.CheckConstantVal
