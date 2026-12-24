import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.MentionsAnyCode
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F11.MentionsC
import ConLecheX86.Prove.F11.MentionsGo
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.MentionsGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.MentionsGo
open ConLecheX86.F2.Prove.F11.MentionsAnyCode
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

omit [XHost] in
theorem setWidth8_eq32 (w : BitVec 32) : BitVec.setWidth 8 w = BitVec.ofNat 8 (w.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

omit [XHost] in
/-- The seven tag tests failed on the header unit: a leaf without a constant, answer 0. -/
theorem leaf_ment32 {st : Store} {nm : List Handle} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    {w : BitVec 32} (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    (h4 : (BitVec.setWidth 8 w == 4#8) = false) (h2 : (BitVec.setWidth 8 w == 2#8) = false)
    (h5 : (BitVec.setWidth 8 w == 5#8) = false) (h6 : (BitVec.setWidth 8 w == 6#8) = false)
    (h7 : (BitVec.setWidth 8 w == 7#8) = false) (h8 : (BitVec.setWidth 8 w == 8#8) = false)
    (h11 : (BitVec.setWidth 8 w == 11#8) = false) : mentP st nm h = false := by
  rw [setWidth8_eq32, ht] at h4 h2 h5 h6 h7 h8 h11
  rw [mentP, hv]
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
/-- A tag test of the memoised shapes succeeded on the header unit. -/
theorem comp_of_tag32 {v : NodeE} {w : BitVec 32} (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    {c : BitVec 8} (hc : c = 2#8 ∨ c = 5#8 ∨ c = 6#8 ∨ c = 7#8 ∨ c = 8#8 ∨ c = 11#8) (he : BitVec.setWidth 8 w = c) :
    IsComp v := by
  rw [setWidth8_eq32, ht] at he
  subst he
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp] <;> rcases hc with h | h | h | h | h | h <;>
    simp_all

omit [XHost] in
/-- The tag test of `const` succeeded on the header unit. -/
theorem const_of_tag32 {v : NodeE} {w : BitVec 32} (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    (he : BitVec.setWidth 8 w = 4#8) : ∃ c us, v = .const c us := by
  rw [setWidth8_eq32, ht] at he
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
/-- The header unit zero-extended (the miss's `%al` tests read `rax`): its tag byte. -/
theorem tag_zext {us : List (BitVec 32)} {j c : Nat} (ht : (us.getD j 0).toNat % 256 = c) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat % 256 = c := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))]; exact ht

omit [XHost] in
/-- A unit read by `movl d(%r15,%rdi,4)` (zero-extended into a 64-bit register) is the handle the fields name. -/
theorem zext_unit {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD j 0#32) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [ConLecheX86.Prove.Store.unit_val hf ha, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- An expression node takes at least 3 units (a 12-byte node 3, every other node twice its words). -/
theorem units_e_ge3 (v : NodeE) : 3 ≤ (Node.e v).units := by
  have h1 := words_e_ge v
  have h2 := Node.words_le_units (Node.e v)
  lia

omit [XHost] in
/-- The memoised shapes, by the arm of the miss that works them. -/
theorem comp_cases {v : NodeE} (hc : IsComp v) :
    (∃ f a, v = .app f a ∨ v = .lam f a ∨ v = .forallE f a) ∨ (∃ i ty, v = .fvar i ty) ∨
      (∃ a b c, v = .letE a b c) ∨ (∃ sn i e, v = .proj sn i e) := by
  cases v <;> simp_all [IsComp]

omit [XHost] in
theorem WalkAfter.trans {P : BitVec 64 → BitVec 32 → Prop} {k : Nat} {x : WalkArgs} {m1 m2 : List (BitVec 64)}
    (h1 : WalkAfter P k x m1) (h2 : WalkAfter P k { x with mws := m1 } m2) : WalkAfter P k x m2 :=
  ⟨h2.1, h2.2.1, h2.2.2.1, fun j hj hk => LiveFrom.trans (h1.2.2.2 j hj hk) (h2.2.2.2 j hj hk)⟩

omit [XHost] in
theorem WalkAfter.ok {P : BitVec 64 → BitVec 32 → Prop} {k : Nat} {x : WalkArgs} {m1 : List (BitVec 64)}
    (hx : WalkOK P k x) (h1 : WalkAfter P k x m1) : WalkOK P k { x with mws := m1 } :=
  ⟨h1.1, h1.2.1, h1.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩

omit [XHost] in
theorem WalkAfter.put {P : BitVec 64 → BitVec 32 → Prop} {k : Nat} {x : WalkArgs} {m : List (BitVec 64)}
    (h : WalkAfter P k x m) (hk : k < 16) {i : Nat} (hi : i < kSlots) {key : BitVec 64} {res : BitVec 32}
    (hp : P key res) : WalkAfter P k x (wPut m (kslot k i) key x.gen res) := by
  obtain ⟨hl, hm, hs, hlv⟩ := h
  have hj : 2 * kslot k i + 1 < m.length := by rw [hl]; simp only [kslot, kSlots, aWords, kWords] at *; lia
  refine ⟨by rw [length_wPut]; exact hl, memo_put hm hl hk hi hp, stamps_put hs _ hj key res, ?_⟩
  intro j hj16 hjk
  exact LiveFrom.put_ne (hlv j hj16 hjk) hjk hi key x.gen res

/-- The memo slot of the entry's handle (kind 1). -/
abbrev slotA (x : WalkArgs) (t : MachineData) : BitVec 64 :=
  x.wbase + BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec + 1048576)

def Inner (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : WalkArgs) (t s : MachineData)
    (mws : List (BitVec 64)) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (mentGoC n p as).args x t ∧ (mentGoC n p as).acc x t ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
    (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) ∧
    WalkAfter (MentSlot x.st (names as)) mentKind x mws

/-- The memory while a miss is worked: the three pushed words, the return cell, the walk's cells with the walk
words `mws`, the callee's return cell and the stack area below it, the frame. -/
def MissMem (p : BitVec 64) (as : List (BitVec 32)) (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (mws : List (BitVec 64)) : SepProp :=
  ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotA x t) ∗
    ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat)) ∗ R)

omit [XHost] in
/-- `MissMem` with the three pushed words and the return cell addressed from the stack pointer `r` of the miss. -/
theorem missMem_at {p : BitVec 64} {as : List (BitVec 32)} {x : WalkArgs} {R : SepProp} {ra : Int64}
    {t : MachineData} {mws : List (BitVec 64)} {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 24#64) :
    MissMem p as x R ra t mws = ((r ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 8#64) ↦₆₄ slotA x t) ∗
      ((r + 16#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws ∗
        memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat)) ∗ R)) := by
  have e1 : r + 8#64 = t.regs.rsp.toBitVec - 16#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 16#64 = t.regs.rsp.toBitVec - 8#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 = t.regs.rsp.toBitVec := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, hr]; rfl

omit [XHost] in
/-- At the return: the three pushed words and the callee's return cell go back into the stack area. -/
theorem missMem_ret {p : BitVec 64} {as : List (BitVec 32)} {x : WalkArgs} {R : SepProp} {ra : Int64}
    {t : MachineData} {mws : List (BitVec 64)}
    {m : DataMem} (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) (h : m ⊨ MissMem p as x R ra t mws) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗
      WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
  rw [area_top4 _ _ hlo]
  unfold MissMem at h
  have h' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) h
  xsep h'

/-! ## A miss's calls, once for all sites (the states are variables here: no stepped record for the kernel) -/

/-- The memory of a miss in the walk's own registers: the three pushed words at `S - 24 .. S - 8`, the return cell
at `S`, the arena at `B`, the name list, the walk words at `T`, the callee's return cell and the stack area below. -/
def Frame (S v12 vcx vdi B T p : BitVec 64) (as : List (BitVec 32)) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (mws : List (BitVec 64)) : SepProp :=
  ((S - 24#64) ↦₆₄ v12) ∗ ((S - 16#64) ↦₆₄ vcx) ∗ ((S - 8#64) ↦₆₄ vdi) ∗ (S ↦₆₄ ra.toBitVec) ∗
    (((X86WP.Heap.pointsToWords32 B x.ws) ∗ (p ↦₃₂ᵣ* as) ∗
      (((T + 56#64) ↦₆₄ x.lim) ∗ ((T + 532#64) ↦₃₂ x.gen) ∗ ((T + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* mws)) ∗
      memRegion (S - 32#64) 8 ∗ memRegion x.lo ((S - 32#64).toNat - x.lo.toNat)) ∗ R)

/-- **A recursive call of a miss** (`call ib_mentions_any_go` at `rsp = S - 24`, the child `c` in `rdi`): the callee's
contract at `n`, its return with the new walk words and the child's answer. -/
theorem call_go {n : Nat} {p : BitVec 64} {as : List (BitVec 32)}
    (ih : (mentGoC n p as).Meets 0 (Kraken.Labels.label! "ib_mentions_any_go"))
    {ι : Type} {C : Cuts ι} {N kk : Nat} {t : MachineData}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {σ : MachineData} {S v12 vcx vdi B T : BitVec 64} {x : WalkArgs} {R : SepProp} {ra : Int64}
    {mws : List (BitVec 64)} {c : Nat}
    (htgt : ∀ m, Satisfies (Frame S v12 vcx vdi B T p as x R ra mws) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { σ with dmem := m } pr (Kraken.Labels.label! "ib_mentions_any_go").toBitVec)
    (hS : σ.regs.rsp.toBitVec = S - 24#64) (hdf : σ.df = false) (hrdi : σ.regs.rdi.toBitVec = BitVec.ofNat 64 c)
    (hbx : σ.regs.rbx.toBitVec = p) (hbp : σ.regs.rbp.toBitVec = BitVec.ofNat 64 as.length)
    (hB15 : σ.regs.r15.toBitVec = B) (hT14 : σ.regs.r14.toBitVec = T)
    (h14 : σ.regs.r14 = t.regs.r14) (h15 : σ.regs.r15 = t.regs.r15) (hkept : Kept t σ)
    (hal : S.toNat % 16 = 8) (hlo : x.lo.toNat + 32 ≤ S.toNat) (hSA : StackArea x.lo S)
    (hwf : x.st.WF2) (har : ArenaOK2 x.st x.ws) (hcn : c < n) (hc32 : c < 2 ^ 32) (hve : (x.st.viewE? c).isSome)
    (hwk : WalkOK (MentSlot x.st (names as)) mentKind { x with mws := mws }) (h60 : as.length < 2 ^ 60)
    (hBr : RdOK B (4 * x.ws.length)) (h56 : RdOK (T + 56#64) 8) (h532 : WrOK (T + 532#64) 4)
    (h928 : RdOK (T + 928#64) 8) (hW : WrOK x.wbase (8 * aWords)) (hP : RdOK p (4 * as.length))
    (hret : ∀ σ' mws', WalkAfter (MentSlot x.st (names as)) mentKind { x with mws := mws } mws' →
      σ'.regs.rax.toBitVec = bw (mentP x.st (names as) c) →
      wpS rest Q (fun a s' => Runs a s' (C.Tgt ((mentGoC N p as).Outcome 0 x R ra t) kk)) (afterCall σ σ')
        (Satisfies (Frame S v12 vcx vdi B T p as x R ra mws'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' (C.Tgt ((mentGoC N p as).Outcome 0 x R ra t) kk)) σ
      (Satisfies (Frame S v12 vcx vdi B T p as x R ra mws)) := by
  have hSn := S.isLt
  have hS8' : σ.regs.rsp.toBitVec - 8 = S - 32#64 := by rw [hS]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hS8 : σ.regs.get64 .rsp - 8 = S - 32#64 := hS8'
  have e32 : S - 32#64 = S - BitVec.ofNat 64 32 := rfl
  refine X86WP.wpS_callHe htgt ih (x := { x with mws := mws })
    (F := ((S - 24#64) ↦₆₄ v12) ∗ ((S - 16#64) ↦₆₄ vcx) ∗ ((S - 8#64) ↦₆₄ vdi) ∗ (S ↦₆₄ ra.toBitVec) ∗ R)
    (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    rw [hS8, memRegion_zero, SepProp.emp_sepConj]
    simp only [mentGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB15, hT14, hS]
    rw [show S - 24#64 - 8 = S - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    unfold Frame
    xent
  ·
    show σ.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hS]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  ·
    simp only [mentGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf, har, ?_, ?_, ?_, hwk, hbx, hbp, h60⟩
    · rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by lia)]; exact hcn
    · rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by lia)]; exact hc32
    · rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by lia)]; exact hve
  ·
    intro σ' hres m hm
    simp only [mentGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hres hm
    obtain ⟨mws', hwa, hm'⟩ := sat_open1 hm
    rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by lia)] at hres
    refine hret σ' mws' hwa hres m ?_
    rw [hS8', memRegion_zero, SepProp.emp_sepConj] at hm'
    rw [hB15, hT14] at hm'
    simp only [WalkCells] at hm'
    unfold Frame
    xsep hm'
  ·
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := σ) ⟨hends.1, hends.2.1, hends.2.2.1, hends.2.2.2.1,
      hends.2.2.2.2⟩ h14 h15 hkept, any_absorb (any_absorb (any_absorb (any_absorb hm')))⟩))
  ·
    simp only [mentGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB15, hT14, hS, show S - 24#64 - 8 = S - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ⟨⟨hBr, h56, h532, h928, hW, hSA.below (by lia)⟩, hP⟩
  ·
    rw [hS8, e32]
    have hg := hSA.guard (slack := 32) (by lia)
    exact ⟨hg.1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hg.2.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩

/-- **The `lps_has` call of a `proj` miss** (at `rsp = S - 24`, the list in `rdi`/`rsi`, the u32 name `y` in `edx`). -/
theorem call_lps (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    {p : BitVec 64} {as : List (BitVec 32)}
    {ι : Type} {C : Cuts ι} {N kk : Nat} {t : MachineData}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {σ : MachineData} {S v12 vcx vdi B T : BitVec 64} {x : WalkArgs} {R : SepProp} {ra : Int64}
    {mws : List (BitVec 64)} {y : BitVec 32}
    (htgt : ∀ m, Satisfies (Frame S v12 vcx vdi B T p as x R ra mws) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { σ with dmem := m } pr (Kraken.Labels.label! "lps_has").toBitVec)
    (hS : σ.regs.rsp.toBitVec = S - 24#64) (hdf : σ.df = false) (hrdi : σ.regs.rdi.toBitVec = p)
    (hrsi : σ.regs.rsi.toBitVec = BitVec.ofNat 64 as.length) (hrdx : σ.regs.rdx.toBitVec.setWidth 32 = y)
    (hal : S.toNat % 16 = 8) (hlo : x.lo.toNat + 32 ≤ S.toNat) (hSA : StackArea x.lo S)
    (h60 : as.length < 2 ^ 60) (hP : RdOK p (4 * as.length))
    (hret : ∀ σ', σ'.regs.rax.toBitVec = (if y ∈ as then 1#64 else 0#64) →
      wpS rest Q (fun a s' => Runs a s' (C.Tgt ((mentGoC N p as).Outcome 0 x R ra t) kk)) (afterCall σ σ')
        (Satisfies (Frame S v12 vcx vdi B T p as x R ra mws))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' (C.Tgt ((mentGoC N p as).Outcome 0 x R ra t) kk)) σ
      (Satisfies (Frame S v12 vcx vdi B T p as x R ra mws)) := by
  have hSn := S.isLt
  have hS8' : σ.regs.rsp.toBitVec - 8 = S - 32#64 := by rw [hS]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hS8 : σ.regs.get64 .rsp - 8 = S - 32#64 := hS8'
  have e32 : S - 32#64 = S - BitVec.ofNat 64 32 := rfl
  refine X86WP.wpS_callHe htgt hlh (x := (⟨p, as, y⟩ : ConLecheX86.Prove.F9.LpsHas.Args))
    (F := ((S - 24#64) ↦₆₄ v12) ∗ ((S - 16#64) ↦₆₄ vcx) ∗ ((S - 8#64) ↦₆₄ vdi) ∗ (S ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 B x.ws) ∗
      (((T + 56#64) ↦₆₄ x.lim) ∗ ((T + 532#64) ↦₃₂ x.gen) ∗ ((T + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* mws)) ∗
      memRegion x.lo ((S - 32#64).toNat - x.lo.toNat)) ∗ R))
    (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  · rw [hS8, memRegion_zero, SepProp.emp_sepConj]
    simp only [ConLecheX86.Prove.F9.LpsHas.lpsHasC]
    unfold Frame
    xent
  · show σ.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hS]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  · simp only [ConLecheX86.Prove.F9.LpsHas.lpsHasC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hrdi, hrsi, hrdx, h60⟩
  · intro σ' hres m hm
    simp only [ConLecheX86.Prove.F9.LpsHas.lpsHasC, ConLecheX86.Prove.F9.LpsHas.Untouched, callEntry,
      MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hres hm
    refine hret σ' hres.1 m ?_
    rw [hS8', memRegion_zero, SepProp.emp_sepConj] at hm
    unfold Frame
    xsep hm
  · intro ra' a' s' hends _
    exact hends.elim
  · exact hP
  · rw [hS8, e32]
    have hg := hSA.guard (slack := 32) (by lia)
    exact ⟨hg.1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hg.2.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩

/-- What every cut of `ib_mentions_any_go` keeps: the entry's stack pointer, handle and saved registers; the
arguments and access facts at the entry `t`. -/
def cuts (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts ConLecheX86.Prove.F11.MentionsGo.Cut where
  lab
    | .entry => "ib_mentions_any_go"
    | .memo => "ib_mentions_any_go__memo"
    | .miss => "ib_mentions_any_go__miss"
    | .put _ => "ib_mentions_any_go__put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (mentGoC n p as).args x t ∧
        (mentGoC n p as).acc x t ∧ RdOK s.regs.rsp.toBitVec 8
    | .memo => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (mentGoC n p as).args x t ∧
        (mentGoC n p as).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.ws.getD t.regs.rdi.toBitVec.toNat 0#32) ∧
        ∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (mentGoC n p as).args x t ∧
        (mentGoC n p as).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.ws.getD t.regs.rdi.toBitVec.toNat 0#32) ∧
        (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) ∧
        s.regs.rcx.toBitVec = x.wbase + BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec + 1048576)
    | .put mws => fun s => Inner n p as x t s mws ∧
        s.regs.rax.toBitVec = bw (mentP x.st (names as) t.regs.rdi.toBitVec.toNat)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((mentGoC n p as).pre x t.noMem ∗ R))
    | .memo => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((mentGoC n p as).pre x t.noMem ∗ R))
    | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((mentGoC n p as).pre x t.noMem ∗ R))
    | .put mws => fun _ => SepProp.Satisfies (MissMem p as x R ra t mws)
  meas
    | .entry => fun _ => 3
    | .memo => fun _ => 2
    | .miss => fun _ => 1
    | .put _ => fun _ => 0

theorem cuts_pre_miss (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (t s : MachineData) :
    (cuts n p as x R ra t).pre .miss s = (s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧
      Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
      (mentGoC n p as).args x t ∧ (mentGoC n p as).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧
      x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec = BitVec.setWidth 64 (x.ws.getD t.regs.rdi.toBitVec.toNat 0#32) ∧
      (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) ∧
      s.regs.rcx.toBitVec = x.wbase + BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec + 1048576)) := rfl

theorem cuts_pre_memo (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (t s : MachineData) :
    (cuts n p as x R ra t).pre .memo s = (s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧
      Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
      (mentGoC n p as).args x t ∧ (mentGoC n p as).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧
      x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec = BitVec.setWidth 64 (x.ws.getD t.regs.rdi.toBitVec.toNat 0#32) ∧
      ∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) := rfl

theorem cuts_mem (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (t s : MachineData) (m : DataMem) :
    (cuts n p as x R ra t).mem .miss s m = SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((mentGoC n p as).pre x t.noMem ∗ R)) m := rfl

theorem cuts_mem_memo (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (t s : MachineData) (m : DataMem) :
    (cuts n p as x R ra t).mem .memo s m = SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((mentGoC n p as).pre x t.noMem ∗ R)) m := rfl

theorem cuts_mem_put (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (t s : MachineData) (mws : List (BitVec 64)) (m : DataMem) :
    (cuts n p as x R ra t).mem (.put mws) s m = SepProp.Satisfies (MissMem p as x R ra t mws) m := rfl

theorem cuts_pre_put (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (t s : MachineData) (mws : List (BitVec 64)) :
    (cuts n p as x R ra t).pre (.put mws) s = (Inner n p as x t s mws ∧
      s.regs.rax.toBitVec = bw (mentP x.st (names as) t.regs.rdi.toBitVec.toNat)) := rfl

theorem post_intro {n : Nat} {p : BitVec 64} {as : List (BitVec 32)} {x : WalkArgs} {t st : MachineData}
    (mws' : List (BitVec 64)) (ha : WalkAfter (MentSlot x.st (names as)) mentKind x mws') :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ⊢ (mentGoC n p as).post x t st :=
  fun h hp => ⟨mws', (pure_intro ha) h hp⟩

/-- **A return of `ib_mentions_any_go`**: what the outcome asks, from the cells after the walk. -/
theorem go_ret {n : Nat} {p : BitVec 64} {as : List (BitVec 32)} {x : WalkArgs} {R : SepProp} {ra : Int64}
    {t st : MachineData} (mws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (ha : WalkAfter (MentSlot x.st (names as)) mentKind x mws')
    (hres : st.regs.rax.toBitVec = bw (mentP x.st (names as) t.regs.rdi.toBitVec.toNat))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (mentGoC n p as).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (post_intro (n := n) (st := st) mws' ha))) hm

set_option maxHeartbeats 1000000 in
theorem r_memo {k : Nat} (hk : XInfixAt code k) (n : Nat) (p : BitVec 64) (as : List (BitVec 32))
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) p as x R ra t).Region ((mentGoC (n + 1) p as).Outcome 0 x R ra t) .memo := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hgd, hrax, v, hv, hcomp⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, h60⟩ := id hargs
  obtain ⟨⟨hB, h56, h532, h928, hW, hSA⟩, hP⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hslack, hwb⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  simp only [mentGoC, WalkCells]
  rw [← h14, ← h15]
  have hsl : slotOf s.regs.rdi.toBitVec < 65536 := slotOf_lt s.regs.rdi.toBitVec
  have hml' : x.mws.length = 2097152 := hml
  have hW' : WrOK x.wbase 16777216 := hW
  have hwb' : x.wbase.toNat + 16777216 ≤ 2 ^ 64 := hwb
  xrun hk
  simp only [slot_off, slot1]
  have hJ16 : (16 * slotOf s.regs.rdi.toBitVec + 1048576) % 16 = 0 := by lia
  have hJ2 : 16 * slotOf s.regs.rdi.toBitVec + 1048576 + 16 ≤ 16777216 := by lia
  generalize hJ : 16 * slotOf s.regs.rdi.toBitVec + 1048576 = J at hJ16 hJ2 ⊢
  have hJl : J / 8 + 1 < x.mws.length := by lia
  have hj : J / 16 = kslot mentKind (slotOf s.regs.rdi.toBitVec) := by
    simp only [kslot, kSlots, mentKind]; lia
  rw [slot_split x.wbase x.mws hJ16 hJl]
  have hAw : WrOK (x.wbase + BitVec.ofNat 64 J) 16 := hW'.within (by rw [off_eq _ (by lia)]; lia)
  have hAr : RdOK (x.wbase + BitVec.ofNat 64 J) 16 := RdOK.of_wr hAw
  generalize hA : x.wbase + BitVec.ofNat 64 J = A at hAw hAr ⊢
  xrun hk
  rotate_left 2
  ·
    rename_i hkey hgen
    xend
    rw [← hA, ← slot_split x.wbase x.mws hJ16 hJl, h14, h15, hsp] at hm
    refine go_ret x.mws ?_ ?_ ?_ ?_ ⟨hml, hmok, hmst, fun j _ _ => LiveFrom.refl j x.gen x.mws⟩ ?_ hm
    · xnormt; rw [hsp]
    · xn hdf
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
    · refine ⟨?_, ?_, ?_, ?_⟩
      · xn hkept.1
      · xn hkept.2.1
      · xn hkept.2.2.1
      · xn hkept.2.2.2
    rw [hj] at hkey hgen
    have hh : (wRes x.mws (kslot mentKind (slotOf s.regs.rdi.toBitVec))).setWidth 64 =
        bw (mentP x.st (names as) s.regs.rdi.toBitVec.toNat) := memo_hit hmok hsl hkey hgen
    xnormt
    rw [hj, hh, hrdi]
  all_goals
    xcutm ConLecheX86.Prove.F11.MentionsGo.Cut.miss
    · rw [cuts_pre_miss]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hargs, hacc, ?_, ?_, ?_, ⟨v, hv, hcomp⟩, ?_⟩
      · xn hsp
      · xn hrdi
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · xn hbx
        · xn hbp
        · xn h12
        · xn h13
        · xn h14
        · xn h15
      · xn hdf
      · refine ⟨?_, ?_, ?_, ?_⟩
        · xn hkept.1
        · xn hkept.2.1
        · xn hkept.2.2.1
        · xn hkept.2.2.2
      · xn hal
      · xn hrR
      · xn hgd
      · xn hrax
      · xnormt; rw [← hA, ← hJ, hrdi]
    · rw [← hA, ← slot_split x.wbase x.mws hJ16 hJl] at hm
      rw [cuts_mem]
      xnormt
      simp only [mentGoC, WalkCells]
      rw [← h14, ← h15]
      xsep hm
    · show 1 < 2
      decide

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (p : BitVec 64) (as : List (BitVec 32))
    (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) p as x R ra t).Region ((mentGoC (n + 1) p as).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, h60⟩ := id hargs
  obtain ⟨⟨hB, h56, h532, h928, hW, hSA⟩, hP⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hslack, hwb⟩ := id hwk
  rw [← hrdi] at hn h32 hve
  have hlen := har.len
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hve
  have hspan := viewE_span hwf har hv
  have hw3 := units_e_ge3 v
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.ws.length := hspan.2
  have hix : s.regs.rdi.toBitVec.toNat < x.ws.length := by lia
  have htag := viewE_tag har hv
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  rw [← hsp] at hSA
  simp only [mentGoC, WalkCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    xend
    refine Or.inr ⟨⟨GiveUp.exhausted, ?_, ?_, ?_, ?_⟩, end_mem hm⟩
    · xn h14
    · xn h15
    · xn hdf
    · refine ⟨?_, ?_, ?_, ?_⟩
      · xn hkept.1
      · xn hkept.2.1
      · xn hkept.2.2.1
      · xn hkept.2.2.2
  rotate_left 6
  ·
    rename_i hg h4 h2 h5 h6 h7 h8 h11 _
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.mws ?_ ?_ ?_ ?_ ⟨hml, hmok, hmst, fun j _ _ => LiveFrom.refl j x.gen x.mws⟩ ?_ hm
    · xnormt; rw [hsp]
    · xn hdf
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
    · refine ⟨?_, ?_, ?_, ?_⟩
      · xn hkept.1
      · xn hkept.2.1
      · xn hkept.2.2.1
      · xn hkept.2.2.2
    xnormt
    rw [← hrdi, leaf_ment32 hv htag h4 h2 h5 h6 h7 h8 h11]
    rfl
  ·
    rename_i hg he
    obtain ⟨c, us, rfl⟩ := const_of_tag32 htag he
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hs2'
    have hf : u64At x.ws (s.regs.rdi.toBitVec.toNat + 2) = pack c us := viewE_fields har hv
    have hc : c < s.regs.rdi.toBitVec.toNat := hwf.toWF.kids_lt (node_of_viewE hv) c (by simp [Node.kids])
    have hus : us < s.regs.rdi.toBitVec.toNat := hwf.toWF.kids_lt (node_of_viewE hv) us (by simp [Node.kids])
    have hc32 : @LT.lt Nat _ c (2 ^ 32) := Nat.lt_trans hc h32
    have hus32 : @LT.lt Nat _ us (2 ^ 32) := Nat.lt_trans hus h32
    have hg' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by simpa [BitVec.ult] using hg
    have hlo16 : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by rw [← hsp]; lia
    rw [area_top2 x.lo t.regs.rsp.toBitVec hlo16]
    have hr16 : 16 ≤ t.regs.rsp.toBitVec.toNat := by lia
    have e16 : s.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hstk16 := hSA.guard (slack := 16) (by lia)
    xcallHe hlh with (⟨p, as, BitVec.ofNat 32 c⟩ : ConLecheX86.Prove.F9.LpsHas.Args) (frame := F)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.Prove.F9.LpsHas.lpsHasC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e16, memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      xnormt
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    case hdf => xn hdf
    case hargs =>
      simp only [ConLecheX86.Prove.F9.LpsHas.lpsHasC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by rw [hbx]; exact hrbx, by rw [hbp]; exact hrbp, ?_, h60⟩
      xnormt
      exact (ConLecheX86.Prove.Store.u64At_pack hf hc32 hus32).1
    case hacc => exact hP
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hstk16.1.within ?_, hstk16.2.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hend =>
      intro ra' a' s' hends hm'
      exact hends.elim
    case hret =>
      intro s' hres
      simp only [ConLecheX86.Prove.F9.LpsHas.lpsHasC, ConLecheX86.Prove.F9.LpsHas.Untouched, afterCall, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres
      obtain ⟨hrax, -⟩ := hres
      simp only [ConLecheX86.Prove.F9.LpsHas.lpsHasC]
      xrun hk
      xend
      rw [h14, h15, hsp] at hm
      refine go_ret x.mws ?_ ?_ ?_ ?_ ⟨hml, hmok, hmst, fun j _ _ => LiveFrom.refl j x.gen x.mws⟩ ?_ ?_
      · xnormt; rw [hsp]
      · xnormt; rfl
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · xn hbx
        · xn hbp
        · xn h12
        · xn h13
        · xn h14
        · xn h15
      · refine ⟨?_, ?_, ?_, ?_⟩
        · xn hkept.1
        · xn hkept.2.1
        · xn hkept.2.2.1
        · xn hkept.2.2.2
      · xnormt
        rw [hrax, ← hrdi, mentP_const hv, contains_names as hc32, bw_mem]
      · rw [area_top2 x.lo t.regs.rsp.toBitVec hlo16]
        simp only [WalkCells]
        xsep hm
  all_goals
    rename_i he
    have hg' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simpa [BitVec.ult] using ‹s.regs.rsp.toBitVec.ult x.lim = false›
    xcutm ConLecheX86.Prove.F11.MentionsGo.Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hargs, hacc, ?_, ?_, ?_, ⟨v, by rw [← hrdi]; exact hv,
        comp_of_tag32 htag (by decide) he⟩⟩
      · xn hsp
      · xn hrdi
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · xn hbx
        · xn hbp
        · xn h12
        · xn h13
        · xn h14
        · xn h15
      · xn hdf
      · refine ⟨?_, ?_, ?_, ?_⟩
        · xn hkept.1
        · xn hkept.2.1
        · xn hkept.2.2.1
        · xn hkept.2.2.2
      · xn hal
      · xn hrR
      · xn hg'
      · xnormt; rw [hrdi]
    · rw [cuts_mem_memo]
      xnormt
      simp only [mentGoC, WalkCells]
      rw [← h14, ← h15]
      xsep hm
    · show 2 < 3
      decide

set_option maxHeartbeats 1000000 in
theorem r_put {k : Nat} (hk : XInfixAt code k) (n : Nat) (p : BitVec 64) (as : List (BitVec 32))
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (mws : List (BitVec 64)) :
    (cuts (n + 1) p as x R ra t).Region ((mentGoC (n + 1) p as).Outcome 0 x R ra t) (.put mws) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, ⟨v, hv, hcomp⟩, hwa⟩, hres⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, h60⟩ := id hargs
  obtain ⟨⟨hB, h56, h532, h928, hW, hSA⟩, hP⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hlive⟩ := id hwa
  obtain ⟨hml0, hmok0, hmst0, hslack, hwb⟩ := id hwk
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hWs : WrOK s.regs.rsp.toBitVec 32 :=
    hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hRs : RdOK s.regs.rsp.toBitVec 32 := RdOK.of_wr hWs
  rw [← h14] at h56 h532 h928
  rw [missMem_at hsp]
  simp only [WalkCells, slotA]
  rw [← h14]
  have hsl : slotOf t.regs.rdi.toBitVec < 65536 := slotOf_lt t.regs.rdi.toBitVec
  have hml' : mws.length = 2097152 := hml
  have hW' : WrOK x.wbase 16777216 := hW
  have hwb' : x.wbase.toNat + 16777216 ≤ 2 ^ 64 := hwb
  have hJ16 : (16 * slotOf t.regs.rdi.toBitVec + 1048576) % 16 = 0 := by lia
  have hJ2 : 16 * slotOf t.regs.rdi.toBitVec + 1048576 + 16 ≤ 16777216 := by lia
  generalize hJ : 16 * slotOf t.regs.rdi.toBitVec + 1048576 = J at hJ16 hJ2 ⊢
  have hJl : J / 8 + 1 < mws.length := by lia
  have hj : J / 16 = kslot mentKind (slotOf t.regs.rdi.toBitVec) := by
    simp only [kslot, kSlots, mentKind]; lia
  rw [slot_split x.wbase mws hJ16 hJl]
  have hAw : WrOK (x.wbase + BitVec.ofNat 64 J) 16 := hW'.within (by rw [off_eq _ (by lia)]; lia)
  have hAr : RdOK (x.wbase + BitVec.ofNat 64 J) 16 := RdOK.of_wr hAw
  generalize hA : x.wbase + BitVec.ofNat 64 J = A at hAw hAr ⊢
  xrun hk
  xend
  have hm2 : m ⊨ MissMem p as x R ra t (wPut mws (J / 16) t.regs.rdi.toBitVec x.gen
      (BitVec.setWidth 32 s.regs.rax.toBitVec)) := by
    rw [missMem_at hsp]
    simp only [WalkCells, slotA]
    rw [← h14, hJ, ← slot_join x.wbase mws hJ16 hJl, hA]
    xsep hm
  have hp : MentSlot x.st (names as) t.regs.rdi.toBitVec (BitVec.setWidth 32 s.regs.rax.toBitVec) := by
    show (BitVec.setWidth 32 s.regs.rax.toBitVec).setWidth 64 = bw (mentP x.st (names as) t.regs.rdi.toBitVec.toNat)
    rw [hres, bw_lo]
  refine go_ret _ ?_ ?_ ?_ ?_ (hj ▸ WalkAfter.put hwa (by decide) hsl hp) ?_ (missMem_ret hlo32 hm2)
  · xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · xn hdf
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · xn hbx
    · xn hbp
    · xnormt; try rfl
    · xn h13
    · xn h14
    · xn h15
  · refine ⟨?_, ?_, ?_, ?_⟩
    · xn hkept.1
    · xn hkept.2.1
    · xn hkept.2.2.1
    · xn hkept.2.2.2
  · xn hres

set_option maxHeartbeats 3000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (n : Nat) (p : BitVec 64) (as : List (BitVec 32))
    (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (ih : (mentGoC n p as).Meets 0 (Kraken.Labels.label! "ib_mentions_any_go"))
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) p as x R ra t).Region ((mentGoC (n + 1) p as).Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hgd, hrax, ⟨v, hv, hcomp⟩, hrcx⟩ := hpre
  have hv0 := hv
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, h60⟩ := id hargs
  obtain ⟨⟨hB, h56, h532, h928, hW, hSA⟩, hP⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hslack, hwb⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hk1, hk2, hk3, hk4⟩ := id hkept
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  rw [← hsp] at hSA
  rw [← hrdi] at hn h32 hve hv hrax hrcx
  have hbxp : s.regs.rbx.toBitVec = p := by rw [hbx]; exact hrbx
  have hbpl : s.regs.rbp.toBitVec = BitVec.ofNat 64 as.length := by rw [hbp]; exact hrbp
  have hlen := har.len
  obtain ⟨hs1, hs2⟩ := viewE_span hwf har hv
  have hw3 := units_e_ge3 v
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.ws.length := hs2
  have hix : s.regs.rdi.toBitVec.toNat < x.ws.length := by lia
  have htag := viewE_tag har hv
  have htag64 := tag_zext htag
  rw [← hrax] at htag64
  have hsw : BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 (tagOf (.e v)) := by
    rw [setWidth8_eq, htag64]
  simp only [mentGoC, WalkCells]
  rw [← h14, ← h15, ← hsp]
  have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [area_top4 x.lo s.regs.rsp.toBitVec hlo32]
  have hWst : WrOK x.lo (s.regs.rsp.toBitVec.toNat + 8 - x.lo.toNat) := hSA.2.2
  have hsp32 : s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rcases comp_cases hcomp with ⟨f, a, hsh⟩ | ⟨i, ty, rfl⟩ | ⟨a1, a2, a3, rfl⟩ | ⟨sn, i, e, rfl⟩
  ·
    have hu3 : (Node.e v).units = 3 := by rcases hsh with rfl | rfl | rfl <;> rfl
    rw [hu3] at hs2'
    have hn2 : (BitVec.setWidth 8 s.regs.rax.toBitVec == 2#8) = false := by
      rw [hsw]; rcases hsh with rfl | rfl | rfl <;> rfl
    have hn8 : (BitVec.setWidth 8 s.regs.rax.toBitVec == 8#8) = false := by
      rw [hsw]; rcases hsh with rfl | rfl | rfl <;> rfl
    have hn11 : (BitVec.setWidth 8 s.regs.rax.toBitVec == 11#8) = false := by
      rw [hsw]; rcases hsh with rfl | rfl | rfl <;> rfl
    have hfa : x.ws.getD (s.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
        x.ws.getD (s.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := by
      rcases hsh with rfl | rfl | rfl <;> exact viewE_fields har hv
    xrun hk
    obtain ⟨hfs, has, hf3, ha3⟩ := echild2 hwf.toWF hv hsh
    have hf3' : @LE.le Nat _ (f + 3) s.regs.rdi.toBitVec.toNat := hf3
    have ha3' : @LE.le Nat _ (a + 3) s.regs.rdi.toBitVec.toNat := ha3
    refine call_go ih (S := s.regs.rsp.toBitVec) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdi.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (mws := x.mws) (c := f)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by lia) hSA hwf har (by lia) (by lia) hfs hwk h60 hB h56 h532 h928 hW hP ?_
    · xnormt; exact zext_unit hfa.1 (by lia)
    intro σ1 mws1 hwa1 hr1
    simp only [Frame]
    xrun hk
    refine call_go ih (S := s.regs.rsp.toBitVec) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdi.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (mws := mws1) (c := a)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by lia) hSA hwf har (by lia) (by lia) has (WalkAfter.ok hwk hwa1) h60 hB h56 h532 h928 hW hP ?_
    · xnormt; exact zext_unit hfa.2 (by lia)
    intro σ2 mws2 hwa2 hr2
    simp only [Frame]
    xrun hk
    xcutm (ConLecheX86.Prove.F11.MentionsGo.Cut.put mws2)
    · rw [cuts_pre_put]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, by rw [← hsp]; exact hal, hargs, hacc,
        by rw [← hsp]; exact hgd, ⟨v, hv0, hcomp⟩, WalkAfter.trans hwa1 hwa2⟩, ?_⟩
      · xnormt; rw [hsp]
      · xstf
      · xstf
      · xstf
      · xstf
      · xstf
      · xstf
      · xn hk1
      · xn hk2
      · xn hk3
      · xn hk4
      · xnormt
        rw [hr2, hr1, bw_or, ← hrdi, mentP_two hv hsh (by simp only [Handle]; lia) (by simp only [Handle]; lia),
          Bool.or_comm]
    · rw [cuts_mem_put]
      simp only [MissMem, WalkCells, slotA]
      rw [← hrdi, ← hsp, ← h12, ← h14, ← h15, ← hrcx]
      xsep hm
    · show 0 < 1
      decide
  ·
    have hfa : u64At x.ws (s.regs.rdi.toBitVec.toNat + 2) = pack i ty := viewE_fields har hv
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hs2'
    have hx2 : BitVec.setWidth 8 s.regs.rax.toBitVec = 2#8 := by rw [hsw]; rfl
    xrun hk
    obtain ⟨htys, hty3⟩ := echildF hwf.toWF hv
    have hty3' : @LE.le Nat _ (ty + 3) s.regs.rdi.toBitVec.toNat := hty3
    have hi32 : @LT.lt Nat _ i (2 ^ 32) := fvar_idx_lt hwf.toWF hv
    refine call_go ih (S := s.regs.rsp.toBitVec) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdi.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (mws := x.mws) (c := ty)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by lia) hSA hwf har (by lia) (by lia) htys hwk h60 hB h56 h532 h928 hW hP ?_
    · xnormt; exact zext_unit (ConLecheX86.Prove.Store.u64At_pack hfa hi32 (by lia)).2 (by lia)
    intro σ1 mws1 hwa1 hr1
    simp only [Frame]
    xrun hk
    xcutm (ConLecheX86.Prove.F11.MentionsGo.Cut.put mws1)
    · rw [cuts_pre_put]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, by rw [← hsp]; exact hal, hargs, hacc,
        by rw [← hsp]; exact hgd, ⟨_, hv0, hcomp⟩, hwa1⟩, ?_⟩
      · xnormt; rw [hsp]
      · xstf
      · xstf
      · xstf
      · xstf
      · xstf
      · xstf
      · xn hk1
      · xn hk2
      · xn hk3
      · xn hk4
      · xnormt
        rw [hr1, ← hrdi, mentP_fvar hv (by simp only [Handle]; lia)]
    · rw [cuts_mem_put]
      simp only [MissMem, WalkCells, slotA]
      rw [← hrdi, ← hsp, ← h12, ← h14, ← h15, ← hrcx]
      xsep hm
    · show 0 < 1
      decide
  ·
    have hfab : u64At x.ws (s.regs.rdi.toBitVec.toNat + 2) = pack a1 a2 ∧
      u64At x.ws (s.regs.rdi.toBitVec.toNat + 6) = pack a3 0 := viewE_fields har hv
    obtain ⟨hfa, hfb⟩ := hfab
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hs2'
    have hx8 : BitVec.setWidth 8 s.regs.rax.toBitVec = 8#8 := by rw [hsw]; rfl
    have hn2 : (BitVec.setWidth 8 s.regs.rax.toBitVec == 2#8) = false := by rw [hsw]; rfl
    xrun hk
    obtain ⟨he1, he2, he3, h1, h2, h3⟩ := echild3 hwf.toWF hv
    have h1' : @LE.le Nat _ (a1 + 3) s.regs.rdi.toBitVec.toNat := h1
    have h2' : @LE.le Nat _ (a2 + 3) s.regs.rdi.toBitVec.toNat := h2
    have h3' : @LE.le Nat _ (a3 + 3) s.regs.rdi.toBitVec.toNat := h3
    have hw4 : s.regs.rdi.toBitVec.toNat + 8 ≤ x.ws.length := by lia
    refine call_go ih (S := s.regs.rsp.toBitVec) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdi.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (mws := x.mws) (c := a1)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by lia) hSA hwf har (by lia) (by lia) he1 hwk h60 hB h56 h532 h928 hW hP ?_
    · xnormt; exact zext_unit (ConLecheX86.Prove.Store.u64At_pack hfa (by lia) (by lia)).1 (by lia)
    intro σ1 mws1 hwa1 hr1
    simp only [Frame]
    xrun hk
    refine call_go ih (S := s.regs.rsp.toBitVec) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdi.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (mws := mws1) (c := a2)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by lia) hSA hwf har (by lia) (by lia) he2 (WalkAfter.ok hwk hwa1) h60 hB h56 h532 h928 hW hP ?_
    · xnormt; exact zext_unit (ConLecheX86.Prove.Store.u64At_pack hfa (by lia) (by lia)).2 (by lia)
    intro σ2 mws2 hwa2 hr2
    simp only [Frame]
    xrun hk
    refine call_go ih (S := s.regs.rsp.toBitVec) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdi.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (mws := mws2) (c := a3)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by lia) hSA hwf har (by lia) (by lia) he3 (WalkAfter.ok hwk (WalkAfter.trans hwa1 hwa2)) h60 hB h56 h532 h928 hW hP ?_
    · xnormt; exact zext_unit (ConLecheX86.Prove.Store.u64At_pack hfb (by lia) (by decide)).1 (by lia)
    intro σ3 mws3 hwa3 hr3
    simp only [Frame]
    xrun hk
    xcutm (ConLecheX86.Prove.F11.MentionsGo.Cut.put mws3)
    · rw [cuts_pre_put]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, by rw [← hsp]; exact hal, hargs, hacc,
        by rw [← hsp]; exact hgd, ⟨_, hv0, hcomp⟩, (WalkAfter.trans (WalkAfter.trans hwa1 hwa2) hwa3)⟩, ?_⟩
      · xnormt; rw [hsp]
      · xstf
      · xstf
      · xstf
      · xstf
      · xstf
      · xstf
      · xn hk1
      · xn hk2
      · xn hk3
      · xn hk4
      · xnormt
        rw [hr3, hr2, hr1, ← hrdi, mentP_let hv (by simp only [Handle]; lia) (by simp only [Handle]; lia)
          (by simp only [Handle]; lia)]
        generalize mentP x.st (names as) a1 = c1
        generalize mentP x.st (names as) a2 = c2
        generalize mentP x.st (names as) a3 = c3
        revert c1 c2 c3
        decide
    · rw [cuts_mem_put]
      simp only [MissMem, WalkCells, slotA]
      rw [← hrdi, ← hsp, ← h12, ← h14, ← h15, ← hrcx]
      xsep hm
    · show 0 < 1
      decide
  ·
    have hfab : u64At x.ws (s.regs.rdi.toBitVec.toNat + 2) = pack sn e ∧
      u64At x.ws (s.regs.rdi.toBitVec.toNat + 6) = BitVec.ofNat 64 i := viewE_fields har hv
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hs2'
    have hx11 : BitVec.setWidth 8 s.regs.rax.toBitVec = 11#8 := by rw [hsw]; rfl
    have hn2 : (BitVec.setWidth 8 s.regs.rax.toBitVec == 2#8) = false := by rw [hsw]; rfl
    have hn8 : (BitVec.setWidth 8 s.regs.rax.toBitVec == 8#8) = false := by rw [hsw]; rfl
    xrun hk
    have hfa := hfab.1
    obtain ⟨hes, he3⟩ := echildP hwf.toWF hv
    have he3' : @LE.le Nat _ (e + 3) s.regs.rdi.toBitVec.toNat := he3
    have hsn : sn < s.regs.rdi.toBitVec.toNat := hwf.toWF.kids_lt (node_of_viewE hv) sn (by simp [Node.kids])
    have hsn32 : @LT.lt Nat _ sn (2 ^ 32) := Nat.lt_trans hsn h32
    refine call_go ih (S := s.regs.rsp.toBitVec) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdi.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (mws := x.mws) (c := e)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by lia) hSA hwf har (by lia) (by lia) hes hwk h60 hB h56 h532 h928 hW hP ?_
    · xnormt; exact zext_unit (ConLecheX86.Prove.Store.u64At_pack hfa (by lia) (by lia)).2 (by lia)
    intro σ1 mws1 hwa1 hr1
    simp only [Frame]
    xrun hk
    refine call_lps hlh (S := s.regs.rsp.toBitVec) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdi.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (mws := mws1)
      (y := BitVec.ofNat 32 sn) (by xtgt) (by xstf) (by xstf) (by xstf) (by xstf) ?_ hal (by lia) hSA h60 hP ?_
    · xnormt
      exact (ConLecheX86.Prove.Store.u64At_pack hfa (by lia) (by lia)).1
    intro σ2 hr2
    simp only [Frame]
    xrun hk
    xcutm (ConLecheX86.Prove.F11.MentionsGo.Cut.put mws1)
    · rw [cuts_pre_put]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, by rw [← hsp]; exact hal, hargs, hacc,
        by rw [← hsp]; exact hgd, ⟨_, hv0, hcomp⟩, hwa1⟩, ?_⟩
      · xnormt; rw [hsp]
      · xstf
      · xstf
      · xstf
      · xstf
      · xstf
      · xstf
      · xn hk1
      · xn hk2
      · xn hk3
      · xn hk4
      · xnormt
        rw [hr2, hr1, ← bw_mem, bw_or, ← hrdi, mentP_proj hv (by simp only [Handle]; lia), contains_names as hsn32]
        try rw [Bool.or_comm]
    · rw [cuts_mem_put]
      simp only [MissMem, WalkCells, slotA]
      rw [← hrdi, ← hsp, ← h12, ← h14, ← h15, ← hrcx]
      xsep hm
    · show 0 < 1
      decide

/-- **`ib_mentions_any_go` meets its contract** for every bound `n`, list `as` at `p`, given `lps_has`: by induction on
`n`, the four regions of `cuts` close every path of the code, and the recursive calls of a miss use the contract at
the smaller bound. -/
theorem mentGo_meets {k : Nat} (hk : XInfixAt code k)
    (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has")) :
    ∀ n p as, (mentGoC n p as).Meets 0 (Kraken.Labels.label! "ib_mentions_any_go") := by
  intro n p as
  induction n with
  | zero =>
    intro x R ra t _ hargs _ _
    exact absurd hargs.2.2.1 (Nat.not_lt_zero _)
  | succ n ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts (n + 1) p as x R ra t).runs_label (fun
      | .entry => r_entry hk n p as hlh x R ra t
      | .memo => r_memo hk n p as x R ra t
      | .miss => r_miss hk n p as hlh ih x R ra t
      | .put mws => r_put hk n p as x R ra t mws)
      .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
        hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F11.MentionsGo
