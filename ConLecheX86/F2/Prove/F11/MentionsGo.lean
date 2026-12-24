import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.WkZero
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
import ConLecheX86.F2.Prove.F11.OwnWay
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.F2.Prove.Walk.WkFullAsk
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
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP nKey nRes wpS_nload)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says Memo KLookRuns putK wpS_ask0 wpS_putK1 wpS_lookK)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW wpS_callW)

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
  omega

omit [XHost] in
/-- An expression node takes at least 3 units (a 12-byte node 3, every other node twice its words). -/
theorem units_e_ge3 (v : NodeE) : 3 ≤ (Node.e v).units := by
  have h1 := words_e_ge v
  have h2 := Node.words_le_units (Node.e v)
  omega

omit [XHost] in
/-- The memoised shapes, by the arm of the miss that works them. -/
theorem comp_cases {v : NodeE} (hc : IsComp v) :
    (∃ f a, v = .app f a ∨ v = .lam f a ∨ v = .forallE f a) ∨ (∃ i ty, v = .fvar i ty) ∨
      (∃ a b c, v = .letE a b c) ∨ (∃ sn i e, v = .proj sn i e) := by
  cases v <;> simp_all [IsComp]

omit [XHost] in
theorem ans_sub {b : Bool} {r : BitVec 32} (h : r.setWidth 64 = bw b + 1#64) : BitVec.setWidth 64 (r - 1#32) = bw b := by
  have h' : r = BitVec.setWidth 32 (bw b + 1#64) := by
    rw [← h]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := r.isLt; omega
  subst h'
  cases b <;> decide

omit [XHost] in
theorem low_zext (r : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 r) = r := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := r.isLt; omega

omit [XHost] in
theorem ans_add (b : Bool) : BitVec.setWidth 64 (BitVec.setWidth 32 (bw b + 1#64)) = bw b + 1#64 := by cases b <;> decide

omit [XHost] in
theorem node_of_key {e N : Nat} (he : e < 2 ^ 32) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) : BitVec.setWidth 32 (keyP e 0 N) = BitVec.ofNat 32 e :=
  ConLecheX86.F2.Prove.Walk.Wn.keyP_node he (Nat.zero_le _) hN1 hN

abbrev keyA (x : KWalk) (t : MachineData) : BitVec 64 := keyP t.regs.rdi.toBitVec.toNat 0 x.c.num

omit [XHost] in
theorem area_top24 (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - BitVec.ofNat 64 24) 24 ∗ (memRegion (r - 32#64) 8 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat)) := by
  have e : memRegion (r - BitVec.ofNat 64 24) 24 = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8) := by
    rw [memRegion_split_top (r := r) (n := 8) (d := 24) (by decide) (by decide), show r - BitVec.ofNat 64 24 = r - 8#64 - BitVec.ofNat 64 16 by bv_omega,
      show (24 - 8 : Nat) = 16 from rfl, memRegion_split_top (r := r - 8#64) (n := 8) (d := 16) (by decide) (by decide), show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by bv_omega,
      show r - 8#64 - BitVec.ofNat 64 16 = r - 24#64 by bv_omega]
  rw [area_top4 lo r h, e]
  simp only [sepConj_assoc]

def Inner (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : KWalk) (t s : MachineData)
    (w : NumSt) (i : Place) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (mentGoC n p as).args x t ∧ (mentGoC n p as).acc x t ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
    (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) ∧
    KAfter (MentQ x.st (names as) x.c.num) x.c w ∧ IsPlace i

def MissMem (p : BitVec 64) (as : List (BitVec 32)) (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData)
    (w : NumSt) (i : Place) : SepProp :=
  ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ i.off) ∗
    ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyA x t) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗ KWalkCells t.regs.r14.toBitVec x.lim w ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat)) ∗ R)

omit [XHost] in
/-- `MissMem` with the three pushed words and the return cell addressed from the stack pointer `r` of the miss. -/
theorem missMem_at {p : BitVec 64} {as : List (BitVec 32)} {x : KWalk} {R : SepProp} {ra : Int64}
    {t : MachineData} {w : NumSt} {i : Place} {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 24#64) :
    MissMem p as x R ra t w i = ((r ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 8#64) ↦₆₄ i.off) ∗
      ((r + 16#64) ↦₆₄ keyA x t) ∗ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗ KWalkCells t.regs.r14.toBitVec x.lim w ∗
        memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat)) ∗ R)) := by
  have e1 : r + 8#64 = t.regs.rsp.toBitVec - 16#64 := by subst hr; bv_omega
  have e2 : r + 16#64 = t.regs.rsp.toBitVec - 8#64 := by subst hr; bv_omega
  have e3 : r + 24#64 = t.regs.rsp.toBitVec := by subst hr; bv_omega
  rw [e1, e2, e3, hr]; rfl

omit [XHost] in
/-- At the return: the three pushed words and the callee's return cell go back into the stack area. -/
theorem missMem_ret {p : BitVec 64} {as : List (BitVec 32)} {x : KWalk} {R : SepProp} {ra : Int64}
    {t : MachineData} {w : NumSt} {i : Place}
    {m : DataMem} (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) (h : m ⊨ MissMem p as x R ra t w i) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗
      KWalkCells t.regs.r14.toBitVec x.lim w ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
  rw [area_top4 _ _ hlo]
  unfold MissMem at h
  have h' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) h
  xsep h'

/-! ## A miss's calls, once for all sites (the states are variables here: no stepped record for the kernel) -/

def Frame (S v12 vcx vdi B T p : BitVec 64) (as : List (BitVec 32)) (x : KWalk) (R : SepProp) (ra : Int64)
    (w : NumSt) : SepProp :=
  ((S - 24#64) ↦₆₄ v12) ∗ ((S - 16#64) ↦₆₄ vcx) ∗ ((S - 8#64) ↦₆₄ vdi) ∗ (S ↦₆₄ ra.toBitVec) ∗
    (((X86WP.Heap.pointsToWords32 B x.ws) ∗ (p ↦₃₂ᵣ* as) ∗
      (((T + 56#64) ↦₆₄ x.lim) ∗ NumCells T w) ∗
      memRegion (S - 32#64) 8 ∗ memRegion x.lo ((S - 32#64).toNat - x.lo.toNat)) ∗ R)

abbrev MentOwn (p : BitVec 64) (as : List (BitVec 32)) (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  Own (Kraken.Labels.label! "wk_own_full") (MentQ x.st (names as) x.c.num) ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as)) x R ra t st

abbrev Fin (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  OutcomeW (mentGoC n p as) (MentOwn p as) 0 x R ra t st

abbrev Met (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) : Prop := MeetsW (mentGoC n p as) (MentOwn p as) 0 (Kraken.Labels.label! "ib_mentions_any_go")

theorem call_go {n : Nat} {p : BitVec 64} {as : List (BitVec 32)}
    (ih : Met n p as)
    {ι : Type} {C : Cuts ι} {N kk : Nat} {t : MachineData}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {σ : MachineData} {S v12 vcx vdi B T : BitVec 64} {x : KWalk} {R : SepProp} {ra : Int64}
    {w : NumSt} {c : Nat}
    (htgt : ∀ m, Satisfies (Frame S v12 vcx vdi B T p as x R ra w) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { σ with dmem := m } pr (Kraken.Labels.label! "ib_mentions_any_go").toBitVec)
    (hS : σ.regs.rsp.toBitVec = S - 24#64) (hdf : σ.df = false) (hrdi : σ.regs.rdi.toBitVec = BitVec.ofNat 64 c)
    (hbx : σ.regs.rbx.toBitVec = p) (hbp : σ.regs.rbp.toBitVec = BitVec.ofNat 64 as.length)
    (hB15 : σ.regs.r15.toBitVec = B) (hT14 : σ.regs.r14.toBitVec = T)
    (h14 : σ.regs.r14 = t.regs.r14) (h15 : σ.regs.r15 = t.regs.r15) (hkept : Kept t σ)
    (ht : t.regs.rsp.toBitVec = S) (hal : S.toNat % 16 = 8) (hlo : x.lo.toNat + 32 ≤ S.toNat) (hSA : StackArea x.lo S)
    (hwf : x.st.WF2) (har : ArenaOK2 x.st x.ws) (hcn : c < n) (hc32 : c < 2 ^ 32) (hve : (x.st.viewE? c).isSome)
    (hwk : KWalkOK (MentQ x.st (names as) x.c.num) x) (haf : KAfter (MentQ x.st (names as) x.c.num) x.c w) (h60 : as.length < 2 ^ 60)
    (hBr : RdOK B (4 * x.ws.length)) (hS4 : WrOK T 4096) (hNA : NumAcc T) (hP : RdOK p (4 * as.length))
    (hret : ∀ σ' w', KAfter (MentQ x.st (names as) x.c.num) x.c w' →
      σ'.regs.rax.toBitVec = bw (mentP x.st (names as) c) →
      wpS rest Q (fun a s' => Runs a s' (C.Tgt (Fin N p as x R ra t) kk)) (afterCall σ σ')
        (Satisfies (Frame S v12 vcx vdi B T p as x R ra w'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' (C.Tgt (Fin N p as x R ra t) kk)) σ
      (Satisfies (Frame S v12 vcx vdi B T p as x R ra w)) := by
  have hSn := S.isLt
  have hS8' : σ.regs.rsp.toBitVec - 8 = S - 32#64 := by rw [hS]; bv_omega
  have hS8 : σ.regs.get64 .rsp - 8 = S - 32#64 := hS8'
  have e32 : S - 32#64 = S - BitVec.ofNat 64 32 := rfl
  have hS8w : σ.regs.get64 .rsp - BitVec.ofNat 64 8 = S - 32#64 := hS8'
  refine wpS_callW htgt ih (x := { x with c := w }) (D := 8)
    (F := ((S - 24#64) ↦₆₄ v12) ∗ ((S - 16#64) ↦₆₄ vcx) ∗ ((S - 8#64) ↦₆₄ vdi) ∗ (S ↦₆₄ ra.toBitVec) ∗ R)
    (by decide) (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_ ?_
  ·
    rw [hS8w]
    simp only [mentGoC, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB15, hT14, hS]
    rw [show S - 24#64 - 8 = S - 32#64 by bv_omega]
    unfold Frame
    xent
  ·
    show σ.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hS]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  ·
    simp only [mentGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf, har, ?_, ?_, ?_, by rw [haf.memo.num]; exact haf.ok hwk, hbx, hbp, h60⟩
    · rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]; exact hcn
    · rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]; exact hc32
    · rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]; exact hve
  ·
    intro σ' hres m hm
    simp only [mentGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hres hm
    obtain ⟨w', hwa, hm'⟩ := open0 hm
    rw [haf.memo.num] at hwa
    rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)] at hres
    refine hret σ' w' (haf.trans hwa) hres m ?_
    rw [show σ.regs.rsp.toBitVec - 8#64 = S - 32#64 from hS8', hS8'] at hm'
    rw [hB15, hT14] at hm'
    simp only [KWalkCells] at hm'
    unfold Frame
    xsep hm'
  ·
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := σ) ⟨hends.1, hends.2.1, hends.2.2.1, hends.2.2.2.1,
      hends.2.2.2.2⟩ h14 h15 hkept, any_absorb (any_absorb (any_absorb (any_absorb hm')))⟩)))
  ·
    intro m ra' st h
    refine Runs.done (Or.inl (Or.inr (Own.up (x := x) (ra := ra) h (by rw [← haf.memo.num]) (by show (X86WP.Heap.pointsToWords32 σ.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) = _; rw [h15]) rfl haf h14 h15 hkept ?_ ?_)))
    · rw [hS]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    · rw [hS, ht]
      exact up3 hlo
  ·
    simp only [mentGoC, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB15, hT14, hS, show S - 24#64 - 8 = S - BitVec.ofNat 64 32 by bv_omega]
    exact ⟨⟨hBr, hS4, hNA, hSA.below (by omega)⟩, hP⟩
  ·
    rw [hS8, e32]
    have hg := hSA.guard (slack := 32) (by omega)
    exact ⟨hg.1.within (by bv_omega), hg.2.within (by bv_omega)⟩

/-- **The `lps_has` call of a `proj` miss** (at `rsp = S - 24`, the list in `rdi`/`rsi`, the u32 name `y` in `edx`). -/
theorem call_lps (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    {p : BitVec 64} {as : List (BitVec 32)}
    {ι : Type} {C : Cuts ι} {N kk : Nat} {t : MachineData}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {σ : MachineData} {S v12 vcx vdi B T : BitVec 64} {x : KWalk} {R : SepProp} {ra : Int64}
    {w : NumSt} {y : BitVec 32}
    (htgt : ∀ m, Satisfies (Frame S v12 vcx vdi B T p as x R ra w) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { σ with dmem := m } pr (Kraken.Labels.label! "lps_has").toBitVec)
    (hS : σ.regs.rsp.toBitVec = S - 24#64) (hdf : σ.df = false) (hrdi : σ.regs.rdi.toBitVec = p)
    (hrsi : σ.regs.rsi.toBitVec = BitVec.ofNat 64 as.length) (hrdx : σ.regs.rdx.toBitVec.setWidth 32 = y)
    (hal : S.toNat % 16 = 8) (hlo : x.lo.toNat + 32 ≤ S.toNat) (hSA : StackArea x.lo S)
    (h60 : as.length < 2 ^ 60) (hP : RdOK p (4 * as.length))
    (hret : ∀ σ', σ'.regs.rax.toBitVec = (if y ∈ as then 1#64 else 0#64) →
      wpS rest Q (fun a s' => Runs a s' (C.Tgt (Fin N p as x R ra t) kk)) (afterCall σ σ')
        (Satisfies (Frame S v12 vcx vdi B T p as x R ra w))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' (C.Tgt (Fin N p as x R ra t) kk)) σ
      (Satisfies (Frame S v12 vcx vdi B T p as x R ra w)) := by
  have hSn := S.isLt
  have hS8' : σ.regs.rsp.toBitVec - 8 = S - 32#64 := by rw [hS]; bv_omega
  have hS8 : σ.regs.get64 .rsp - 8 = S - 32#64 := hS8'
  have e32 : S - 32#64 = S - BitVec.ofNat 64 32 := rfl
  refine X86WP.wpS_callHe htgt hlh (x := (⟨p, as, y⟩ : ConLecheX86.Prove.F9.LpsHas.Args))
    (F := ((S - 24#64) ↦₆₄ v12) ∗ ((S - 16#64) ↦₆₄ vcx) ∗ ((S - 8#64) ↦₆₄ vdi) ∗ (S ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 B x.ws) ∗
      (((T + 56#64) ↦₆₄ x.lim) ∗ NumCells T w) ∗
      memRegion x.lo ((S - 32#64).toNat - x.lo.toNat)) ∗ R))
    (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  · rw [hS8, memRegion_zero, SepProp.emp_sepConj]
    simp only [ConLecheX86.Prove.F9.LpsHas.lpsHasC]
    unfold Frame
    xent
  · show σ.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hS]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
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
    have hg := hSA.guard (slack := 32) (by omega)
    exact ⟨hg.1.within (by bv_omega), hg.2.within (by bv_omega)⟩

inductive KCut | entry | memo | miss (w : NumSt) (i : Place) | put (w : NumSt) (i : Place)

def Early (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : KWalk) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    (mentGoC n p as).args x t ∧ (mentGoC n p as).acc x t ∧ RdOK s.regs.rsp.toBitVec 8

def Shaped (x : KWalk) (t s : MachineData) : Prop :=
  x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec = BitVec.setWidth 64 (x.ws.getD t.regs.rdi.toBitVec.toNat 0#32) ∧
    ∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v

def EarlyMem (p : BitVec 64) (as : List (BitVec 32)) (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (w : NumSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗ KWalkCells t.regs.r14.toBitVec x.lim w ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

def cuts (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : KWalk) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts KCut where
  lab
    | .entry => "ib_mentions_any_go"
    | .memo => "ib_mentions_any_go__memo"
    | .miss _ _ => "ib_mentions_any_go__miss"
    | .put _ _ => "ib_mentions_any_go__put"
  pre
    | .entry => fun s => Early n p as x t s
    | .memo => fun s => Early n p as x t s ∧ Shaped x t s
    | .miss w i => fun s => Early n p as x t s ∧ Shaped x t s ∧ s.regs.rdx.toBitVec = keyA x t ∧ s.regs.rcx.toBitVec = i.off ∧
        KAfter (MentQ x.st (names as) x.c.num) x.c w ∧ IsPlace i
    | .put w i => fun s => Inner n p as x t s w i ∧
        s.regs.rax.toBitVec = bw (mentP x.st (names as) t.regs.rdi.toBitVec.toNat)
  mem
    | .entry => fun _ => SepProp.Satisfies (EarlyMem p as x R ra t x.c)
    | .memo => fun _ => SepProp.Satisfies (EarlyMem p as x R ra t x.c)
    | .miss w _ => fun _ => SepProp.Satisfies (EarlyMem p as x R ra t w)
    | .put w i => fun _ => SepProp.Satisfies (MissMem p as x R ra t w i)
  meas
    | .entry => fun _ => 3
    | .memo => fun _ => 2
    | .miss _ _ => fun _ => 1
    | .put _ _ => fun _ => 0

section
variable (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) (x : KWalk) (R : SepProp) (ra : Int64) (t s : MachineData) (w : NumSt) (i : Place) (m : DataMem)

theorem cuts_pre_memo : (cuts n p as x R ra t).pre .memo s = (Early n p as x t s ∧ Shaped x t s) := rfl

theorem cuts_pre_miss : (cuts n p as x R ra t).pre (.miss w i) s = (Early n p as x t s ∧ Shaped x t s ∧ s.regs.rdx.toBitVec = keyA x t ∧ s.regs.rcx.toBitVec = i.off ∧
    KAfter (MentQ x.st (names as) x.c.num) x.c w ∧ IsPlace i) := rfl

theorem cuts_mem_memo : (cuts n p as x R ra t).mem .memo s m = SepProp.Satisfies (EarlyMem p as x R ra t x.c) m := rfl

theorem cuts_mem : (cuts n p as x R ra t).mem (.miss w i) s m = SepProp.Satisfies (EarlyMem p as x R ra t w) m := rfl

theorem cuts_mem_put : (cuts n p as x R ra t).mem (.put w i) s m = SepProp.Satisfies (MissMem p as x R ra t w i) m := rfl

theorem cuts_pre_put : (cuts n p as x R ra t).pre (.put w i) s = (Inner n p as x t s w i ∧
    s.regs.rax.toBitVec = bw (mentP x.st (names as) t.regs.rdi.toBitVec.toNat)) := rfl

end

theorem post_intro {n : Nat} {p : BitVec 64} {as : List (BitVec 32)} {x : KWalk} {t st : MachineData}
    (w : NumSt) (ha : KAfter (MentQ x.st (names as) x.c.num) x.c w) :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗ KWalkCells t.regs.r14.toBitVec x.lim w ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ⊢ (mentGoC n p as).post x t st :=
  fun h hp => ⟨w, (pure_intro ha) h hp⟩

/-- **A return of `ib_mentions_any_go`**: what the outcome asks, from the cells after the walk. -/
theorem go_ret {n : Nat} {p : BitVec 64} {as : List (BitVec 32)} {x : KWalk} {R : SepProp} {ra : Int64}
    {t st : MachineData} (w : NumSt)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (ha : KAfter (MentQ x.st (names as) x.c.num) x.c w)
    (hres : st.regs.rax.toBitVec = bw (mentP x.st (names as) t.regs.rdi.toBitVec.toNat))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗ KWalkCells t.regs.r14.toBitVec x.lim w ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    Fin n p as x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩)
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (post_intro (n := n) (st := st) w ha))) hm

set_option maxHeartbeats 2000000 in
theorem r_memo {k : Nat} (hk : XInfixAt code k) (look : KLookRuns) (n : Nat) (p : BitVec 64) (as : List (BitVec 32))
    (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) p as x R ra t).Region (Fin (n + 1) p as x R ra t) .memo := by
  xenter hk
  obtain ⟨hearly, hshape⟩ := id hpre
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := id hearly
  obtain ⟨hgd, hrax, v, hv, hcomp⟩ := id hshape
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, h60⟩ := id hargs
  obtain ⟨⟨hB, hS4, hNA, hSA⟩, hP⟩ := id hacc
  obtain ⟨hmm, hslack⟩ := id hwk
  obtain ⟨hwT, -, hwW⟩ := id hNA
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS4 hwT hwW
  rw [← h15] at hB
  have hlen := har.len
  have hspan := viewE_span hwf har hv
  have hw3 := units_e_ge3 v
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.ws.length := by rw [hrdi]; exact hspan.2
  have hix : s.regs.rdi.toBitVec.toNat < x.ws.length := by omega
  have hS3640 : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := RdOK.of_wr (hS4.sub 3640 4 (by decide))
  have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hst24 : StackAt 16 (s.regs.rsp.toBitVec - 8#64) := by
    have hg := hSA.guard (slack := 24) (by rw [← hsp]; omega)
    rw [← hsp] at hg
    exact ⟨hg.1.within (by bv_omega), hg.2.within (by bv_omega)⟩
  have hko := ConLecheX86.F2.Prove.Walk.Wn.keyP_of h32 (Nat.zero_le 65535) hmm.pos hmm.ok.num
  simp only [EarlyMem, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  xstep 1
  refine wpS_ask0 (c := x.c) (e := t.regs.rdi.toBitVec.toNat) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmm.ok hmm.pos ?hdi h32 hS3640 hwT ?hF ?_
  case hdi => rw [hrdi]
  case hF => xent
  intro j hj
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyA x t := ⟨_, rfl⟩
  rw [show keyP t.regs.rdi.toBitVec.toNat 0 x.c.num = K from hK.symm]
  xstep 1
  ·
    xcutm (KCut.miss x.c (.own j))
    · rw [cuts_pre_miss]
      exact ⟨⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩, ⟨hgd, hrax, v, hv, hcomp⟩, hK, rfl, KAfter.refl hmm, hj⟩
    · rw [cuts_mem]
      simp only [EarlyMem, KWalkCells]
      rw [← h14, ← h15, ← hsp, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · show 1 < 2
      decide
  xstep 1
  ·
    xrun hk
    rw [area_top24 x.lo s.regs.rsp.toBitVec hlo32]
    refine wpS_lookK look (Q := MentQ x.st (names as) x.c.num) (N := x.c.num) (k := K) (c := x.c) (i := .own j) (F := ?F) hmm (by rw [hK]; exact hko.1) rfl hj rfl hS4 hwW hdf hst24 ?hP ?_
    case hP => xent
    intro q hq s' w hm' hmk hsp' hsv' hdf' hdi' hdx' hor hmem
    obtain ⟨hbx', hbp', h12', h13', h14', h15'⟩ := id hsv'
    simp only at hbx' hbp' h12' h13' h14' h15' hsp' hdi' hdx'
    have haf : KAfter (MentQ x.st (names as) x.c.num) x.c { x.c with wk := w } := ⟨hm', rfl, hmk⟩
    have hrR' : RdOK s'.regs.rsp.toBitVec 8 := by rw [hsp']; exact hrR
    have hB' : RdOK s'.regs.r15.toBitVec (4 * x.ws.length) := by rw [h15']; exact hB
    refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hq hmem ?_
    simp only
    rw [← h14', ← h15', ← hsp']
    rcases hor with ⟨r, hr, hr0, hQ⟩ | ⟨h0, i', hi', hcx'⟩
    ·
      have hz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by
        rw [hr, beq_eq_false_iff_ne]
        intro h; apply hr0
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        have := r.isLt
        simp only [BitVec.toNat_ofNat]; omega
      have hP1 : MentP x.st (names as) t.regs.rdi.toBitVec.toNat 0 r := Says.get (hK ▸ hQ) h32 (Nat.zero_le _)
      xrun hk
      xend
      refine go_ret { x.c with wk := w } ?_ hdf' ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ Kept.intro haf ?_ ?_
      · show s'.regs.rsp.toBitVec + 8#64 = _
        rw [hsp', hsp]
      · exact hbx'.trans hbx
      · exact hbp'.trans hbp
      · exact h12'.trans h12
      · exact h13'.trans h13
      · exact h14'.trans h14
      · exact h15'.trans h15
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec - 1#32) = _
        rw [hr, low_zext]; exact ans_sub hP1
      · rw [area_top24 x.lo t.regs.rsp.toBitVec (by rw [← hsp]; exact hlo32)]
        rw [h14', h15', hsp', h14, h15, hsp] at hm
        simp only [KWalkCells]
        xsep hm
    ·
      have hz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = true := by rw [h0]; rfl
      have hdi2 : s'.regs.rdi = s.regs.rdi := hdi'
      have hix' : s'.regs.rdi.toBitVec.toNat < x.ws.length := by rw [hdi2]; exact hix
      have hS4' : WrOK s'.regs.r14.toBitVec 4096 := by rw [h14']; exact hS4
      xrun hk
      refine wpS_fullWay (c := { x.c with wk := w }) (F := ?F) rfl hS4' ?hP (fun f => ?_) (fun f => ?_)
      case hP => xent
      ·
        refine own_exit (x := x) (R := R) (ra := ra) (c := { x.c with wk := w }) (fun st h => Or.inl (Or.inr h)) (h14'.trans h14) (h15'.trans h15) hdf' Kept.intro haf ?_
        rw [area_top24 x.lo t.regs.rsp.toBitVec (by rw [← hsp]; exact hlo32)]
        simp only [KWalkCells]
        rw [h14', h15', hsp', h14, h15, hsp]
        xent
      xrun hk
      xcutm (KCut.miss { x.c with wk := w } i')
      · rw [cuts_pre_miss]
        refine ⟨⟨hsp'.trans hsp, hdi'.trans hrdi, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13, h14'.trans h14, h15'.trans h15⟩, hdf', Kept.intro, ?_, hargs, hacc, hrR'⟩,
          ⟨?_, ?_, v, hv, hcomp⟩, ?_, hcx', haf, hi'⟩
        · show s'.regs.rsp.toBitVec.toNat % 16 = 8
          rw [hsp']; exact hal
        · show x.lim.toNat ≤ s'.regs.rsp.toBitVec.toNat
          rw [hsp']; exact hgd
        · xnormt; rw [hdi2, hrdi]
        · show s'.regs.rdx.toBitVec = _
          rw [hdx']; exact hK
      · rw [cuts_mem]
        simp only [EarlyMem, KWalkCells]
        rw [area_top24 x.lo t.regs.rsp.toBitVec (by rw [← hsp]; exact hlo32), memRegion_zero, SepProp.emp_sepConj]
        rw [h14', h15', hsp', h14, h15, hsp] at hm
        xsep hm
      · show 1 < 2
        decide
  ·
    have hke : nKey x.c.wn j = K := by
      have h1 : (nKey x.c.wn j).ult K = false := by assumption
      have h2 : K.ult (nKey x.c.wn j) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    refine wpS_nload (c := x.c) (j := j) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmm.ok.len hj rfl hwT ?hF ?_
    case hF => xent
    have hP1 : MentP x.st (names as) t.regs.rdi.toBitVec.toNat 0 (nRes x.c.wn j) := Says.get (hmm.hit hj (hke.trans hK)) h32 (Nat.zero_le _)
    generalize nRes x.c.wn j = r at hP1 ⊢
    xrun hk
    xend
    refine go_ret x.c ?_ hdf hsaved hkept (KAfter.refl hmm) ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · exact ans_sub hP1
    · rw [h14, h15, hsp] at hm
      simp only [KWalkCells]
      xsep hm

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (p : BitVec 64) (as : List (BitVec 32))
    (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) p as x R ra t).Region (Fin (n + 1) p as x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, h60⟩ := id hargs
  obtain ⟨⟨hB, hS4, hNA, hSA⟩, hP⟩ := id hacc
  obtain ⟨hmm, hslack⟩ := id hwk
  rw [← hrdi] at hn h32 hve
  have hlen := har.len
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hve
  have hspan := viewE_span hwf har hv
  have hw3 := units_e_ge3 v
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.ws.length := hspan.2
  have hix : s.regs.rdi.toBitVec.toNat < x.ws.length := by omega
  have htag := viewE_tag har hv
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS4
  rw [← h15] at hB
  rw [← hsp] at hSA
  have h56 : RdOK (s.regs.r14.toBitVec + 56#64) 8 := RdOK.of_wr (hS4.sub 56 8 (by decide))
  simp only [EarlyMem, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    xend
    refine Or.inl (Or.inr ⟨⟨GiveUp.exhausted, ?_, ?_, ?_, ?_⟩, end_mem hm⟩)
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
    refine go_ret x.c ?_ ?_ ?_ ?_ (KAfter.refl hmm) ?_ hm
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
    have hlo16 : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by rw [← hsp]; omega
    have hlo16' : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by omega
    rw [area_top2 x.lo s.regs.rsp.toBitVec hlo16']
    have hr16 : 16 ≤ s.regs.rsp.toBitVec.toNat := by omega
    have e16 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have hstk16 := hSA.guard (slack := 16) (by omega)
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
      omega
    case hdf => xn hdf
    case hargs =>
      simp only [ConLecheX86.Prove.F9.LpsHas.lpsHasC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by rw [hbx]; exact hrbx, by rw [hbp]; exact hrbp, ?_, h60⟩
      xnormt
      exact (ConLecheX86.Prove.Store.u64At_pack hf hc32 hus32).1
    case hacc => exact hP
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hstk16.1.within ?_, hstk16.2.within ?_⟩ <;> bv_omega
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
      refine go_ret x.c ?_ ?_ ?_ ?_ (KAfter.refl hmm) ?_ ?_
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
        simp only [KWalkCells]
        xsep hm
  all_goals
    rename_i he
    have hg' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simpa [BitVec.ult] using ‹s.regs.rsp.toBitVec.ult x.lim = false›
    xcutm KCut.memo
    · rw [cuts_pre_memo]
      exact ⟨⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩, hg', by xnormt; rw [hrdi], v, by rw [← hrdi]; exact hv, comp_of_tag32 htag (by decide) he⟩
    · rw [cuts_mem_memo]
      simp only [EarlyMem, KWalkCells]
      rw [← h14, ← h15, ← hsp, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · show 2 < 3
      decide

set_option maxHeartbeats 1000000 in
theorem r_put {k : Nat} (hk : XInfixAt code k) (n : Nat) (p : BitVec 64) (as : List (BitVec 32))
    (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (w : NumSt) (i : Place) :
    (cuts (n + 1) p as x R ra t).Region (Fin (n + 1) p as x R ra t) (.put w i) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, ⟨v, hv, hcomp⟩, haf, hi⟩, hres⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, h60⟩ := id hargs
  obtain ⟨⟨hB, hS4, hNA, hSA⟩, hP⟩ := id hacc
  obtain ⟨hmm, hslack⟩ := id hwk
  obtain ⟨hwT, -, hwW⟩ := id hNA
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hWs : WrOK s.regs.rsp.toBitVec 32 :=
    hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hRs : RdOK s.regs.rsp.toBitVec 32 := RdOK.of_wr hWs
  rw [← h14] at hwT hwW
  have hko := ConLecheX86.F2.Prove.Walk.Wn.keyP_of h32 (Nat.zero_le 65535) hmm.pos hmm.ok.num
  have haf' : KAfter (MentQ x.st (names as) x.c.num) x.c (putK w i (keyA x t) (BitVec.setWidth 32 (s.regs.rax.toBitVec + 1#64))) :=
    haf.put hi hko (Says.mkP h32 (Nat.zero_le _) hmm.pos hmm.ok.num (by show BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.rax.toBitVec + 1#64)) = _; rw [hres]; exact ans_add _))
  rw [missMem_at hsp]
  simp only [KWalkCells]
  rw [← h14]
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyA x t := ⟨_, rfl⟩
  rw [← hK] at haf' ⊢
  xstep 4
  refine wpS_putK1 (c := w) (i := i) (F := ?F) (S := s.regs.r14.toBitVec) rfl haf.memo.ok hi rfl hwT hwW ?hF ?_
  case hF => xent
  xrun hk
  xend
  refine go_ret _ ?_ hdf ⟨hbx, hbp, ?_, h13, h14, h15⟩ hkept haf' hres (missMem_ret (w := putK w i K (BitVec.setWidth 32 (s.regs.rax.toBitVec + 1#64))) (i := i) hlo32 ?_)
  · show s.regs.rsp.toBitVec + 32#64 = _
    rw [hsp]; bv_omega
  · rfl
  · rw [missMem_at hsp, ← hK]
    simp only [KWalkCells]
    rw [← h14]
    xsep hm

set_option maxHeartbeats 3000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (n : Nat) (p : BitVec 64) (as : List (BitVec 32))
    (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (ih : Met n p as)
    (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (w : NumSt) (pl : Place) :
    (cuts (n + 1) p as x R ra t).Region (Fin (n + 1) p as x R ra t) (.miss w pl) := by
  xenter hk
  obtain ⟨⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩, ⟨hgd, hrax, v, hv, hcomp⟩, hrdx, hrcx, haf, hi⟩ := hpre
  have hv0 := hv
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, h60⟩ := id hargs
  obtain ⟨⟨hB, hS4, hNA, hSA⟩, hP⟩ := id hacc
  obtain ⟨hmm, hslack⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hk1, hk2, hk3, hk4⟩ := id hkept
  rw [← h14] at hS4 hNA
  rw [← h15] at hB
  rw [← hsp] at hSA
  rw [← hrdi] at hn h32 hve hv hrax
  have hlow : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) = s.regs.rdi.toBitVec := by
    rw [hrdx, node_of_key (hrdi ▸ h32) hmm.pos hmm.ok.num, ← hrdi]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hbxp : s.regs.rbx.toBitVec = p := by rw [hbx]; exact hrbx
  have hbpl : s.regs.rbp.toBitVec = BitVec.ofNat 64 as.length := by rw [hbp]; exact hrbp
  have hlen := har.len
  obtain ⟨hs1, hs2⟩ := viewE_span hwf har hv
  have hw3 := units_e_ge3 v
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.ws.length := hs2
  have hix : s.regs.rdi.toBitVec.toNat < x.ws.length := by omega
  have htag := viewE_tag har hv
  have htag64 := tag_zext htag
  rw [← hrax] at htag64
  have hsw : BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 (tagOf (.e v)) := by
    rw [setWidth8_eq, htag64]
  simp only [EarlyMem, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
  rw [area_top4 x.lo s.regs.rsp.toBitVec hlo32]
  have hWst : WrOK x.lo (s.regs.rsp.toBitVec.toNat + 8 - x.lo.toNat) := hSA.2.2
  have hsp32 : s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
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
    refine call_go ih (S := s.regs.rsp.toBitVec) (ht := by rw [hsp]) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdx.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (w := w) (c := f)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by omega) hSA hwf har (by omega) (by omega) hfs hwk haf h60 hB hS4 hNA hP ?_
    · xnormt; exact zext_unit hfa.1 (by omega)
    intro σ1 w1 hwa1 hr1
    simp only [Frame]
    xstep 2
    rw [hlow]
    xrun hk
    refine call_go ih (S := s.regs.rsp.toBitVec) (ht := by rw [hsp]) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdx.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (w := w1) (c := a)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by omega) hSA hwf har (by omega) (by omega) has hwk hwa1 h60 hB hS4 hNA hP ?_
    · xnormt; exact zext_unit hfa.2 (by omega)
    intro σ2 w2 hwa2 hr2
    simp only [Frame]
    xrun hk
    xcutm (KCut.put w2 pl)
    · rw [cuts_pre_put]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, by rw [← hsp]; exact hal, hargs, hacc,
        by rw [← hsp]; exact hgd, ⟨v, hv0, hcomp⟩, hwa2, hi⟩, ?_⟩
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
        rw [hr2, hr1, bw_or, ← hrdi, mentP_two hv hsh (by simp only [Handle]; omega) (by simp only [Handle]; omega),
          Bool.or_comm]
    · rw [cuts_mem_put]
      simp only [MissMem, KWalkCells]
      rw [← hrdx, ← hsp, ← h12, ← h14, ← h15, ← hrcx]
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
    refine call_go ih (S := s.regs.rsp.toBitVec) (ht := by rw [hsp]) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdx.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (w := w) (c := ty)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by omega) hSA hwf har (by omega) (by omega) htys hwk haf h60 hB hS4 hNA hP ?_
    · xnormt; exact zext_unit (ConLecheX86.Prove.Store.u64At_pack hfa hi32 (by omega)).2 (by omega)
    intro σ1 w1 hwa1 hr1
    simp only [Frame]
    xrun hk
    xcutm (KCut.put w1 pl)
    · rw [cuts_pre_put]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, by rw [← hsp]; exact hal, hargs, hacc,
        by rw [← hsp]; exact hgd, ⟨_, hv0, hcomp⟩, hwa1, hi⟩, ?_⟩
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
        rw [hr1, ← hrdi, mentP_fvar hv (by simp only [Handle]; omega)]
    · rw [cuts_mem_put]
      simp only [MissMem, KWalkCells]
      rw [← hrdx, ← hsp, ← h12, ← h14, ← h15, ← hrcx]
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
    have hw4 : s.regs.rdi.toBitVec.toNat + 8 ≤ x.ws.length := by omega
    refine call_go ih (S := s.regs.rsp.toBitVec) (ht := by rw [hsp]) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdx.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (w := w) (c := a1)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by omega) hSA hwf har (by omega) (by omega) he1 hwk haf h60 hB hS4 hNA hP ?_
    · xnormt; exact zext_unit (ConLecheX86.Prove.Store.u64At_pack hfa (by omega) (by omega)).1 (by omega)
    intro σ1 w1 hwa1 hr1
    simp only [Frame]
    xstep 2
    rw [hlow]
    xrun hk
    refine call_go ih (S := s.regs.rsp.toBitVec) (ht := by rw [hsp]) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdx.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (w := w1) (c := a2)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by omega) hSA hwf har (by omega) (by omega) he2 hwk hwa1 h60 hB hS4 hNA hP ?_
    · xnormt; exact zext_unit (ConLecheX86.Prove.Store.u64At_pack hfa (by omega) (by omega)).2 (by omega)
    intro σ2 w2 hwa2 hr2
    simp only [Frame]
    xstep 2
    rw [hlow]
    xrun hk
    refine call_go ih (S := s.regs.rsp.toBitVec) (ht := by rw [hsp]) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdx.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (w := w2) (c := a3)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by omega) hSA hwf har (by omega) (by omega) he3 hwk hwa2 h60 hB hS4 hNA hP ?_
    · xnormt; exact zext_unit (ConLecheX86.Prove.Store.u64At_pack hfb (by omega) (by decide)).1 (by omega)
    intro σ3 w3 hwa3 hr3
    simp only [Frame]
    xrun hk
    xcutm (KCut.put w3 pl)
    · rw [cuts_pre_put]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, by rw [← hsp]; exact hal, hargs, hacc,
        by rw [← hsp]; exact hgd, ⟨_, hv0, hcomp⟩, hwa3, hi⟩, ?_⟩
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
        rw [hr3, hr2, hr1, ← hrdi, mentP_let hv (by simp only [Handle]; omega) (by simp only [Handle]; omega)
          (by simp only [Handle]; omega)]
        generalize mentP x.st (names as) a1 = c1
        generalize mentP x.st (names as) a2 = c2
        generalize mentP x.st (names as) a3 = c3
        revert c1 c2 c3
        decide
    · rw [cuts_mem_put]
      simp only [MissMem, KWalkCells]
      rw [← hrdx, ← hsp, ← h12, ← h14, ← h15, ← hrcx]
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
    refine call_go ih (S := s.regs.rsp.toBitVec) (ht := by rw [hsp]) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdx.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (w := w) (c := e)
      (by xtgt) (by xstf) (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by xstf) (by xstf) (by xstf)
      ⟨by xn hk1, by xn hk2, by xn hk3, by xn hk4⟩
      hal (by omega) hSA hwf har (by omega) (by omega) hes hwk haf h60 hB hS4 hNA hP ?_
    · xnormt; exact zext_unit (ConLecheX86.Prove.Store.u64At_pack hfa (by omega) (by omega)).2 (by omega)
    intro σ1 w1 hwa1 hr1
    simp only [Frame]
    xstep 2
    rw [hlow]
    xrun hk
    refine call_lps hlh (S := s.regs.rsp.toBitVec) (v12 := s.regs.r12.toBitVec) (vcx := s.regs.rcx.toBitVec)
      (vdi := s.regs.rdx.toBitVec) (B := s.regs.r15.toBitVec) (T := s.regs.r14.toBitVec) (w := w1)
      (y := BitVec.ofNat 32 sn) (by xtgt) (by xstf) (by xstf) (by xstf) (by xstf) ?_ hal (by omega) hSA h60 hP ?_
    · xnormt
      exact (ConLecheX86.Prove.Store.u64At_pack hfa (by omega) (by omega)).1
    intro σ2 hr2
    simp only [Frame]
    xrun hk
    xcutm (KCut.put w1 pl)
    · rw [cuts_pre_put]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, by rw [← hsp]; exact hal, hargs, hacc,
        by rw [← hsp]; exact hgd, ⟨_, hv0, hcomp⟩, hwa1, hi⟩, ?_⟩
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
        rw [hr2, hr1, ← bw_mem, bw_or, ← hrdi, mentP_proj hv (by simp only [Handle]; omega), contains_names as hsn32]
        try rw [Bool.or_comm]
    · rw [cuts_mem_put]
      simp only [MissMem, KWalkCells]
      rw [← hrdx, ← hsp, ← h12, ← h14, ← h15, ← hrcx]
      xsep hm
    · show 0 < 1
      decide

theorem mentGo_met {k : Nat} (hk : XInfixAt code k)
    (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has")) (look : KLookRuns) :
    ∀ n p as, Met n p as := by
  intro n p as
  induction n with
  | zero =>
    intro x R ra t _ hargs _ _
    exact absurd hargs.2.2.1 (Nat.not_lt_zero _)
  | succ n ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts (n + 1) p as x R ra t).runs_label (fun
      | .entry => r_entry hk n p as hlh x R ra t
      | .memo => r_memo hk look n p as x R ra t
      | .miss w i => r_miss hk n p as hlh ih x R ra t w i
      | .put w i => r_put hk n p as x R ra t w i)
      .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
        hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F11.MentionsGo
