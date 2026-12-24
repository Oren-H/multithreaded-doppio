import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells cSlack resB)
open ConLecheX86.Prove.F9.Decl (stack_split)

namespace ConLecheX86.F2.Prove.Env.Tests

/-! ## The form -/

/-- The ghost of a test: the store and its image, the view of the environment and its image, the fixed slots, the fuel
word, the stack limit word, the stack area's lowest byte. -/
structure EX where
  st : Store
  img : StoreImg2
  V : EnvV
  e : EnvImg
  hs : List (BitVec 32)
  f : Nat
  lim : BitVec 64
  lo : BitVec 64

/-- The ghost with another fuel word. -/
abbrev EX.fu (x : EX) (f : Nat) : EX := { x with f := f }

/-- The cells of a test, the fuel word at `f`. -/
def ECells (B S : BitVec 64) (x : EX) (f : Nat) : SepProp :=
  StoreCells2 B S x.img ∗ EnvCells S x.e ∗ FuelCell S f ∗ LimitCell S x.lim ∗ HCells S x.hs

/-- What the images stand for. -/
structure ERep (x : EX) : Prop where
  img : StoreImgOK2 x.st x.img
  env : ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e
  len : x.hs.length = 4096
  fuel : x.f < 2 ^ 64
  slack : x.lo.toNat + cSlack ≤ x.lim.toNat

theorem ERep.fu {x : EX} (h : ERep x) {f : Nat} (hf : f ≤ x.f) : ERep (x.fu f) :=
  ⟨h.img, h.env, h.len, Nat.lt_of_le_of_lt hf h.fuel, h.slack⟩

/-- A test's argument registers and what they mean, and the bytes of the stack area it uses without a guard. -/
structure ESig (α : Type) where
  regs : EX → α → MachineData → Prop
  need : Nat := 0

/-- The ghost of a call. -/
structure EArgs (α : Type) where
  x : EX
  a : α

variable [XHost]

/-- The access facts of the cells. -/
def EAcc (B S : BitVec 64) (x : EX) : Prop :=
  StoreAcc2 B S x.img ∧ EnvAcc x.e ∧ RdOK (S + 8192#64) 16384

/-- **The form of a test**: `rax` is `m x a` as 1 or 0. -/
def eC {α : Type} (sig : ESig α) (m : EX → α → Bool) : Contract (EArgs α) where
  pre c t := ECells t.regs.r15.toBitVec t.regs.r14.toBitVec c.x c.x.f ∗
    memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat)
  args c t := sig.regs c.x c.a t ∧ ERep c.x ∧ c.x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post c t _ := ∃∗ f' : Nat, ⌜f' ≤ c.x.f⌝ ∗ (ECells t.regs.r15.toBitVec t.regs.r14.toBitVec c.x f' ∗
    memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat))
  res c _ s := resB (m c.x c.a) s
  ends _ t a s := GiveUpAt t a s
  acc c t := EAcc t.regs.r15.toBitVec t.regs.r14.toBitVec c.x ∧ StackArea c.x.lo t.regs.rsp.toBitVec

/-! ## Stack arithmetic -/

omit [XHost] in
theorem sub_toNat {r : BitVec 64} {n : Nat} (h : n ≤ r.toNat) : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- The stack area with its top 8 bytes apart. -/
theorem area8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - 8#64).toNat - lo.toNat) ∗ memRegion (r - 8#64) 8 :=
  stack_split (n := 8) h

omit [XHost] in
theorem sub8_8 (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sat_open {α : Type} {A F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-! ## The memory of a body -/

/-- **The memory between `subq $8, %rsp` and `addq $8, %rsp`** of a test entered in `t`: the return cell, the 8 bytes
below it, the cells with the fuel word at `f`, the stack area below, the caller's frame. -/
def Body (x : EX) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗
    (ECells t.regs.r15.toBitVec t.regs.r14.toBitVec x f ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R

/-- The memory at the entry, after the return address was split off, is the body's. -/
theorem body_of_entry {α : Type} {sig : ESig α} {m : EX → α → Bool} {c : EArgs α} {R : SepProp} {ra : Int64}
    {t : MachineData} (hroom : c.x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat) :
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((eC sig m).pre c t.noMem ∗ R) ⊢ Body c.x R ra t c.x.f := by
  simp only [eC, MachineData.noMem, Body]
  rw [area8 hroom]
  exact Entails.of_eq (by ac_rfl)

/-- **The return of a test**, the stack back at the entry's. -/
theorem ret_eC {α : Type} {sig : ESig α} {m : EX → α → Bool} {c : EArgs α} {R : SepProp} {ra : Int64}
    {t st : MachineData} {f' : Nat} (hroom : c.x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hf' : f' ≤ c.x.f)
    (hres : resB (m c.x c.a) st) (hm : st.dmem ⊨ Body c.x R ra t f') :
    (eC sig m).Outcome 0 c R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  simp only [eC, MachineData.noMem, BitVec.sub_zero, memRegion_zero, emp_sepConj]
  refine Satisfies.mono ?_ hm
  unfold Body
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [area8 hroom, ← sepConj_assoc]
  refine sepConj_mono_left ?_
  refine entails_trans ?_ (sepExists_intro f')
  refine entails_trans ?_ (pure_intro hf')
  exact Entails.of_eq (by ac_rfl)

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- A give-up reached inside a body. -/
theorem giveup_eC {α : Type} {sig : ESig α} {m : EX → α → Bool} {c : EArgs α} {R : SepProp} {ra a : Int64}
    {t st : MachineData} (h : GiveUpAt t.noMem a st.noMem) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (eC sig m).Outcome 0 c R ra t ⟨st, a⟩ := Or.inr ⟨h, hm⟩

/-- A weaker assertion under a WP judgement. -/
theorem wpS_wk {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (hw : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  fun m hm => hw m (Satisfies.mono h hm)

/-! ## Calls from a body -/

omit [XHost] in
theorem callEntry_rsp (s : MachineData) (ra : Int64) :
    (callEntry s ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by
  simp [callEntry, Reg64s.set64, Reg64s.get64]

/-- **A call of a test from the body of a test.** -/
theorem call_eC {α : Type} {sig : ESig α} {m : EX → α → Bool} {l : Kraken.Label} {aw : Width} {tgt : RelRegOrMem}
    {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {t s : MachineData} {x : EX}
    {R P : SepProp} {ra : Int64} {f : Nat} {a : α}
    (hc : (eC sig m).Meets 0 (Kraken.Labels.label! l))
    (htgt : ∀ m, Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! l).toBitVec)
    (hmem : P ⊢ Body x R ra t f)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hkept : Kept t s)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hrep : ERep x) (hf : f ≤ x.f)
    (hroom : x.lo.toNat + (16 + sig.need) ≤ t.regs.rsp.toBitVec.toNat)
    (hacc : EAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x) (harea : StackArea x.lo t.regs.rsp.toBitVec)
    (hregs : sig.regs (x.fu f) a (callEntry s 0).noMem)
    (hE : ∀ a' s', GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (hk : ∀ (s' : MachineData) (f' : Nat), f' ≤ f → resB (m (x.fu f) a) (afterCall s s') →
      wpS rest Q E (afterCall s s') (Satisfies (Body x R ra t f'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hr := t.regs.rsp.toBitVec.isLt
  have h8 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := sub_toNat (n := 8) (by lia)
  have h16 : (t.regs.rsp.toBitVec - 16#64).toNat = t.regs.rsp.toBitVec.toNat - 16 := sub_toNat (n := 16) (by lia)
  have hsp16 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp, sub8_8]
  have hsplit := area8 (lo := x.lo) (r := t.regs.rsp.toBitVec - 8#64) (by lia)
  rw [sub8_8] at hsplit
  have harea16 : StackArea x.lo (t.regs.rsp.toBitVec - 16#64) := harea.below (n := 16) (by lia)
  refine wpS_callHe (x := (⟨x.fu f, a⟩ : EArgs α))
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ R)
    htgt hc (by lia) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine Entails.trans hmem ?_
    simp only [eC, MachineData.noMem, callEntry_rsp, Reg64s.get64, BitVec.sub_zero, memRegion_zero, Body, emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl, hsp16, hsplit]
    simp only [callEntry, Reg64s.set64, h14, h15]
    exact Entails.of_eq (by ac_rfl)
  · rw [hsp, h8]; lia
  ·
    refine ⟨hregs, hrep.fu hf, ?_⟩
    show x.lo.toNat + sig.need ≤ (callEntry s 0).regs.rsp.toBitVec.toNat
    rw [callEntry_rsp, hsp16, h16]; lia
  ·
    intro s' hres mm hm
    simp only [eC, MachineData.noMem, callEntry_rsp, Reg64s.get64, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hm
    obtain ⟨f', hf', hm⟩ := sat_open hm
    refine hk s' f' hf' hres mm (Satisfies.mono ?_ hm)
    simp only [Body]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl, hsp16, hsplit]
    simp only [callEntry, Reg64s.set64, h14, h15]
    exact Entails.of_eq (by simp only [ECells]; ac_rfl)
  ·
    intro ra' a' s' hends hm'
    refine hE a' s' (hends.trans h14 h15 hkept) (any_absorb (any_absorb hm'))
  ·
    refine ⟨?_, ?_⟩
    · show EAcc (callEntry s 0).regs.r15.toBitVec (callEntry s 0).regs.r14.toBitVec x
      have e14 : (callEntry s 0).regs.r14 = s.regs.r14 := rfl
      have e15 : (callEntry s 0).regs.r15 = s.regs.r15 := rfl
      rw [e14, e15, h14, h15]; exact hacc
    · show StackArea x.lo (callEntry s 0).regs.rsp.toBitVec
      rw [callEntry_rsp, hsp16]; exact harea16
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    rw [hsp16]
    exact harea16.guard (slack := 0) (by rw [h16]; lia)

/-- **A call of `env_find` from the body of a test** (`rdi` = the name handle `n`). -/
theorem call_find {aw : Width} {tgt : RelRegOrMem}
    {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {t s : MachineData} {x : EX}
    {R P : SepProp} {ra : Int64} {f : Nat} {n : Handle}
    (hc : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (htgt : ∀ m, Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "env_find").toBitVec)
    (hmem : P ⊢ Body x R ra t f)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hkept : Kept t s)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hrep : ERep x) (hf : f ≤ x.f)
    (hroom : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat)
    (hacc : EAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x) (harea : StackArea x.lo t.regs.rsp.toBitVec)
    (hdi : s.regs.rdi.toBitVec.toNat = n) (hn : ∃ v, x.st.node? n = some (.n v))
    (hE : ∀ a' s', GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (hk : ∀ (s' : MachineData) (f' : Nat), f' ≤ f →
      (match x.V.findV x.st n with
        | none => s'.regs.rax.toBitVec = 0#64 ∧ s'.regs.rdx.toBitVec = 0#64
        | some c => CRecAt x.e c s'.regs.rax.toBitVec s'.regs.rdx.toBitVec) →
      s'.regs.rdi = s.regs.rdi → s'.regs.r9 = s.regs.r9 → s'.regs.r10 = s.regs.r10 → s'.regs.r11 = s.regs.r11 →
      wpS rest Q E (afterCall s s') (Satisfies (Body x R ra t f'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hr := t.regs.rsp.toBitVec.isLt
  have h8 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := sub_toNat (n := 8) (by lia)
  have h16 : (t.regs.rsp.toBitVec - 16#64).toNat = t.regs.rsp.toBitVec.toNat - 16 := sub_toNat (n := 16) (by lia)
  have hsp16 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp, sub8_8]
  have hsplit := area8 (lo := x.lo) (r := t.regs.rsp.toBitVec - 8#64) (by lia)
  rw [sub8_8] at hsplit
  have harea16 : StackArea x.lo (t.regs.rsp.toBitVec - 16#64) := harea.below (n := 16) (by lia)
  refine wpS_callHe (x := (⟨x.st, x.V, x.img, x.e, n, 0, f⟩ : ConLecheX86.F2.Prove.Env.FindArgs))
    (F := (LimitCell t.regs.r14.toBitVec x.lim ∗ HCells t.regs.r14.toBitVec x.hs ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat) ∗
        (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8) ∗ R)
    htgt hc (by lia) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine Entails.trans hmem ?_
    simp only [ConLecheX86.F2.Prove.Env.envFindC, MachineData.noMem, Reg64s.get64, BitVec.sub_zero, memRegion_zero, Body,
      ECells, emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl, hsp16, hsplit]
    simp only [callEntry, Reg64s.set64, h14, h15]
    exact Entails.of_eq (by ac_rfl)
  · rw [hsp, h8]; lia
  · exact ⟨⟨hrep.img, hrep.env, hn, hdi⟩, Nat.lt_of_le_of_lt hf hrep.fuel⟩
  ·
    intro s' hres mm hm
    simp only [ConLecheX86.F2.Prove.Env.envFindC, MachineData.noMem, Reg64s.get64, BitVec.sub_zero, memRegion_zero,
      emp_sepConj] at hm hres
    obtain ⟨f', hf', hm⟩ := sat_open hm
    obtain ⟨hfd, hrdi, h9, h10, h11⟩ := hres
    refine hk s' f' hf' hfd hrdi h9 h10 h11 mm (Satisfies.mono ?_ hm)
    simp only [Body, ECells]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl, hsp16, hsplit]
    simp only [callEntry, Reg64s.set64, h14, h15]
    exact Entails.of_eq (by ac_rfl)
  ·
    intro ra' a' s' hends hm'
    exact hE a' s' (hends.trans h14 h15 hkept) (any_absorb hm')
  ·
    show StoreAcc2 (callEntry s 0).regs.r15.toBitVec (callEntry s 0).regs.r14.toBitVec x.img ∧ EnvAcc x.e
    have e14 : (callEntry s 0).regs.r14 = s.regs.r14 := rfl
    have e15 : (callEntry s 0).regs.r15 = s.regs.r15 := rfl
    rw [e14, e15, h14, h15]; exact ⟨hacc.1, hacc.2.1⟩
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    rw [hsp16]
    exact harea16.guard (slack := 0) (by rw [h16]; lia)

/-! ## A tail jump of a test to a test -/

/-- **A tail jump**: at the jump the stack is the entry's; the callee's answer is the caller's. -/
theorem tail_eC {α β : Type} {sig : ESig α} {m : EX → α → Bool} {sig' : ESig β} {m' : EX → β → Bool} {l : Kraken.Label}
    {T : MachineState → Prop} {t s : MachineData} {x : EX} {R P : SepProp} {ra : Int64} {f : Nat} (a : α) (b : β)
    (hc : (eC sig m).Meets 0 (Kraken.Labels.label! l)) (hmem : P ⊢ Body x R ra t f)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hdf : s.df = false) (hkept : Kept t s)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hrep : ERep x) (hf : f ≤ x.f)
    (hroom8 : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat)
    (hroom : x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat)
    (hacc : EAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x) (harea : StackArea x.lo t.regs.rsp.toBitVec)
    (hregs : sig.regs (x.fu f) a s.noMem) (hans : m (x.fu f) a = m' x b)
    (hE : ∀ st, (eC sig' m').Outcome 0 ⟨x, b⟩ R ra t st → T st) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! l) s (Satisfies P) := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  intro mm hmm
  have h1 : mm ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((eC sig m).pre (⟨x.fu f, a⟩ : EArgs α) s.noMem ∗ R) := by
    refine Satisfies.mono (Entails.trans hmem ?_) hmm
    simp only [eC, MachineData.noMem, BitVec.sub_zero, memRegion_zero, emp_sepConj, Body]
    rw [hsp, h14, h15, area8 hroom8]
    exact Entails.of_eq (by simp only [ECells]; ac_rfl)
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
  refine hc.use (x := (⟨x.fu f, a⟩ : EArgs α)) (R := R) (ra := ra) (t := { s with dmem := mm })
    ⟨hal', hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => X86WP.Heap.sat_split_region (by lia) h)
      (X86WP.Heap.sat_split_retCell h1)⟩
    ⟨hregs, hrep.fu hf, by show _ ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; exact hroom⟩ ?_ ?_ ?_
  · show EAcc s.regs.r15.toBitVec s.regs.r14.toBitVec x ∧ StackArea x.lo s.regs.rsp.toBitVec
    rw [h14, h15, hsp]; exact ⟨hacc, harea⟩
  · show StackAt 0 s.regs.rsp.toBitVec
    rw [hsp]; exact harea.guard (slack := 0) (by lia)
  · intro st ho
    refine Runs.done (hE st ?_)
    rcases ho with ⟨hpc, ⟨h1, h2, ⟨g1, g2, g3, g4, g5, g6⟩, h3⟩, hk, hr⟩ | ⟨hends, hany⟩
    · refine Or.inl ⟨hpc, ⟨?_, h2, ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩,
        ?_⟩, ⟨hk.1.trans hkept.1, hk.2.1.trans hkept.2.1, hk.2.2.1.trans hkept.2.2.1, hk.2.2.2.trans hkept.2.2.2⟩, ?_⟩
      · rw [h1]; show s.regs.rsp.toBitVec + 8 = _; rw [hsp]
      · have e : ({ s with dmem := mm } : MachineData).regs.rsp.toBitVec = t.regs.rsp.toBitVec := hsp
        rw [e] at h3
        refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ h => Satisfies.mono (sepConj_mono_left ?_) h) h) h3
        simp only [eC, MachineData.noMem]
        rw [hsp, h14, h15]
        refine sepExists_elim fun f' => pure_elim fun hf' => ?_
        exact entails_trans (pure_intro (Nat.le_trans hf' hf)) (sepExists_intro
          (P := fun f' : Nat => ⌜f' ≤ x.f⌝ ∗ (ECells t.regs.r15.toBitVec t.regs.r14.toBitVec x f' ∗
            memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) f')
      · show resB (m' x b) st.data.noMem
        rw [← hans]; exact hr
    · exact Or.inr ⟨GiveUpAt.trans (t := t.noMem) hends h14 h15 hkept, hany⟩

/-! ## Registers and slots -/

/-- The handle in the fixed slot at `S + 8192 + 4 i`. -/
abbrev sl (x : EX) (i : Nat) : Nat := (x.hs.getD i 0#32).toNat

omit [XHost] in
/-- A slot after `movl`: its handle. -/
theorem sw_slot (hs : List (BitVec 32)) (i : Nat) : (BitVec.setWidth 64 (hs.getD i 0#32)).toNat = (hs.getD i 0#32).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (hs.getD i 0#32).isLt; lia)]

omit [XHost] in
theorem sw_ofNat (v : BitVec 32) : BitVec.setWidth 64 v = BitVec.ofNat 64 v.toNat := (BitVec.ofNat_toNat _ _).symm

/-- A slot at a literal byte offset `c` from `S` may be read. -/
theorem slot_rd {S : BitVec 64} (hH : RdOK (S + 8192#64) 16384) (c : Nat) (h1 : 8192 ≤ c) (h2 : c + 4 ≤ 24576) :
    RdOK (S + BitVec.ofNat 64 c) 4 := by
  have := hH.sub (c - 8192) 4 (by lia)
  rwa [BitVec.add_assoc, show (8192#64 : BitVec 64) = BitVec.ofNat 64 8192 from rfl, BitVec.ofNat_add_ofNat,
    Nat.add_sub_cancel' h1] at this

omit [XHost] in
/-- `testl %eax, %eax` after a test. -/
theorem res_bool {b : Bool} {s s1 : MachineData} (h : resB b (afterCall s s1)) :
    (BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 → b = false) ∧
      ((BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false → b = true) := by
  simp only [resB, afterCall] at h
  rw [h]
  cases b <;> decide

omit [XHost] in
theorem node_of_decodeN {st : Store} {h : Handle} {N : ConLeche.Name} (hd : st.decodeN h = some N) :
    ∃ v, st.node? h = some (.n v) := by
  have := ConLecheX86.Link.decodeN_inv hd
  cases N with
  | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN this⟩
  | str p x =>
    obtain ⟨ph, xh, hv, -⟩ := this
    exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩
  | num p k =>
    obtain ⟨ph, hv, -⟩ := this
    exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩

end ConLecheX86.F2.Prove.Env.Tests
