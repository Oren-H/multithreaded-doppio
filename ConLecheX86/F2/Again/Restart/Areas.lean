import ConLecheX86.F2.Again.RestartC
import ConLecheX86.F2.Again.Restart.Code

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Cap16.ZeroSide (zwC ZwArgs)

namespace ConLecheX86.F2.Again.Restart

/-! ## Areas as words -/

/-- An area of `8 n` bytes is `n` words. -/
theorem region_words : ∀ (n : Nat) (a : BitVec 64), 8 * n ≤ 2 ^ 64 → memRegion a (8 * n) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws)
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    refine SepProp.entails_trans ?_ (sepExists_intro [])
    rw [pointsToWords64_nil, sepConj_emp]
    exact Entails.pure_right_only rfl (SepProp.entails_refl _)
  | n + 1, a, h => by
    rw [show 8 * (n + 1) = 8 + 8 * n by lia, memRegion_split a 8 (8 * n) (by lia), memRegion_eight]
    refine SepProp.entails_trans (sepConj_mono_right (region_words n (a + BitVec.ofNat 64 8) (by lia))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    refine SepProp.entails_trans ?_ (sepExists_intro (v :: ws))
    rw [pointsToWords64_cons, sepConj_pure_left_comm]
    refine Entails.pure_left fun hl => Entails.pure_right (by simp [hl]) ?_
    exact SepProp.entails_refl _

/-- The areas made zero, in another order. -/
theorem zeroWords_perm (S : BitVec 64) {l l' : List (Nat × Nat)} (h : l.Perm l') : zeroWords S l = zeroWords S l' := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp only [zeroWords, ih]
  | swap p q l => simp only [zeroWords]; rw [sepConj_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

/-- One area of the list, and the others. -/
theorem zeroWords_pick (S : BitVec 64) {l l' : List (Nat × Nat)} {o n : Nat} (h : l.Perm ((o, n) :: l')) :
    zeroWords S l = ((S + BitVec.ofNat 64 o) ↦₆₄* List.replicate (n / 8) 0#64) ∗ zeroWords S l' :=
  zeroWords_perm S h

/-! ## The registers and the memory during the calls -/

/-- From the entry's push to the return: the stack pointer, the saved registers and the direction flag. -/
structure Held (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64
  saved : Kraken.X64.SysV.SavedRegs t s
  df : s.df = false

theorem Held.r14 {t s : MachineData} (h : Held t s) : s.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg (·.toBitVec) h.saved.2.2.2.2.1

/-- A callee's return cell at `c`, what is done, what is left, and the rest. -/
def CallMem (c : BitVec 64) (Z A F : SepProp) : SepProp := memRegion c 8 ∗ (Z ∗ (A ∗ F))

variable [XHost]

/-- Ghost values under a pure fact in the memory, opened. -/
theorem wpS_openEx {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (C a))) : wpS p Q E s (Satisfies (∃∗ a, ⌜φ a⌝ ∗ C a)) := by
  rintro m ⟨g, ⟨a, hg⟩, hm⟩
  simp only [] at hg
  rw [pure_sepConj] at hg
  exact h a hg.1 m ⟨g, hg.2, hm⟩

/-- What a call of the leaf asks of the area at `a` of `n` bytes. -/
structure AreaOK (a : BitVec 64) (n : Nat) : Prop where
  al : a.toNat % 8 = 0
  mul : n % 64 = 0
  pos : 64 ≤ n
  lt : n < 2 ^ 64
  nowrap : a.toNat + n ≤ 2 ^ 64
  wr : WrOK a n

theorem zero_call_room (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {t s : MachineData}
    (hs : Held t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) {d : Nat} (hd : 16 ≤ d ∧ d < 2 ^ 64) (hstk : StackAt d t.regs.rsp.toBitVec) {a : BitVec 64} {n : Nat} (ha : AreaOK a n)
    (hdi : s.regs.rdi.toBitVec = a) (hsi : s.regs.rsi.toBitVec.toNat = n) {F : SepProp}
    (h : ∀ s', Held t s' → wpS rest Q E s' (Satisfies (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ ((a ↦₆₄* List.replicate (n / 8) 0#64) ∗ F)))) :
    wpS (⸨prog| callq cap_zero_seen⸩ ++ rest) Q E s (Satisfies (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ (memRegion a n ∗ F))) := by
  obtain ⟨hrsp, hsaved, hdf⟩ := hs
  obtain ⟨hal8, hmul, hpos, -, hnw, hwr⟩ := ha
  have hn8 : 8 * (n / 8) = n := by lia
  have hc : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hopen : memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ (memRegion a n ∗ F) ⊢
      ∃∗ ws : List (BitVec 64), ⌜ws.length = n / 8⌝ ∗ (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ ((a ↦₆₄* ws) ∗ F)) := by
    have hw := region_words (n / 8) a (by lia)
    rw [hn8] at hw
    refine entails_trans (sepConj_mono_right (sepConj_mono_left hw)) ?_
    rw [sepExists_sepConj, sepConj_sepExists]
    refine sepExists_elim fun ws => entails_trans ?_ (sepExists_intro ws)
    rw [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _
  refine wpS_conseq (M' := Satisfies _) (fun m hm => Satisfies.mono hopen hm) ?_
  refine wpS_openEx (fun ws hlen => ?_)
  show wpS (_ :: rest) Q E s _
  xcallHe hz with (⟨a, ws⟩ : ZwArgs) (frame := F0)
  case F0 => exact F
  case hd => exact Nat.zero_le _
  case hmem =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion _ 0 ∗ ((a ↦₆₄* ws) ∗ F))
    rw [hc, memRegion_zero, emp_sepConj]
    exact entails_refl _
  case hal => rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨hal8, ⟨n / 64, by lia, by show ws.length = _; lia⟩, by show a.toNat + 8 * ws.length ≤ _; lia, hdi, by show s.regs.rsi.toBitVec.toNat = 8 * ws.length; lia⟩
  case hacc => show WrOK a (8 * ws.length); rw [hlen, hn8]; exact hwr
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    rw [hc]
    exact ⟨hstk.1.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), hstk.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  case hend => intro _ _ _ hends _; exact hends.elim
  case hret =>
    intro s1 _
    refine wpS_conseq (M' := Satisfies _) (fun m hm => ?_) (h (afterCall s s1) ⟨hrsp, hsaved, rfl⟩)
    have hm' : m ⊨ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0) 0 ∗ ((a ↦₆₄* List.replicate ws.length 0#64) ∗ F)) := hm
    rw [hc, memRegion_zero, emp_sepConj, hlen] at hm'
    exact hm'

theorem zero_call (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {t s : MachineData}
    (hs : Held t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt 32 t.regs.rsp.toBitVec) {a : BitVec 64} {n : Nat} (ha : AreaOK a n)
    (hdi : s.regs.rdi.toBitVec = a) (hsi : s.regs.rsi.toBitVec.toNat = n) {F : SepProp}
    (h : ∀ s', Held t s' → wpS rest Q E s' (Satisfies (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ ((a ↦₆₄* List.replicate (n / 8) 0#64) ∗ F)))) :
    wpS (⸨prog| callq cap_zero_seen⸩ ++ rest) Q E s (Satisfies (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ (memRegion a n ∗ F))) :=
  zero_call_room hz hs hal ⟨by decide, by decide⟩ hstk ha hdi hsi h

/-- **A call of the zero leaf on the next area of the list.** -/
theorem area_call (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {t s : MachineData}
    (hs : Held t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt 32 t.regs.rsp.toBitVec) {S : BitVec 64} {o n : Nat} {l done : List (Nat × Nat)}
    (hok : ∀ p ∈ (o, n) :: l, AreaOK (S + BitVec.ofNat 64 p.1) p.2)
    (hdi : s.regs.rdi.toBitVec = S + BitVec.ofNat 64 o) (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 n) {F : SepProp}
    (h : ∀ s', Held t s' → (∀ p ∈ l, AreaOK (S + BitVec.ofNat 64 p.1) p.2) →
      wpS rest Q E s' (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S ((o, n) :: done)) (anyAreas S l) F))) :
    wpS (⸨prog| callq cap_zero_seen⸩ ++ rest) Q E s (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S done) (anyAreas S ((o, n) :: l)) F)) := by
  have e1 : CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S done) (anyAreas S ((o, n) :: l)) F =
      memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ (memRegion (S + BitVec.ofNat 64 o) n ∗ (zeroWords S done ∗ (anyAreas S l ∗ F))) := by
    simp only [CallMem, anyAreas]
    rw [sepConj_assoc, sepConj_left_comm (zeroWords S done)]
  rw [e1]
  have ha := hok _ (List.mem_cons_self ..)
  refine zero_call hz hs hal hstk ha hdi (by rw [hsi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha.lt) (fun s' hs' => ?_)
  have := h s' hs' (fun p hp => hok p (List.mem_cons_of_mem _ hp))
  simp only [CallMem, zeroWords, sepConj_assoc] at this
  exact this

end ConLecheX86.F2.Again.Restart
