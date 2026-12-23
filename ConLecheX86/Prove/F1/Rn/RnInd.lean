import ConLecheX86.Prove.F1.Rn.RnIndC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.PgView ConLecheX86.Prove.F1.PgLine ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.Rn.RnInd

/-! ## Which places are replaced -/

/-- The places replaced after `kt` types, `kc` constructors, the words of `kh` recursors, all rules of `kr` recursors and
`ku` rules of recursor `kr`. -/
def Dn (x : Cx) (kt kc kh kr ku : Nat) : Slot → Prop
  | .l (.tA i) | .l (.tC i) | .l (.tL i) | .ty i _ => i < kt
  | .l (.cL c) | .ct c _ => c < kc
  | .ci c => c < kc ∧ (wn x.W.I (x.oc + 10 * c)).testBit 1 = true
  | .l (.rA r) | .l (.rL r) | .rc r _ => r < kh
  | .ru r u _ => u < indRulesCnt x.W.I x.or r ∧ (r < kr ∨ (r = kr ∧ u < ku))

theorem Dn_ok {x : Cx} {kt kc kh kr ku : Nat} (h1 : kt ≤ x.nt) (h2 : kc ≤ x.nc) (h3 : kh ≤ x.nr)
    (h4 : kr < x.nr ∨ (kr = x.nr ∧ ku = 0)) : ∀ s, Dn x kt kc kh kr ku s → s.ok x := by
  intro s hs
  cases s with
  | l f => cases f <;> exact Nat.lt_of_lt_of_le hs (by assumption)
  | ty i e => exact Nat.lt_of_lt_of_le hs h1
  | ci c => exact ⟨Nat.lt_of_lt_of_le hs.1 h2, hs.2⟩
  | ct c e => exact Nat.lt_of_lt_of_le hs h2
  | rc r e => exact Nat.lt_of_lt_of_le hs h3
  | ru r u e => exact ⟨by have := hs.2; omega, hs.1⟩

theorem Dn_zero (x : Cx) : ∀ s, False ↔ Dn x 0 0 0 0 0 s := by
  intro s
  refine ⟨False.elim, fun hs => ?_⟩
  cases s with
  | l f => cases f <;> exact Nat.not_lt_zero _ hs
  | ty i e => exact Nat.not_lt_zero _ hs
  | ci c => exact Nat.not_lt_zero _ hs.1
  | ct c e => exact Nat.not_lt_zero _ hs
  | rc r e => exact Nat.not_lt_zero _ hs
  | ru r u e => have := hs.2; omega

/-- One more type. -/
theorem Dn_ty (x : Cx) (k : Nat) : ∀ s, (((((Dn x k 0 0 0 0 s ∨ s = .l (.tA k)) ∨ s = .l (.tC k)) ∨ s = .l (.tL k)) ∨
    s = .ty k false) ∨ s = .ty k true) ↔ Dn x (k + 1) 0 0 0 0 s := by
  intro s
  cases s with
  | l f => cases f <;> simp [Dn] <;> omega
  | ty i e => cases e <;> simp [Dn] <;> omega
  | ru r u e => simp [Dn]
  | _ => simp [Dn]

/-- The `induct` word of constructor `k` when its seen bit is set, then the constructor's other places. -/
theorem Dn_ct (x : Cx) (k : Nat) : ∀ s, (((((Dn x x.nt k 0 0 0 s ∨
    (s = .ci k ∧ (wn x.W.I (x.oc + 10 * k)).testBit 1 = true)) ∨ s = .l (.cL k)) ∨
    s = .ct k false) ∨ s = .ct k true)) ↔ Dn x x.nt (k + 1) 0 0 0 s := by
  intro s
  cases s with
  | l f => cases f <;> simp [Dn] <;> omega
  | ct c e => cases e <;> simp [Dn] <;> omega
  | ci c =>
    simp only [Dn, reduceCtorEq, or_false, Slot.ci.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h : c = k
      · exact Or.inr ⟨h, h ▸ h2⟩
      · exact Or.inl ⟨by omega, h2⟩
  | ru r u e => simp [Dn]
  | _ => simp [Dn]

/-- The words of one more recursor. -/
theorem Dn_rc (x : Cx) (k : Nat) : ∀ s, ((((Dn x x.nt x.nc k k 0 s ∨ s = .l (.rA k)) ∨ s = .l (.rL k)) ∨
    s = .rc k false) ∨ s = .rc k true) ↔ Dn x x.nt x.nc (k + 1) k 0 s := by
  intro s
  cases s with
  | l f => cases f <;> simp [Dn] <;> omega
  | rc r e => cases e <;> simp [Dn] <;> omega
  | ru r u e => simp [Dn]
  | _ => simp [Dn]

/-- One more rule of recursor `k`. -/
theorem Dn_ru (x : Cx) {k u : Nat} (hu : u < indRulesCnt x.W.I x.or k) :
    ∀ s, ((Dn x x.nt x.nc (k + 1) k u s ∨ s = .ru k u false) ∨ s = .ru k u true) ↔
      Dn x x.nt x.nc (k + 1) k (u + 1) s := by
  intro s
  cases s with
  | ru r v e =>
    have e1 : (Slot.ru r v e = .ru k u false ∨ Slot.ru r v e = .ru k u true) ↔ (r = k ∧ v = u) := by
      cases e <;> simp
    rw [or_assoc, e1]
    simp only [Dn]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨hu, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases h : r = k ∧ v = u
      · exact Or.inr h
      · exact Or.inl ⟨h1, by omega⟩
  | l f => cases f <;> simp [Dn]
  | _ => simp [Dn]

/-- All rules of recursor `k`: the next recursor. -/
theorem Dn_next (x : Cx) (k : Nat) : ∀ s, Dn x x.nt x.nc (k + 1) k (indRulesCnt x.W.I x.or k) s ↔
    Dn x x.nt x.nc (k + 1) (k + 1) 0 s := by
  intro s
  cases s with
  | ru r v e =>
    simp only [Dn]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_cases h : r = k
      · subst h; exact Or.inr ⟨rfl, h1⟩
      · exact Or.inl (by omega)
  | l f => cases f <;> exact Iff.rfl
  | _ => exact Iff.rfl

theorem Dn_all (x : Cx) : ∀ s, Dn x x.nt x.nc x.nr x.nr 0 s ↔ s.ok x := by
  intro s
  cases s with
  | l f => cases f <;> exact Iff.rfl
  | ru r v e =>
    simp only [Dn, Slot.ok]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, Or.inl h1⟩
  | _ => exact Iff.rfl

/-! ## The cuts -/

variable [XHost]

inductive Cut where
  | entry
  | ty (k : Nat) (V : Arr)
  | ct (k : Nat) (V : Arr)
  | ctl (k : Nat) (V : Arr)
  | rc (k : Nat) (V : Arr)
  | ru (k u : Nat) (V : Arr)

/-- The memory at a loop cut whose `rsp` is `r` (the entry's `rsp` is `r + 40`): the return cell, the four saved words,
the pad and the callee's return slot, LREC, the buffers, the tables, the caller's frame. -/
def LoopMem (x : Cx) (lr : List (BitVec 64)) (T : TabImg) (V : Arr) (R : SepProp) (ra : Int64) (t : MachineData)
    (r : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗
    memRegion (r - 8#64) 8 ∗ BufC x V ∗ TabCells t.regs.r14.toBitVec T ∗
    ((t.regs.r14.toBitVec + 1280#64) ↦₆₄* lr) ∗ R

/-- The registers at every loop cut. -/
def Common (x : Cx) (lr : List (BitVec 64)) (T : TabImg) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ Fx x t.regs.r14.toBitVec T ∧ LrAt lr x.ib x.o x.oc x.or x.nt x.nc x.nr ∧
    WrOK t.regs.r14.toBitVec 4096 ∧ StackAt 48 t.regs.rsp.toBitVec ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

/-- Block `k` of `n` blocks of `w` words from word `o` of INDBUF: the cursor in `rbx`, the blocks left in `rbp`. -/
def Cur (x : Cx) (s : MachineData) (o w n k : Nat) : Prop :=
  k ≤ n ∧ s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (o + w * k)) ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 (n - k)

/-- The rule cursor of recursor `k`: `r12` at rule `u`, `r13` the rules left. -/
def CurR (x : Cx) (s : MachineData) (k u : Nat) : Prop :=
  u ≤ indRulesCnt x.W.I x.or k ∧
    s.regs.r12.toBitVec = x.rb + BitVec.ofNat 64 (8 * (indRulesOff x.W.I x.rb x.or k + 4 * u)) ∧
    s.regs.r13.toBitVec = BitVec.ofNat 64 (indRulesCnt x.W.I x.or k - u)

def cuts (x : Cx) (lr : List (BitVec 64)) (T : TabImg) (P0 R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "rn_ind"
    | .ty .. => "rn_ind__ty"
    | .ct .. => "rn_ind__ct"
    | .ctl .. => "rn_ind__ctl"
    | .rc .. => "rn_ind__rc"
    | .ru .. => "rn_ind__ru"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi.toBitVec = t.regs.r14.toBitVec + 1280#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        Fx x t.regs.r14.toBitVec T ∧ LrAt lr x.ib x.o x.oc x.or x.nt x.nc x.nr ∧ WrOK t.regs.r14.toBitVec 4096 ∧
        StackAt 48 s.regs.rsp.toBitVec
    | .ty k V => fun s => Common x lr T t s ∧ s.regs.r12.toBitVec = t.regs.r14.toBitVec + 1280#64 ∧
        Cur x s x.o 20 x.nt k ∧ St x (Dn x k 0 0 0 0) V
    | .ct k V => fun s => Common x lr T t s ∧ s.regs.r12.toBitVec = t.regs.r14.toBitVec + 1280#64 ∧
        Cur x s x.oc 10 x.nc k ∧ St x (Dn x x.nt k 0 0 0) V
    | .ctl k V => fun s => Common x lr T t s ∧ s.regs.r12.toBitVec = t.regs.r14.toBitVec + 1280#64 ∧
        Cur x s x.oc 10 x.nc k ∧ k < x.nc ∧ St x (fun s => Dn x x.nt k 0 0 0 s ∨
          (s = .ci k ∧ (wn x.W.I (x.oc + 10 * k)).testBit 1 = true)) V
    | .rc k V => fun s => Common x lr T t s ∧ Cur x s x.or 15 x.nr k ∧ St x (Dn x x.nt x.nc k k 0) V
    | .ru k u V => fun s => Common x lr T t s ∧ Cur x s x.or 15 x.nr k ∧ k < x.nr ∧ CurR x s k u ∧
        St x (Dn x x.nt x.nc (k + 1) k u) V
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ (P0 ∗ R))
    | .ty _ V | .ct _ V | .ctl _ V | .rc _ V | .ru _ _ V => fun s =>
        SepProp.Satisfies (LoopMem x lr T V R ra t s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 * 2 ^ 64 * x.nr + 2 * x.nc + x.nt + 10
    | .ty k _ => fun _ => 2 * 2 ^ 64 * x.nr + 2 * x.nc + (x.nt - k) + 9
    | .ct k _ => fun _ => 2 * 2 ^ 64 * x.nr + 2 * (x.nc - k) + 8
    | .ctl k _ => fun _ => 2 * 2 ^ 64 * x.nr + 2 * (x.nc - k) + 7
    | .rc k _ => fun _ => 2 * 2 ^ 64 * (x.nr - k) + 1
    | .ru k u _ => fun _ => 2 * 2 ^ 64 * (x.nr - k) - u

/-! ## Small facts -/

omit [XHost] in
theorem al40 {a b : BitVec 64} (h : a = b - 40#64) (hb : b.toNat % 16 = 8) : a.toNat % 16 = 0 := by
  subst h; bv_omega

omit [XHost] in
theorem sub_40_8 {a b : BitVec 64} (h : a = b - 40#64) : a - 8#64 = b - 48#64 := by subst h; bv_omega

theorem stk48 {a r : BitVec 64} (ha : a = r - 40#64) (h : StackAt 48 r) : StackAt 0 (a - 8#64) := by
  rw [sub_40_8 ha]
  have e : r - 48#64 - BitVec.ofNat 64 0 = r - BitVec.ofNat 64 48 := by bv_omega
  refine ⟨?_, ?_⟩ <;> rw [e]
  · exact h.1.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  · exact h.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)

omit [XHost] in
theorem dec_ofNat {n : Nat} (h : 0 < n) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem ofNat_ne {n : Nat} (h : 0 < n) (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  exact absurd this (by simp; omega)

omit [XHost] in
theorem add8 (b : BitVec 64) (a c e : Nat) (he : e = 8 * a + c) :
    b + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 c = b + BitVec.ofNat 64 e := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem bit1 (w : BitVec 64) : (BitVec.setWidth 8 w &&& 2#8 = 0#8) ↔ w.toNat.testBit 1 = false := by
  have h : ∀ b : BitVec 8, (b &&& 2#8 = 0#8) ↔ b.getLsbD 1 = false := by decide
  rw [h, BitVec.getLsbD_setWidth, BitVec.testBit_toNat]; simp

omit [XHost] in
theorem or_ok {x : Cx} {D : Slot → Prop} (h : ∀ s, D s → s.ok x) {sl : Slot} (h2 : sl.ok x) :
    ∀ s, (D s ∨ s = sl) → s.ok x := fun s hs => hs.elim (h s) (fun e => e ▸ h2)

/-! ## The entry -/

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Cx) (lr : List (BitVec 64)) (T : TabImg) (P0 R : SepProp)
    (ra : Int64) (t : MachineData) {O : MachineState → Prop}
    (hP0 : P0 ⊢ BufC x x.W ∗ TabCells t.regs.r14.toBitVec T ∗ ((t.regs.r14.toBitVec + 1280#64) ↦₆₄* lr)) :
    (cuts x lr T P0 R ra t).Region O .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hal, hF, hL, hS, hstk⟩ := hpre
  refine wpS_conseq (fun m hm => SepProp.Satisfies.mono
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hP0))) hm) ?_
  have hsw : WrOK (s.regs.rsp.toBitVec - 48#64) 56 := hstk.2
  have hLR : RdOK s.regs.rdi.toBitVec 96 := by
    rw [hdi]; exact (RdOK.of_wr hS).sub 1280 96 (by omega)
  have hLRl : lr.length = 12 := hL.len
  rw [← hdi]
  xrun hk
  xcut (.ty 0 x.W)
  · refine ⟨⟨?_, h14, h15, hdf, hkept, hF, hL, hS, ?_, ?_⟩, hdi, ⟨Nat.zero_le _, ?_, ?_⟩, (St.start x).congr (Dn_zero x)⟩
    · show s.regs.rsp.toBitVec - 40#64 = t.regs.rsp.toBitVec - 40#64
      rw [hsp]
    · rw [← hsp]; exact hstk
    · rw [← hsp]; exact hal
    · show lr.getD 2 0#64 = _
      rw [hL.w2, Nat.mul_zero, Nat.add_zero]
    · show lr.getD 3 0#64 = _
      apply BitVec.eq_of_toNat_eq
      have := hL.w3
      have := (lr.getD 3 0#64).isLt
      rw [BitVec.toNat_ofNat]; omega
  · simp only [LoopMem]
    have e0 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by bv_omega
    have e1 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
    have e2 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have e3 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by bv_omega
    have e4 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
    have e5 : s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 := by bv_omega
    have e6 : memRegion (s.regs.rsp.toBitVec - 48#64) 16 =
        memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 := by
      have h := memRegion_split (s.regs.rsp.toBitVec - 48#64) 8 8 (by omega)
      rw [show s.regs.rsp.toBitVec - 48#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 40#64 by bv_omega] at h
      exact h
    rw [e6] at hm
    rw [e0, e1, e2, e3, e4, e5, ← hbx, ← hbp, ← h12, ← h13, ← hdi]
    xsep hm
  · omega

/-! ## The TYPE blocks -/

set_option maxHeartbeats 4000000 in
theorem r_ty {k0 : Nat} (hk : XInfixAt code k0) (hseg : segC.Meets 0 (Kraken.Labels.label! "rn_ids")) (x : Cx)
    (lr : List (BitVec 64)) (T : TabImg) (P0 R : SepProp) (ra : Int64) (t : MachineData) {O : MachineState → Prop}
    (k : Nat) (V0 : Arr) : (cuts x lr T P0 R ra t).Region O (.ty k V0) := by
  xenter hk
  obtain ⟨hC, hr12, ⟨hkn, hbx, hbp⟩, hSt0⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, h14, h15, hdf, hkept, hF, hL, hS, hstk, hal⟩ := hC
  have hal' := al40 hsp hal
  have hstk' := stk48 hsp hstk
  have hF' : Fx x s.regs.r14.toBitVec T := by rw [h14]; exact hF
  have G := hF.good
  have hlI : x.W.I.length < 2 ^ 61 := G.len .I
  have hlR : x.W.R.length < 2 ^ 61 := G.len .R
  have hb1 := G.bty
  have hb2 := G.bct
  have hb3 := G.brc
  have hwI : WrOK x.ib (8 * x.W.I.length) := hF.acc.buf .I
  simp only [LoopMem]
  rw [← h14]
  by_cases hkk : k = x.nt
  · subst hkk
    have hbp0 : s.regs.rbp.toBitVec = 0#64 := by rw [hbp, Nat.sub_self]
    have hr12' : s.regs.r12.toBitVec = s.regs.r14.toBitVec + 1280#64 := by rw [h14]; exact hr12
    have hLR : RdOK s.regs.r12.toBitVec 96 := by rw [hr12]; exact (RdOK.of_wr hS).sub 1280 96 (by omega)
    have hLRl : lr.length = 12 := hL.len
    rw [← hr12']
    xrun hk
    xcut (.ct 0 V0)
    · refine ⟨hC0, hr12, ⟨Nat.zero_le _, ?_, ?_⟩, hSt0⟩
      · show lr.getD 4 0#64 = _
        rw [hL.w4, Nat.mul_zero, Nat.add_zero]
      · show lr.getD 5 0#64 = _
        apply BitVec.eq_of_toNat_eq
        have := hL.w5
        have := (lr.getD 5 0#64).isLt
        rw [BitVec.toNat_ofNat]; omega
    · simp only [LoopMem]
      rw [← h14, ← hr12']
      xsep hm
    · omega
  · have hkl : k < x.nt := by omega
    have hbp0 : (s.regs.rbp.toBitVec == 0#64) = false := by rw [hbp]; exact ofNat_ne (by omega) (by omega)
    have hD0 : ∀ s, Dn x k 0 0 0 0 s → s.ok x := Dn_ok hkn (Nat.zero_le _) (Nat.zero_le _) (by omega)
    have hq : x.o + 20 * k + 20 ≤ x.W.I.length := by omega
    have hbR : RdOK s.regs.rbx.toBitVec 160 := by rw [hbx]; exact (RdOK.of_wr hwI).sub _ _ (by omega)
    rw [bufO_eq x V0 (p := x.o + 20 * k) (n := 20) (by rw [show V0.I.length = x.W.I.length from hSt0.len .I]; exact hq)]
    simp only [BufO, sepConj_assoc]
    rw [← hbx]
    obtain ⟨blk0, hblk0⟩ : ∃ b, b = (V0.I.drop (x.o + 20 * k)).take 20 := ⟨_, rfl⟩
    rw [← hblk0]
    have hbl0 : blk0.length = 20 := by
      rw [hblk0, List.length_take, List.length_drop, show V0.I.length = x.W.I.length from hSt0.len .I]; omega
    have hb0 : ∀ f, f < 20 → f ≠ 10 → f ≠ 14 → blk0.getD f 0#64 = x.W.I.getD (x.o + 20 * k + f) 0#64 :=
      fun f h1 h2 h3 => by rw [hblk0, blk_getD h1]; exact hSt0.keep_ty G hD0 hkl h1 h2 h3
    xrun hk
    refine wpS_callV (F := ?F1) X86WP.tgt_label hseg hF' hSt0 hD0 (.l (.tA k)) hkl ?hn (x.o + 20 * k) 20 hq
      ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
    case hn => simp [Dn]
    case hmem => rw [BufO, ← hbx, ← hblk0]; xent
    case hdi => show blk0.getD 1 0#64 = _; rw [hb0 1 (by omega) (by omega) (by omega)]; exact G.ptr (.tA k) hkl
    case hsi => show (blk0.getD 2 0#64).toNat = _; rw [hb0 2 (by omega) (by omega) (by omega)]; rfl
    case hret =>
    intro s1 V1 hSt1
    have hD1 := or_ok hD0 (show Slot.ok x (.l (.tA k)) from hkl)
    simp only [BufO, sepConj_assoc]
    rw [← hbx]
    obtain ⟨blk1, hblk1⟩ : ∃ b, b = (V1.I.drop (x.o + 20 * k)).take 20 := ⟨_, rfl⟩
    rw [← hblk1]
    have hbl1 : blk1.length = 20 := by
      rw [hblk1, List.length_take, List.length_drop, show V1.I.length = x.W.I.length from hSt1.len .I]; omega
    have hb1 : ∀ f, f < 20 → f ≠ 10 → f ≠ 14 → blk1.getD f 0#64 = x.W.I.getD (x.o + 20 * k + f) 0#64 :=
      fun f h1 h2 h3 => by rw [hblk1, blk_getD h1]; exact hSt1.keep_ty G hD1 hkl h1 h2 h3
    xrun hk
    refine wpS_callV (F := ?F2) X86WP.tgt_label hseg hF' hSt1 hD1 (.l (.tC k)) hkl ?hn (x.o + 20 * k) 20 hq
      ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
    case hn => simp [Dn]
    case hmem => rw [BufO, ← hbx, ← hblk1]; xent
    case hdi => show blk1.getD 3 0#64 = _; rw [hb1 3 (by omega) (by omega) (by omega)]; exact G.ptr (.tC k) hkl
    case hsi => show (blk1.getD 4 0#64).toNat = _; rw [hb1 4 (by omega) (by omega) (by omega)]; rfl
    case hret =>
    intro s2 V2 hSt2
    have hD2 := or_ok hD1 (show Slot.ok x (.l (.tC k)) from hkl)
    simp only [BufO, sepConj_assoc]
    rw [← hbx]
    obtain ⟨blk2, hblk2⟩ : ∃ b, b = (V2.I.drop (x.o + 20 * k)).take 20 := ⟨_, rfl⟩
    rw [← hblk2]
    have hbl2 : blk2.length = 20 := by
      rw [hblk2, List.length_take, List.length_drop, show V2.I.length = x.W.I.length from hSt2.len .I]; omega
    have hb2 : ∀ f, f < 20 → f ≠ 10 → f ≠ 14 → blk2.getD f 0#64 = x.W.I.getD (x.o + 20 * k + f) 0#64 :=
      fun f h1 h2 h3 => by rw [hblk2, blk_getD h1]; exact hSt2.keep_ty G hD2 hkl h1 h2 h3
    xrun hk
    refine wpS_callV (F := ?F3) X86WP.tgt_label hseg hF' hSt2 hD2 (.l (.tL k)) hkl ?hn (x.o + 20 * k) 20 hq
      ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
    case hn => simp [Dn]
    case hmem => rw [BufO, ← hbx, ← hblk2]; xent
    case hdi => show blk2.getD 8 0#64 = _; rw [hb2 8 (by omega) (by omega) (by omega)]; exact G.ptr (.tL k) hkl
    case hsi => show (blk2.getD 9 0#64).toNat = _; rw [hb2 9 (by omega) (by omega) (by omega)]; rfl
    case hret =>
    intro s3 V3 hSt3
    have hD3 := or_ok hD2 (show Slot.ok x (.l (.tL k)) from hkl)
    simp only [BufO, sepConj_assoc]
    rw [← hbx]
    obtain ⟨blk3, hblk3⟩ : ∃ b, b = (V3.I.drop (x.o + 20 * k)).take 20 := ⟨_, rfl⟩
    rw [← hblk3]
    have hbl3 : blk3.length = 20 := by
      rw [hblk3, List.length_take, List.length_drop, show V3.I.length = x.W.I.length from hSt3.len .I]; omega
    have hb3 : ∀ f, f < 20 → f ≠ 10 → f ≠ 14 → blk3.getD f 0#64 = x.W.I.getD (x.o + 20 * k + f) 0#64 :=
      fun f h1 h2 h3 => by rw [hblk3, blk_getD h1]; exact hSt3.keep_ty G hD3 hkl h1 h2 h3
    xrun hk
    refine wpS_callV (F := ?F4) X86WP.tgt_label hseg hF' hSt3 hD3 (.ty k false) hkl ?hn (x.o + 20 * k) 20 hq
      ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
    case hn => simp [Dn]
    case hmem => rw [BufO, ← hbx, ← hblk3]; xent
    case hdi => show s.regs.rbx.toBitVec + 80#64 = _; rw [hbx]; exact add8 _ _ _ _ (by show 8 * (x.o + 20 * k + 10) = _; omega)
    case hsi => rfl
    case hret =>
    intro s4 V4 hSt4
    have hD4 := or_ok hD3 (show Slot.ok x (.ty k false) from hkl)
    simp only [BufO, sepConj_assoc]
    rw [← hbx]
    obtain ⟨blk4, hblk4⟩ : ∃ b, b = (V4.I.drop (x.o + 20 * k)).take 20 := ⟨_, rfl⟩
    rw [← hblk4]
    have hbl4 : blk4.length = 20 := by
      rw [hblk4, List.length_take, List.length_drop, show V4.I.length = x.W.I.length from hSt4.len .I]; omega
    have hb4 : ∀ f, f < 20 → f ≠ 10 → f ≠ 14 → blk4.getD f 0#64 = x.W.I.getD (x.o + 20 * k + f) 0#64 :=
      fun f h1 h2 h3 => by rw [hblk4, blk_getD h1]; exact hSt4.keep_ty G hD4 hkl h1 h2 h3
    xrun hk
    refine wpS_callV (F := ?F5) X86WP.tgt_label hseg hF' hSt4 hD4 (.ty k true) hkl ?hn (x.o + 20 * k) 20 hq
      ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
    case hn => simp [Dn]
    case hmem => rw [BufO, ← hbx, ← hblk4]; xent
    case hdi => show s.regs.rbx.toBitVec + 112#64 = _; rw [hbx]; exact add8 _ _ _ _ (by show 8 * (x.o + 20 * k + 14) = _; omega)
    case hsi => rfl
    case hret =>
    intro s5 V5 hSt5
    have hD5 := or_ok hD4 (show Slot.ok x (.ty k true) from hkl)
    simp only [BufO, sepConj_assoc]
    rw [← hbx]
    obtain ⟨blk5, hblk5⟩ : ∃ b, b = (V5.I.drop (x.o + 20 * k)).take 20 := ⟨_, rfl⟩
    rw [← hblk5]
    have hbl5 : blk5.length = 20 := by
      rw [hblk5, List.length_take, List.length_drop, show V5.I.length = x.W.I.length from hSt5.len .I]; omega
    have hb5 : ∀ f, f < 20 → f ≠ 10 → f ≠ 14 → blk5.getD f 0#64 = x.W.I.getD (x.o + 20 * k + f) 0#64 :=
      fun f h1 h2 h3 => by rw [hblk5, blk_getD h1]; exact hSt5.keep_ty G hD5 hkl h1 h2 h3
    xrun hk
    xcut (.ty (k + 1) V5)
    · refine ⟨⟨hsp, h14, h15, by first | exact hdf | rfl, hkept, hF, hL, hS, hstk, hal⟩, hr12, ⟨hkl, ?_, ?_⟩, hSt5.congr (Dn_ty x k)⟩
      · show s.regs.rbx.toBitVec + 160#64 = _
        rw [hbx]; exact add8 _ _ _ _ (by omega)
      · show s.regs.rbp.toBitVec - 1#64 = _
        rw [hbp, dec_ofNat (by omega) (by omega)]; congr 1
    · simp only [LoopMem]
      rw [← h14, bufO_eq x V5 (p := x.o + 20 * k) (n := 20)
        (by rw [show V5.I.length = x.W.I.length from hSt5.len .I]; exact hq), BufO, ← hbx, ← hblk5]
      xsep hm
    · omega

/-! ## The CTOR blocks -/

set_option maxHeartbeats 4000000 in
theorem r_ct {k0 : Nat} (hk : XInfixAt code k0) (hseg : segC.Meets 0 (Kraken.Labels.label! "rn_ids")) (x : Cx)
    (lr : List (BitVec 64)) (T : TabImg) (P0 R : SepProp) (ra : Int64) (t : MachineData) {O : MachineState → Prop}
    (k : Nat) (V0 : Arr) : (cuts x lr T P0 R ra t).Region O (.ct k V0) := by
  xenter hk
  obtain ⟨hC, hr12, ⟨hkn, hbx, hbp⟩, hSt0⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, h14, h15, hdf, hkept, hF, hL, hS, hstk, hal⟩ := hC
  have hal' := al40 hsp hal
  have hstk' := stk48 hsp hstk
  have hF' : Fx x s.regs.r14.toBitVec T := by rw [h14]; exact hF
  have G := hF.good
  have hlI : x.W.I.length < 2 ^ 61 := G.len .I
  have hlR : x.W.R.length < 2 ^ 61 := G.len .R
  have hb1 := G.bty
  have hb2 := G.bct
  have hb3 := G.brc
  have hwI : WrOK x.ib (8 * x.W.I.length) := hF.acc.buf .I
  simp only [LoopMem]
  rw [← h14]
  by_cases hkk : k = x.nc
  · subst hkk
    have hbp0 : s.regs.rbp.toBitVec = 0#64 := by rw [hbp, Nat.sub_self]
    have hr12' : s.regs.r12.toBitVec = s.regs.r14.toBitVec + 1280#64 := by rw [h14]; exact hr12
    have hLR : RdOK s.regs.r12.toBitVec 96 := by rw [hr12]; exact (RdOK.of_wr hS).sub 1280 96 (by omega)
    have hLRl : lr.length = 12 := hL.len
    rw [← hr12']
    xrun hk
    xcut (.rc 0 V0)
    · refine ⟨hC0, ⟨Nat.zero_le _, ?_, ?_⟩, hSt0⟩
      · show lr.getD 6 0#64 = _
        rw [hL.w6, Nat.mul_zero, Nat.add_zero]
      · show lr.getD 7 0#64 = _
        apply BitVec.eq_of_toNat_eq
        have := hL.w7
        have := (lr.getD 7 0#64).isLt
        rw [BitVec.toNat_ofNat]; omega
    · simp only [LoopMem]
      rw [← h14, ← hr12']
      xsep hm
    · omega
  · have hkl : k < x.nc := by omega
    have hbp0 : (s.regs.rbp.toBitVec == 0#64) = false := by rw [hbp]; exact ofNat_ne (by omega) (by omega)
    have hD0 : ∀ s, Dn x x.nt k 0 0 0 s → s.ok x := Dn_ok (Nat.le_refl _) hkn (Nat.zero_le _) (by omega)
    have hq : x.oc + 10 * k + 10 ≤ x.W.I.length := by omega
    have hbR : RdOK s.regs.rbx.toBitVec 80 := by rw [hbx]; exact (RdOK.of_wr hwI).sub _ _ (by omega)
    rw [bufO_eq x V0 (p := x.oc + 10 * k) (n := 10) (by rw [show V0.I.length = x.W.I.length from hSt0.len .I]; exact hq)]
    simp only [BufO, sepConj_assoc]
    rw [← hbx]
    obtain ⟨blk0, hblk0⟩ : ∃ b, b = (V0.I.drop (x.oc + 10 * k)).take 10 := ⟨_, rfl⟩
    rw [← hblk0]
    have hbl0 : blk0.length = 10 := by
      rw [hblk0, List.length_take, List.length_drop, show V0.I.length = x.W.I.length from hSt0.len .I]; omega
    have hb0 : ∀ f, f < 10 → f ≠ 6 → f ≠ 9 → f ≠ 2 → blk0.getD f 0#64 = x.W.I.getD (x.oc + 10 * k + f) 0#64 :=
      fun f h1 h2 h3 h4 => by
        rw [hblk0, blk_getD h1]; exact hSt0.keep_ct G hD0 hkl h1 h2 h3 (fun e => absurd e h4)
    have hw0 : blk0.getD 0 0#64 = x.W.I.getD (x.oc + 10 * k) 0#64 := hb0 0 (by omega) (by omega) (by omega) (by omega)
    cases hbit : (wn x.W.I (x.oc + 10 * k)).testBit 1 with
    | false =>
      have hz : BitVec.setWidth 8 (blk0.getD 0 0#64) &&& 2#8 = 0#8 := (bit1 _).2 (by rw [hw0]; exact hbit)
      xrun hk
      xcut (.ctl k V0)
      · refine ⟨hC0, hr12, ⟨hkn, hbx, hbp⟩, hkl, hSt0.congr (fun s => ?_)⟩
        rw [hbit]; simp
      · simp only [LoopMem]
        rw [← h14, bufO_eq x V0 (p := x.oc + 10 * k) (n := 10)
        (by rw [show V0.I.length = x.W.I.length from hSt0.len .I]; exact hq), BufO, ← hbx, ← hblk0]
        xsep hm
      · omega
    | true =>
      have hz : (BitVec.setWidth 8 (blk0.getD 0 0#64) &&& 2#8 == 0#8) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        have := (bit1 _).1 h
        rw [hw0] at this
        rw [show (x.W.I.getD (x.oc + 10 * k) 0#64).toNat.testBit 1 = true from hbit] at this
        exact absurd this (by decide)
      xrun hk
      refine wpS_callV (F := ?F1) X86WP.tgt_label hseg hF' hSt0 hD0 (.ci k) ⟨hkl, hbit⟩ ?hn (x.oc + 10 * k) 10 hq
        ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
      case hn => simp [Dn]
      case hmem => rw [BufO, ← hbx, ← hblk0]; xent
      case hdi => show s.regs.rbx.toBitVec + 16#64 = _; rw [hbx]; exact add8 _ _ _ _ (by show 8 * (x.oc + 10 * k + 2) = _; omega)
      case hsi => rfl
      case hret =>
      intro s1 V1 hSt1
      have hD1 := or_ok hD0 (show Slot.ok x (.ci k) from ⟨hkl, hbit⟩)
      simp only [BufO, sepConj_assoc]
      rw [← hbx]
      obtain ⟨blk1, hblk1⟩ : ∃ b, b = (V1.I.drop (x.oc + 10 * k)).take 10 := ⟨_, rfl⟩
      rw [← hblk1]
      have hbl1 : blk1.length = 10 := by
        rw [hblk1, List.length_take, List.length_drop, show V1.I.length = x.W.I.length from hSt1.len .I]; omega
      xrun hk
      xcut (.ctl k V1)
      · refine ⟨⟨hsp, h14, h15, by first | exact hdf | rfl, hkept, hF, hL, hS, hstk, hal⟩, hr12, ⟨hkn, hbx, hbp⟩, hkl,
          hSt1.congr (fun s => ?_)⟩
        rw [hbit]; simp
      · simp only [LoopMem]
        rw [← h14, bufO_eq x V1 (p := x.oc + 10 * k) (n := 10)
        (by rw [show V1.I.length = x.W.I.length from hSt1.len .I]; exact hq), BufO, ← hbx, ← hblk1]
        xsep hm
      · omega

set_option maxHeartbeats 4000000 in
theorem r_ctl {k0 : Nat} (hk : XInfixAt code k0) (hseg : segC.Meets 0 (Kraken.Labels.label! "rn_ids")) (x : Cx)
    (lr : List (BitVec 64)) (T : TabImg) (P0 R : SepProp) (ra : Int64) (t : MachineData) {O : MachineState → Prop}
    (k : Nat) (V0 : Arr) : (cuts x lr T P0 R ra t).Region O (.ctl k V0) := by
  xenter hk
  obtain ⟨hC, hr12, ⟨hkn, hbx, hbp⟩, hkl, hSt0⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, h14, h15, hdf, hkept, hF, hL, hS, hstk, hal⟩ := hC
  have hal' := al40 hsp hal
  have hstk' := stk48 hsp hstk
  have hF' : Fx x s.regs.r14.toBitVec T := by rw [h14]; exact hF
  have G := hF.good
  have hlI : x.W.I.length < 2 ^ 61 := G.len .I
  have hlR : x.W.R.length < 2 ^ 61 := G.len .R
  have hb1 := G.bty
  have hb2 := G.bct
  have hb3 := G.brc
  have hwI : WrOK x.ib (8 * x.W.I.length) := hF.acc.buf .I
  simp only [LoopMem]
  rw [← h14]
  have hD0 : ∀ s, (Dn x x.nt k 0 0 0 s ∨ (s = .ci k ∧ (wn x.W.I (x.oc + 10 * k)).testBit 1 = true)) → s.ok x :=
    fun s hs => hs.elim (Dn_ok (Nat.le_refl _) hkn (Nat.zero_le _) (by omega) s) (fun h => by rw [h.1]; exact ⟨hkl, h.2⟩)
  have hq : x.oc + 10 * k + 10 ≤ x.W.I.length := by omega
  have hbR : RdOK s.regs.rbx.toBitVec 80 := by rw [hbx]; exact (RdOK.of_wr hwI).sub _ _ (by omega)
  rw [bufO_eq x V0 (p := x.oc + 10 * k) (n := 10) (by rw [show V0.I.length = x.W.I.length from hSt0.len .I]; exact hq)]
  simp only [BufO, sepConj_assoc]
  rw [← hbx]
  obtain ⟨blk0, hblk0⟩ : ∃ b, b = (V0.I.drop (x.oc + 10 * k)).take 10 := ⟨_, rfl⟩
  rw [← hblk0]
  have hbl0 : blk0.length = 10 := by
    rw [hblk0, List.length_take, List.length_drop, show V0.I.length = x.W.I.length from hSt0.len .I]; omega
  have hb0 : ∀ f, f < 10 → f ≠ 6 → f ≠ 9 → f ≠ 2 → blk0.getD f 0#64 = x.W.I.getD (x.oc + 10 * k + f) 0#64 :=
    fun f h1 h2 h3 h4 => by
      rw [hblk0, blk_getD h1]; exact hSt0.keep_ct G hD0 hkl h1 h2 h3 (fun e => absurd e h4)
  xrun hk
  refine wpS_callV (F := ?F1) X86WP.tgt_label hseg hF' hSt0 hD0 (.l (.cL k)) hkl ?hn (x.oc + 10 * k) 10 hq
    ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
  case hn => simp [Dn]
  case hmem => rw [BufO, ← hbx, ← hblk0]; xent
  case hdi => show blk0.getD 4 0#64 = _; rw [hb0 4 (by omega) (by omega) (by omega) (by omega)]; exact G.ptr (.cL k) hkl
  case hsi => show (blk0.getD 5 0#64).toNat = _; rw [hb0 5 (by omega) (by omega) (by omega) (by omega)]; rfl
  case hret =>
  intro s1 V1 hSt1
  have hD1 := or_ok hD0 (show Slot.ok x (.l (.cL k)) from hkl)
  simp only [BufO, sepConj_assoc]
  rw [← hbx]
  obtain ⟨blk1, hblk1⟩ : ∃ b, b = (V1.I.drop (x.oc + 10 * k)).take 10 := ⟨_, rfl⟩
  rw [← hblk1]
  have hbl1 : blk1.length = 10 := by
    rw [hblk1, List.length_take, List.length_drop, show V1.I.length = x.W.I.length from hSt1.len .I]; omega
  have hb1 : ∀ f, f < 10 → f ≠ 6 → f ≠ 9 → f ≠ 2 → blk1.getD f 0#64 = x.W.I.getD (x.oc + 10 * k + f) 0#64 :=
    fun f h1 h2 h3 h4 => by
      rw [hblk1, blk_getD h1]; exact hSt1.keep_ct G hD1 hkl h1 h2 h3 (fun e => absurd e h4)
  xrun hk
  refine wpS_callV (F := ?F2) X86WP.tgt_label hseg hF' hSt1 hD1 (.ct k false) hkl ?hn (x.oc + 10 * k) 10 hq
    ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
  case hn => simp [Dn]
  case hmem => rw [BufO, ← hbx, ← hblk1]; xent
  case hdi => show s.regs.rbx.toBitVec + 48#64 = _; rw [hbx]; exact add8 _ _ _ _ (by show 8 * (x.oc + 10 * k + 6) = _; omega)
  case hsi => rfl
  case hret =>
  intro s2 V2 hSt2
  have hD2 := or_ok hD1 (show Slot.ok x (.ct k false) from hkl)
  simp only [BufO, sepConj_assoc]
  rw [← hbx]
  obtain ⟨blk2, hblk2⟩ : ∃ b, b = (V2.I.drop (x.oc + 10 * k)).take 10 := ⟨_, rfl⟩
  rw [← hblk2]
  have hbl2 : blk2.length = 10 := by
    rw [hblk2, List.length_take, List.length_drop, show V2.I.length = x.W.I.length from hSt2.len .I]; omega
  have hb2 : ∀ f, f < 10 → f ≠ 6 → f ≠ 9 → f ≠ 2 → blk2.getD f 0#64 = x.W.I.getD (x.oc + 10 * k + f) 0#64 :=
    fun f h1 h2 h3 h4 => by
      rw [hblk2, blk_getD h1]; exact hSt2.keep_ct G hD2 hkl h1 h2 h3 (fun e => absurd e h4)
  xrun hk
  refine wpS_callV (F := ?F3) X86WP.tgt_label hseg hF' hSt2 hD2 (.ct k true) hkl ?hn (x.oc + 10 * k) 10 hq
    ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
  case hn => simp [Dn]
  case hmem => rw [BufO, ← hbx, ← hblk2]; xent
  case hdi => show s.regs.rbx.toBitVec + 72#64 = _; rw [hbx]; exact add8 _ _ _ _ (by show 8 * (x.oc + 10 * k + 9) = _; omega)
  case hsi => rfl
  case hret =>
  intro s3 V3 hSt3
  have hD3 := or_ok hD2 (show Slot.ok x (.ct k true) from hkl)
  simp only [BufO, sepConj_assoc]
  rw [← hbx]
  obtain ⟨blk3, hblk3⟩ : ∃ b, b = (V3.I.drop (x.oc + 10 * k)).take 10 := ⟨_, rfl⟩
  rw [← hblk3]
  have hbl3 : blk3.length = 10 := by
    rw [hblk3, List.length_take, List.length_drop, show V3.I.length = x.W.I.length from hSt3.len .I]; omega
  have hb3 : ∀ f, f < 10 → f ≠ 6 → f ≠ 9 → f ≠ 2 → blk3.getD f 0#64 = x.W.I.getD (x.oc + 10 * k + f) 0#64 :=
    fun f h1 h2 h3 h4 => by
      rw [hblk3, blk_getD h1]; exact hSt3.keep_ct G hD3 hkl h1 h2 h3 (fun e => absurd e h4)
  xrun hk
  xcut (.ct (k + 1) V3)
  · refine ⟨⟨hsp, h14, h15, by first | exact hdf | rfl, hkept, hF, hL, hS, hstk, hal⟩, hr12, ⟨hkl, ?_, ?_⟩, hSt3.congr (Dn_ct x k)⟩
    · show s.regs.rbx.toBitVec + 80#64 = _
      rw [hbx]; exact add8 _ _ _ _ (by omega)
    · show s.regs.rbp.toBitVec - 1#64 = _
      rw [hbp, dec_ofNat (by omega) (by omega)]; congr 1
  · simp only [LoopMem]
    rw [← h14, bufO_eq x V3 (p := x.oc + 10 * k) (n := 10)
        (by rw [show V3.I.length = x.W.I.length from hSt3.len .I]; exact hq), BufO, ← hbx, ← hblk3]
    xsep hm
  · omega

/-! ## The REC blocks and their rules -/

/-- What the return owes to the caller's outcome `O`. -/
def RetOK (x : Cx) (lr : List (BitVec 64)) (T : TabImg) (R : SepProp) (ra : Int64) (t : MachineData)
    (O : MachineState → Prop) : Prop :=
  ∀ (st : MachineData) (V : Arr), st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false →
    Kraken.X64.SysV.SavedRegs t st → Kept t st → St x (fun s => s.ok x) V →
    st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗
      ((BufC x V ∗ TabCells t.regs.r14.toBitVec T ∗ ((t.regs.r14.toBitVec + 1280#64) ↦₆₄* lr)) ∗ R) → O ⟨st, ra⟩

omit [XHost] in
/-- The frame below the entry's `rsp`, whole again. -/
theorem frame48 {r : BitVec 64} {a b c d : BitVec 64} :
    ((r - 40#64 + 32#64) ↦₆₄ a) ∗ ((r - 40#64 + 24#64) ↦₆₄ b) ∗ ((r - 40#64 + 16#64) ↦₆₄ c) ∗
      ((r - 40#64 + 8#64) ↦₆₄ d) ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 40#64 - 8#64) 8 ⊢
    memRegion (r - 48#64) 48 := by
  have m1 := memRegion_split (r - 48#64) 8 40 (by omega)
  have m2 := memRegion_split (r - 48#64 + BitVec.ofNat 64 8) 8 32 (by omega)
  have m3 := memRegion_split (r - 48#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 24 (by omega)
  have m4 := memRegion_split (r - 48#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 16 (by omega)
  have m5 := memRegion_split (r - 48#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
    BitVec.ofNat 64 8) 8 8 (by omega)
  rw [show (48 : Nat) = 8 + 40 from rfl, m1, show (40 : Nat) = 8 + 32 from rfl, m2, show (32 : Nat) = 8 + 24 from rfl, m3,
    show (24 : Nat) = 8 + 16 from rfl, m4, show (16 : Nat) = 8 + 8 from rfl, m5]
  have e0 : r - 40#64 - 8#64 = r - 48#64 := by bv_omega
  have e1 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by bv_omega
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 40#64 + 8#64 := rfl
  have e3 : r - 40#64 + 8#64 + BitVec.ofNat 64 8 = r - 40#64 + 16#64 := by bv_omega
  have e4 : r - 40#64 + 16#64 + BitVec.ofNat 64 8 = r - 40#64 + 24#64 := by bv_omega
  have e5 : r - 40#64 + 24#64 + BitVec.ofNat 64 8 = r - 40#64 + 32#64 := by bv_omega
  rw [e0, e1, e2, e3, e4, e5]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _))))) ?_
  xent

set_option maxHeartbeats 4000000 in
theorem r_rc {k0 : Nat} (hk : XInfixAt code k0) (hseg : segC.Meets 0 (Kraken.Labels.label! "rn_ids")) (x : Cx)
    (lr : List (BitVec 64)) (T : TabImg) (P0 R : SepProp) (ra : Int64) (t : MachineData) {O : MachineState → Prop}
    (hO : RetOK x lr T R ra t O) (k : Nat) (V0 : Arr) : (cuts x lr T P0 R ra t).Region O (.rc k V0) := by
  xenter hk
  obtain ⟨hC, ⟨hkn, hbx, hbp⟩, hSt0⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, h14, h15, hdf, hkept, hF, hL, hS, hstk, hal⟩ := hC
  have hal' := al40 hsp hal
  have hstk' := stk48 hsp hstk
  have hF' : Fx x s.regs.r14.toBitVec T := by rw [h14]; exact hF
  have G := hF.good
  have hlI : x.W.I.length < 2 ^ 61 := G.len .I
  have hlR : x.W.R.length < 2 ^ 61 := G.len .R
  have hb1 := G.bty
  have hb2 := G.bct
  have hb3 := G.brc
  have hwI : WrOK x.ib (8 * x.W.I.length) := hF.acc.buf .I
  simp only [LoopMem]
  rw [← h14]
  by_cases hkk : k = x.nr
  · subst hkk
    have hbp0 : s.regs.rbp.toBitVec = 0#64 := by rw [hbp, Nat.sub_self]
    have hsw := hstk.2
    have hrd : RdOK s.regs.rsp.toBitVec 48 := by
      rw [hsp]
      exact (RdOK.of_wr hsw).within (by
        have e : t.regs.rsp.toBitVec - 40#64 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 48) = 8#64 := by bv_omega
        rw [e]; decide)
    xrun hk
    xend
    refine hO _ V0 ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept (hSt0.congr (Dn_all x)) ?_
    · show s.regs.rsp.toBitVec + 48#64 = _
      rw [hsp]; bv_omega
    · show m ⊨ _
      have e0 : t.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec := by bv_omega
      rw [hsp, e0] at hm
      rw [← h14]
      refine SepProp.Satisfies.mono (entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (frame48
        (r := t.regs.rsp.toBitVec) (a := t.regs.rbx.toBitVec) (b := t.regs.rbp.toBitVec) (c := t.regs.r12.toBitVec)
        (d := t.regs.r13.toBitVec))))) hm
      xent
  · have hkl : k < x.nr := by omega
    have hbp0 : (s.regs.rbp.toBitVec == 0#64) = false := by rw [hbp]; exact ofNat_ne (by omega) (by omega)
    have hD0 : ∀ s, Dn x x.nt x.nc k k 0 s → s.ok x := Dn_ok (Nat.le_refl _) (Nat.le_refl _) hkn (Or.inl hkl)
    have hq : x.or + 15 * k + 15 ≤ x.W.I.length := by omega
    have hbR : RdOK s.regs.rbx.toBitVec 120 := by rw [hbx]; exact (RdOK.of_wr hwI).sub _ _ (by omega)
    rw [bufO_eq x V0 (p := x.or + 15 * k) (n := 15) (by rw [show V0.I.length = x.W.I.length from hSt0.len .I]; exact hq)]
    simp only [BufO, sepConj_assoc]
    rw [← hbx]
    obtain ⟨blk0, hblk0⟩ : ∃ b, b = (V0.I.drop (x.or + 15 * k)).take 15 := ⟨_, rfl⟩
    rw [← hblk0]
    have hbl0 : blk0.length = 15 := by
      rw [hblk0, List.length_take, List.length_drop, show V0.I.length = x.W.I.length from hSt0.len .I]; omega
    have hb0 : ∀ f, f < 15 → f ≠ 7 → f ≠ 14 → blk0.getD f 0#64 = x.W.I.getD (x.or + 15 * k + f) 0#64 :=
      fun f h1 h2 h3 => by rw [hblk0, blk_getD h1]; exact hSt0.keep_rc G hD0 hkl h1 h2 h3
    xrun hk
    refine wpS_callV (F := ?F1) X86WP.tgt_label hseg hF' hSt0 hD0 (.l (.rA k)) hkl ?hn (x.or + 15 * k) 15 hq
      ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
    case hn => simp [Dn]
    case hmem => rw [BufO, ← hbx, ← hblk0]; xent
    case hdi => show blk0.getD 1 0#64 = _; rw [hb0 1 (by omega) (by omega) (by omega)]; exact G.ptr (.rA k) hkl
    case hsi => show (blk0.getD 2 0#64).toNat = _; rw [hb0 2 (by omega) (by omega) (by omega)]; rfl
    case hret =>
    intro s1 V1 hSt1
    have hD1 := or_ok hD0 (show Slot.ok x (.l (.rA k)) from hkl)
    simp only [BufO, sepConj_assoc]
    rw [← hbx]
    obtain ⟨blk1, hblk1⟩ : ∃ b, b = (V1.I.drop (x.or + 15 * k)).take 15 := ⟨_, rfl⟩
    rw [← hblk1]
    have hbl1 : blk1.length = 15 := by
      rw [hblk1, List.length_take, List.length_drop, show V1.I.length = x.W.I.length from hSt1.len .I]; omega
    have hb1 : ∀ f, f < 15 → f ≠ 7 → f ≠ 14 → blk1.getD f 0#64 = x.W.I.getD (x.or + 15 * k + f) 0#64 :=
      fun f h1 h2 h3 => by rw [hblk1, blk_getD h1]; exact hSt1.keep_rc G hD1 hkl h1 h2 h3
    xrun hk
    refine wpS_callV (F := ?F2) X86WP.tgt_label hseg hF' hSt1 hD1 (.l (.rL k)) hkl ?hn (x.or + 15 * k) 15 hq
      ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
    case hn => simp [Dn]
    case hmem => rw [BufO, ← hbx, ← hblk1]; xent
    case hdi => show blk1.getD 5 0#64 = _; rw [hb1 5 (by omega) (by omega) (by omega)]; exact G.ptr (.rL k) hkl
    case hsi => show (blk1.getD 6 0#64).toNat = _; rw [hb1 6 (by omega) (by omega) (by omega)]; rfl
    case hret =>
    intro s2 V2 hSt2
    have hD2 := or_ok hD1 (show Slot.ok x (.l (.rL k)) from hkl)
    simp only [BufO, sepConj_assoc]
    rw [← hbx]
    obtain ⟨blk2, hblk2⟩ : ∃ b, b = (V2.I.drop (x.or + 15 * k)).take 15 := ⟨_, rfl⟩
    rw [← hblk2]
    have hbl2 : blk2.length = 15 := by
      rw [hblk2, List.length_take, List.length_drop, show V2.I.length = x.W.I.length from hSt2.len .I]; omega
    have hb2 : ∀ f, f < 15 → f ≠ 7 → f ≠ 14 → blk2.getD f 0#64 = x.W.I.getD (x.or + 15 * k + f) 0#64 :=
      fun f h1 h2 h3 => by rw [hblk2, blk_getD h1]; exact hSt2.keep_rc G hD2 hkl h1 h2 h3
    xrun hk
    refine wpS_callV (F := ?F3) X86WP.tgt_label hseg hF' hSt2 hD2 (.rc k false) hkl ?hn (x.or + 15 * k) 15 hq
      ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
    case hn => simp [Dn]
    case hmem => rw [BufO, ← hbx, ← hblk2]; xent
    case hdi => show s.regs.rbx.toBitVec + 56#64 = _; rw [hbx]; exact add8 _ _ _ _ (by show 8 * (x.or + 15 * k + 7) = _; omega)
    case hsi => rfl
    case hret =>
    intro s3 V3 hSt3
    have hD3 := or_ok hD2 (show Slot.ok x (.rc k false) from hkl)
    simp only [BufO, sepConj_assoc]
    rw [← hbx]
    obtain ⟨blk3, hblk3⟩ : ∃ b, b = (V3.I.drop (x.or + 15 * k)).take 15 := ⟨_, rfl⟩
    rw [← hblk3]
    have hbl3 : blk3.length = 15 := by
      rw [hblk3, List.length_take, List.length_drop, show V3.I.length = x.W.I.length from hSt3.len .I]; omega
    have hb3 : ∀ f, f < 15 → f ≠ 7 → f ≠ 14 → blk3.getD f 0#64 = x.W.I.getD (x.or + 15 * k + f) 0#64 :=
      fun f h1 h2 h3 => by rw [hblk3, blk_getD h1]; exact hSt3.keep_rc G hD3 hkl h1 h2 h3
    xrun hk
    refine wpS_callV (F := ?F4) X86WP.tgt_label hseg hF' hSt3 hD3 (.rc k true) hkl ?hn (x.or + 15 * k) 15 hq
      ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
    case hn => simp [Dn]
    case hmem => rw [BufO, ← hbx, ← hblk3]; xent
    case hdi => show s.regs.rbx.toBitVec + 112#64 = _; rw [hbx]; exact add8 _ _ _ _ (by show 8 * (x.or + 15 * k + 14) = _; omega)
    case hsi => rfl
    case hret =>
    intro s4 V4 hSt4
    have hD4 := or_ok hD3 (show Slot.ok x (.rc k true) from hkl)
    simp only [BufO, sepConj_assoc]
    rw [← hbx]
    obtain ⟨blk4, hblk4⟩ : ∃ b, b = (V4.I.drop (x.or + 15 * k)).take 15 := ⟨_, rfl⟩
    rw [← hblk4]
    have hbl4 : blk4.length = 15 := by
      rw [hblk4, List.length_take, List.length_drop, show V4.I.length = x.W.I.length from hSt4.len .I]; omega
    have hb4 : ∀ f, f < 15 → f ≠ 7 → f ≠ 14 → blk4.getD f 0#64 = x.W.I.getD (x.or + 15 * k + f) 0#64 :=
      fun f h1 h2 h3 => by rw [hblk4, blk_getD h1]; exact hSt4.keep_rc G hD4 hkl h1 h2 h3
    xrun hk
    xcut (.ru k 0 V4)
    · refine ⟨⟨hsp, h14, h15, by first | exact hdf | rfl, hkept, hF, hL, hS, hstk, hal⟩, ⟨hkn, hbx, hbp⟩, hkl,
        ⟨Nat.zero_le _, ?_, ?_⟩, hSt4.congr (Dn_rc x k)⟩
      · show blk4.getD 12 0#64 = _
        rw [hb4 12 (by omega) (by omega) (by omega), G.rptr k hkl]; rfl
      · show blk4.getD 13 0#64 = _
        rw [hb4 13 (by omega) (by omega) (by omega)]
        apply BitVec.eq_of_toNat_eq
        have := (x.W.I.getD (x.or + 15 * k + 13) 0#64).isLt
        rw [BitVec.toNat_ofNat]
        show _ = (indRulesCnt x.W.I x.or k - 0) % 2 ^ 64
        unfold indRulesCnt
        omega
    · simp only [LoopMem]
      rw [← h14, bufO_eq x V4 (p := x.or + 15 * k) (n := 15)
        (by rw [show V4.I.length = x.W.I.length from hSt4.len .I]; exact hq), BufO, ← hbx, ← hblk4]
      xsep hm
    · omega

set_option maxHeartbeats 4000000 in
theorem r_ru {k0 : Nat} (hk : XInfixAt code k0) (hseg : segC.Meets 0 (Kraken.Labels.label! "rn_ids")) (x : Cx)
    (lr : List (BitVec 64)) (T : TabImg) (P0 R : SepProp) (ra : Int64) (t : MachineData) {O : MachineState → Prop}
    (k u : Nat) (V0 : Arr) : (cuts x lr T P0 R ra t).Region O (.ru k u V0) := by
  xenter hk
  obtain ⟨hC, ⟨hkn, hbx, hbp⟩, hkl, ⟨hun, hrc, hr13⟩, hSt0⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, h14, h15, hdf, hkept, hF, hL, hS, hstk, hal⟩ := hC
  have hal' := al40 hsp hal
  have hstk' := stk48 hsp hstk
  have hF' : Fx x s.regs.r14.toBitVec T := by rw [h14]; exact hF
  have G := hF.good
  have hlI : x.W.I.length < 2 ^ 61 := G.len .I
  have hlR : x.W.R.length < 2 ^ 61 := G.len .R
  have hb1 := G.bty
  have hb2 := G.bct
  have hb3 := G.brc
  have hwI : WrOK x.ib (8 * x.W.I.length) := hF.acc.buf .I
  simp only [LoopMem]
  rw [← h14]
  have hcnt : indRulesCnt x.W.I x.or k < 2 ^ 64 := by unfold indRulesCnt; exact BitVec.isLt _
  by_cases huu : u = indRulesCnt x.W.I x.or k
  · have h130 : s.regs.r13.toBitVec = 0#64 := by rw [hr13, huu, Nat.sub_self]
    xrun hk
    xcut (.rc (k + 1) V0)
    · refine ⟨hC0, ⟨hkl, ?_, ?_⟩, hSt0.congr (fun s => by rw [huu]; exact Dn_next x k s)⟩
      · show s.regs.rbx.toBitVec + 120#64 = _
        rw [hbx]; exact add8 _ _ _ _ (by omega)
      · show s.regs.rbp.toBitVec - 1#64 = _
        rw [hbp, dec_ofNat (by omega) (by omega)]; congr 1
    · simp only [LoopMem]
      rw [← h14]
      xsep hm
    · omega
  · have hul : u < indRulesCnt x.W.I x.or k := by omega
    have h130 : (s.regs.r13.toBitVec == 0#64) = false := by rw [hr13]; exact ofNat_ne (by omega) (by omega)
    have hD0 : ∀ s, Dn x x.nt x.nc (k + 1) k u s → s.ok x := Dn_ok (Nat.le_refl _) (Nat.le_refl _) hkl (Or.inl hkl)
    xrun hk
    refine wpS_callV (F := ?F1) X86WP.tgt_label hseg hF' hSt0 hD0 (.ru k u false) ⟨hkl, hul⟩ ?hn (0) 0 (Nat.zero_le _)
      ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
    case hn => simp [Dn]
    case hmem => rw [← bufO_eq x V0 (p := 0) (n := 0) (Nat.zero_le _)]; xent
    case hdi => show s.regs.r12.toBitVec + 8#64 = _; rw [hrc]; exact add8 _ _ _ _ (by show 8 * (indRulesOff x.W.I x.rb x.or k + 4 * u + 1) = _; omega)
    case hsi => rfl
    case hret =>
    intro s1 V1 hSt1
    have hD1 := or_ok hD0 (show Slot.ok x (.ru k u false) from ⟨hkl, hul⟩)
    rw [← bufO_eq x V1 (p := 0) (n := 0) (Nat.zero_le _)]
    xrun hk
    refine wpS_callV (F := ?F2) X86WP.tgt_label hseg hF' hSt1 hD1 (.ru k u true) ⟨hkl, hul⟩ ?hn (0) 0 (Nat.zero_le _)
      ?hmem ?hdi ?hsi rfl hal' (by first | exact hdf | rfl) hstk' ?hret
    case hn => simp [Dn]
    case hmem => rw [← bufO_eq x V1 (p := 0) (n := 0) (Nat.zero_le _)]; xent
    case hdi => show s.regs.r12.toBitVec + 24#64 = _; rw [hrc]; exact add8 _ _ _ _ (by show 8 * (indRulesOff x.W.I x.rb x.or k + 4 * u + 3) = _; omega)
    case hsi => rfl
    case hret =>
    intro s2 V2 hSt2
    have hD2 := or_ok hD1 (show Slot.ok x (.ru k u true) from ⟨hkl, hul⟩)
    rw [← bufO_eq x V2 (p := 0) (n := 0) (Nat.zero_le _)]
    xrun hk
    xcut (.ru k (u + 1) V2)
    · refine ⟨⟨hsp, h14, h15, by first | exact hdf | rfl, hkept, hF, hL, hS, hstk, hal⟩, ⟨hkn, hbx, hbp⟩, hkl,
        ⟨hul, ?_, ?_⟩, hSt2.congr (Dn_ru x hul)⟩
      · show s.regs.r12.toBitVec + 32#64 = _
        rw [hrc]; exact add8 _ _ _ _ (by omega)
      · show s.regs.r13.toBitVec - 1#64 = _
        rw [hr13, dec_ofNat (by omega) (by omega)]; congr 1
    · simp only [LoopMem]
      rw [← h14]
      xsep hm
    · omega

/-! ## The whole function -/

/-- **`rn_ind` meets its contract**: the code above, placed anywhere in any host program, when `rn_ids` meets its own. -/
theorem rn_ind_meets_code {k : Nat} (hk : XInfixAt code k)
    (hids : RnIds.rnIdsC.Meets 0 (Kraken.Labels.label! "rn_ids")) :
    indC.Meets 48 (Kraken.Labels.label! "rn_ind") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hdi, hrec, hpc, hT⟩ := hargs
  obtain ⟨⟨hS, hLB, hIB, hRB⟩, hTA⟩ := hacc
  obtain ⟨base, L, wi, pl, idx, m, T, ids⟩ := y
  have hpl : ∃ ts cs rs, pl = .decl (.ind ts cs rs) := by
    cases pl with
    | name r => cases r <;> cases hpc
    | level r => cases r <;> cases hpc
    | expr r => cases r <;> cases hpc
    | decl d =>
      cases d with
      | ind ts cs rs => exact ⟨ts, cs, rs, rfl⟩
      | _ => cases hpc
    | header => cases hpc
    | absent => cases hpc
  obtain ⟨ts, cs, rs, rfl⟩ := hpl
  obtain ⟨ot, oc, oR, hL, hB, hG⟩ := good_of hrec.words.2 hrec.ok T
  have hF : Fx (cxOf wi ot oc oR ts.length cs.length rs.length T) t.regs.r14.toBitVec T :=
    ⟨hG, ⟨fun a => match a with | .L => hLB | .I => hIB | .R => hRB, hTA⟩, rfl, rfl, hT.names.len, hT.exprs.len⟩
  have hseg := seg_meets hids
  have hO : RetOK (cxOf wi ot oc oR ts.length cs.length rs.length T) wi.lr T R ra t
      (indC.Outcome 48 ⟨base, L, wi, .decl (.ind ts cs rs), idx, m, T, ids⟩ R ra t) := by
    intro st V hrsp hdf' hsaved hkept hSt hm
    obtain ⟨hr1, hr2⟩ := recAt_of hrec hL hB ⟨hG, hSt, hT.names, hT.exprs⟩
    refine Or.inl ⟨rfl, ⟨hrsp, hdf', hsaved, ?_⟩, hkept, trivial⟩
    apply sysv_ret_mem (by omega)
    have hm' := SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) hm
    refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm'
    refine entails_trans ?_ (sepExists_intro (P := fun wi' : LImg =>
      ⌜RecAt base L wi' (renPl m (.decl (.ind ts cs rs))) idx ∧ Reworded wi wi'⌝ ∗
        (RecCells t.regs.r14.toBitVec wi' ∗ TabCells t.regs.r14.toBitVec T)) (rewords wi wi.lr V.L V.I V.R))
    refine entails_trans ?_ (pure_intro ⟨hr1, hr2⟩)
    show BufC _ V ∗ TabCells t.regs.r14.toBitVec T ∗ ((t.regs.r14.toBitVec + 1280#64) ↦₆₄* wi.lr) ⊢
      (((t.regs.r14.toBitVec + 1280#64) ↦₆₄* wi.lr) ∗ (wi.c.LA.b ↦₆₄* V.L) ∗ (wi.c.IA.b ↦₆₄* V.I) ∗
        (wi.c.RA.b ↦₆₄* V.R)) ∗ TabCells t.regs.r14.toBitVec T
    show ((wi.c.LA.b ↦₆₄* V.L) ∗ (wi.c.IA.b ↦₆₄* V.I) ∗ (wi.c.RA.b ↦₆₄* V.R)) ∗ TabCells t.regs.r14.toBitVec T ∗
      ((t.regs.r14.toBitVec + 1280#64) ↦₆₄* wi.lr) ⊢ _
    xent
  have hP0 : indC.pre ⟨base, L, wi, .decl (.ind ts cs rs), idx, m, T, ids⟩ t.noMem ⊢
      BufC (cxOf wi ot oc oR ts.length cs.length rs.length T) (cxOf wi ot oc oR ts.length cs.length rs.length T).W ∗
        TabCells t.regs.r14.toBitVec T ∗ ((t.regs.r14.toBitVec + 1280#64) ↦₆₄* wi.lr) := by
    show (((t.regs.r14.toBitVec + 1280#64) ↦₆₄* wi.lr) ∗ (wi.c.LA.b ↦₆₄* wi.c.LA.W) ∗ (wi.c.IA.b ↦₆₄* wi.c.IA.W) ∗
      (wi.c.RA.b ↦₆₄* wi.c.RA.W)) ∗ TabCells t.regs.r14.toBitVec T ⊢
      ((wi.c.LA.b ↦₆₄* wi.c.LA.W) ∗ (wi.c.IA.b ↦₆₄* wi.c.IA.W) ∗ (wi.c.RA.b ↦₆₄* wi.c.RA.W)) ∗
        TabCells t.regs.r14.toBitVec T ∗ ((t.regs.r14.toBitVec + 1280#64) ↦₆₄* wi.lr)
    xent
  exact (cuts _ wi.lr T _ R ra t).runs_label (fun
      | .entry => r_entry hk _ wi.lr T _ R ra t hP0
      | .ty j V => r_ty hk hseg _ wi.lr T _ R ra t j V
      | .ct j V => r_ct hk hseg _ wi.lr T _ R ra t j V
      | .ctl j V => r_ctl hk hseg _ wi.lr T _ R ra t j V
      | .rc j V => r_rc hk hseg _ wi.lr T _ R ra t hO j V
      | .ru j u V => r_ru hk hseg _ wi.lr T _ R ra t j u V)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hdi, hal, hF, hL, hS, hstk⟩ hmem

end ConLecheX86.Prove.F1.Rn.RnInd
