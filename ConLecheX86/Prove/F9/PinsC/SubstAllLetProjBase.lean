import ConLecheX86.Prove.F9.PinsC.SubstAllLemmas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.Prove.F9.PinsC.SCA

open ConLecheX86.Prove.F9.PinsC

/-! ## Reading the arena -/

/-- A `letE` node's children: below it, and expressions. -/
theorem lp_let_facts {st : Store} (hwf : st.WF) {e ty v b : Nat} (hv : st.viewE? e = some (.letE ty v b)) :
    ty < e ∧ v < e ∧ b < e ∧ (st.decodeE ty).isSome ∧ (st.decodeE v).isSome ∧ (st.decodeE b).isSome := by
  have hd := decodeE_isSome_of_view hwf hv
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  by_cases h1 : ty < e
  · by_cases h2 : v < e
    · by_cases h3 : b < e
      · rw [dif_pos h1, dif_pos h2, dif_pos h3, opt3_isSome] at hd
        simp only [Bool.and_eq_true] at hd
        exact ⟨h1, h2, h3, hd.1.1, hd.1.2, hd.2⟩
      · rw [dif_pos h1, dif_pos h2, dif_neg h3] at hd; simp at hd
    · rw [dif_pos h1, dif_neg h2] at hd; simp at hd
  · rw [dif_neg h1] at hd; simp at hd

/-- A `proj` node's children: the structure name (a name below it) and the expression (below it). -/
theorem lp_proj_facts {st : Store} (hwf : st.WF) {e sn i y : Nat} (hv : st.viewE? e = some (.proj sn i y)) :
    y < e ∧ sn < e ∧ (st.decodeN sn).isSome ∧ (st.decodeE y).isSome := by
  have hd := decodeE_isSome_of_view hwf hv
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  by_cases h1 : y < e
  · rw [dif_pos h1, opt2_isSome, below_isSome] at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    exact ⟨h1, hd.1.1, hd.1.2, hd.2⟩
  · rw [dif_neg h1] at hd; simp at hd

/-! ## The walk -/

/-! ## The memo invariant at a grown store -/

/-! ## Steps of the ghost state -/

variable [XHost]

omit [XHost] in
theorem lp_lt32_of_dec {st : Store} {h : Nat} (hwf : st.WF) (hd : (st.decodeE h).isSome) : h < 2 ^ 32 := by
  obtain ⟨ent, he⟩ := nodes_of_dec hd
  exact lt32_of_ent hwf he

omit [XHost] in
theorem lp_hi32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.setWidth 32 (pack a b >>> 32) = BitVec.ofNat 32 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, pack_toNat' ha hb, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
theorem lp_sw_eq {r : BitVec 64} {m : Nat} (hr : r.toNat < 2 ^ 32) (hm : m < 2 ^ 32)
    (h : BitVec.setWidth 32 r = BitVec.ofNat 32 m) : r.toNat = m := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
theorem lp_sw_ne {r : BitVec 64} {m : Nat} (hr : r.toNat < 2 ^ 32)
    (h : (BitVec.setWidth 32 r == BitVec.ofNat 32 m) = false) : r.toNat ≠ m := by
  intro he
  have e : BitVec.setWidth 32 r = BitVec.ofNat 32 m := sw32_of he (he ▸ hr)
  rw [e] at h; simp at h

omit [XHost] in
theorem lp_sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem lp_wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := lp_sat_open3 hm; h a b c hφ m hm'

/-- A maker's give-up (`mkVC`'s `ends`) is the caller's. -/
theorem lp_mk_give {t s0 s'' : MachineData} {a : Int64}
    (h : a = Kraken.Labels.label! "cl_exhausted" ∧ s''.regs.rsp = s0.regs.rsp ∧ s''.regs.r14 = s0.regs.r14 ∧
      s''.regs.r15 = s0.regs.r15 ∧ s''.df = false ∧ Kept s0 s'')
    (h14 : s0.regs.r14 = t.regs.r14) (h15 : s0.regs.r15 = t.regs.r15) (hk : Kept t s0) : GiveUpAt t a s'' := by
  obtain ⟨ha, -, h14e, h15e, hdfe, hke⟩ := h
  exact ⟨by rw [ha]; exact GiveUp.exhausted, h14e.trans h14, h15e.trans h15, hdfe,
    ConLecheX86.Prove.Exit.kept_trans hk hke⟩

/-- `lp_drop h`: from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`, the goal `m ⊨ anyHeap ∗ R`. -/
macro "lp_drop " h:ident : tactic =>
  `(tactic| (have hh := any_first $h; repeat (first | with_reducible exact hh | replace hh := any_absorb hh)))

end ConLecheX86.Prove.F9.PinsC.SCA
