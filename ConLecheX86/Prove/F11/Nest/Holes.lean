import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.Code.IbNestHoles
import ConLecheX86.Prove.F11.InstPisWithC
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.Store
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

set_option linter.unusedSimpArgs false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest.Proof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest
open ConLecheX86.Prove.F11.Nest.Code.IbNestHoles (code_ib_nest_holes code)

/-! ## The model, one member at a time -/

/-! ## Small facts -/

/-- A live handle of a well-formed store is not 0. -/
theorem LiveE.pos {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveE st h) : 1 ≤ h := by
  obtain ⟨v, hv⟩ := hl.node
  exact (handle_bounds hwf hv).1

theorem callEntry_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]

theorem callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- A give-up's memory: the frame `R` beside anything. -/
theorem end_any' {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- `n` rounded up to 8 stays below a multiple of 8 above `n`. -/
theorem round8_le {n m : Nat} (h : n ≤ m) (h8 : m % 8 = 0) : round8 n ≤ m := by
  unfold round8; lia

theorem round8_ge (n : Nat) : n ≤ round8 n := by unfold round8; lia

theorem round8_mod (n : Nat) : round8 n % 8 = 0 := by unfold round8; lia

/-- The room after an allocation of `n` bytes (`n ≤ lim - top`, a multiple of 8). -/
theorem roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by lia), Nat.mod_eq_of_lt (by lia)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; lia
  · have := h.le2; lia
  · have := h.al_top; lia

theorem IbRoomAcc.mono' [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

/-- Two adjacent spans of the room's used part are one. -/
theorem junk_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    (memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat)) = memRegion a (c.toNat - a.toNat) := by
  have := c.isLt
  have e : c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) := by lia
  rw [e, memRegion_split _ _ _ (by lia)]
  congr 2
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := b.isLt; lia

/-- The frame of five words below the return address (four pushes and the alignment word). -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h]
  have hs : ∀ (b : BitVec 64) (k : Nat), k + 8 ≤ 2 ^ 64 → memRegion b (8 + k) = memRegion b 8 ∗
      memRegion (b + BitVec.ofNat 64 8) k := fun b k hk => memRegion_split b 8 k (by lia)
  rw [show (40 : Nat) = 8 + 32 from rfl, hs _ 32 (by decide), show (32 : Nat) = 8 + 24 from rfl,
    hs _ 24 (by decide), show (24 : Nat) = 8 + 16 from rfl, hs _ 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, hs _ 8 (by decide)]
  have e0 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e1 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, e1, e2, e3, e4, e5]
  simp only [sepConj_assoc]

/-- The same frame from the loop's `rsp` `r` (the entry's `r + 40`). -/
theorem frame5s {lo r : BitVec 64} (h : lo.toNat + 40 ≤ (r + 40#64).toNat) :
    memRegion lo ((r + 40#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗
        (memRegion (r + 32#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))))) := by
  rw [frame5 h]
  have e1 : r + 40#64 - 40#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 40#64 - 32#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 40#64 - 24#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 40#64 - 16#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 40#64 - 8#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

/-! ## Opening the memory assertion inside a block -/

section
variable [XHost]

/-- An existential of the memory assertion, opened (the assertion first brought to `∃∗ x, X x`). -/
theorem wpS_sat_ex {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

/-- A pure fact of the memory assertion, taken out (the assertion first brought to `⌜φ⌝ ∗ P'`). -/
theorem wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem hsRO_def (L : BitVec 64) (hs : List Handle) :
    HsRO L hs = ∃∗ vs : List (BitVec 32), ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗ (L ↦₃₂ᵣ* vs) := rfl

end

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-- The pure facts of the NCTX words (`NctxPre`'s). -/
def NPure (C : BitVec 64) (ctx : NestCtx) (cw : List (BitVec 64)) : Prop :=
  cw.length = 9 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
    ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
    ctx.formers.length = ctx.names.length ∧ (cw.getD 3 0#64).toNat = ctx.lps.length ∧
    (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
    cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ RdOK C 88

/-! ## Closing the records at the return -/

theorem hsRO_intro (L : BitVec 64) (hs : List Handle) (vs : List (BitVec 32)) (h1 : vs.map BitVec.toNat = hs)
    (h2 : RdOK L (4 * vs.length)) : (L ↦₃₂ᵣ* vs) ⊢ HsRO L hs :=
  Entails.sepExists_right vs (pure_intro ⟨h1, h2⟩)

/-- The NCTX's opened words closed back into `NctxPre`. -/
theorem nctx_close (C : BitVec 64) (ctx : NestCtx) (cw : List (BitVec 64)) (fvs : List (BitVec 32))
    (hnp : NPure C ctx cw) (hfv1 : fvs.map BitVec.toNat = ctx.formers.map (·.type))
    (hfv2 : RdOK (cw.getD 6 0#64) (4 * fvs.length)) :
    ((C ↦₆₄ᵣ* cw) ∗ ((C + 80#64) ↦₆₄ᵣ 0#64) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗
      LpsRO (cw.getD 2 0#64) ctx.lps ∗ HsRO (cw.getD 4 0#64) ctx.params ∗
      NsRO (cw.getD 5 0#64) ctx.nIdxs ∗ ((cw.getD 6 0#64) ↦₃₂ᵣ* fvs)) ⊢ NctxPre C ctx :=
  Entails.sepExists_right cw (entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (hsRO_intro _ _ fvs hfv1 hfv2))))))) (pure_intro hnp))

omit [XHost] in
theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := hpick_region_of_pts32 (Q := (a ↦₃₂ v) ∗ emp) (F := emp) (entails_refl _)
  rw [sepConj_emp, sepConj_emp] at h; exact h

omit [XHost] in
/-- A written u32 list is owned bytes. -/
theorem ibList_region (a : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    IbList a vs ⊢ memRegion a (4 * vs.length) := by
  induction vs generalizing a with
  | nil =>
    rw [IbList, X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | cons v vs ih =>
    simp only [List.length_cons] at h
    rw [IbList, X86WP.Heap.pointsToWords32_cons, List.length_cons,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia, memRegion_split a 4 _ (by lia)]
    exact sepConj_mono (pts32_region a v) (ih (a + 4#64) (by lia))

omit [XHost] in
/-- The room's bytes and `NC_HOLES` at a `some` return: `H` (the entry's top) holds the holes. -/
theorem out_close_some (x : NH) (s : MachineData) (rt rt' t8 : BitVec 64) (outs : List Handle)
    (h32 : ∀ h ∈ outs, h < 2 ^ 32) (ht8 : t8.toNat = rt.toNat + round8 (4 * outs.length))
    (htop : t8.toNat ≤ rt'.toNat) :
    (((x.C + 72#64) ↦₆₄ rt) ∗ (IbList rt (outs.map (BitVec.ofNat 32)) ∗
      (memRegion (rt + BitVec.ofNat 64 (4 * outs.length)) (round8 (4 * outs.length) - 4 * outs.length) ∗
        memRegion t8 (rt'.toNat - t8.toNat)))) ⊢
    NH.out x (some outs) s rt rt' := by
  have hr := rt'.isLt
  have hg := round8_ge (4 * outs.length)
  have h4 : (rt + BitVec.ofNat 64 (4 * outs.length)).toNat = rt.toNat + 4 * outs.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * outs.length) (by lia),
      Nat.mod_eq_of_lt (by lia)]
  have hj := junk_join (a := rt + BitVec.ofNat 64 (4 * outs.length)) (b := t8) (c := rt') (by rw [h4]; lia) htop
  have e1 : t8.toNat - (rt + BitVec.ofNat 64 (4 * outs.length)).toNat = round8 (4 * outs.length) - 4 * outs.length := by
    rw [h4]; lia
  rw [e1] at hj
  rw [hj]
  refine Entails.sepExists_right rt (sepConj_mono_right ?_)
  unfold ListOut
  refine entails_trans ?_ (pure_intro ⟨Nat.le_refl _, by lia, h32⟩)
  rw [Nat.sub_self, memRegion_zero, emp_sepConj, h4]
  exact entails_refl _

omit [XHost] in
/-- The room's bytes and `NC_HOLES` at a `none` return: the word as it was, the room's bytes any. -/
theorem out_close_none (x : NH) (s : MachineData) (rt rt' t8 : BitVec 64) (outs : List Handle) (n : Nat)
    (hmm : outs.length ≤ n) (ht8 : t8.toNat = rt.toNat + round8 (4 * n)) (htop : t8.toNat ≤ rt'.toNat) :
    (((x.C + 72#64) ↦₆₄ x.hw) ∗ (IbList rt (outs.map (BitVec.ofNat 32)) ∗
      (memRegion (rt + BitVec.ofNat 64 (4 * outs.length)) (round8 (4 * n) - 4 * outs.length) ∗
        memRegion t8 (rt'.toNat - t8.toNat)))) ⊢
    NH.out x none s rt rt' := by
  have hr := rt'.isLt
  have hg := round8_ge (4 * n)
  have h4 : (rt + BitVec.ofNat 64 (4 * outs.length)).toNat = rt.toNat + 4 * outs.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * outs.length) (by lia),
      Nat.mod_eq_of_lt (by lia)]
  have hj := junk_join (a := rt + BitVec.ofNat 64 (4 * outs.length)) (b := t8) (c := rt') (by rw [h4]; lia) htop
  have e1 : t8.toNat - (rt + BitVec.ofNat 64 (4 * outs.length)).toNat = round8 (4 * n) - 4 * outs.length := by
    rw [h4]; lia
  rw [e1] at hj
  rw [hj]
  have hj2 := junk_join (a := rt) (b := rt + BitVec.ofNat 64 (4 * outs.length)) (c := rt') (by rw [h4]; lia)
    (by rw [h4]; lia)
  have e2 : (rt + BitVec.ofNat 64 (4 * outs.length)).toNat - rt.toNat = 4 * (outs.map (BitVec.ofNat 32)).length := by
    rw [h4, List.length_map]; lia
  rw [e2] at hj2
  show _ ⊢ ((x.C + 72#64) ↦₆₄ x.hw) ∗ memRegion rt (rt'.toNat - rt.toNat)
  rw [← hj2]
  exact sepConj_mono_right (sepConj_mono_left (ibList_region _ _ (by rw [List.length_map]; lia)))

omit [XHost] in
/-- One u32 cell at the front of the unwritten part of `H`. -/
theorem region_take4 (b : BitVec 64) (j n : Nat) (hj : 4 * j + 4 ≤ n) (hb : b.toNat + n ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 (4 * j)) (n - 4 * j) =
      (memRegion (b + BitVec.ofNat 64 (4 * j)) 4 ∗
        memRegion (b + BitVec.ofNat 64 (4 * (j + 1))) (n - 4 * (j + 1))) := by
  have e : n - 4 * j = 4 + (n - 4 * (j + 1)) := by lia
  have ea : b + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 4 = b + BitVec.ofNat 64 (4 * (j + 1)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
  rw [e, memRegion_split _ 4 _ (by lia), ea]

omit [XHost] in
/-- A u32 list with one more cell at its end. -/
theorem ibList_snoc (a : BitVec 64) (vs : List (BitVec 32)) (w : BitVec 32) :
    IbList a (vs ++ [w]) = (IbList a vs ∗ ((a + BitVec.ofNat 64 (4 * vs.length)) ↦₃₂ w)) := by
  simp only [IbList]
  rw [WordList.words32_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]

end ConLecheX86.Prove.F11.Nest.Proof
