import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F11.LeafCall
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G2.AbsSorts

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## Small facts -/

theorem LiveL.ext' {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveL st h) : LiveL st' h := by
  unfold LiveL at hl ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.viewL? hv]
  rfl

theorem LiveNm.ext' {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveNm st h) : LiveNm st' h := by
  unfold LiveNm at *
  cases hd : st.decodeN h with
  | none => rw [hd] at hl; cases hl
  | some n => rw [ConLecheX86.Link.decodeN_ext hx hd]; rfl

/-- A list of live names decodes. -/
theorem decNs_isSome {st : Store} : ∀ (hs : List Handle), (∀ n ∈ hs, LiveNm st n) → (st.decNs hs).isSome
  | [], _ => rfl
  | h :: hs, hl => by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hl h (List.mem_cons_self ..))
    obtain ⟨ns, hns⟩ := Option.isSome_iff_exists.mp (decNs_isSome hs (fun n hn => hl n (List.mem_cons_of_mem _ hn)))
    unfold Store.decNs at hns ⊢
    rw [List.mapM_cons, hn, hns]; rfl

theorem zx (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))

variable [XHost] in
/-- A record of the chunks is readable. -/
theorem roAcc_rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub (8 * o) (8 * rec.length) (by lia)
    · exact ih hacc.2 ⟨c', hc', o, rfl, hl, hr⟩

/-- **The stack area at the frame of four pushed words and 24 bytes of locals** (`[r - 56, r)`). -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h, show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) = r - 56#64 := rfl
  have e2 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [sepConj_assoc]

/-- A 32-bit cell is an owned region of 4 bytes. -/
theorem pointsTo32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (unpack32 v)
  rw [← pointsTo32_eq_pointsToBytes] at h
  exact h

/-- A W_IB list is an owned region of `4 n` bytes. -/
theorem ibList_memRegion (L : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    IbList L vs ⊢ memRegion L (4 * vs.length) := by
  induction vs generalizing L with
  | nil => simp only [IbList, X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact fun _ h => h
  | cons v vs ih =>
    simp only [IbList, X86WP.Heap.pointsToWords32_cons, List.length_cons] at h ⊢
    rw [show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia, memRegion_split _ 4 _ (by lia)]
    exact sepConj_mono (pointsTo32_memRegion _ _) (ih (L + 4#64) (by lia))

/-- Two adjacent owned regions are one. -/
theorem memRegion_join (a : BitVec 64) (i j : Nat) (b : BitVec 64) (hb : b = a + BitVec.ofNat 64 i)
    (h : i + j ≤ 2 ^ 64) : memRegion a i ∗ memRegion b j = memRegion a (i + j) := by
  rw [memRegion_split a i j h, hb]

/-- **The room given back**: the bytes `[rt, rt')` with the list `vs` at `r` inside them, then the free bytes
`[rt', rl)`, are the free bytes `[rt, rl)`. -/
theorem room_back {rt rt' rl r : BitVec 64} (vs : List (BitVec 32)) (h2 : rt.toNat ≤ r.toNat)
    (h3 : r.toNat + 4 * vs.length ≤ rt'.toNat) (h4 : rt'.toNat ≤ rl.toNat) :
    (memRegion rt (r.toNat - rt.toNat) ∗ IbList r vs ∗
      memRegion (r + BitVec.ofNat 64 (4 * vs.length)) (rt'.toNat - (r.toNat + 4 * vs.length))) ∗
      memRegion rt' (rl.toNat - rt'.toNat) ⊢
      memRegion rt (rl.toNat - rt.toNat) := by
  have hl := rl.isLt
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_left (ibList_memRegion r vs (by lia))))) ?_
  have j1 := memRegion_join r (4 * vs.length) (rt'.toNat - (r.toNat + 4 * vs.length))
    (r + BitVec.ofNat 64 (4 * vs.length)) rfl (by lia)
  have j2 := memRegion_join rt (r.toNat - rt.toNat) (4 * vs.length + (rt'.toNat - (r.toNat + 4 * vs.length))) r
    (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia)
  have j3 := memRegion_join rt (r.toNat - rt.toNat + (4 * vs.length + (rt'.toNat - (r.toNat + 4 * vs.length))))
    (rl.toNat - rt'.toNat) rt'
    (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia)
  rw [j1, j2, j3, show r.toNat - rt.toNat + (4 * vs.length + (rt'.toNat - (r.toNat + 4 * vs.length))) +
    (rl.toNat - rt'.toNat) = rl.toNat - rt.toNat by lia]
  exact fun _ h => h

/-- A pure fact out of the memory. -/
theorem sat_pure {φ : Prop} {P Q : SepProp} {m : Mem 64} (he : P ⊢ ⌜φ⌝ ∗ Q) (hm : m ⊨ P) : φ ∧ m ⊨ Q := by
  obtain ⟨h, hP, hk⟩ := Satisfies.mono he hm
  rw [pure_sepConj] at hP
  exact ⟨hP.1, h, hP.2, hk⟩

/-- A copy of a record of the chunks, in the memory. -/
theorem sat_take {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {m : Mem 64} (he : P ⊢ ROCells R ∗ Q) (hm : m ⊨ P) : m ⊨ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q) :=
  Satisfies.mono (SepProp.entails_trans he (SepProp.entails_trans (sepConj_mono_left (ro_take h)) (by xent))) hm

/-- A copy of a record given back to the chunks. -/
theorem sat_give {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {m : Mem 64} (he : P ⊢ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)) (hm : m ⊨ P) : m ⊨ ROCells R ∗ Q :=
  Satisfies.mono (SepProp.entails_trans he (SepProp.entails_trans (by xent) (sepConj_mono_left (ro_give h)))) hm

/-- An owned word list split at `n` words. -/
theorem words_split (a : BitVec 64) (ws : List (BitVec 64)) (n : Nat) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take n) ∗ ((a + BitVec.ofNat 64 (8 * (ws.take n).length)) ↦₆₄* ws.drop n) := by
  conv => lhs; rw [← List.take_append_drop n ws]
  exact WordList.words_append a _ _

/-- The OUTS words before entry `j` and from entry `j` on (16 bytes an entry) are the whole list. -/
theorem ow_join (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : 2 * j ≤ ws.length) :
    ((b ↦₆₄* ws.take (2 * j)) ∗ ((b + BitVec.ofNat 64 (16 * j)) ↦₆₄* ws.drop (2 * j))) = (b ↦₆₄* ws) := by
  rw [words_split b ws (2 * j), List.length_take, Nat.min_eq_left h, show 8 * (2 * j) = 16 * j by lia]

/-- One OUTS entry moves from the rest to the done part. -/
theorem ow_step (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : 2 * j + 2 ≤ ws.length) :
    ((b ↦₆₄* ws.take (2 * j)) ∗ ((b + BitVec.ofNat 64 (16 * j)) ↦₆₄* ws.drop (2 * j))) =
      ((b ↦₆₄* ws.take (2 * (j + 1))) ∗ ((b + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄* ws.drop (2 * (j + 1)))) := by
  have e : b + BitVec.ofNat 64 (16 * j) + 16#64 = b + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  rw [e, ow_join b ws j (by lia), ow_join b ws (j + 1) (by lia)]

/-- `ow_step` with the rest of the assertion. -/
theorem ow_step' (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : 2 * j + 2 ≤ ws.length) (Q : SepProp) :
    ((b ↦₆₄* ws.take (2 * j)) ∗ (((b + BitVec.ofNat 64 (16 * j)) ↦₆₄* ws.drop (2 * j)) ∗ Q)) =
      ((b ↦₆₄* ws.take (2 * (j + 1))) ∗
        (((b + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄* ws.drop (2 * (j + 1))) ∗ Q)) := by
  rw [← sepConj_assoc, ow_step b ws j h, sepConj_assoc]

/-! ## The NCTX view, opened -/

section Nctx

variable [XHost]

def NcFacts (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : Prop :=
  cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
      ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
      ctx.formers.length = ctx.names.length ∧ holes.length = ctx.names.length ∧
      (cw.getD 3 0#64).toNat = ctx.lps.length ∧ (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
      cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ cw.getD 10 0#64 = 0#64 ∧ RdOK C 88

def NcRest (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : SepProp :=
  HsRO (cw.getD 4 0#64) ctx.params ∗ Nest.NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
    HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) holes

/-- The NCTX view at the words `cw`: the words, `NC_LPS` (a counted list), the rest. -/
def NcBody (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : SepProp :=
  (C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗ NcRest ctx holes cw

theorem nctx_eq (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) :
    Nest.NctxFix C ctx holes = ∃∗ cw : List (BitVec 64), ⌜NcFacts C ctx holes cw⌝ ∗ NcBody C ctx holes cw := rfl

/-- Opening the NCTX view in the memory assertion of a WP goal. -/
theorem wpS_nctx {C : BitVec 64} {ctx : NestCtx} {holes : List Handle} {P Q : SepProp}
    {p : Program} {Qp : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (he : P ⊢ Nest.NctxFix C ctx holes ∗ Q)
    (hw : ∀ cw, NcFacts C ctx holes cw → wpS p Qp E s (SepProp.Satisfies (NcBody C ctx holes cw ∗ Q))) :
    wpS p Qp E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono he hm
  rw [nctx_eq, sepExists_sepConj] at h1
  obtain ⟨hh, ⟨cw, hx⟩, hk⟩ := h1
  simp only [] at hx
  rw [sepConj_assoc, pure_sepConj] at hx
  exact hw cw hx.1 m ⟨hh, hx.2, hk⟩

/-- Closing the NCTX view. -/
theorem nctx_close {C : BitVec 64} {ctx : NestCtx} {holes : List Handle} {cw : List (BitVec 64)}
    (hf : NcFacts C ctx holes cw) : NcBody C ctx holes cw ⊢ Nest.NctxFix C ctx holes := by
  rw [nctx_eq]
  exact SepProp.entails_trans (pure_intro hf) (sepExists_intro (P := fun cw => ⌜NcFacts C ctx holes cw⌝ ∗
    NcBody C ctx holes cw) cw)

/-- A copy of a record of the chunks taken into the memory assertion of a WP goal. -/
theorem wpS_take {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {p : Program} {Qp : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (he : P ⊢ ROCells R ∗ Q) (hw : wpS p Qp E s (SepProp.Satisfies ((a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)))) :
    wpS p Qp E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => sat_take h he hm) hw

/-- A pure fact taken out of the memory assertion of a WP goal. -/
theorem wpS_pure {φ : Prop} {P Q : SepProp}
    {p : Program} {Qp : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (he : P ⊢ ⌜φ⌝ ∗ Q) (hw : φ → wpS p Qp E s (SepProp.Satisfies Q)) :
    wpS p Qp E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hφ, hq⟩ := sat_pure he hm
  exact hw hφ m hq

end Nctx

theorem sat_conv {P Q A B : SepProp} {m : Mem 64} (he : P ⊢ A ∗ Q) (hab : A ⊢ B) (hm : m ⊨ P) : m ⊨ B ∗ Q :=
  Satisfies.mono (SepProp.entails_trans he (sepConj_mono_left hab)) hm

/-- Every part but `R` dropped into `anyHeap`. -/
theorem sat_any {P R X : SepProp} {m : Mem 64} (he : P ⊢ R ∗ X) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono he hm
  rw [sepConj_comm] at h1
  exact ConLecheX86.Prove.F7.any_frame h1

theorem ibList_nil (L : BitVec 64) : IbList L [] = emp := rfl

/-- Every part of a callee's frame but `R` dropped into `anyHeap`. -/
theorem sat_drop {F R X : SepProp} {m : Mem 64} (he : F ⊢ R ∗ X) (hm : m ⊨ anyHeap ∗ F) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right he) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact ConLecheX86.Prove.F7.any_frame h1

/-! ## The model: the groups' walk is the flat walk -/

section Model

variable (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (isProp : Bool)

end Model

theorem flat_len {α β : Type} : ∀ (css : List (List α)) (oss : List (List β)), css.length = oss.length →
    (∀ i (h1 : i < css.length) (h2 : i < oss.length), css[i].length = oss[i].length) →
    css.flatten.length = oss.flatten.length
  | [], [], _, _ => rfl
  | cs :: css, os :: oss, hl, hg => by
      have h0 : cs.length = os.length := hg 0 (by simp) (by simp)
      rw [List.flatten_cons, List.flatten_cons, List.length_append, List.length_append, h0,
        flat_len css oss (by simpa using hl) (fun i h1 h2 => hg (i + 1) (by simp; lia) (by simp; lia))]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-! ## The cuts -/

section Proof

variable [XHost] (T : TierI)

end Proof

end ConLecheX86.Prove.F11.G2.AbsSorts
