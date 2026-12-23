import ConLecheX86.Prove.F11.G4T.NSpec
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G4T.Code.IbClassFieldsOf
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.Prove.F11.G4T.MinorSlotSpec
import ConLecheX86.Prove.F11.G4T.FieldsOfRokLend
import ConLecheX86.Pilot.WordArrays
import X86WP.Loop.Tactic
import X86WP.Heap.Lend
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.FieldsOf

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.Code.IbClassFieldsOf (code code_eq_text)
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.viewFVarTy_apply ExprOpsAux.tagV)

/-! ## The model, one field at a time -/

section Model

variable {I : IndCtx RState}

/-- `fvarTypeD` on a live node: its annotation at an `fvar`, else the node; the state unchanged. -/
def fvTy (v : NodeE) (f : Handle) : Handle :=
  match v with
  | .fvar _ ty => ty
  | _ => f

theorem fvarTypeD_run {σ : RState} {f : Handle} {v : NodeE} (hv : (I.store σ).viewE? f = some v) :
    @fvarTypeD RState I f σ = .ok (fvTy v f, σ) := by
  have e1 : @fvarTypeD RState I f σ = ((@tagOf RState I f) σ) >>= fun p =>
      (if p.1 == ETag.fvar then do
        match ← @viewFVarTy RState I f with
        | none => failDanglingE
        | some ty => pure ty
      else pure f : AM RState Handle) p.2 := rfl
  rw [e1, @ExprOpsAux.tagOf_apply RState I, hv]
  cases v with
  | fvar i ty =>
    show ((@viewFVarTy RState I f σ) >>= fun p => (match p.1 with
      | none => failDanglingE
      | some ty => pure ty : AM RState Handle) p.2) = _
    rw [@ExprOpsAux.viewFVarTy_apply RState I, hv]; rfl
  | _ => rfl

/-- The hits of field `i` among the first `j` pairs. -/
abbrev hitsJ (ihs : List (Nat × Nat)) (i j : Nat) : List (Nat × Nat) := (ihs.take j).filter (·.1 == i)

theorem hitsJ_succ (ihs : List (Nat × Nat)) (i j : Nat) (hj : j < ihs.length) :
    hitsJ ihs i (j + 1) = hitsJ ihs i j ++ (if ihs[j].1 == i then [ihs[j]] else []) := by
  unfold hitsJ
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]

/-- An ordinary field. -/
theorem cf_ord {p : BlockShape} {ihs : List (Nat × Nat)} {i : Nat} {f : Handle} {fs : List Handle}
    {σ0 σ1 σ2 : RState} {w : Handle} {rest : List ClassField}
    (hw : @fvarTypeD RState I f σ0 = .ok (w, σ0))
    (ho : @nestOcc RState I p.memberNames 0 0 w σ0 = .ok (false, σ1))
    (hh : (ihs.filter (·.1 == i)).length = 0)
    (hr : @classFieldsOf RState I p ihs (i + 1) fs σ1 = .ok (rest, σ2)) :
    @classFieldsOf RState I p ihs i (f :: fs) σ0 = .ok (.ordinary :: rest, σ2) := by
  unfold classFieldsOf
  rw [RM.bind_ok hw, RM.bind_ok ho]
  simp only [hh, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [RM.bind_ok hr]
  rfl

/-- A recursive field. -/
theorem cf_rec {p : BlockShape} {ihs : List (Nat × Nat)} {i : Nat} {f : Handle} {fs : List Handle}
    {σ0 σ1 σ2 σ3 : RState} {w r : Handle} {bs : List Handle} {rest : List ClassField}
    (hw : @fvarTypeD RState I f σ0 = .ok (w, σ0))
    (ho : @nestOcc RState I p.memberNames 0 0 w σ0 = .ok (true, σ1))
    (hh : (ihs.filter (·.1 == i)).length = 1)
    (hb : @piBinders RState I coreWalkFuel w σ1 = .ok ((bs, r), σ2))
    (hr : @classFieldsOf RState I p ihs (i + 1) fs σ2 = .ok (rest, σ3)) :
    @classFieldsOf RState I p ihs i (f :: fs) σ0 =
      .ok (.recursive ((ihs.filter (·.1 == i)).getD 0 default).2 bs.length :: rest, σ3) := by
  unfold classFieldsOf
  rw [RM.bind_ok hw, RM.bind_ok ho]
  simp only [hh, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.and_self]
  rw [RM.bind_ok hb]
  dsimp only
  rw [RM.bind_ok hr]
  rfl

def Prefix (p : BlockShape) (ihs : List (Nat × Nat)) (fvs : List Handle) (σ0 : RState) (i : Nat)
    (ks : List ClassField) (σ : RState) : Prop :=
  ∀ rest σ', @classFieldsOf RState I p ihs i (fvs.drop i) σ = .ok (rest, σ') →
    @classFieldsOf RState I p ihs 0 fvs σ0 = .ok (ks ++ rest, σ')

theorem prefix_zero (p : BlockShape) (ihs : List (Nat × Nat)) (fvs : List Handle) (σ0 : RState) :
    @Prefix I p ihs fvs σ0 0 [] σ0 := fun _ _ h => by simpa using h

theorem prefix_step {p : BlockShape} {ihs : List (Nat × Nat)} {fvs : List Handle} {σ0 σ σ' : RState} {i : Nat}
    {ks : List ClassField} (c : ClassField) (hi : i < fvs.length) (hP : @Prefix I p ihs fvs σ0 i ks σ)
    (hstep : ∀ rest σ'', @classFieldsOf RState I p ihs (i + 1) (fvs.drop (i + 1)) σ' = .ok (rest, σ'') →
      @classFieldsOf RState I p ihs i (fvs[i] :: fvs.drop (i + 1)) σ = .ok (c :: rest, σ'')) :
    @Prefix I p ihs fvs σ0 (i + 1) (ks ++ [c]) σ' := by
  intro rest σ'' h
  have := hP (c :: rest) σ'' (by rw [List.drop_eq_getElem_cons hi]; exact hstep rest σ'' h)
  simpa using this

theorem prefix_done {p : BlockShape} {ihs : List (Nat × Nat)} {fvs : List Handle} {σ0 σ : RState}
    {ks : List ClassField} (hP : @Prefix I p ihs fvs σ0 fvs.length ks σ) :
    @classFieldsOf RState I p ihs 0 fvs σ0 = .ok (ks, σ) := by
  have := hP [] σ (by rw [List.drop_length]; rfl)
  simpa using this

/-- `piBinders` keeps at most `fuel` binders. -/
theorem piBinders_len : ∀ (fuel : Nat) {h : Handle} {σ σ' : RState} {bs : List Handle} {r : Handle},
    @piBinders RState I fuel h σ = .ok ((bs, r), σ') → bs.length ≤ fuel
  | 0, _, _, _, _, _, hr => nomatch hr
  | fuel + 1, h, σ, σ', bs, r, hr => by
    have e1 : @piBinders RState I (fuel + 1) h σ = ((@tagOf RState I h) σ) >>= fun p =>
        (if p.1 == ETag.forallE then do
          match ← @viewBind RState I h with
          | none => failDanglingE
          | some (ty, b) => do
            let (bs, e) ← @piBinders RState I fuel b
            pure (ty :: bs, e)
        else pure ([], h) : AM RState (List Handle × Handle)) p.2 := rfl
    rw [e1] at hr
    rcases ht : (@tagOf RState I h) σ with _ | ⟨tg, σa⟩
    · rw [ht] at hr; exact nomatch hr
    rw [ht] at hr
    change (if tg == ETag.forallE then _ else _ : AM RState (List Handle × Handle)) σa = _ at hr
    split at hr
    · change ((@viewBind RState I h) σa >>= fun p => (match p.1 with
          | none => failDanglingE
          | some (ty, b) => (do
            let (bs, e) ← @piBinders RState I fuel b
            pure (ty :: bs, e) : AM RState (List Handle × Handle))) p.2) = _ at hr
      rcases hv : (@viewBind RState I h) σa with _ | ⟨ob, σb⟩
      · rw [hv] at hr; exact nomatch hr
      rw [hv] at hr
      change (match ob with
          | none => failDanglingE
          | some (ty, b) => (do
            let (bs, e) ← @piBinders RState I fuel b
            pure (ty :: bs, e) : AM RState (List Handle × Handle))) σb = _ at hr
      rcases ob with _ | ⟨ty, b⟩
      · exact nomatch hr
      change ((@piBinders RState I fuel b) σb >>= fun p => (pure (ty :: p.1.1, p.1.2) : AM RState _) p.2) = _ at hr
      rcases hb : (@piBinders RState I fuel b) σb with _ | ⟨⟨bs', r'⟩, σc⟩
      · rw [hb] at hr; exact nomatch hr
      rw [hb] at hr
      have := piBinders_len fuel hb
      change Except.ok ((ty :: bs', r'), σc) = _ at hr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr
      rw [← hr.1.1]
      simp only [List.length_cons]; omega
    · simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
      rw [← hr.1.1]; simp

end Model

/-! ## Frame and memory tools -/

/-- An existential of the memory assertion, opened. -/
theorem wpS_sat_ex [XHost] {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

/-- A pure fact of the memory assertion, taken out. -/
theorem wpS_sat_pure [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- A give-up's memory: the frame `R` beside anything. -/
theorem end_any' {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem callEntry_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_r15' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r15 = s.regs.r15 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; omega
  · have := h.le2; omega
  · have := h.al_top; omega

/-- The room's access facts at a higher top. -/
theorem roomAcc_up [XHost] {S t l : BitVec 64} {n : Nat} (h : IbRoomAcc S t l) (hn : t.toNat + n ≤ l.toNat) :
    IbRoomAcc S (t + BitVec.ofNat 64 n) l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  have hl := l.isLt
  have e : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e]
  have := h4.sub n (l.toNat - t.toNat - n) (by omega)
  rwa [show l.toNat - t.toNat - n = l.toNat - (t.toNat + n) by omega] at this

/-- The low half of a word, zero-extended, as a number. -/
theorem lo_toNat (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0))).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := Nat.mod_lt w.toNat (show 0 < 2 ^ 32 by decide)
  omega

theorem round8_ge' (n : Nat) : n ≤ round8 n := by unfold round8; omega

theorem split4' {a : BitVec 64} {n : Nat} (h4 : 4 ≤ n) (hn : n ≤ 2 ^ 64) :
    memRegion a n = memRegion a 4 ∗ memRegion (a + 4#64) (n - 4) := by
  have := memRegion_split a 4 (n - 4) (by omega)
  rwa [show 4 + (n - 4) = n by omega] at this

theorem nat_le3' {a b : Nat} (h : a + 3 ≤ b) : a + 3 ≤ b := h

theorem nat_lt' {a b : Nat} (h : a < b) : a < b := h

/-! ## Memory reshaping at the return -/

theorem pts32_memRegion' (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

theorem words32_memRegion' : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, h => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at h; omega)]
    exact SepProp.sepConj_mono (pts32_memRegion' a v)
      (words32_memRegion' vs (a + 4#64) (by simp only [List.length_cons] at h; omega))

/-- A part `A` of the assertion weakened to `B`. -/
theorem sat_swap {m : Mem 64} {P A B Q : SepProp} (hm : m ⊨ P) (he : P ⊢ A ∗ Q) (hab : A ⊢ B) : m ⊨ B ∗ Q :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (SepProp.sepConj_mono_left hab)) hm

/-- Twelve words as their bytes. -/
theorem pts12_mr (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64) :
    ((a0 ↦₆₄ v0) ∗ (a1 ↦₆₄ v1) ∗ (a2 ↦₆₄ v2) ∗ (a3 ↦₆₄ v3) ∗ (a4 ↦₆₄ v4) ∗ (a5 ↦₆₄ v5) ∗ (a6 ↦₆₄ v6) ∗
      (a7 ↦₆₄ v7) ∗ (a8 ↦₆₄ v8) ∗ (a9 ↦₆₄ v9) ∗ (a10 ↦₆₄ v10) ∗ (a11 ↦₆₄ v11)) ⊢
    (memRegion a0 8 ∗ memRegion a1 8 ∗ memRegion a2 8 ∗ memRegion a3 8 ∗ memRegion a4 8 ∗ memRegion a5 8 ∗
      memRegion a6 8 ∗ memRegion a7 8 ∗ memRegion a8 8 ∗ memRegion a9 8 ∗ memRegion a10 8 ∗ memRegion a11 8) := by
  repeat (first | exact pointsTo64_memRegion _ _ | refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) ?_)

syntax "xcallK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallK $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The cuts -/

section Cuts

variable [XHost] (T : TierI)

end Cuts

/-! ## Tools of the ih scan and the KIND writes -/

theorem ihWords_cons (q : Nat × Nat) (r : List (Nat × Nat)) :
    MinorSlot.ihWords (q :: r) = BitVec.ofNat 32 q.1 :: BitVec.ofNat 32 q.2 :: MinorSlot.ihWords r := by
  obtain ⟨f, c⟩ := q; rfl

theorem ihWords_append (xs ys : List (Nat × Nat)) :
    MinorSlot.ihWords (xs ++ ys) = MinorSlot.ihWords xs ++ MinorSlot.ihWords ys := by
  induction xs with
  | nil => rfl
  | cons q xs ih => rw [List.cons_append, ihWords_cons, ihWords_cons, ih]; rfl

theorem ihWords_length (xs : List (Nat × Nat)) : (MinorSlot.ihWords xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons q xs ih => rw [ihWords_cons, List.length_cons, List.length_cons, ih, List.length_cons]; omega

/-- The ih pairs around pair `j` (its two cells at `A + 8j` and `A + 8j + 4`). -/
theorem ih_split (A : BitVec 64) (ihs : List (Nat × Nat)) (j : Nat) (hj : j < ihs.length) :
    (A ↦₃₂ᵣ* MinorSlot.ihWords ihs) =
      (A ↦₃₂ᵣ* MinorSlot.ihWords (ihs.take j)) ∗
        ((A + BitVec.ofNat 64 (8 * j)) ↦₃₂ᵣ BitVec.ofNat 32 (ihs[j]).1) ∗
        ((A + BitVec.ofNat 64 (8 * j) + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 (ihs[j]).2) ∗
        ((A + BitVec.ofNat 64 (8 * j) + 4#64 + 4#64) ↦₃₂ᵣ* MinorSlot.ihWords (ihs.drop (j + 1))) := by
  conv => lhs; rw [← List.take_append_drop j ihs]
  rw [ihWords_append, ConLecheX86.Prove.F9.words32RO_append, List.drop_eq_getElem_cons hj, ihWords_cons,
    ConLecheX86.Prove.F9.pointsToWords32RO_cons, ConLecheX86.Prove.F9.pointsToWords32RO_cons, ihWords_length,
    List.length_take, Nat.min_eq_left (Nat.le_of_lt hj), show 4 * (2 * j) = 8 * j by omega]

/-- One more KIND word, as its two halves. -/
theorem kinds_snoc (rt : BitVec 64) (ks : List ClassField) (c : ClassField) :
    X86WP.Heap.pointsToWords32 rt (Env.Halves.halves ((ks ++ [c]).map kindWord)) =
      X86WP.Heap.pointsToWords32 rt (Env.Halves.halves (ks.map kindWord)) ∗
        ((rt + BitVec.ofNat 64 (8 * ks.length)) ↦₃₂ (kindWord c).extractLsb' 0 32) ∗
        ((rt + BitVec.ofNat 64 (8 * ks.length) + 4#64) ↦₃₂ (kindWord c).extractLsb' 32 32) := by
  rw [List.map_append, Env.Halves.halves_append, X86WP.Heap.WordList.words32_append, Env.Halves.length_halves,
    List.length_map, show 4 * (2 * ks.length) = 8 * ks.length by omega]
  simp only [List.map_cons, List.map_nil, Env.Halves.halves, X86WP.Heap.pointsToWords32_cons,
    X86WP.Heap.pointsToWords32_nil, SepProp.sepConj_emp]

theorem kind_ord_lo : (kindWord .ordinary).extractLsb' 0 32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq; simp [kindWord]

theorem kind_ord_hi : (kindWord .ordinary).extractLsb' 32 32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq; simp [kindWord]

/-- A recursive field's KIND word as its two halves. -/
theorem kindWord_rec {c n : Nat} (hc : c + 1 < 2 ^ 32) (hn : n < 2 ^ 32) :
    kindWord (.recursive c n) = BitVec.ofNat 32 n ++ BitVec.ofNat 32 (c + 1) := by
  have hx : c + 1 + n * 2 ^ 32 < 2 ^ 64 := by
    have h1 : c + 1 + n * 2 ^ 32 < (n + 1) * 2 ^ 32 := by rw [Nat.succ_mul]; omega
    have h2 : (n + 1) * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hn
    exact Nat.lt_of_lt_of_le h1 h2
  apply BitVec.eq_of_toNat_eq
  rw [Env.Halves.append_toNat]
  simp only [kindWord, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hn]

theorem kind_rec_lo {c n : Nat} (hc : c + 1 < 2 ^ 32) (hn : n < 2 ^ 32) :
    (kindWord (.recursive c n)).extractLsb' 0 32 = BitVec.ofNat 32 (c + 1) := by
  rw [kindWord_rec hc hn, Env.Halves.extract_lo]

theorem kind_rec_hi {c n : Nat} (hc : c + 1 < 2 ^ 32) (hn : n < 2 ^ 32) :
    (kindWord (.recursive c n)).extractLsb' 32 32 = BitVec.ofNat 32 n := by
  rw [kindWord_rec hc hn, Env.Halves.extract_hi]

theorem hitsJ_all (ihs : List (Nat × Nat)) (i : Nat) : hitsJ ihs i ihs.length = ihs.filter (·.1 == i) := by
  simp [hitsJ]

theorem hitsJ_hit (ihs : List (Nat × Nat)) (i j : Nat) (hj : j < ihs.length) (he : (ihs[j]).1 = i) :
    hitsJ ihs i (j + 1) = hitsJ ihs i j ++ [ihs[j]] := by
  rw [hitsJ_succ ihs i j hj]; simp [he]

theorem hitsJ_miss (ihs : List (Nat × Nat)) (i j : Nat) (hj : j < ihs.length) (he : (ihs[j]).1 ≠ i) :
    hitsJ ihs i (j + 1) = hitsJ ihs i j := by
  rw [hitsJ_succ ihs i j hj]; simp [he]

theorem getD0_snoc {α : Type} (l : List α) (x d : α) (h : l.length ≠ 0) : (l ++ [x]).getD 0 d = l.getD 0 d := by
  cases l with
  | nil => exact absurd rfl h
  | cons y l => rfl

theorem roomAcc_mono [XHost] {S t t' l : BitVec 64} (h : IbRoomAcc S t l) (h1 : t.toNat ≤ t'.toNat)
    (h2 : t'.toNat ≤ l.toNat) : IbRoomAcc S t' l := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨a1, a2, a3, ?_⟩
  have := a4.sub (t'.toNat - t.toNat) (l.toNat - t'.toNat) (by omega)
  have e : t + BitVec.ofNat 64 (t'.toNat - t.toNat) = t' := by
    apply BitVec.eq_of_toNat_eq
    have := t'.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := t'.toNat - t.toNat) (by omega)]
    omega
  rwa [e] at this

/-- The room's tail grows over a list `ib_pi_binders` made and its pad. -/
theorem tail_grow {X top : BitVec 64} {bs : List Handle} (hX : X.toNat ≤ top.toNat)
    (htop : top.toNat + round8 (4 * bs.length) < 2 ^ 64) :
    memRegion X (top.toNat - X.toNat) ∗ IbList top (G0.cells32 bs) ∗
        memRegion (top + BitVec.ofNat 64 (4 * bs.length)) (round8 (4 * bs.length) - 4 * bs.length) ⊢
      memRegion X ((top + BitVec.ofNat 64 (round8 (4 * bs.length))).toNat - X.toNat) := by
  have h4 := round8_ge' (4 * bs.length)
  have e1 : (top + BitVec.ofNat 64 (round8 (4 * bs.length))).toNat - X.toNat =
      (top.toNat - X.toNat) + (4 * bs.length + (round8 (4 * bs.length) - 4 * bs.length)) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := round8 (4 * bs.length)) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hXl := X.isLt
  rw [e1, memRegion_split X (top.toNat - X.toNat) (4 * bs.length + (round8 (4 * bs.length) - 4 * bs.length))
    (by omega)]
  have e2 : X + BitVec.ofNat 64 (top.toNat - X.toNat) = top := by
    apply BitVec.eq_of_toNat_eq
    have := top.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := top.toNat - X.toNat) (by omega)]
    omega
  rw [e2, memRegion_split top (4 * bs.length) (round8 (4 * bs.length) - 4 * bs.length) (by omega)]
  refine SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_)
  have := words32_memRegion' (G0.cells32 bs) top (by simp only [G0.cells32, List.length_map]; omega)
  simp only [G0.cells32, List.length_map] at this
  exact this

/-! ## The regions -/

section Regions

variable [XHost] (T : TierI)

end Regions

section RegionsW

variable [XHost] (T : TierI)

end RegionsW

end ConLecheX86.Prove.F11.G4T.FieldsOf
