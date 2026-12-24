import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Pilot.WordArrays
import X86WP.Loop.Tactic
import X86WP.Heap.Lend
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.DmatchSpec
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.CrestIpwOwn
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.MajorNfs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.MajorNfs

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs (code)
open ConLecheX86.WordArrays (wordsRO_splitB)

/-! ## The model, one cell at a time -/

/-- The model on a list of cells (the function's model is this at `a.es`). -/
noncomputable def tm (T : TierI) (a : Args) (fe : EnvV) (l : List NestCtorNf) : RM (List NestCtorNf) :=
  @targetMajorNfsF2 RState T.I a.mode fe a.p a.fts a.M.pfvs a.M.lvls a.M.ds a.M.ctors l

/-- The class match of cell `e`, as the model calls it. -/
def tcmA (a : Args) (e : NestCtorNf) (edsA : BitVec 64) : ConLecheX86.Prove.F11.TargetClassMatch.Args :=
  ⟨a.mode, a.p, a.lv, a.pA, a.hdr, a.mw, a.ftA, a.fts, a.mA, a.M, e.lvls, edsA, e.ds⟩

/-- A cell none of whose class's constructors it records: the answer does not change. -/
theorem tm_skip {T : TierI} {a : Args} {fe : EnvV} {l : List NestCtorNf} {e : NestCtorNf} {σ0 σi : RState}
    {rest : List NestCtorNf} (h : tm T a fe l σ0 = .ok (rest, σi))
    (hany : a.M.ctors.any (·.1.name == e.ctor) = false) : tm T a fe (e :: l) σ0 = .ok (rest, σi) := by
  show (do let rest ← tm T a fe l; _) σ0 = _
  rw [RM.bind_ok h]
  simp only [hany]
  rfl

/-- A cell of a constructor of the class: the class match decides. -/
theorem tm_match {T : TierI} {a : Args} {fe : EnvV} {l : List NestCtorNf} {e : NestCtorNf} {σ0 σi σj : RState}
    {rest : List NestCtorNf} {b : Bool} {edsA : BitVec 64} (h : tm T a fe l σ0 = .ok (rest, σi))
    (hany : a.M.ctors.any (·.1.name == e.ctor) = true)
    (hc : ConLecheX86.F2.Prove.F11.TargetClassMatch.model T (tcmA a e edsA) fe σi = .ok (b, σj)) :
    tm T a fe (e :: l) σ0 = .ok (if b then e :: rest else rest, σj) := by
  show (do let rest ← tm T a fe l; _) σ0 = _
  rw [RM.bind_ok h]
  simp only [hany, ↓reduceIte]
  have hc' : @targetClassMatchF2 RState T.I a.mode fe a.p a.fts a.M.pfvs a.M.lvls a.M.ds e.lvls e.ds σi =
      .ok (b, σj) := hc
  rw [RM.bind_ok hc']
  cases b <;> rfl

/-- `any` over the constructors, by the index of the first hit. -/
theorem any_true {cs : List (CValH × Nat)} {c : Nat} {j : Nat} (hj : j < cs.length) (h : (cs[j]).1.name = c) :
    cs.any (·.1.name == c) = true := by
  rw [List.any_eq_true]; exact ⟨cs[j], List.getElem_mem hj, by simp [h]⟩

theorem any_false {cs : List (CValH × Nat)} {c : Nat} (h : ∀ j (hj : j < cs.length), (cs[j]).1.name ≠ c) :
    cs.any (·.1.name == c) = false := by
  rw [List.any_eq_false]
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  simpa using h j hj

/-! ## Read-only views may be held twice -/

theorem ROPlain.words32RO (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.F9.pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem ROPlain.hsRO [XHost] (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.words32RO _ _)

theorem ROPlain.nfsRO [XHost] (a : BitVec 64) (e : NestCtorNf) : ROPlain (NfsRO a e) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.hsRO _ _))

/-! ## The table's cells around cell `c` -/

theorem nfsCells_split [XHost] (as : List (BitVec 64)) (es : List NestCtorNf) (c : Nat) (hc : c < es.length)
    (hl : as.length = es.length) :
    nfsCellsRO as es = nfsCellsRO (as.take c) (es.take c) ∗ (NfsRO (as.getD c 0#64) es[c] ∗
      nfsCellsRO (as.drop (c + 1)) (es.drop (c + 1))) := by
  induction c generalizing as es with
  | zero =>
    match as, es, hc, hl with
    | [], [], hc, _ => exact absurd hc (Nat.not_lt_zero _)
    | [], _ :: _, _, hl => exact absurd hl (by simp)
    | _ :: _, [], hc, _ => exact absurd hc (Nat.not_lt_zero _)
    | a :: as, e :: es, _, _ =>
      simp only [nfsCellsRO, List.take_zero, List.getD_cons_zero, List.getElem_cons_zero, List.drop_succ_cons,
        List.drop_zero, emp_sepConj]
  | succ c ih =>
    match as, es, hc, hl with
    | [], [], hc, _ => exact absurd hc (Nat.not_lt_zero _)
    | [], _ :: _, _, hl => exact absurd hl (by simp)
    | _ :: _, [], hc, _ => exact absurd hc (Nat.not_lt_zero _)
    | a :: as, e :: es, hc, hl =>
      simp only [List.length_cons] at hc hl
      simp only [nfsCellsRO, List.take_succ_cons, List.getD_cons_succ, List.getElem_cons_succ, List.drop_succ_cons]
      rw [ih as es (by lia) (by lia), sepConj_assoc]

/-! ## The frame of seven words below the return address -/

theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h]
  have hs : ∀ (b : BitVec 64) (k : Nat), k + 8 ≤ 2 ^ 64 → memRegion b (8 + k) = memRegion b 8 ∗
      memRegion (b + BitVec.ofNat 64 8) k := fun b k hk => memRegion_split b 8 k (by lia)
  rw [show (56 : Nat) = 8 + 48 from rfl, hs _ 48 (by decide), show (48 : Nat) = 8 + 40 from rfl, hs _ 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, hs _ 32 (by decide), show (32 : Nat) = 8 + 24 from rfl, hs _ 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, hs _ 16 (by decide), show (16 : Nat) = 8 + 8 from rfl, hs _ 8 (by decide)]
  have e0 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) = r - 56#64 := rfl
  have e1 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  simp only [sepConj_assoc]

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

/-- A pure fact of one part of the memory assertion, read without changing the assertion. -/
theorem mn_pure_part {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P A A' R : SepProp} (he : P ⊢ A ∗ R) (hA : A ⊢ ⌜φ⌝ ∗ A')
    (h : φ → wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h2 : P ⊢ ⌜φ⌝ ∗ (A' ∗ R) := by
    rw [← sepConj_assoc]; exact entails_trans he (sepConj_mono_left hA)
  obtain ⟨_, hp, _⟩ := SepProp.Satisfies.mono h2 hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m hm

theorem wpS_sat_conv {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  exact h m (SepProp.Satisfies.mono he hm)

end

theorem callEntry_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- A give-up's memory: the frame `R` beside anything (after `F7.Whnf.end_any`). -/
theorem end_any' {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]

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

theorem frame7s {lo r : BitVec 64} (h : lo.toNat + 56 ≤ (r + 56#64).toNat) :
    memRegion lo ((r + 56#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗ (memRegion (r + 40#64) 8 ∗
        (memRegion (r + 48#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))))))) := by
  rw [frame7 h]
  have e1 : r + 56#64 - 56#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 56#64 - 48#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 56#64 - 40#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 56#64 - 32#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 56#64 - 24#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 56#64 - 16#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r + 56#64 - 8#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

/-- A word of the assertion seen as its eight bytes, any contents. -/
theorem sat_pts_mr {m : Mem 64} {P Q : SepProp} (a v : BitVec 64) (hm : m ⊨ P) (he : P ⊢ (a ↦₆₄ v) ∗ Q) :
    m ⊨ memRegion a 8 ∗ Q :=
  SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion a v)) (SepProp.Satisfies.mono he hm)

/-- The count of kept cells: `(top - r13) >> 3`. -/
theorem rdx_count {rt r13 : BitVec 64} {n r : Nat} (hrl : rt.toNat + 8 * n < 2 ^ 64) (hr : r ≤ n)
    (h13 : r13 = rt + BitVec.ofNat 64 (8 * (n - r))) :
    ((rt + BitVec.ofNat 64 (8 * n) - r13) >>> 3).toNat = r := by
  subst h13
  have h1 : (rt + BitVec.ofNat 64 (8 * n)).toNat = rt.toNat + 8 * n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * n) (by lia), Nat.mod_eq_of_lt hrl]
  have h2 : (rt + BitVec.ofNat 64 (8 * (n - r))).toNat = rt.toNat + 8 * (n - r) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * (n - r)) (by lia),
      Nat.mod_eq_of_lt (by lia)]
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, h1, h2, Nat.shiftRight_eq_div_pow]
  lia

/-! ## Closing the opened views again -/

section
variable [XHost]

theorem ent_conv {P A B Q : SepProp} (he : P ⊢ A ∗ Q) (hab : A ⊢ B) : P ⊢ B ∗ Q :=
  entails_trans he (sepConj_mono_left hab)

theorem sat_conv {m : Mem 64} {P A B Q : SepProp} (hm : m ⊨ P) (he : P ⊢ A ∗ Q) (hab : A ⊢ B) : m ⊨ B ∗ Q :=
  SepProp.Satisfies.mono (ent_conv he hab) hm

theorem close_cell {c : BitVec 64} {e : NestCtorNf} {nw : List (BitVec 64)} (hok : NfsOK e nw) (hrd : RdOK c 40) :
    ((c ↦₆₄ᵣ* nw) ∗ HsRO (nw.getD 2 0#64) e.ds) ⊢ NfsRO c e := by
  unfold NfsRO
  refine entails_trans ?_ (sepExists_intro nw)
  rw [pure_sepConj_of_true ⟨hok, hrd⟩]
  exact entails_refl _

theorem close_cs {C : BitVec 64} {cs : List (CValH × Nat)} {cw : List (BitVec 64)} (hrep : CsRep cs cw)
    (hrd : RdOK C (8 * cw.length)) : (C ↦₆₄ᵣ* cw) ⊢ CsRO C cs := by
  unfold CsRO
  refine entails_trans ?_ (sepExists_intro cw)
  rw [pure_sepConj_of_true ⟨hrep, fun _ _ => trivial, hrd⟩]
  exact entails_refl _

theorem close_tmaj {A : BitVec 64} {M : TargetMajor} {tm : List (BitVec 64)} (hok : TmOK M tm) (hrd : RdOK A 64) :
    ((A ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors ∗
      NfsTblRO (tmNfs tm) M.nfs) ⊢ TmajROw A M tm := by
  unfold TmajROw
  rw [pure_sepConj_of_true ⟨hok, hrd⟩]
  exact entails_refl _

/-! The class match's records are read-only plain, so the caller keeps a copy. -/

theorem mn_ro_hs (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

theorem mn_ro_cs (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (CsRO C cs Loc) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.pointsToWords64RO _ _)

theorem mn_ro_nfs (a : BitVec 64) (e : NestCtorNf) : ROPlain (NfsRO a e) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (mn_ro_hs _ _))

theorem mn_ro_nfsCells : ∀ (as : List (BitVec 64)) (es : List NestCtorNf), ROPlain (nfsCellsRO as es)
  | [], _ => ROPlain.emp
  | _ :: _, [] => ROPlain.emp
  | a :: as, e :: es => (mn_ro_nfs a e).sepConj (mn_ro_nfsCells as es)

theorem mn_ro_nfsTbl (T : BitVec 64) (es : List NestCtorNf) : ROPlain (NfsTblRO T es) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (mn_ro_nfsCells _ _))

theorem mn_ro_tmajw (a : BitVec 64) (M : TargetMajor) (tm : List (BitVec 64))
    (Loc : BitVec 64 → List Handle → Prop) : ROPlain (TmajROw a M tm Loc) :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj ((mn_ro_hs _ _).sepConj ((mn_ro_hs _ _).sepConj
    ((mn_ro_cs _ _ _).sepConj (mn_ro_nfsTbl _ _)))))

theorem mn_ro_shape (pA : BitVec 64) (hdr mw : List (BitVec 64)) : ROPlain (ShapeRO pA hdr mw) :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.pointsToWords64RO _ _))

/-- The SHAPE view's access facts (the class match's `xacc`). -/
theorem mn_shape_pure (pA : BitVec 64) (hdr mw : List (BitVec 64)) :
    ShapeRO pA hdr mw ⊢ ⌜RdOK pA (8 * hdr.length) ∧ RdOK (shMembers hdr) (8 * mw.length)⌝ ∗
      ((pA ↦₆₄ᵣ* hdr) ∗ (shMembers hdr ↦₆₄ᵣ* mw)) :=
  entails_refl _

theorem join_cells {as : List (BitVec 64)} {es : List NestCtorNf} {c : Nat} (hc : c < es.length)
    (hl : as.length = es.length) :
    (nfsCellsRO (as.take c) (es.take c) ∗ (NfsRO (as.getD c 0#64) es[c] ∗ nfsCellsRO (as.drop (c + 1)) (es.drop (c + 1))))
      ⊢ nfsCellsRO as es := by
  rw [← nfsCells_split as es c hc hl]; exact entails_refl _

/-- A read-only word array around entry `i`, at an address `r` given as `C + 8 i`. -/
theorem wordsRO_at {C r : BitVec 64} {ws : List (BitVec 64)} {i : Nat} (hi : i < ws.length)
    (hr : r = C + BitVec.ofNat 64 (8 * i)) :
    (C ↦₆₄ᵣ* ws) = (C ↦₆₄ᵣ* ws.take i) ∗ ((r ↦₆₄ᵣ ws.getD i 0#64) ∗ ((r + 8#64) ↦₆₄ᵣ* ws.drop (i + 1))) := by
  rw [ConLecheX86.WordArrays.wordsRO_split C ws i hi, ConLecheX86.WordArrays.ofNat_mul8, hr]

end

/-! ## Facts that the store's growth keeps -/

theorem ParamLvlsAt.ext {st st' : Store} {lps : List Handle} {lv : Handle} (hx : st.Ext st')
    (h : ConLecheX86.Prove.F11.G4T.ParamLvlsAt st lps lv) : ConLecheX86.Prove.F11.G4T.ParamLvlsAt st' lps lv := by
  obtain ⟨us, hl, hq, hv⟩ := h
  exact ⟨us, hl, fun q hq' => hx.node? (hq q hq'), hx.node? hv⟩

theorem AllLiveH.ext {st st' : Store} {hs : List Handle} (hx : st.Ext st') (h : ConLecheX86.Prove.F11.G4T.AllLiveH st hs) :
    ConLecheX86.Prove.F11.G4T.AllLiveH st' hs := fun x hx' => (h x hx').ext hx

theorem decodeLs_some_ext {st st' : Store} {l : Handle} (hx : st.Ext st') (h : (st.decodeLs l).isSome) :
    (st'.decodeLs l).isSome := by
  obtain ⟨us, hus⟩ := Option.isSome_iff_exists.mp h
  rw [ConLecheX86.Link.decodeLs_ext hx hus]; rfl

/-! ## The kept cells: a sublist of the table's (address, entry) pairs -/

/-- A skipped cell `i - 1`: the kept pairs stay a sublist of the table's from cell `i - 1` on. -/
theorem mn_sub_skip {as tas : List (BitVec 64)} {rest es : List NestCtorNf} {i : Nat} (hi : 0 < i)
    (hc : i - 1 < es.length) (hl : tas.length = es.length)
    (h : (as.zip rest).Sublist ((tas.drop i).zip (es.drop i))) :
    (as.zip rest).Sublist ((tas.drop (i - 1)).zip (es.drop (i - 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by lia⟩
  simp only [Nat.add_sub_cancel] at hc ⊢
  rw [List.drop_eq_getElem_cons (show j < tas.length by lia), List.drop_eq_getElem_cons hc, List.zip_cons_cons]
  exact h.cons _

/-- A kept cell `i - 1` (its address the table's word `i - 1`): the pair goes in front. -/
theorem mn_sub_keep {as tas : List (BitVec 64)} {rest es : List NestCtorNf} {i : Nat} (hi : 0 < i)
    (hc : i - 1 < es.length) (hl : tas.length = es.length)
    (h : (as.zip rest).Sublist ((tas.drop i).zip (es.drop i))) :
    ((tas.getD (i - 1) 0#64 :: as).zip (es[i - 1] :: rest)).Sublist ((tas.drop (i - 1)).zip (es.drop (i - 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by lia⟩
  simp only [Nat.add_sub_cancel] at hc ⊢
  have hj : j < tas.length := by lia
  rw [List.drop_eq_getElem_cons hj, List.drop_eq_getElem_cons hc, List.zip_cons_cons, List.zip_cons_cons,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact h.cons₂ _

/-! ## The cuts -/

variable [XHost] (T : TierI)

structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rest : List NestCtorNf
  as : List (BitVec 64)

inductive Cut (T : TierI) | entry | loop (g : G T) | any (g : G T) (j : Nat) (nw cw : List (BitVec 64))

/-- The room's top after the function's own allocation. -/
abbrev top8 (a : IArgs T Args) : BitVec 64 := a.rt + BitVec.ofNat 64 (8 * a.a.es.length)

/-- The facts of the loop head (registers and ghost) after the cells `es.drop g.i`. -/
def LoopRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    s.regs.rbx.toBitVec = a.a.pA ∧ s.regs.rbp.toBitVec = a.a.mA ∧
    s.regs.r13.toBitVec = a.rt + BitVec.ofNat 64 (8 * (a.a.es.length - g.rest.length)) ∧
    g.i ≤ a.a.es.length ∧ g.rest.length + g.i ≤ a.a.es.length ∧ g.as.length = g.rest.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (majorNfsC T nd).args a s0 ∧ (majorNfsC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    tm T a.a a.fe (a.a.es.drop g.i) a.σ = .ok (g.rest, g.σ) ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat + 8 * a.a.es.length ≤ a.rl.toNat ∧ IbRoomOK a.rb (top8 T a) a.rl ∧
    a.a.tas.length = a.a.es.length ∧ RdOK a.a.tA (8 * a.a.es.length) ∧
    (g.as.zip g.rest).Sublist ((a.a.tas.drop g.i).zip (a.a.es.drop g.i))

def AnyRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : G T) (j : Nat) (nw cw : List (BitVec 64)) :
    Prop :=
  0 < g.i ∧ s.regs.r12.toBitVec.toNat = g.i - 1 ∧ ∃ hc : g.i - 1 < a.a.es.length,
    s.regs.rdx.toBitVec = a.a.tas.getD (g.i - 1) 0#64 ∧ BitVec.setWidth 32 s.regs.rcx.toBitVec = lo32 nw 1 ∧
    s.regs.rsi.toBitVec = tmCtors a.a.tm + BitVec.ofNat 64 (8 * (3 * j)) ∧
    s.regs.rdi.toBitVec.toNat = a.a.M.ctors.length - j ∧ j ≤ a.a.M.ctors.length ∧
    (∀ j' (hj' : j' < a.a.M.ctors.length), j' < j → (a.a.M.ctors[j']).1.name ≠ (a.a.es[g.i - 1]).ctor) ∧
    NfsOK (a.a.es[g.i - 1]) nw ∧ RdOK (a.a.tas.getD (g.i - 1) 0#64) 40 ∧ TmOK a.a.M a.a.tm ∧ RdOK a.a.mA 64 ∧
    CsRep a.a.M.ctors cw ∧ RdOK (tmCtors a.a.tm) (8 * cw.length)

/-- The memory of the loop head: the seven frame words, the reduction state, the room at the function's top, the
argument records (the table opened at its words), the kept part of the room, the stack area, the frame. -/
def loopMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ top8 T a) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.a.tA) ∗ (s.regs.rsp.toBitVec ↦₆₄ a.a.ftA) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb (top8 T a) a.rl ∗
    ShapeRO a.a.pA a.a.hdr a.a.mw ∗ HsRO a.a.ftA a.a.fts ∗ TmajROw a.a.mA a.a.M a.a.tm ∗
    (a.a.tA ↦₆₄ᵣ* a.a.tas) ∗ nfsCellsRO a.a.tas a.a.es ∗
    memRegion a.rt (8 * (a.a.es.length - g.rest.length)) ∗ (s.regs.r13.toBitVec ↦₆₄* g.as) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def anyMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (nw cw : List (BitVec 64)) :
    SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ top8 T a) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.a.tA) ∗ (s.regs.rsp.toBitVec ↦₆₄ a.a.ftA) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb (top8 T a) a.rl ∗
    ShapeRO a.a.pA a.a.hdr a.a.mw ∗ HsRO a.a.ftA a.a.fts ∗
    (a.a.mA ↦₆₄ᵣ* a.a.tm) ∗ HsRO (tmDs a.a.tm) a.a.M.ds ∗ HsRO (tmPfvs a.a.tm) a.a.M.pfvs ∗
    (tmCtors a.a.tm ↦₆₄ᵣ* cw) ∗ NfsTblRO (tmNfs a.a.tm) a.a.M.nfs ∗
    (a.a.tA ↦₆₄ᵣ* a.a.tas) ∗ nfsCellsRO (a.a.tas.take (g.i - 1)) (a.a.es.take (g.i - 1)) ∗
    (a.a.tas.getD (g.i - 1) 0#64 ↦₆₄ᵣ* nw) ∗ HsRO (nw.getD 2 0#64) (a.a.es.getD (g.i - 1) default).ds ∗
    nfsCellsRO (a.a.tas.drop g.i) (a.a.es.drop g.i) ∗
    memRegion a.rt (8 * (a.a.es.length - g.rest.length)) ∗ (s.regs.r13.toBitVec ↦₆₄* g.as) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-! ## The result -/

end ConLecheX86.F2.Prove.F11.G4T.MajorNfs
