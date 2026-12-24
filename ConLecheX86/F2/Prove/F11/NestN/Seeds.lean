import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.Nest.Keeps158
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupKC
import ConLecheX86.F2.Prove.F11.NestN.SeedsCode
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.RfvPolicy
import X86WP.Loop.Tactic
import X86WP.Heap.Lend
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.NestN.Seeds
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestN

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix NsCells NsAcc nsOutR roomSpan_join roomSpan_of_mem KeyRO KeyPRO ProgRO HolesNRO)
open ConLecheX86.F2.Prove.F11.NestN.SeedsCode (code)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

/-! ## The model -/

section Model

variable (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)

/-- The fold step of `nestSeeds` (the fuel of a seed: the maximum of the parameters' walk fuels). -/
def fstep (a : Nat) (d : Handle) : AM RState Nat := do
  let w ← @whnfWalkFuel RState I d
  pure (max a w)

/-- What `nestSeeds` does with a seed after its fuel `f`: the instance type, the continuation, the rest. -/
noncomputable def restS (key : NestKey) (nPc : Nat) (rest : List (NestKey × Nat)) (ns : NestState) (f : Nat) :
    AM RState NestState := do
  let (_, cty) ← @nestInstTypeF2 RState I mode fe ctx (ctx.hiAt 0) key
  let (_, ns2) ← @nestContKeyF2 RState I mode fe ctx f [] 0 key.cname key.lvls key.ds nPc cty ns
  @nestSeedsF2 RState I mode fe ctx rest ns2

theorem seeds_cons (key : NestKey) (nPc : Nat) (rest : List (NestKey × Nat)) (ns : NestState) :
    @nestSeedsF2 RState I mode fe ctx ((key, nPc) :: rest) ns =
      (key.ds.foldlM (fstep I) fuelSlack >>= restS I mode fe ctx key nPc rest ns) := rfl

def OD (seeds : List (NestKey × Nat)) (ns0 : NestState) (σ0 : RState) (i : Nat) (nsi : NestState)
    (σi : RState) : Prop :=
  ∀ v σ', @nestSeedsF2 RState I mode fe ctx (seeds.drop i) nsi σi = .ok (v, σ') →
    @nestSeedsF2 RState I mode fe ctx seeds ns0 σ0 = .ok (v, σ')

/-- **What the inner loop has done after `j` parameters of seed `i`** (partial maximum `f`, state `σj`). -/
def ID (seeds : List (NestKey × Nat)) (ns0 : NestState) (σ0 : RState) (i : Nat) (key : NestKey) (nPc : Nat)
    (nsi : NestState) (j f : Nat) (σj : RState) : Prop :=
  ∀ v σ', ((key.ds.drop j).foldlM (fstep I) f >>= restS I mode fe ctx key nPc (seeds.drop (i + 1)) nsi) σj =
      .ok (v, σ') →
    @nestSeedsF2 RState I mode fe ctx seeds ns0 σ0 = .ok (v, σ')

variable {I mode fe ctx}

theorem OD.zero (seeds : List (NestKey × Nat)) (ns0 : NestState) (σ0 : RState) :
    OD I mode fe ctx seeds ns0 σ0 0 ns0 σ0 := by
  intro v σ' h; simpa using h

theorem OD.last {seeds : List (NestKey × Nat)} {ns0 : NestState} {σ0 : RState} {i : Nat} {nsi : NestState}
    {σi : RState} (hi : seeds.length ≤ i) (hd : OD I mode fe ctx seeds ns0 σ0 i nsi σi) :
    @nestSeedsF2 RState I mode fe ctx seeds ns0 σ0 = .ok (nsi, σi) := by
  apply hd
  rw [List.drop_eq_nil_of_le hi]
  rfl

theorem ID.start {seeds : List (NestKey × Nat)} {ns0 : NestState} {σ0 : RState} {i : Nat} {key : NestKey}
    {nPc : Nat} {nsi : NestState} {σi : RState} (hget : seeds[i]? = some (key, nPc))
    (hd : OD I mode fe ctx seeds ns0 σ0 i nsi σi) :
    ID I mode fe ctx seeds ns0 σ0 i key nPc nsi 0 fuelSlack σi := by
  intro v σ' h
  apply hd
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
  rw [List.drop_eq_getElem_cons hi, he, seeds_cons]
  simpa using h

theorem ID.step {seeds : List (NestKey × Nat)} {ns0 : NestState} {σ0 : RState} {i : Nat} {key : NestKey}
    {nPc : Nat} {nsi : NestState} {j f w : Nat} {σj σj' : RState} (hj : j < key.ds.length)
    (hd : ID I mode fe ctx seeds ns0 σ0 i key nPc nsi j f σj)
    (hw : @whnfWalkFuel RState I key.ds[j] σj = .ok (w, σj')) :
    ID I mode fe ctx seeds ns0 σ0 i key nPc nsi (j + 1) (max f w) σj' := by
  intro v σ' h
  apply hd
  have hs : (fstep I f key.ds[j]) σj = .ok (max f w, σj') := by
    unfold fstep
    rw [RM.bind_ok hw]
    rfl
  rw [List.drop_eq_getElem_cons hj, List.foldlM_cons, bind_assoc, RM.bind_ok hs]
  exact h

theorem ID.last {seeds : List (NestKey × Nat)} {ns0 : NestState} {σ0 : RState} {i : Nat} {key : NestKey}
    {nPc : Nat} {nsi : NestState} {j f : Nat} {σj : RState} (hj : key.ds.length ≤ j)
    (hd : ID I mode fe ctx seeds ns0 σ0 i key nPc nsi j f σj) :
    ∀ v σ', restS I mode fe ctx key nPc (seeds.drop (i + 1)) nsi f σj = .ok (v, σ') →
      @nestSeedsF2 RState I mode fe ctx seeds ns0 σ0 = .ok (v, σ') := by
  intro v σ' h
  apply hd
  rw [List.drop_eq_nil_of_le hj, List.foldlM_nil]
  exact h

theorem OD.next {seeds : List (NestKey × Nat)} {ns0 : NestState} {σ0 : RState} {i : Nat} {key : NestKey}
    {nPc : Nat} {nsi : NestState} {f : Nat} {σj σ1 σ2 : RState} {nI : Nat} {cty : Handle}
    {kind : NestFieldKind} {ns2 : NestState}
    (hd : ∀ v σ', restS I mode fe ctx key nPc (seeds.drop (i + 1)) nsi f σj = .ok (v, σ') →
      @nestSeedsF2 RState I mode fe ctx seeds ns0 σ0 = .ok (v, σ'))
    (h1 : @nestInstTypeF2 RState I mode fe ctx (ctx.hiAt 0) key σj = .ok ((nI, cty), σ1))
    (h2 : @nestContKeyF2 RState I mode fe ctx f [] 0 key.cname key.lvls key.ds nPc cty nsi σ1 =
      .ok ((kind, ns2), σ2)) :
    OD I mode fe ctx seeds ns0 σ0 (i + 1) ns2 σ2 := by
  intro v σ' h
  apply hd
  unfold restS
  rw [RM.bind_ok h1]
  dsimp only
  rw [RM.bind_ok h2]
  exact h

end Model

/-! ## Heap facts -/

section Heap

/-- `KeyLive` holds in every extension of the store. -/
theorem keyLive_ext {st st' : Store} (hx : st.Ext st') {key : NestKey} (h : KeyLive st key) :
    KeyLive st' key := by
  obtain ⟨⟨v, hv⟩, hl, hd⟩ := h
  refine ⟨⟨v, hx.node? hv⟩, ?_, fun d hd' => LiveE.ext hx (hd d hd')⟩
  obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.mp hl
  have : st'.lsLen? key.lvls = some n := by
    unfold Store.lsLen? Store.viewLs? Store.node? at *
    cases hn : st.nodes[key.lvls]? with
    | none => simp [hn] at hn'
    | some ent => rw [hx.nodes key.lvls ent hn]; simpa [hn] using hn'
  rw [this]; rfl

/-- **A part of the memory**: an assertion of the memory holds of every part of it it names. -/
theorem sat_drop {P Q J : SepProp} {m : Mem 64} (he : P ⊢ Q ∗ J) (hm : m ⊨ P) : m ⊨ Q := by
  obtain ⟨h, hh, hk⟩ := Satisfies.mono he hm
  obtain ⟨h₁, h₂, -, rfl, hq, -⟩ := hh
  exact ⟨h₁, hq, Heap.KMatches.union_left hk⟩

theorem ex_intro_pure {α : Type} {φ : α → Prop} {C : α → SepProp} (a : α) (h : φ a) :
    C a ⊢ ∃∗ x, ⌜φ x⌝ ∗ C x :=
  entails_trans (pure_intro h) (sepExists_intro (P := fun x => ⌜φ x⌝ ∗ C x) a)

variable [XHost]

/-- Opening an existential at the front of the memory. -/
theorem wpS_open_front {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : α → Prop} {C : α → SepProp} {G : SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (C a ∗ G))) :
    wpS p Q E s (Satisfies ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ G)) := by
  intro m hm
  obtain ⟨hh, ⟨h₁, h₂, hd, hu, ⟨a, ha⟩, hg⟩, hk⟩ := hm
  have ha' : φ a ∧ (C a).holds h₁ := by
    change (⌜φ a⌝ ∗ C a).holds h₁ at ha; rw [pure_sepConj] at ha; exact ha
  exact h a ha'.1 m ⟨hh, ⟨h₁, h₂, hd, hu, ha'.2, hg⟩, hk⟩

/-- **Opening a record of the memory** (`R0` unfolds to `∃∗ a, ⌜φ a⌝ ∗ C a`; `he` by `xent`). -/
theorem wpS_open_at {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P R0 F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (hR : R0 = ∃∗ a, ⌜φ a⌝ ∗ C a) (he : P ⊢ R0 ∗ F)
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (C a ∗ F))) : wpS p Q E s (Satisfies P) := by
  intro m hm
  have hm' := Satisfies.mono he hm
  rw [hR] at hm'
  exact wpS_open_front h m hm'

/-- **A pure fact out of the memory** (`he` by `xent`). -/
theorem wpS_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {φ : Prop} (he : P ⊢ ⌜φ⌝ ∗ F)
    (h : φ → wpS p Q E s (Satisfies F)) : wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := Satisfies.mono he hm
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- **A copy out of a record of the memory**. -/
theorem wpS_take {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P R0 F X J : SepProp} (hx : R0 ⊢ R0 ∗ (X ∗ J)) (he : P ⊢ R0 ∗ F)
    (h : wpS p Q E s (Satisfies (X ∗ (R0 ∗ F)))) : wpS p Q E s (Satisfies P) := by
  intro m hm
  refine h m (sat_drop (J := J) ?_ hm)
  refine entails_trans he (entails_trans (sepConj_mono_left hx) ?_)
  xent

/-- **A copy out of a record, opened.** -/
theorem wpS_take_open {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P R0 F J : SepProp} {φ : α → Prop} {C : α → SepProp}
    (hx : R0 ⊢ R0 ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ J)) (he : P ⊢ R0 ∗ F)
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (C a ∗ (R0 ∗ F)))) : wpS p Q E s (Satisfies P) :=
  wpS_take hx he (wpS_open_front h)

omit [XHost] in
theorem roP_w32 (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.F9.pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem roP_hs (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roP_w32 _ _)

theorem roP_key (A : BitVec 64) (k : NestKey) (n : Nat) : ROPlain (KeyPRO A k n) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (roP_hs _ _))

/-- A copy of a KEY. -/
theorem key_dup (A : BitVec 64) (k : NestKey) (n : Nat) : KeyPRO A k n ⊢ KeyPRO A k n ∗ (KeyPRO A k n ∗ emp) := by
  rw [sepConj_emp]; exact Lend.dup (roP_key A k n)

/-- A copy of a KEY, its words and parameters' list in the open. -/
theorem key_open (A : BitVec 64) (k : NestKey) (n : Nat) :
    KeyPRO A k n ⊢ KeyPRO A k n ∗ ((∃∗ kw : List (BitVec 64),
      ⌜(kw.length = 3 ∧ (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧
        (lo32 kw 2).toNat = k.ds.length ∧ RdOK A 24) ∧ (hi32 kw 2).toNat = n⌝ ∗
      ((A ↦₆₄ᵣ* kw) ∗ HsRO (kw.getD 1 0#64) k.ds)) ∗ emp) :=
  key_dup A k n

theorem seedsAt_take : ∀ (A : BitVec 64) (ss : List (NestKey × Nat)) (i : Nat) (hi : i < ss.length),
    SeedsAt A ss ⊢ SeedsAt A ss ∗ KeyPRO (A + BitVec.ofNat 64 (24 * i)) (ss[i]).1 (ss[i]).2
  | _, [], _, hi => absurd hi (by simp)
  | A, s :: ss, 0, _ => by
    simp only [SeedsAt, Nat.mul_zero, List.getElem_cons_zero]
    rw [show A + BitVec.ofNat 64 0 = A by simp]
    refine entails_trans (sepConj_mono_left (Lend.dup (roP_key A s.1 s.2))) ?_
    xent
  | A, s :: ss, i + 1, hi => by
    simp only [SeedsAt, List.getElem_cons_succ]
    have ih := seedsAt_take (A + 24#64) ss i (by simp at hi; lia)
    rw [show A + 24#64 + BitVec.ofNat 64 (24 * i) = A + BitVec.ofNat 64 (24 * (i + 1)) by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia] at ih
    refine entails_trans (sepConj_mono_right ih) ?_
    xent

/-- The address of seed `i`'s KEY. -/
abbrev keyAt (Q : BitVec 64) (i : Nat) : BitVec 64 := Q + 8#64 + BitVec.ofNat 64 (24 * i)

theorem seeds_key {Q : BitVec 64} {seeds : List (NestKey × Nat)} {i : Nat} {key : NestKey} {nPc : Nat}
    (hget : seeds[i]? = some (key, nPc)) :
    SeedsRO Q seeds ⊢ SeedsRO Q seeds ∗ (KeyPRO (keyAt Q i) key nPc ∗ emp) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
  rw [sepConj_emp]
  unfold SeedsRO
  refine sepExists_elim fun w => pure_elim fun hw => ?_
  have ht := seedsAt_take (Q + 8#64) seeds i hi
  rw [he] at ht
  refine entails_trans (sepConj_mono_right ht) ?_
  refine entails_trans ?_ (sepConj_mono_left (ex_intro_pure (C := fun w => (Q ↦₆₄ᵣ w) ∗ SeedsAt (Q + 8#64) seeds)
    w hw))
  try dsimp only
  xent

theorem seeds_count {Q Y : BitVec 64} (seeds : List (NestKey × Nat)) (hY : Y = Q) :
    SeedsRO Q seeds ⊢ SeedsRO Q seeds ∗
      ((∃∗ w : BitVec 64, ⌜w.toNat = seeds.length ∧ RdOK Y 8⌝ ∗ (Y ↦₆₄ᵣ w)) ∗ anyHeap) := by
  subst hY
  unfold SeedsRO
  refine sepExists_elim fun w => pure_elim fun hw => ?_
  refine entails_trans (sepConj_mono_left (Lend.dup (ROPlain.pointsTo64RO Y w))) ?_
  refine entails_trans ?_ (sepConj_mono (ex_intro_pure (C := fun w => (Y ↦₆₄ᵣ w) ∗ SeedsAt (Y + 8#64) seeds)
    w hw) (sepConj_mono_left (ex_intro_pure (C := fun w => (Y ↦₆₄ᵣ w)) w hw)))
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (entails_anyHeap emp)))
  try dsimp only
  xent

/-- The NCTX facts the text reads (`NC_K`, `NC_NP`). -/
def NF (ctx : NestCtx) (Y : BitVec 64) (cw : List (BitVec 64)) : Prop :=
  cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧ RdOK Y 88

theorem nctx_words {X Y : BitVec 64} (ctx : NestCtx) (holes : List Handle) (hY : Y = X) :
    NctxFix X ctx holes ⊢ NctxFix X ctx holes ∗ ((∃∗ cw, ⌜NF ctx Y cw⌝ ∗ (Y ↦₆₄ᵣ* cw)) ∗ emp) := by
  subst hY
  rw [sepConj_emp]
  unfold NctxFix
  refine sepExists_elim fun cw => pure_elim fun hc => ?_
  refine entails_trans (sepConj_mono_left (Lend.dup (ROPlain.pointsToWords64RO Y cw))) ?_
  refine entails_trans ?_ (sepConj_mono (ex_intro_pure cw hc)
    (ex_intro_pure (φ := NF ctx Y) (C := fun cw => (Y ↦₆₄ᵣ* cw)) cw ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2⟩))
  try dsimp only
  xent

theorem nctx_prog {X : BitVec 64} (ctx : NestCtx) (holes : List Handle) :
    NctxFix X ctx holes ⊢ NctxFix X ctx holes ∗ (ProgRO (X + 80#64) [] ∗ anyHeap) := by
  unfold NctxFix
  refine sepExists_elim fun cw => pure_elim fun hc => ?_
  obtain ⟨hl, -, -, -, -, -, -, -, -, -, -, h10, hrd⟩ := id hc
  have hsp := wordsRO_split X cw 10
  have hd : cw.drop 10 = [0#64] := by
    rw [List.drop_eq_getElem_cons (by lia), List.drop_eq_nil_of_le (by lia)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some] at h10
    rw [h10]
  rw [hd, List.length_take, Nat.min_eq_left (by lia), pointsToWords64RO_cons, pointsToWords64RO_nil,
    sepConj_emp, show X + BitVec.ofNat 64 (8 * 10) = X + 80#64 from rfl] at hsp
  have hP : ((X + 80#64) ↦₆₄ᵣ 0#64) ⊢ ProgRO (X + 80#64) [] := by
    unfold ProgRO
    refine entails_trans ?_ (ex_intro_pure (C := fun w => ((X + 80#64) ↦₆₄ᵣ w) ∗ HolesNRO (X + 80#64 + 8#64) [])
      (0#64) ⟨rfl, hrd.sub 80 8 (by lia)⟩)
    simp only [HolesNRO, sepConj_emp]
    exact entails_refl _
  have hs2 : (X ↦₆₄ᵣ* cw) ⊢ (X ↦₆₄ᵣ* cw.take 10) ∗ ((X + 80#64) ↦₆₄ᵣ 0#64) := by
    rw [hsp]; exact entails_refl _
  refine entails_trans (sepConj_mono_left (entails_trans (Lend.dup (ROPlain.pointsToWords64RO X cw))
    (sepConj_mono_right hs2))) ?_
  refine entails_trans ?_ (sepConj_mono (ex_intro_pure cw hc)
    (sepConj_mono hP (entails_anyHeap (X ↦₆₄ᵣ* cw.take 10))))
  try dsimp only
  xent

end Heap

/-! ## The frame -/

/-- The top 8 bytes of a stack area. -/
theorem split8 {lo r q : BitVec 64} (hq : r = q + 8#64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion q 8 ∗ memRegion lo (q.toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e1 : r - BitVec.ofNat 64 8 = q := by rw [hq]; exact BitVec.add_sub_cancel _ _
  have e2 : r.toNat - 8 = q.toNat := by
    have hr := r.isLt
    have : q = r - 8#64 := by rw [hq]; exact (BitVec.add_sub_cancel _ _).symm
    rw [this, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  rw [e1, e2]

/-- **The frame of the entry**: the 5 words below `r` (four pushes, the slot), the area below them. -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  have hk : ∀ c : Nat, c ≤ 40 → (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
    intro c hc; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [split8 (q := r - 8#64) (BitVec.sub_add_cancel _ _).symm (by lia)]
  rw [split8 (q := r - 16#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 8 (by lia)]; lia)]
  rw [split8 (q := r - 24#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 16 (by lia)]; lia)]
  rw [split8 (q := r - 32#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 24 (by lia)]; lia)]
  rw [split8 (q := r - 40#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 32 (by lia)]; lia)]

/-- **The frame at the return**, from the loop's `rsp` `p` (the entry's `p + 40`). -/
theorem frame5s {lo p : BitVec 64} (h : lo.toNat + 40 ≤ (p + 40#64).toNat) :
    memRegion lo ((p + 40#64).toNat - lo.toNat) = memRegion (p + 32#64) 8 ∗ (memRegion (p + 24#64) 8 ∗
      (memRegion (p + 16#64) 8 ∗ (memRegion (p + 8#64) 8 ∗ (memRegion p 8 ∗
        memRegion lo (p.toNat - lo.toNat))))) := by
  rw [frame5 h]
  have e1 : p + 40#64 - 8#64 = p + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : p + 40#64 - 16#64 = p + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : p + 40#64 - 24#64 = p + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : p + 40#64 - 32#64 = p + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : p + 40#64 - 40#64 = p := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

theorem ext_trans {a b c : Store} (h1 : a.Ext b) (h2 : b.Ext c) : a.Ext c :=
  ⟨fun h e he => h2.nodes h e (h1.nodes h e he), Nat.le_trans h1.top h2.top, h2.cap.trans h1.cap, h2.ctx.trans h1.ctx⟩

theorem ext_refl (a : Store) : a.Ext a := ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩

/-! ## The cuts -/

variable [XHost] (T : TierI)

abbrev seedsI : Contract (IArgs T SdA) := F2.Prove.F11.Nest.seedsKC T

/-- The ghost of the outer head after `i` seeds: the model state, the image, the fuel word, the room's top, the
nest state. -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  ns : NestState

structure H where
  i : Nat
  key : NestKey
  nPc : Nat
  j : Nat
  f : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  ns : NestState
  kw : List (BitVec 64)
  vs : List (BitVec 32)

inductive Cut (T : TierI) | entry | seed (g : G T) | ds (h : H T) | inst (h : H T)

/-- What every loop cut keeps: the frame's place, `rbx = X`, the saved and kept registers, the entry's facts. -/
def Comm (a : IArgs T SdA) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rbx.toBitVec = a.a.X ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (seedsC T).args a s0 ∧ (seedsC T).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ a.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat

/-- The model state's facts at a cut. -/
def Rep (a : IArgs T SdA) (σ : RState) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) (ns : NestState) : Prop :=
  KRep T.V a.fe x σ ∧ IGeom T a.x x ∧ KAcc T.V a.S a.B x ∧ a.σ.store.Ext σ.store ∧ φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ.store a.x.img x.img ∧
    a.rt.toNat ≤ rt.toNat ∧ IbRoomOK a.rb rt a.rl ∧ Nest.NsRoomOK ns rt ∧ x.env = a.x.env

def SeedRegs (a : IArgs T SdA) (t s : MachineData) (g : G T) : Prop :=
  Comm T a t s ∧ s.regs.rbp.toBitVec = keyAt a.a.Q g.i ∧
    s.regs.r12.toBitVec.toNat = a.a.seeds.length - g.i ∧ g.i ≤ a.a.seeds.length ∧
    OD T.I a.a.mode a.fe a.a.ctx a.a.seeds a.a.ns a.σ g.i g.ns g.σ ∧ Rep T a g.σ g.x g.φ g.rt g.ns

/-- `KeyPRO`'s facts of the words `kw`. -/
abbrev KPF (A : BitVec 64) (k : NestKey) (nPc : Nat) (kw : List (BitVec 64)) : Prop :=
  (kw.length = 3 ∧ (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧
    (lo32 kw 2).toNat = k.ds.length ∧ RdOK A 24) ∧ (hi32 kw 2).toNat = nPc

def DsRegs (a : IArgs T SdA) (t s : MachineData) (h : H T) : Prop :=
  Comm T a t s ∧ s.regs.rbp.toBitVec = keyAt a.a.Q h.i ∧
    s.regs.r12.toBitVec.toNat = a.a.seeds.length - h.i ∧ h.i < a.a.seeds.length ∧
    a.a.seeds[h.i]? = some (h.key, h.nPc) ∧ s.regs.r13.toBitVec.toNat = h.f ∧ h.j ≤ h.key.ds.length ∧
    KPF (keyAt a.a.Q h.i) h.key h.nPc h.kw ∧
    (h.vs.map BitVec.toNat = h.key.ds ∧ RdOK (h.kw.getD 1 0#64) (4 * h.vs.length)) ∧
    ID T.I a.a.mode a.fe a.a.ctx a.a.seeds a.a.ns a.σ h.i h.key h.nPc h.ns h.j h.f h.σ ∧
    Rep T a h.σ h.x h.φ h.rt h.ns

/-- The saved registers and the return cell, from the loop's `rsp` `r`. -/
def FrameW (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec)

def SeedMem (a : IArgs T SdA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  FrameW ra t s.regs.rsp.toBitVec ∗ memRegion s.regs.rsp.toBitVec 8 ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    NctxFix a.a.X a.a.ctx a.a.holes ∗ SeedsRO a.a.Q a.a.seeds ∗ NsCells a.a.X g.ns ∗
    RoomBytes a.rt (g.rt.toNat - a.rt.toNat) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def DsMem (a : IArgs T SdA) (R : SepProp) (ra : Int64) (t s : MachineData) (h : H T) : SepProp :=
  FrameW ra t s.regs.rsp.toBitVec ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 h.j) ∗
    KCells T.V a.S a.B h.x ∗ KnotWords a.S a.lim h.φ false ∗ IbRoom a.S a.rb h.rt a.rl ∗
    NctxFix a.a.X a.a.ctx a.a.holes ∗ SeedsRO a.a.Q a.a.seeds ∗ NsCells a.a.X h.ns ∗
    KeyPRO (keyAt a.a.Q h.i) h.key h.nPc ∗ (keyAt a.a.Q h.i ↦₆₄ᵣ* h.kw) ∗ (h.kw.getD 1 0#64 ↦₃₂ᵣ* h.vs) ∗
    RoomBytes a.rt (h.rt.toNat - a.rt.toNat) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def InstMem (a : IArgs T SdA) (R : SepProp) (ra : Int64) (t s : MachineData) (h : H T) : SepProp :=
  FrameW ra t s.regs.rsp.toBitVec ∗ memRegion s.regs.rsp.toBitVec 8 ∗
    KCells T.V a.S a.B h.x ∗ KnotWords a.S a.lim h.φ false ∗ IbRoom a.S a.rb h.rt a.rl ∗
    NctxFix a.a.X a.a.ctx a.a.holes ∗ SeedsRO a.a.Q a.a.seeds ∗ NsCells a.a.X h.ns ∗
    KeyPRO (keyAt a.a.Q h.i) h.key h.nPc ∗
    RoomBytes a.rt (h.rt.toNat - a.rt.toNat) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (a : IArgs T SdA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_nest_seeds" | .seed _ => "ib_nest_seeds__seed" | .ds _ => "ib_nest_seeds__ds"
    | .inst _ => "ib_nest_seeds__inst"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (seedsC T).args a s ∧ (seedsC T).acc a s
    | .seed g => fun s => SeedRegs T a t s g
    | .ds h => fun s => DsRegs T a t s h
    | .inst h => fun s => DsRegs T a t s h ∧ h.key.ds.length ≤ h.j
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((seedsC T).pre a t.noMem ∗ R))
    | .seed g => fun s => SepProp.Satisfies (SeedMem T a R ra t s g)
    | .ds h => fun s => SepProp.Satisfies (DsMem T a R ra t s h)
    | .inst h => fun s => SepProp.Satisfies (InstMem T a R ra t s h)
  meas
    | .entry => fun _ => (a.a.seeds.length + 1) * 8589934592
    | .seed g => fun _ => (a.a.seeds.length - g.i) * 8589934592 + 4294967298
    | .ds h => fun _ => (a.a.seeds.length - h.i) * 8589934592 + (h.key.ds.length - h.j) + 1
    | .inst h => fun _ => (a.a.seeds.length - h.i) * 8589934592

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
syntax "sdrop " term : tactic
macro_rules
  | `(tactic| sdrop $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | with_reducible exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (a : IArgs T SdA) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts T a R ra t).Region ((seedsI T).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hlive, hnp, -⟩, hrep, hφ, hlim, hneed, hroom⟩, -, hnsr⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hka.1.1
  simp only [seedsC, seedsSig]
  delta ibWC ibC MachineData.noMem
  dsimp only
  simp only [KnotWords, LimitCell]
  rw [show a.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [h14], ← hsp]
  refine wpS_take_open (seeds_count (Y := s.regs.rsi.toBitVec) a.a.seeds hsi) (by xent) (fun w ⟨hw1, hw2⟩ => ?_)
  xstep 3
  ·
    xend
    refine ConLecheX86.F2.Prove.F11.ibKWC.out_end (sig := seedsSig) (m := fun x fe => @nestSeedsF2 RState T.I x.mode fe x.ctx x.seeds x.ns) T
      GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept ?_
    simp only [← sepConj_assoc] at hm
    exact any_frame hm
  rename_i hg
  have hg' : a.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by simpa [BitVec.ult] using hg
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  rw [frame5 h40]
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := id hsaved
  xcut (.seed ⟨0, a.σ, a.x, a.φ, a.rt, a.a.ns⟩)
  · refine ⟨⟨?_, hdi, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal,
      by rw [← hsp]; lia⟩, ?_, ?_, Nat.zero_le _, OD.zero _ _ _,
      ⟨hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ext_refl _, Nat.le_refl _,
        ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, Nat.le_refl _, hroom, hnsr, rfl⟩⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
      rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
    · show s.regs.rsi.toBitVec + 8#64 = a.a.Q + 8#64 + BitVec.ofNat 64 (24 * 0)
      rw [hsi]; simp
    · show w.toNat = _
      lia
  · simp only [SeedMem, FrameW, KnotWords, LimitCell]
    have e1 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    have e2 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e3 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e4 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e5 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, e2, e3, e4, e5]
    rw [hbx, hbp, h12, h13, show s.regs.r14.toBitVec + 56#64 = a.S + 56#64 by rw [h14]] at hm
    simp only [Nat.sub_self, roomBytes_zero, SepProp.emp_sepConj]
    exact sat_drop (by xent) hm
  · lia

omit [XHost] in
/-- What `movl 8j(%r), %e..` leaves in the register, as a number: `lo32`. -/
theorem zext_lo32 (ws : List (BitVec 64)) (j : Nat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD j 0#64 >>> 0))).toNat = (lo32 ws j).toNat := by
  simp only [lo32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_zero]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

omit [XHost] in
theorem getD_ds {l : List (BitVec 32)} {d : List Nat} (e : l.map BitVec.toNat = d) {j : Nat}
    (hj : j < d.length) : (BitVec.setWidth 64 (l.getD j 0#32)).toNat = d[j] := by
  subst e
  have hj' : j < l.length := by simpa using hj
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (l.getD j 0#32).isLt (by decide))]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_map]

/-- **The return** from the loop's frame (`rsp` back to the entry's plus 8), at the state of the outer head
`g` (every seed done). -/
theorem ret_out {a : IArgs T SdA} {R : SepProp} {ra : Int64} {t s st : MachineData} {g : G T}
    (htsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64)
    (hslack : a.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat)
    (hrun : @nestSeedsF2 RState T.I a.a.mode a.fe a.a.ctx a.a.seeds a.a.ns a.σ = .ok (g.ns, g.σ))
    (hrep : Rep T a g.σ g.x g.φ g.rt g.ns)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : st.dmem ⊨ (FrameW ra t s.regs.rsp.toBitVec ∗ memRegion s.regs.rsp.toBitVec 8 ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        NctxFix a.a.X a.a.ctx a.a.holes ∗ SeedsRO a.a.Q a.a.seeds ∗ NsCells a.a.X g.ns ∗
        RoomBytes a.rt (g.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) :
    (seedsI T).Outcome 0 a R ra t ⟨st, ra⟩ := by
  obtain ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hnsr, henv⟩ := hrep
  refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret T g.ns g.σ g.x g.φ g.rt ?_ hdf hsaved hkept
    ⟨hrun, trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ henv ?_
  · rw [hrsp, htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hle : a.lo.toNat + 40 ≤ (s.regs.rsp.toBitVec + 40#64).toNat := by
    rw [← htsp]; unfold cStackSlack at hslack; lia
  simp only [seedsSig, nsOutR]
  rw [sepConj_comm _ ⌜_⌝, pure_sepConj_of_true hnsr, htsp, frame5s (lo := a.lo) (p := s.regs.rsp.toBitVec) hle]
  simp only [FrameW] at hm
  xsep hm

set_option maxHeartbeats 4000000 in
theorem r_seed {k : Nat} (hk : XInfixAt code k) (a : IArgs T SdA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) : (cuts T a R ra t).Region ((seedsI T).Outcome 0 a R ra t) (.seed g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hslack⟩, hrbp, hr12, hin,
    hod, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hnsr, henv⟩ := hpre
  obtain ⟨-, hra, hxa, harea⟩ := id hacc
  rw [hs0] at harea
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by unfold cStackSlack at hslack; lia)
  rw [hts] at hsr hsw
  simp only [SeedMem, FrameW]
  by_cases hlt : g.i < a.a.seeds.length
  · obtain ⟨⟨key, nPc⟩, hget⟩ : ∃ p, a.a.seeds[g.i]? = some p := ⟨_, List.getElem?_eq_getElem hlt⟩
    refine wpS_take (seeds_key hget) (by xent) ?_
    refine wpS_take_open (key_open _ key nPc) (by xent) (fun kw hkw => ?_)
    refine wpS_open_at (R0 := HsRO (kw.getD 1 0#64) key.ds) rfl (by xent) (fun vs hvs => ?_)
    xrun hk
    ·
      xcut (.ds ⟨g.i, key, nPc, 0, fuelSlack, g.σ, g.x, g.φ, g.rt, g.ns, kw, vs⟩)
      · exact ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hslack⟩, hrbp, hr12, hlt,
          hget, rfl, Nat.zero_le _, hkw, hvs, ID.start hget hod,
          ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hnsr, henv⟩⟩
      · simp only [DsMem, FrameW]
        exact sat_drop (by xent) hm
      · have h32 := (lo32 kw 2).isLt
        have hd := hkw.1.2.2.2.1
        show (a.a.seeds.length - g.i) * 8589934592 + (key.ds.length - 0) + 1 <
          (a.a.seeds.length - g.i) * 8589934592 + 4294967298
        lia
    ·
      exfalso
      rename_i hz
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at this
      lia
  · have hin' : g.i = a.a.seeds.length := by lia
    have hz : s.regs.r12.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr12]; simp; lia)
    xrun hk
    xend
    exact ret_out T htsp hslack (OD.last (by lia) hod) ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hnsr, henv⟩
      rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept hm

set_option maxHeartbeats 4000000 in
theorem r_ds {k : Nat} (hk : XInfixAt code k) (n1 : Nat) (hn1 : n1 + 64 ≤ cStackSlack)
    (hwf : (walkFuelK T n1).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (a : IArgs T SdA) (R : SepProp) (ra : Int64) (t : MachineData) (h : H T) :
    (cuts T a R ra t).Region ((seedsI T).Outcome 0 a R ra t) (.ds h) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hslack⟩, hrbp, hr12, hin,
    hget, hr13, hj, ⟨⟨hkl, hkc, hkv, hkd, hkr⟩, hkn⟩, ⟨hvs, hvr⟩, hid, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
    hnsr, henv⟩ := hpre
  obtain ⟨-, hra, hxa, harea⟩ := id hacc
  rw [hs0] at harea
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by unfold cStackSlack at hslack; lia)
  rw [hts] at hsr hsw
  have hkr' : RdOK s.regs.rbp.toBitVec 24 := hrbp ▸ hkr
  simp only [DsMem, FrameW]
  rw [show (keyAt a.a.Q h.i ↦₆₄ᵣ* h.kw) = (s.regs.rbp.toBitVec ↦₆₄ᵣ* h.kw) by rw [hrbp]]
  obtain ⟨⟨-, -, ⟨-, -, hlive, -, -⟩, -, hφt, hlim, -, -⟩, -, -⟩ := id hargs
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    unfold cStackSlack at hslack
    lia
  have h32 := (lo32 h.kw 2).isLt
  have hj64 : (BitVec.ofNat 64 h.j).toNat = h.j := by rw [BitVec.toNat_ofNat]; lia
  by_cases hjl : h.j < h.key.ds.length
  · have hvl : h.vs.length = h.key.ds.length := by rw [← hvs, List.length_map]
    have hjv : (BitVec.ofNat 64 h.j).toNat < h.vs.length := by lia
    rw [words32RO_splitB (h.kw.getD 1 0#64) (BitVec.ofNat 64 h.j) h.vs hjv]
    have hvr' : RdOK (h.kw.getD 1 0#64) (4 * h.vs.length) := hvr
    xrun hk
    ·
      exfalso
      rename_i hge
      simp only [BitVec.ult, decide_eq_false_iff_not, zext_lo32, hkd, hj64] at hge
      lia
    ·
      have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
        have := harea.below (n := 48) (by unfold cStackSlack at hslack; lia)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          at this
      have hkl' := keyLive_ext hext (hlive _ (List.mem_of_getElem? hget))
      have hdj : (BitVec.setWidth 64 (h.vs.getD (BitVec.ofNat 64 h.j).toNat 0#32)).toNat = h.key.ds[h.j] := by
        rw [hj64]; exact getD_ds hvs hjl
      xcallK hwf with (⟨a.S, a.B, a.fe, h.x, h.σ, h.φ, false, a.lo, a.lim, ⟨h.key.ds[h.j]⟩⟩ : KArgs T.V WFA)
        (frame := F1)
      case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs => exact ⟨hdj, hkl'.2.2 _ (List.getElem_mem hjl)⟩
      case hrep => exact hrep
      case hn => exact Nat.le_trans hφ hφt
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlim
      case hneed =>
        show a.lo.toNat + n1 + 8 ≤ s.regs.rsp.toBitVec.toNat
        unfold cStackSlack at hslack hn1; lia
      case hacc => exact hka
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · sdrop hm'
      case hret =>
        intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        have hr1 : s1.regs.rax.toBitVec.toNat = v := hres1
        have hj1 : BitVec.ofNat 64 h.j + 1#64 = BitVec.ofNat 64 (h.j + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hj64]
          simp only [BitVec.toNat_ofNat]
          all_goals lia
        xrun hk
        xcut (.ds ⟨h.i, h.key, h.nPc, h.j + 1, max h.f v, σ1, x1, φ1, h.rt, h.ns, h.kw, h.vs⟩)
        · refine ⟨⟨htsp, hrbx, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
            hslack⟩, hrbp, hr12, hin, hget, ?_, (show h.j + 1 ≤ h.key.ds.length by lia), ⟨⟨hkl, hkc, hkv, hkd, hkr⟩, hkn⟩, ⟨hvs, hvr⟩,
            ID.step hjl hid hm1, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hka.of_geom hgeo1,
            ext_trans hext hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt, hroom, hnsr,
            (F2.Prove.F11.Nest.env_eq_of_kgeom T hgeo1).trans henv⟩
          show (if s.regs.r13.toBitVec.ult s1.regs.rax.toBitVec = true then s1.regs.rax.toBitVec
            else s.regs.r13.toBitVec).toNat = max h.f v
          split
          · rename_i hc
            simp only [BitVec.ult, decide_eq_true_eq] at hc
            lia
          · rename_i hc
            simp only [BitVec.ult, decide_eq_true_eq] at hc
            lia
        · rw [← words32RO_splitB (h.kw.getD 1 0#64) (BitVec.ofNat 64 h.j) h.vs hjv, hj1, hrbp] at hm
          simp only [DsMem, FrameW]
          exact sat_drop (by xent) hm
        · show _ < _
          lia
  · xstep 6
    ·
      have hjd : h.key.ds.length ≤ h.j := by lia
      xcut (.inst h)
      · exact ⟨⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hslack⟩, hrbp, hr12, hin,
          hget, hr13, hj, ⟨⟨hkl, hkc, hkv, hkd, hkr⟩, hkn⟩, ⟨hvs, hvr⟩, hid, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
          hnsr, henv⟩, hjd⟩
      · simp only [InstMem, FrameW]
        exact sat_drop (by xent) hm
      · show _ < _
        lia
    ·
      exfalso
      rename_i hlt'
      simp only [BitVec.ult, decide_eq_true_eq, zext_lo32, hkd, hj64] at hlt'
      lia

set_option maxHeartbeats 4000000 in
theorem r_inst {k : Nat} (hk : XInfixAt code k) (n2 n3 : Nat) (hn2 : n2 + 64 ≤ cStackSlack)
    (hn3 : n3 + 64 ≤ cStackSlack)
    (hit : ∀ mode, (ConLecheX86.F2.Prove.F11.Nest.instTypeKC T mode n2).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type"))
    (hck : (Nest.nckC T n3).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key"))
    (a : IArgs T SdA) (R : SepProp) (ra : Int64) (t : MachineData) (h : H T) :
    (cuts T a R ra t).Region ((seedsI T).Outcome 0 a R ra t) (.inst h) := by
  xenter hk
  obtain ⟨⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hslack⟩, hrbp, hr12, hin,
    hget, hr13, hj, ⟨⟨hkl, hkc, hkv, hkd, hkr⟩, hkn⟩, ⟨hvs, hvr⟩, hid, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
    hnsr, henv⟩, hjd⟩ := hpre
  obtain ⟨-, hra, hxa, harea⟩ := id hacc
  rw [hs0] at harea
  obtain ⟨⟨-, -, ⟨-, -, hlive, hnp, hsort, hfv0⟩, -, hφt, hlim, -, -⟩, hrb0, -⟩ := id hargs
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by unfold cStackSlack at hslack; lia)
  rw [hts] at hsr hsw
  simp only [InstMem, FrameW]
  refine wpS_take_open (nctx_words a.a.ctx a.a.holes (Y := s.regs.rbx.toBitVec) hrbx) (by xent)
    (fun cw hcw => ?_)
  obtain ⟨hcl, hc0, hc0', hcr⟩ := hcw
  refine wpS_take (key_dup (keyAt a.a.Q h.i) h.key h.nPc) (by xent) ?_
  refine wpS_take (nctx_prog a.a.ctx a.a.holes) (by xent) ?_
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    unfold cStackSlack at hslack
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by unfold cStackSlack at hslack; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hkl' := keyLive_ext hext (hlive _ (List.mem_of_getElem? hget))
  have hcw0 : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = a.a.ctx.hiAt 0 := by
    have e1 := zext_lo32 cw 0
    have e2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = (hi32 cw 0).toNat := by
      simp only [hi32, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    rw [BitVec.toNat_add, e1, e2, hc0, hc0']
    unfold NestCtx.hiAt
    lia
  have hracc : IbRoomAcc a.S h.rt a.rl := hra.mono hrt hroom.le2
  xrun hk
  refine wpS_callIE T (F := ?F1) (by xtgt) (hit a.a.mode)
      (⟨a.S, a.B, a.fe, h.x, h.σ, h.φ, a.lo, a.lim, a.rb, h.rt, a.rl,
        ⟨a.a.X, a.a.ctx, a.a.holes, a.a.ctx.hiAt 0, keyAt a.a.Q h.i, h.key, true, h.nPc⟩⟩ : IArgs T Nest.IT)
      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret
      ?hend
  case hxargs => trivial
  case hmem =>
    simp only [IAt, Nest.itSig, Nest.keyIn_true]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    exact ⟨hrbx, hcw0, by show a.a.ctx.hiAt 0 < 2 ^ 64; rw [← hcw0]; exact BitVec.isLt _, hrbp, hkl'.1, hkl'.2.1, hkl'.2.2, Leaf.LiveL.ext hext hsort⟩
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed =>
    show a.lo.toNat + n2 + 8 ≤ s.regs.rsp.toBitVec.toNat
    unfold cStackSlack at hslack hn2; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hracc
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · sdrop hm'
  case hret =>
    rintro s1 ⟨nI, cty⟩ σ1 x1 φ1 rt1 hm1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    obtain ⟨hv1, -, hv2, hv3⟩ := hres1
    simp only [IAt, Nest.itSig, Nest.keyIn_true]
    xrun hk
    have hr9 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)).toNat = cty := by
      rw [BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.setWidth 32 s1.regs.rdx.toBitVec).isLt (by decide))]
      exact hv2
    refine wpS_callKWC T (F := ?F2) (by xtgt) hck
      (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
        ⟨a.a.mode, a.a.X, a.a.ctx, a.a.holes, a.a.X + 80#64, [], h.f, 0, keyAt a.a.Q h.i, h.key, h.nPc, cty,
          h.ns⟩⟩ : IArgs T Nest.NKA)
      ?hmem2 ?h14b ?h15b ?hregs2 ?hrep2 ?htop2 ?hlo2 ?hneed2 ?hroom2 ?hw2 ?hacc2 ?hracc2 ?hxacc2 ?harea2 ?hal2
      ?hdf2 ?hret2 ?hend2
    case hmem2 =>
      simp only [IAt, Nest.nkSig]
      xent
    case h14b => rw [h14]; exact hS
    case h15b => rw [h15]; exact hB
    case hregs2 =>
      have hkl1 := keyLive_ext hext1 hkl'
      have hcn32 : h.key.cname < 2 ^ 32 := by
        obtain ⟨v, hv⟩ := hkl1.1
        exact (handle_bounds hrep1.1.wf hv).2
      have hcty32 : @LT.lt Nat _ cty (2 ^ 32) := by
        have hv2' : @Eq Nat (BitVec.setWidth 32 s1.regs.rdx.toBitVec).toNat cty := hv2
        have := (BitVec.setWidth 32 s1.regs.rdx.toBitVec).isLt
        lia
      exact ⟨hrbx, hr13, (show s.regs.rbx.toBitVec + 80#64 = a.a.X + 80#64 by rw [hrbx]), rfl, hrbp, hr9, hv3,
        fun d hd => LiveE.ext hext1 (hkl'.2.2 d hd), hkl1.1, hcn32, hkl1.2.1,
        hcty32, by
          unfold NestCtx.hiAt
          simp only [List.length_nil, Nat.add_zero]
          lia,
        ConLecheX86.Prove.F11.Replace.FvMapOK.mono (ext_trans hext hext1) hfv0,
        Leaf.LiveL.ext (ext_trans hext hext1) hsort⟩
    case hrep2 => exact hrep1
    case htop2 => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case hlo2 => exact hlim
    case hneed2 =>
      show a.lo.toNat + n3 + 8 ≤ s.regs.rsp.toBitVec.toNat
      unfold cStackSlack at hslack hn3; lia
    case hroom2 => exact hroom1
    case hw2 => exact ⟨hrb0, Nest.NsRoomOK.mono hnsr hrt1⟩
    case hacc2 => exact hka1
    case hracc2 => exact hracc.mono hrt1 hroom1.le2
    case hxacc2 => exact hxa
    case harea2 => exact harea'
    case hal2 => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf2 => first | rfl | exact hdf
    case hend2 =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · sdrop hm'
    case hret2 =>
      rintro s2 ⟨kind, ns2⟩ σ2 x2 φ2 rt2 hm2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
      simp only [IAt, Nest.nkSig, nsOutR]
      refine wpS_pure (φ := Nest.NsRoomOK ns2 rt2) (by xent) (fun hnsr2 => ?_)
      xrun hk
      have hj : RoomBytes a.rt (h.rt.toNat - a.rt.toNat) ∗ (memRegion h.rt (rt1.toNat - h.rt.toNat) ∗
          RoomBytes rt1 (rt2.toNat - rt1.toNat)) ⊢ RoomBytes a.rt (rt2.toNat - a.rt.toNat) :=
        entails_trans (sepConj_mono_right (entails_trans (sepConj_mono_left (roomSpan_of_mem _ _))
          (roomSpan_join hrt1 hrt2))) (roomSpan_join hrt (Nat.le_trans hrt1 hrt2))
      xcut (.seed ⟨h.i + 1, σ2, x2, φ2, rt2, ns2⟩)
      · refine ⟨⟨htsp, hrbx, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
          hslack⟩, ?_, ?_, (show h.i + 1 ≤ a.a.seeds.length by lia), OD.next (ID.last hjd hid) hm1 hm2,
          hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1) hgeo2, hka2, ext_trans (ext_trans hext hext1) hext2,
          Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ext_trans hext hext1) hext2 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) hext2_pk), Nat.le_trans hrt (Nat.le_trans hrt1 hrt2), hroom2, hnsr2,
          henv2.trans (henv1.trans henv)⟩
        · show s.regs.rbp.toBitVec + 24#64 = keyAt a.a.Q (h.i + 1)
          rw [hrbp]
          simp only [keyAt]
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · show (s.regs.r12.toBitVec - 1#64).toNat = a.a.seeds.length - (h.i + 1)
          rw [BitVec.toNat_sub, hr12]
          simp only [BitVec.toNat_ofNat]
          lia
      · simp only [SeedMem, FrameW]
        have hm' := Satisfies.mono (sepConj_mono_left hj) (Satisfies.mono (by xent) hm)
        exact sat_drop (by xent) hm'
      · show _ < _
        lia

/-! ## The result -/

/-- **`ib_nest_seeds` meets `seedsC`** on every host that holds the file's code, at every placement `k`,
whenever its three callees meet their contracts with `n + 64 ≤ C_STACK_SLACK` for each callee's need. -/
theorem seeds_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.NestN.SeedsCode.code k)
    (n1 n2 n3 : Nat) (hn1 : n1 + 64 ≤ cStackSlack) (hn2 : n2 + 64 ≤ cStackSlack) (hn3 : n3 + 64 ≤ cStackSlack)
    (hwf : (walkFuelK T n1).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hit : ∀ mode, (F2.Prove.F11.Nest.instTypeKC T mode n2).Meets 0
      (Kraken.Labels.label! "ib_nest_inst_type"))
    (hck : (ConLecheX86.F2.Prove.F11.Nest.nckC T n3).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key")) :
    (F2.Prove.F11.Nest.seedsKC T).Meets 0 (Kraken.Labels.label! "ib_nest_seeds") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T x R ra t).runs_label
    (fun | .entry => r_entry T hk x R ra t | .seed g => r_seed T hk x R ra t g
         | .ds h => r_ds T hk n1 hn1 hwf x R ra t h
         | .inst h => r_inst T hk n2 n3 hn2 hn3 hit hck x R ra t h)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.NestN.Seeds
