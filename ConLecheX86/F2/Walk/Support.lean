import ConLecheX86.F2.Compose.SketchC
import ConLecheX86.F2.Walk.Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Entries.BridgeProof
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK padOf Gaps)
open ConLecheX86.Prove.F0.Layout (cellsAt cellsAt_perm cellsAt_append zeroOffs offs)
open ConLecheX86.F2.Compose.C (PartsF2)

namespace ConLecheX86.F2.Walk.Support

/-! ## 2. `SupportedIn` from a support fact -/

theorem supportedIn_intro {Q : BitVec 64 → HeapCell → Prop} {P : SepProp}
    (h : ∀ hp : Heap, P.holds hp → (∀ x c, hp.phys x = some c → Q x c) ∧ ∀ x, hp.mapped x = false) :
    P ⊢ SupportedIn Q P :=
  fun hp hP => ⟨hP, h hp hP⟩

/-! ## 3. The support of the junction -/

/-- Every heap of `P` holds only cells satisfying `Q` and no mapping token. -/
def Supp (Q : BitVec 64 → HeapCell → Prop) (P : SepProp) : Prop :=
  ∀ h : Heap, P.holds h → (∀ x c, h.phys x = some c → Q x c) ∧ ∀ x, h.mapped x = false

theorem supp_sepConj {Q : BitVec 64 → HeapCell → Prop} {P1 P2 : SepProp} (h1 : Supp Q P1) (h2 : Supp Q P2) :
    Supp Q (P1 ∗ P2) := by
  rintro _ ⟨g1, g2, -, rfl, hg1, hg2⟩
  refine ⟨fun x c hc => ?_, fun x => ?_⟩
  · have hc' : (g1.phys x).or (g2.phys x) = some c := hc
    cases e : g1.phys x with
    | none => rw [e] at hc'; exact (h2 g2 hg2).1 x c hc'
    | some c' =>
      rw [e] at hc'
      cases hc'
      exact (h1 g1 hg1).1 x _ e
  · show (g1.mapped x || g2.mapped x) = false
    rw [(h1 g1 hg1).2 x, (h2 g2 hg2).2 x]; rfl

theorem supp_pure {Q : BitVec 64 → HeapCell → Prop} (φ : Prop) : Supp Q ⌜φ⌝ := by
  rintro _ ⟨rfl, -⟩
  exact ⟨fun x c hc => (by cases hc), fun x => rfl⟩

theorem supp_pt8 {Q : BitVec 64 → HeapCell → Prop} (p : BitVec 64) (v : BitVec 8) (hq : ∀ b, Q p (.rw b)) :
    Supp Q (pointsTo8 p v) := by
  rintro _ rfl
  refine ⟨fun x c hc => ?_, fun x => rfl⟩
  simp only [Heap.singleton] at hc
  split at hc
  · rename_i hx
    cases hc
    rw [hx]; exact hq v
  · cases hc

theorem supp_pt64 {Q : BitVec 64 → HeapCell → Prop} (p v : BitVec 64)
    (hq : ∀ j, j < 8 → ∀ b, Q (p + BitVec.ofNat 64 j) (.rw b)) : Supp Q (p ↦₆₄ v) := by
  unfold pointsTo64
  exact supp_sepConj (supp_pt8 _ _ (hq 0 (by omega))) <| supp_sepConj (supp_pt8 _ _ (hq 1 (by omega))) <|
    supp_sepConj (supp_pt8 _ _ (hq 2 (by omega))) <| supp_sepConj (supp_pt8 _ _ (hq 3 (by omega))) <|
    supp_sepConj (supp_pt8 _ _ (hq 4 (by omega))) <| supp_sepConj (supp_pt8 _ _ (hq 5 (by omega))) <|
    supp_sepConj (supp_pt8 _ _ (hq 6 (by omega))) (supp_pt8 _ _ (hq 7 (by omega)))

theorem supp_memRegion {Q : BitVec 64 → HeapCell → Prop} (base : BitVec 64) (len : Nat)
    (hq : ∀ x b, (x - base).toNat < len → Q x (.rw b)) : Supp Q (memRegion base len) := by
  intro h hh
  obtain ⟨f, hf⟩ := hh
  have hf' : h = regionHeap base len f := hf
  subst hf'
  refine ⟨fun x c hc => ?_, fun x => rfl⟩
  simp only [regionHeap] at hc
  split at hc
  · rename_i hx
    cases hc
    exact hq x _ hx
  · cases hc

/-- An address as its base plus its distance. -/
theorem toNat_eq_add_sub (x q : BitVec 64) : x.toNat = (q.toNat + (x - q).toNat) % 2 ^ 64 := by
  have := x.isLt; have := q.isLt
  rw [BitVec.toNat_sub]; omega

/-- A byte of the state block lies in the work region. -/
theorem inBlock_S {a : CallArgs} (hB : BootOK a) (x : BitVec 64) (i : Nat) (hi : i < 4096)
    (hx : x.toNat = ((Wof a).toNat + i) % 2 ^ 64) : InBlock a.work a.wlen x.toNat := by
  have hp := ConLecheX86.Prove.F9.ClCheck.padOf_lt a.work
  have hB' : (padOf a.work).toNat + 2097152 ≤ a.wlen := hB
  refine ⟨(padOf a.work).toNat + i, by omega, ?_⟩
  rw [hx]
  show ((a.work + padOf a.work).toNat + i) % 2 ^ 64 = _
  rw [BitVec.toNat_add]; omega

/-- The bytes of a word of the state block lie in the work region. -/
theorem word_in [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o : Nat)
    (ho : o + 8 ≤ 4096) : ∀ j, j < 8 → ∀ b,
      RegionCell code ro k0 k1 a (Wof a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) (.rw b) := by
  intro j hj b
  show InBlock a.work a.wlen _
  refine inBlock_S hB _ (o + j) (by omega) ?_
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The 56 bytes of saves lie in the work region. -/
theorem saves_in [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) :
    ∀ x b, (x - Wof a).toNat < 56 → RegionCell code ro k0 k1 a x (.rw b) := by
  intro x b hx
  show InBlock a.work a.wlen _
  exact inBlock_S hB x _ (by omega) (toNat_eq_add_sub x (Wof a))

/-- The cells of `ExtraCells` lie in the work region (the return cell by the hypothesis `hret`, the form of
`PartsF2.ret_in`). -/
theorem supp_extra [Host] {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (top B : BitVec 64)
    (hB : BootOK a) (hret : ∀ j, j < 8 → InBlock a.work a.wlen (((top - 8#64).toNat + j) % 2 ^ 64)) :
    Supp (RegionCell code ro k0 k1 a) (ExtraCells a top B) := by
  unfold ExtraCells
  refine supp_sepConj (supp_pt64 _ _ (word_in hB 1216 (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_in hB 2144 (by decide))) <|
    supp_sepConj (supp_memRegion _ _ (saves_in hB)) <|
    supp_sepConj (supp_pt64 _ _ (word_in hB 4088 (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_in hB 512 (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_in hB 1208 (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_in hB 1408 (by decide))) <|
    supp_sepConj (supp_pt64 _ _ (word_in hB 520 (by decide))) (supp_memRegion _ _ ?_)
  intro x b hx
  show InBlock a.work a.wlen _
  have h := hret _ hx
  rwa [← toNat_eq_add_sub x (top - 8#64)] at h

/-- **3a**: two supported parts side by side are a supported whole. -/
theorem supportedIn_sepConj {Q : BitVec 64 → HeapCell → Prop} {A B : SepProp} :
    SupportedIn Q A ∗ SupportedIn Q B ⊢ SupportedIn Q (A ∗ B) := by
  rintro _ ⟨g1, g2, hd, rfl, ⟨hA, hs1⟩, ⟨hB, hs2⟩⟩
  refine ⟨⟨g1, g2, hd, rfl, hA, hB⟩, ?_⟩
  exact supp_sepConj (P1 := ⟨fun h => h = g1⟩) (P2 := ⟨fun h => h = g2⟩)
    (fun h e => by subst e; exact hs1) (fun h e => by subst e; exact hs2) _ ⟨g1, g2, hd, rfl, rfl, rfl⟩

/-- **3b**: a pure fact is supported. -/
theorem supportedIn_pure {Q : BitVec 64 → HeapCell → Prop} (φ : Prop) : ⌜φ⌝ ⊢ SupportedIn Q ⌜φ⌝ :=
  supportedIn_intro (supp_pure φ)

/-- **3b**, the form with a part beside the fact. -/
theorem supportedIn_pure_sep {Q : BitVec 64 → HeapCell → Prop} (φ : Prop) {A : SepProp} :
    ⌜φ⌝ ∗ SupportedIn Q A ⊢ SupportedIn Q (⌜φ⌝ ∗ A) :=
  entails_trans (sepConj_mono_left (supportedIn_pure φ)) supportedIn_sepConj

/-- **3c**: `ExtraCells` is supported, under the boot check and the return cell's place. -/
theorem extra_supportedIn [Host] {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (top B : BitVec 64)
    (hB : BootOK a) (hret : ∀ j, j < 8 → InBlock a.work a.wlen (((top - 8#64).toNat + j) % 2 ^ 64)) :
    ExtraCells a top B ⊢ SupportedIn (RegionCell code ro k0 k1 a) (ExtraCells a top B) :=
  supportedIn_intro (supp_extra a top B hB hret)

/-- A pure fact in front gives its fact to the entailment of the rest. -/
theorem pure_sep_mono {φ : Prop} {A B : SepProp} (h : φ → A ⊢ B) : ⌜φ⌝ ∗ A ⊢ ⌜φ⌝ ∗ B := by
  rintro _ ⟨g0, g1, hd, rfl, ⟨h0, hφ⟩, hA⟩
  exact ⟨g0, g1, hd, rfl, ⟨h0, hφ⟩, h hφ g1 hA⟩

/-- **3d**: the supported front and tiers, `ExtraCells` and the fact `ElOK a` give the supported junction `JP`
(the return cell's place from `PartsF2.ret_in`, at the fact `ElOK a` the junction carries). -/
theorem jp_supportedIn [XHost] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (a : CallArgs)
    (hB : BootOK a) (hS : ConLecheX86.Check.SliceOk a.work a.wlen) :
    ⌜P.ElOK a⌝ ∗ SupportedIn (RegionCell code ro k0 k1 a)
        (ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE (P.M a).I (P.E a) a.b a.pb (Wof a) (P.B a) (P.lo a)
          (P.top a - 8#64) ∗ P.TierIn a) ∗ ExtraCells a (P.top a) (P.B a) ⊢
      SupportedIn (RegionCell code ro k0 k1 a) (JP P.toPartsCE a) := by
  have h1 : ∀ hE : P.ElOK a, SupportedIn (RegionCell code ro k0 k1 a)
        (ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE (P.M a).I (P.E a) a.b a.pb (Wof a) (P.B a) (P.lo a)
          (P.top a - 8#64) ∗ P.TierIn a) ∗ ExtraCells a (P.top a) (P.B a) ⊢
      SupportedIn (RegionCell code ro k0 k1 a)
        ((ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE (P.M a).I (P.E a) a.b a.pb (Wof a) (P.B a) (P.lo a)
          (P.top a - 8#64) ∗ P.TierIn a) ∗ ExtraCells a (P.top a) (P.B a)) := fun hE =>
    entails_trans (sepConj_mono_right (extra_supportedIn a _ _ hB (P.ret_in a hB hE hS))) supportedIn_sepConj
  refine entails_trans (pure_sep_mono h1) (entails_trans (supportedIn_pure_sep _) ?_)
  refine supportedIn_mono (sepConj_mono_right ?_)
  intro h hh
  rw [sepConj_assoc] at hh
  exact hh

/-- **3d**, the form with the fact `ElOK a` as a hypothesis. -/
theorem jp_supportedIn' [XHost] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (a : CallArgs)
    (hB : BootOK a) (hS : ConLecheX86.Check.SliceOk a.work a.wlen) (hE : P.ElOK a) :
    SupportedIn (RegionCell code ro k0 k1 a)
        (ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE (P.M a).I (P.E a) a.b a.pb (Wof a) (P.B a) (P.lo a)
          (P.top a - 8#64) ∗ P.TierIn a) ∗ ExtraCells a (P.top a) (P.B a) ⊢
      SupportedIn (RegionCell code ro k0 k1 a) (JP P.toPartsCE a) := by
  refine entails_trans ?_ (jp_supportedIn P a hB hS)
  intro h hh
  exact ⟨Heap.empty, h, ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩, by apply Heap.ext <;> funext x <;> rfl,
    ⟨rfl, hE⟩, hh⟩

/-- `fr_post2`'s supported front (read at the state `e`) is the supported front of `JP` when `rsp = top - 8` at
`e`, as at `fr_main`'s call. -/
theorem supportedIn_frontOutE [XHost] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (a : CallArgs)
    (e : MachineData) (hrsp : e.regs.rsp.toBitVec = P.top a - 8#64) :
    SupportedIn (RegionCell code ro k0 k1 a)
        (ConLecheX86.Prove.F9.Top.FrontOutE (P.M a).I (P.E a) a.b a.pb (Wof a) (P.B a) (P.lo a) e ∗
          P.TierIn a) ⊢
      SupportedIn (RegionCell code ro k0 k1 a)
        (ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE (P.M a).I (P.E a) a.b a.pb (Wof a) (P.B a) (P.lo a)
          (P.top a - 8#64) ∗ P.TierIn a) := by
  rw [ConLecheX86.Prove.F9.ClCheckCap.frontOutE_eq, hrsp]
  exact fun _ h => h

end ConLecheX86.F2.Walk.Support
