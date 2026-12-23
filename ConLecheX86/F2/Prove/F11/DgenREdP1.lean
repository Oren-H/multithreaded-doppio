import ConLecheX86.F2.Prove.F11.DgenREdP0
import ConLecheX86.Prove.F11.DpinsOpen
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.DgenREd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove.F11.Dgen.REd
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.F2.Prove.F11.Dgen.REd
open ConLecheX86.F2.Prove.F11.DgenREdP0
open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors ConLecheX86.Prove.F11.G4.P3
open_if_ns ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4T.ClassesCtors ConLecheX86.F2.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.Pins (words64RO_sub words64RO_one)

variable [XHost] (T : TierI)

/-! ## Two general steps on `Lends` -/

omit [XHost] in
/-- **A pure factor on the left is a hypothesis.** `Lends.pure` keeps a pure factor on both sides; this is what
lets the facts a made record carries (`msPartOwned`'s write access, `fcPart`'s `us.map toNat = ftc`) be USED. -/
theorem lends_pureL {φ : Prop} {O L : SepProp} (h : φ → Lends O L) : Lends (⌜φ⌝ ∗ O) L := by
  intro hh hp
  rw [pure_sepConj] at hp
  exact h hp.1 hh hp.2

omit [XHost] in
/-- **An existential on the left is a universal.** (`Lends.sepExists` relates two existentials at ONE witness;
here the right side need not be an existential at all.) -/
theorem lends_sepExists_left {α : Sort _} {O : α → SepProp} {L : SepProp} (h : ∀ v, Lends (O v) L) :
    Lends (∃∗ v, O v) L := by
  rintro hh ⟨v, hv⟩
  exact h v hh hv

/-! ## The MS' TMAJ records, at the words `z` gives -/

theorem lends_tmaj {A q : BitVec 64} {n : Nat} {M : TargetMajor} {tm0 e : List (BitVec 64)} (hA : RdOK A 64)
    (hq : ∀ Tb : BitVec 64, Tb.toNat = q.toNat + 8 * (n - M.nfs.length) → RdOK Tb (8 * M.nfs.length)) :
    Lends (tmajOwned A M tm0 q n e) (tmajLent A M e) := by
  unfold tmajOwned tmajLent
  refine lends_pureL fun hp => ?_
  refine Lends.mono (Lends.sepConj (Lends.pointsToWords64 A (tmOf e))
    (Lends.sepConj (Lends.keep _) (Lends.pointsToWords64 (tmNfs (tmOf e)) (asOf e)))) ?_
  refine Entails.pure_right ⟨hp.1, hA, hp.2.2.2, ?_⟩ ?_
  · rw [hp.2.2.2]; exact hq _ hp.2.2.1
  · simp only [emp_sepConj]
    exact entails_refl _

theorem lends_ms : ∀ (A q : BitVec 64) (n : Nat) (ms : List TargetMajor)
    (msw z : List (List (BitVec 64))),
    RdOK A (64 * ms.length) → RdOK q (8 * n * ms.length) → (∀ M ∈ ms, M.nfs.length ≤ n) →
    Lends (msOwned A q n ms msw z) (msLent A ms z)
  | _, _, _, [], _, _, _, _, _ => by
    unfold msOwned msLent
    exact Lends.emp
  | _, _, _, _ :: _, [], _, _, _, _ => by
    unfold msOwned
    exact fun _ hf => absurd hf.2 not_false
  | A, q, n, M :: ms, tm0 :: msw, z, hA, hq, hn => by
    unfold msOwned msLent
    have hA' : RdOK A (64 + 64 * ms.length) := by
      have e : 64 * (M :: ms).length = 64 + 64 * ms.length := by simp; omega
      rwa [e] at hA
    have hq' : RdOK q (8 * n + 8 * n * ms.length) := by
      have e : 8 * n * (M :: ms).length = 8 * n + 8 * n * ms.length := by
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega
      rwa [e] at hq
    refine Lends.sepConj (lends_tmaj (gl_rdOK_le hA' (by omega)) fun Tb hT =>
      gl_rdOK_at (gl_rdOK_le hq' (by omega)) (hn M (by simp)) hT) ?_
    exact lends_ms _ _ n ms msw z.tail (gl_rdOK_shift hA') (gl_rdOK_shift hq')
      fun M' hM => hn M' (by simp [hM])

/-- **MS' lent, out of what `msPartOwned` itself carries.** The two read-access facts the class walk needs come
from the write access to the whole room, `WrOK (slotW T g 5) (msEnd - slotW T g 5)` (`XHost.wr_rd`), cut at
`64 nCls`: the TMAJ records first, the NFS blocks after them. `hlen` is `EdG`'s class count. -/
theorem lends_msPartOwned (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64)))
    (hlen : g.ms2.length = nCls T a) :
    Lends (msPartOwned T a g z) (msLent (slotW T g 5) g.ms2 z) := by
  unfold msPartOwned
  refine lends_pureL fun h => ?_
  obtain ⟨-, hw, hn⟩ := h
  refine lends_sepExists_left fun msw => lends_pureL fun _ => ?_
  have he : msEnd T a g - (slotW T g 5).toNat = 64 * nCls T a + 8 * a.a.tbl.length * nCls T a := by
    unfold msEnd; omega
  rw [he] at hw
  have hr := RdOK.of_wr hw
  refine lends_ms _ _ _ g.ms2 msw z ?_ ?_ hn
  · rw [hlen]; exact gl_rdOK_le hr (by omega)
  · rw [hlen]; exact gl_rdOK_shift hr

/-! ## formerTysC -/

/-- **formerTysC's u32 cells lend the `HsRO` view the callees read.** Its own pure factor says the cells spell
`g.ftc` and that the whole `4 nCls`-byte array is writable, hence readable; the block after the array and the
bytes up to the room's top stay with the caller. -/
theorem lends_fcPart (a : IArgs T GA) (g : G T) :
    Lends (fcPart T a g (nCls T a)) (HsRO (slotW T g 7) g.ftc) := by
  unfold fcPart
  refine lends_sepExists_left fun us => lends_pureL fun h => ?_
  obtain ⟨h1, -, h3, -, -, h6⟩ := h
  refine Lends.mono (Lends.sepConj (gl_lends_hs _ us g.ftc h3 ?_) (Lends.keep _))
    (Entails.of_eq (by simp))
  rw [h1]; exact RdOK.of_wr h6

omit [XHost] in
/-- **A lending may offer more than is taken.** The lent heap need only be a PART of the owned part's read-only
image, so an `anyHeap` factor on the right can be dropped afterwards. -/
theorem lends_drop_anyHeap {O L : SepProp} (h : Lends O (L ∗ anyHeap)) : Lends O L := by
  intro hh ho
  obtain ⟨h₁, h₂, hd, he, hp, hl, hLh, hs⟩ := h hh ho
  obtain ⟨l₁, l₂, -, rfl, hL, -⟩ := hLh
  refine ⟨h₁, h₂, hd, he, hp, l₁, hL, ⟨fun a c hc => hs.cells a c ?_, ?_⟩⟩
  · show (l₁.phys a).or (l₂.phys a) = some c
    rw [hc]; rfl
  · funext a
    have h2 : (l₁.mapped a || l₂.mapped a) = false := congrFun hs.mapped a
    exact (Bool.or_eq_false_iff.mp h2).1

/-- The room's records read-only, one by one, each with its read access. -/
def recsRO : List (BitVec 64 × List (BitVec 64)) → SepProp
  | [] => emp
  | r :: rs => ⌜RdOK r.1 (8 * r.2.length) ∧ r.1.toNat + 8 * r.2.length < 2 ^ 64⌝ ∗
      (r.1 ↦₆₄ᵣ* r.2) ∗ recsRO rs

theorem lends_roomRecs : ∀ (rs : List (BitVec 64 × List (BitVec 64))) (lo hi : BitVec 64),
    RdOK lo (hi.toNat - lo.toNat) → Lends (RoomRecs lo hi rs) (recsRO rs)
  | [], _, _, _ => by
    unfold RoomRecs recsRO
    exact Lends.keep _
  | r :: rs, lo, hi, hacc => by
    unfold RoomRecs recsRO
    refine lends_pureL fun hb => ?_
    obtain ⟨hb1, hb2⟩ := hb
    have hhi := hi.isLt
    have hr1 : RdOK r.1 (8 * r.2.length) := by
      intro j hj
      have hx := hacc (r.1.toNat - lo.toNat + j) (by omega)
      rwa [show (lo.toNat + (r.1.toNat - lo.toNat + j)) % 2 ^ 64 = (r.1.toNat + j) % 2 ^ 64 from by
        congr 1; omega] at hx
    have hlo' : (r.1 + BitVec.ofNat 64 (8 * r.2.length)).toNat = r.1.toNat + 8 * r.2.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * r.2.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : r.1.toNat + 8 * r.2.length < 2 ^ 64)]
    have hacc' : RdOK (r.1 + BitVec.ofNat 64 (8 * r.2.length))
        (hi.toNat - (r.1 + BitVec.ofNat 64 (8 * r.2.length)).toNat) := by
      intro j hj
      rw [hlo'] at hj ⊢
      have hx := hacc (r.1.toNat - lo.toNat + 8 * r.2.length + j) (by omega)
      rwa [show (lo.toNat + (r.1.toNat - lo.toNat + 8 * r.2.length + j)) % 2 ^ 64
        = (r.1.toNat + 8 * r.2.length + j) % 2 ^ 64 from by congr 1; omega] at hx
    refine Lends.mono (Lends.sepConj (Lends.keep _) (Lends.sepConj (Lends.pointsToWords64 r.1 r.2)
      (lends_roomRecs rs _ hi hacc'))) ?_
    rw [emp_sepConj]
    exact pure_intro ⟨hr1, by omega⟩

theorem roPlain_recsRO : ∀ rs : List (BitVec 64 × List (BitVec 64)), ROPlain (recsRO rs)
  | [] => by unfold recsRO; exact ROPlain.emp
  | _ :: rs => by
    unfold recsRO
    exact (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_recsRO rs))

omit [XHost] in
/-- Two offers combine: what is dropped stays dropped. -/
theorem any_pair {X Y : SepProp} : (X ∗ anyHeap) ∗ (Y ∗ anyHeap) ⊢ (X ∗ Y) ∗ anyHeap :=
  entails_trans
    (Entails.of_eq (show (X ∗ anyHeap) ∗ (Y ∗ anyHeap) = (X ∗ Y) ∗ (anyHeap ∗ anyHeap) from by ac_rfl))
    (sepConj_mono_right (sepConj_anyHeap (anyHeap : SepProp)))

omit [XHost] in
/-- An offer of an offer. -/
theorem any_any {X : SepProp} : (X ∗ anyHeap) ∗ anyHeap ⊢ X ∗ anyHeap :=
  entails_trans (Entails.of_eq (sepConj_assoc X anyHeap anyHeap))
    (sepConj_mono_right (sepConj_anyHeap (anyHeap : SepProp)))

omit [XHost] in
/-- Anything may be added to what is dropped. -/
theorem any_frame {X Y : SepProp} (h : Y ⊢ X ∗ anyHeap) (Z : SepProp) : Z ∗ Y ⊢ X ∗ anyHeap := by
  refine entails_trans (sepConj_mono_right h) ?_
  refine entails_trans (Entails.of_eq (show Z ∗ (X ∗ anyHeap) = X ∗ (Z ∗ anyHeap) from by ac_rfl)) ?_
  exact sepConj_mono_right (sepConj_anyHeap Z)

omit [XHost] in
theorem any_frame_right {X Y : SepProp} (h : Y ⊢ X ∗ anyHeap) (Z : SepProp) : Y ∗ Z ⊢ X ∗ anyHeap :=
  entails_trans (Entails.of_eq (sepConj_comm Y Z)) (any_frame h Z)

/-- **One record of the room, read-only**, out of the whole offer. -/
theorem recsRO_mem : ∀ (rs : List (BitVec 64 × List (BitVec 64))) (a : BitVec 64) (w : List (BitVec 64)),
    (a, w) ∈ rs →
    recsRO rs ⊢ (⌜RdOK a (8 * w.length) ∧ a.toNat + 8 * w.length < 2 ^ 64⌝ ∗ (a ↦₆₄ᵣ* w)) ∗ anyHeap
  | [], _, _, h => by cases h
  | r :: rs, a, w, h => by
    unfold recsRO
    rcases List.mem_cons.mp h with rfl | h
    · rw [← sepConj_assoc]
      exact sepConj_mono_right (entails_anyHeap _)
    · exact any_frame (any_frame (recsRO_mem rs a w h) _) _

/-- **One record of the room named beside the whole offer**: the offer is read-only, so it may be held twice. -/
theorem recsRO_with (rs : List (BitVec 64 × List (BitVec 64))) (a : BitVec 64) (w : List (BitVec 64))
    (h : (a, w) ∈ rs) :
    recsRO rs ⊢ (⌜RdOK a (8 * w.length) ∧ a.toNat + 8 * w.length < 2 ^ 64⌝ ∗
      ((a ↦₆₄ᵣ* w) ∗ recsRO rs)) ∗ anyHeap := by
  refine entails_trans (Lend.dup (roPlain_recsRO rs)) ?_
  refine entails_trans (sepConj_mono_left (recsRO_mem rs a w h)) (Entails.of_eq (show
    (((⌜RdOK a (8 * w.length) ∧ a.toNat + 8 * w.length < 2 ^ 64⌝ ∗ (a ↦₆₄ᵣ* w)) ∗ anyHeap) ∗ recsRO rs)
      = ((⌜RdOK a (8 * w.length) ∧ a.toNat + 8 * w.length < 2 ^ 64⌝ ∗
          ((a ↦₆₄ᵣ* w) ∗ recsRO rs)) ∗ anyHeap) from by ac_rfl))

/-- **One CCT read-only**: its three words are the sub-run of its class's CCTL record `lw` from word `k`, its
KIND words are a record of the room. -/
theorem cctRO_of (rs : List (BitVec 64 × List (BitVec 64))) (y : ClassCtor) (lw : List (BitVec 64))
    (b aw ka : BitVec 64) (k : Nat) (hk : k + 3 ≤ lw.length) (ha : aw = b + BitVec.ofNat 64 (8 * k))
    (hrd : RdOK b (8 * lw.length)) (hnw : b.toNat + 8 * lw.length < 2 ^ 64)
    (hok : ConLecheX86.Prove.F11.G4T.ClassesCtors.CctOK y ((lw.drop k).take 3) ka)
    (hmem : (ka, y.kinds.map kindWord) ∈ rs) (hnk : y.kinds.length = y.nF) (hks : KindsOK y.kinds) :
    (b ↦₆₄ᵣ* lw) ∗ recsRO rs ⊢ ConLecheX86.Prove.F11.CctRO aw y ∗ anyHeap := by
  subst ha
  have hb : (b + BitVec.ofNat 64 (8 * k)).toNat = b.toNat + 8 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat + 8 * k < 2 ^ 64)]
  have hrdA : RdOK (b + BitVec.ofNat 64 (8 * k)) 24 := by
    intro j hj
    rw [hb]
    have hx := hrd (8 * k + j) (by omega)
    rwa [show (b.toNat + (8 * k + j)) % 2 ^ 64 = (b.toNat + 8 * k + j) % 2 ^ 64 from by
      congr 1; omega] at hx
  refine entails_trans (sepConj_mono (words64RO_sub b lw k 3 hk) (recsRO_mem rs ka _ hmem)) ?_
  refine entails_trans any_pair (sepConj_mono_left ?_)
  refine entails_trans (Entails.of_eq (show
      ((b + BitVec.ofNat 64 (8 * k)) ↦₆₄ᵣ* ((lw.drop k).take 3)) ∗
        (⌜RdOK ka (8 * (y.kinds.map kindWord).length) ∧
          ka.toNat + 8 * (y.kinds.map kindWord).length < 2 ^ 64⌝ ∗ (ka ↦₆₄ᵣ* y.kinds.map kindWord))
      = ⌜RdOK ka (8 * (y.kinds.map kindWord).length) ∧
          ka.toNat + 8 * (y.kinds.map kindWord).length < 2 ^ 64⌝ ∗
        (((b + BitVec.ofNat 64 (8 * k)) ↦₆₄ᵣ* ((lw.drop k).take 3)) ∗ (ka ↦₆₄ᵣ* y.kinds.map kindWord))
      from by ac_rfl)) ?_
  refine pure_elim fun hq => ?_
  rw [List.length_map] at hq
  unfold ConLecheX86.Prove.F11.CctRO
  refine Entails.sepExists_right ((lw.drop k).take 3) ?_
  rw [show ConLecheX86.Prove.F11.cctKinds ((lw.drop k).take 3) = ka from hok.2.2.2.2.2]
  exact pure_intro ⟨⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, hnk, hks⟩, hrdA, hq.1⟩

/-- **A class's CCTs read-only**, from word `k` of its CCTL record on. -/
theorem cctArrRO_of : ∀ (ys : List ClassCtor) (rs : List (BitVec 64 × List (BitVec 64)))
    (lw : List (BitVec 64)) (b a : BitVec 64) (k : Nat),
    k + 3 * ys.length ≤ lw.length → a = b + BitVec.ofNat 64 (8 * k) →
    RdOK b (8 * lw.length) → b.toNat + 8 * lw.length < 2 ^ 64 →
    (∀ j (hj : j < ys.length), ∃ ka, ConLecheX86.Prove.F11.G4T.ClassesCtors.CctOK ys[j]
        ((lw.drop (k + 3 * j)).take 3) ka ∧ (ka, ys[j].kinds.map kindWord) ∈ rs ∧
        ys[j].kinds.length = ys[j].nF ∧ KindsOK ys[j].kinds) →
    (b ↦₆₄ᵣ* lw) ∗ recsRO rs ⊢ ConLecheX86.Prove.F11.cctArrRO a ys ∗ anyHeap
  | [], _, _, _, _, _, _, _, _, _, _ => by
    unfold ConLecheX86.Prove.F11.cctArrRO
    exact entails_trans (entails_anyHeap _) (Entails.of_eq (emp_sepConj (anyHeap : SepProp)).symm)
  | y :: ys, rs, lw, b, a, k, hk, ha, hrd, hnw, hfs => by
    unfold ConLecheX86.Prove.F11.cctArrRO
    obtain ⟨ka, hok, hmem, hnk, hks⟩ := hfs 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] at hok hmem hnk hks
    have hlen : 3 * (y :: ys).length = 3 + 3 * ys.length := by simp; omega
    rw [hlen] at hk
    have ha' : a + 24#64 = b + BitVec.ofNat 64 (8 * (k + 3)) := by
      rw [ha, BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hro : ROPlain ((b ↦₆₄ᵣ* lw) ∗ recsRO rs) :=
      (ROPlain.pointsToWords64RO _ _).sepConj (roPlain_recsRO rs)
    refine entails_trans (Lend.dup hro) (entails_trans (sepConj_mono
      (cctRO_of rs y lw b a ka k (by omega) ha hrd hnw hok hmem hnk hks)
      (cctArrRO_of ys rs lw b (a + 24#64) (k + 3) (by omega) ha' hrd hnw ?_)) any_pair)
    intro j hj
    obtain ⟨ka', hok', hmem', hnk', hks'⟩ := hfs (j + 1) (by simp; omega)
    refine ⟨ka', ?_, ?_, ?_, ?_⟩
    · rw [show k + 3 + 3 * j = k + 3 * (j + 1) from by omega]
      simpa using hok'
    · simpa using hmem'
    · simpa using hnk'
    · simpa using hks'

/-- **One class's CCTL read-only**: the count word and the CCTs, out of the one record `CctlOK` puts them in. -/
theorem cctlRO_of (rs : List (BitVec 64 × List (BitVec 64))) (ys : List ClassCtor) (lw : List (BitVec 64))
    (b : BitVec 64) (hmem : (b, lw) ∈ rs)
    (hok : ConLecheX86.Prove.F11.G4T.ClassesCtors.CctlOK rs ys lw) :
    recsRO rs ⊢ ConLecheX86.Prove.F11.CctlRO b ys ∗ anyHeap := by
  obtain ⟨hlen, h0, hfs⟩ := hok
  refine entails_trans (recsRO_with rs b lw hmem)
    (entails_trans (sepConj_mono_left (pure_elim fun hq => ?_)) any_any)
  have hrd8 : RdOK b 8 := fun j hj => hq.1 j (by omega)
  have hys : ys.length < 2 ^ 64 := by omega
  have hcount : (b ↦₆₄ᵣ* lw) ⊢ (b ↦₆₄ᵣ BitVec.ofNat 64 ys.length) ∗ anyHeap := by
    refine entails_trans (words64RO_one b lw 0 (by omega)) (sepConj_mono_left (Entails.of_eq ?_))
    rw [h0]
    try simp
  have harr : (b ↦₆₄ᵣ* lw) ∗ recsRO rs ⊢ ConLecheX86.Prove.F11.cctArrRO (b + 8#64) ys ∗ anyHeap :=
    cctArrRO_of ys rs lw b (b + 8#64) 1 (by omega)
      (by congr 1) hq.1 hq.2 hfs
  have hro : ROPlain ((b ↦₆₄ᵣ* lw) ∗ recsRO rs) :=
    (ROPlain.pointsToWords64RO _ _).sepConj (roPlain_recsRO rs)
  refine entails_trans (Lend.dup hro)
    (entails_trans (sepConj_mono (any_frame_right hcount _) harr)
      (entails_trans any_pair (sepConj_mono_left ?_)))
  unfold ConLecheX86.Prove.F11.CctlRO
  exact pure_intro ⟨hrd8, hys⟩

/-- **The CCTLs of all the classes read-only**, at the addresses the CTORS array holds. -/
theorem cctlsRO_of : ∀ (cw : List (BitVec 64)) (yss : List (List ClassCtor))
    (rs : List (BitVec 64 × List (BitVec 64))),
    cw.length = yss.length →
    (∀ c (hc : c < yss.length), ∃ lw, (cw.getD c 0#64, lw) ∈ rs ∧
      ConLecheX86.Prove.F11.G4T.ClassesCtors.CctlOK rs yss[c] lw) →
    recsRO rs ⊢ ConLecheX86.Prove.F11.cctlsRO cw yss ∗ anyHeap
  | [], [], rs, _, _ => by
    unfold ConLecheX86.Prove.F11.cctlsRO
    exact entails_trans (entails_anyHeap _) (Entails.of_eq (emp_sepConj (anyHeap : SepProp)).symm)
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | c :: cw, ys :: yss, rs, hlen, hfs => by
    unfold ConLecheX86.Prove.F11.cctlsRO
    obtain ⟨lw, hmem, hok⟩ := hfs 0 (by simp)
    simp only [List.getElem_cons_zero, List.getD_cons_zero] at hmem hok
    refine entails_trans (Lend.dup (roPlain_recsRO rs)) ?_
    refine entails_trans (sepConj_mono (cctlRO_of rs ys lw c hmem hok)
      (cctlsRO_of cw yss rs (by simpa using hlen) ?_)) any_pair
    intro d hd
    obtain ⟨lw', hmem', hok'⟩ := hfs (d + 1) (by simp; omega)
    exact ⟨lw', by simpa using hmem', by simpa using hok'⟩

/-- **The CTORS view read-only**, out of the room's records: the array at `A` and every class's CCTL. -/
theorem ctorsRO_of (rs : List (BitVec 64 × List (BitVec 64))) (yss : List (List ClassCtor)) (A : BitVec 64)
    (h : CtorsAt rs yss A) : recsRO rs ⊢ CtorsRO A yss ∗ anyHeap := by
  obtain ⟨cw, hA, hlen, hcs⟩ := h
  refine entails_trans (Lend.dup (roPlain_recsRO rs)) ?_
  refine entails_trans (sepConj_mono (recsRO_mem rs A cw hA) (cctlsRO_of cw yss rs hlen hcs.1)) ?_
  refine entails_trans any_pair (sepConj_mono_left ?_)
  refine entails_trans (Entails.of_eq (show
      (⌜RdOK A (8 * cw.length) ∧ A.toNat + 8 * cw.length < 2 ^ 64⌝ ∗ (A ↦₆₄ᵣ* cw)) ∗
        ConLecheX86.Prove.F11.cctlsRO cw yss
      = ⌜RdOK A (8 * cw.length) ∧ A.toNat + 8 * cw.length < 2 ^ 64⌝ ∗
        ((A ↦₆₄ᵣ* cw) ∗ ConLecheX86.Prove.F11.cctlsRO cw yss) from by ac_rfl)) ?_
  refine pure_elim fun hq => ?_
  unfold CtorsRO
  exact Entails.sepExists_right cw (pure_intro ⟨hlen, hq.1⟩)

/-- **A room of owned records lends the `CtorsRO` view that `CtorsAt` names in it**, given read access to the
room. The records not named are offered and dropped; a record named twice is held twice (`Lend.dup`), so no
disjointness of the KIND arrays' addresses is needed anywhere. -/
theorem lends_roomCtors (lo hi A : BitVec 64) (rs : List (BitVec 64 × List (BitVec 64)))
    (yss : List (List ClassCtor)) (hca : CtorsAt rs yss A) (hacc : RdOK lo (hi.toNat - lo.toNat)) :
    Lends (RoomRecs lo hi rs) (CtorsRO A yss) :=
  lends_drop_anyHeap (Lends.mono (lends_roomRecs rs lo hi hacc) (ctorsRO_of rs yss A hca))

/-! ## The CTORS run -/

/-- **The CTORS array, the CCTLs' count words and `ctRest` lend the `CtorsRO` view.** `ctRest` carries the room's
records `rs`, write access to the room, the entailment that turns the three owned runs into `RoomRecs`, and
`CtorsAt`, which names the CTORS view inside it. Nothing is left for the caller: the read access the view asks
for is the room's write access weakened by `RdOK.of_wr` (`XHost.wr_rd`). -/
theorem lends_ctors (a : IArgs T GA) (g : G T) (hi : BitVec 64) (as : List (BitVec 64)) :
    Lends (((slotW T g 6) ↦₆₄* as) ∗ RMcCc.cctlNs as g.ctors ∗ ctRest T a g hi as)
      (CtorsRO (slotW T g 6) g.ctors) := by
  unfold ctRest
  simp only [sepExists_sepConj_right]
  refine lends_sepExists_left fun rs => lends_sepExists_left fun J => ?_
  refine Lends.of_entails
    (O := ⌜msEnd T a g ≤ hi.toNat ∧
        WrOK (BitVec.ofNat 64 (msEnd T a g)) (hi.toNat - (BitVec.ofNat 64 (msEnd T a g)).toNat) ∧
        CtorsAt rs g.ctors (slotW T g 6) ∧ (slotW T g 6, as) ∈ rs ∧
        ((((slotW T g 6) ↦₆₄* as) ∗ RMcCc.cctlNs as g.ctors ∗ J) ⊢
          RoomRecs (BitVec.ofNat 64 (msEnd T a g)) hi rs)⌝ ∗
      (((slotW T g 6) ↦₆₄* as) ∗ RMcCc.cctlNs as g.ctors ∗ J))
    (Entails.of_eq (by ac_rfl)) ?_
  refine lends_pureL fun hf => ?_
  obtain ⟨-, hwr, hca, -, hent⟩ := hf
  exact Lends.of_entails hent
    (lends_roomCtors _ hi _ rs g.ctors hca (RdOK.of_wr hwr))

/-! ## `edOwned` regrouped, and the field -/

/-- `edOwned`'s factors regrouped by run: the CTORS material together, then MS', then formerTysC, then what the
caller keeps whole. One `ac_rfl` away from `edOwned` (`edOwned_regroup`). -/
def edOwnedG (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) (as : List (BitVec 64)) : SepProp :=
  (((slotW T g 6) ↦₆₄* as) ∗ RMcCc.cctlNs as g.ctors ∗ ctRest T a g (slotW T g 7) as) ∗
    msPartOwned T a g z ∗ fcPart T a g (nCls T a) ∗
      (⌜as.length = g.ctors.length ∧ RdOK (slotW T g 6) (8 * as.length) ∧ ∀ c ∈ as, RdOK c 8⌝ ∗
        ftPart T a g (kM T a) (slotW T g 5))

theorem edOwned_regroup (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) :
    edOwned T a g z = ∃∗ as : List (BitVec 64), edOwnedG T a g z as := by
  unfold edOwned ccMade callsPartOwned edOwnedG
  simp only [sepExists_sepConj_left]
  exact congrArg SepProp.sepExists (funext fun _ => by ac_rfl)

theorem mo_lends_C (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64)))
    (hg : EdG T a g) :
    Lends (edOwned T a g z) (edLent T a g z) := by
  obtain ⟨-, hms2, -, -⟩ := hg
  rw [edOwned_regroup]
  refine lends_sepExists_left fun as => ?_
  unfold edOwnedG edLent
  refine Lends.mono (Lends.sepConj (lends_ctors T a g _ as)
    (Lends.sepConj (lends_msPartOwned T a g z hms2)
      (Lends.sepConj (lends_fcPart T a g) (Lends.keep _)))) (Entails.of_eq ?_)
  simp only [sepConj_emp]
  ac_rfl

end ConLecheX86.F2.Prove.F11.DgenREd
