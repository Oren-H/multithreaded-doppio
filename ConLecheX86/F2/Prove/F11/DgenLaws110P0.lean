import ConLecheX86.F2.Prove.F11.DgenLaws110
import ConLecheX86.F2.Prove.F11.DgenRFt
import ConLecheX86.F2.Prove.F11.DgenMade
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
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
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

omit [XHost] in
/-- An owned u32 run with one more cell at its end. -/
theorem gl_w32_snoc : ∀ (a : BitVec 64) (vs : List (BitVec 32)) (v : BitVec 32),
    X86WP.Heap.pointsToWords32 a (vs ++ [v]) =
      X86WP.Heap.pointsToWords32 a vs ∗ ((a + BitVec.ofNat 64 (4 * vs.length)) ↦₃₂ v)
  | a, [], v => by
    simp [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil]
  | a, w :: ws, v => by
    rw [List.cons_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, gl_w32_snoc (a + 4#64) ws v,
      sepConj_assoc, List.length_cons, ConLecheX86.Prove.Store.addr4_succ]

/-- Write access to `k + m` bytes at `a` gives it to the last `m` bytes. -/
theorem gl_wrOK_shift {a : BitVec 64} {k m : Nat} (h : WrOK a (k + m)) : WrOK (a + BitVec.ofNat 64 k) m := by
  intro j hj
  have := h (k + j) (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  exact this

omit [XHost] in
theorem gl_take_succ (l : List Nat) (j : Nat) (h : j < l.length) : l.take (j + 1) = l.take j ++ [l.getD j 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

section P0C

variable (T : TierI)

/-- **The u32 chunks are readable** at an `EntOK` argument (DgenSpec v4's `xacc`: `ROAcc32 R32`; `gl_ent` gives
`ROAcc R`). -/
theorem gl_ent_acc32 {nd : Nat} {made : K → IArgs T GA → G T → SepProp} {a : IArgs T GA}
    (h : EntOK T (P0 T nd made) a) : ROAcc32 a.a.R32 := by
  obtain ⟨_, _, hacc⟩ := h
  exact hacc.2.2.1.2.1

/-- **`ft_hole` at `P0C`**: `madeC .ft` at round `j` (formerTys' first `j` cells filled, the rest of its block a
region) has cell `j` as a writable hole beside `Y`; the cell filled with the `j`-th former type is `madeC .ft` at
round `j + 1`. -/
theorem gl_ft_hole_P0C (nd : Nat) (a : IArgs T GA) : ∀ g : G T, g.j < kM T a → EntOK T (P0C T nd) a →
    ∃ Y : SepProp, ((P0C T nd).made .ft a g ⊢
        ⌜WrOK (RFt.ftAt T g g.j) 4⌝ ∗ (memRegion (RFt.ftAt T g g.j) 4 ∗ Y)) ∧
      ∀ v : BitVec 32, v.toNat = (RFt.fts T a).getD g.j 0 →
        ((RFt.ftAt T g g.j ↦₃₂ v) ∗ Y) ⊢ (P0C T nd).made .ft a (RFt.gR T g) := by
  intro g hj _
  have hk : (ftsM T a).length = kM T a := gl_fts_length a.a.toGenA
  refine ⟨∃∗ vs : List (BitVec 32),
    ⌜vs.length = g.j ∧ vs.map BitVec.toNat = (ftsM T a).take g.j ∧ a.rt.toNat ≤ (g.w.getD 4 0#64).toNat ∧
      (g.w.getD 4 0#64).toNat + 4 * kM T a ≤ g.rt.toNat ∧ WrOK (g.w.getD 4 0#64) (4 * kM T a)⌝ ∗
    memRegion a.rt ((g.w.getD 4 0#64).toNat - a.rt.toNat) ∗ X86WP.Heap.pointsToWords32 (g.w.getD 4 0#64) vs ∗
    memRegion (g.w.getD 4 0#64 + BitVec.ofNat 64 (4 * (g.j + 1)))
      (g.rt.toNat - ((g.w.getD 4 0#64).toNat + 4 * (g.j + 1))), ?_, ?_⟩
  · show ftPart T a g g.j g.rt ⊢ _
    unfold ftPart RFt.ftAt
    refine sepExists_elim fun vs => pure_elim fun ⟨hl, hm, _, hrt, hhi, hwr⟩ => ?_
    simp only [slotW] at hrt hhi hwr ⊢
    have hrtl := g.rt.isLt
    have hsplit : memRegion (g.w.getD 4 0#64 + BitVec.ofNat 64 (4 * g.j))
        (g.rt.toNat - ((g.w.getD 4 0#64).toNat + 4 * g.j)) =
        memRegion (g.w.getD 4 0#64 + BitVec.ofNat 64 (4 * g.j)) 4 ∗
          memRegion (g.w.getD 4 0#64 + BitVec.ofNat 64 (4 * (g.j + 1)))
            (g.rt.toNat - ((g.w.getD 4 0#64).toNat + 4 * (g.j + 1))) := by
      have e := memRegion_split (g.w.getD 4 0#64 + BitVec.ofNat 64 (4 * g.j)) 4
        (g.rt.toNat - ((g.w.getD 4 0#64).toNat + 4 * (g.j + 1))) (by omega)
      rw [show 4 + (g.rt.toNat - ((g.w.getD 4 0#64).toNat + 4 * (g.j + 1))) =
        g.rt.toNat - ((g.w.getD 4 0#64).toNat + 4 * g.j) by omega] at e
      rw [e, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 4 * g.j + 4 = 4 * (g.j + 1) by omega]
    have hwh : WrOK (g.w.getD 4 0#64 + BitVec.ofNat 64 (4 * g.j)) 4 :=
      gl_wrOK_shift (fun i hi => hwr i (by omega))
    rw [hsplit]
    refine entails_trans ?_ (pure_intro hwh)
    refine entails_trans ?_ (sepConj_mono_right (sepExists_intro vs))
    refine entails_trans ?_ (sepConj_mono_right (pure_intro ⟨hl, hm, hrt, hhi, hwr⟩))
    exact Entails.of_eq (by ac_rfl)
  · intro v hv
    show _ ⊢ ftPart T a (RFt.gR T g) (g.j + 1) g.rt
    unfold ftPart RFt.ftAt
    rw [sepConj_sepExists]
    refine sepExists_elim fun vs => ?_
    rw [sepConj_pure_left_comm]
    refine pure_elim fun ⟨hl, hm, hrt, hhi, hwr⟩ => ?_
    simp only [slotW] at ⊢
    refine entails_trans ?_ (sepExists_intro (vs ++ [v]))
    have hmap : (vs ++ [v]).map BitVec.toNat = (ftsM T a).take (g.j + 1) := by
      rw [List.map_append, hm, gl_take_succ _ _ (by omega)]
      simp only [List.map_cons, List.map_nil, hv]
      rfl
    refine entails_trans ?_ (pure_intro ⟨by simp [hl], hmap, by omega, hrt, hhi, hwr⟩)
    show _ ⊢ memRegion a.rt ((g.w.getD 4 0#64).toNat - a.rt.toNat) ∗
      X86WP.Heap.pointsToWords32 (g.w.getD 4 0#64) (vs ++ [v]) ∗
      memRegion (g.w.getD 4 0#64 + BitVec.ofNat 64 (4 * (g.j + 1)))
        (g.rt.toNat - ((g.w.getD 4 0#64).toNat + 4 * (g.j + 1)))
    rw [gl_w32_snoc, hl]
    exact Entails.of_eq (by ac_rfl)

/-- `ON`: formerTys owned (its words `vs` stand for the formers' types, readable). -/
def gl_ON (a : IArgs T GA) (g : G T) (vs : List (BitVec 32)) : SepProp :=
  ⌜vs.map BitVec.toNat = RFt.fts T a ∧ RdOK (g.w.getD 4 0#64) (4 * vs.length)⌝ ∗
    X86WP.Heap.pointsToWords32 (g.w.getD 4 0#64) vs

/-- `LN`: formerTys read-only. -/
def gl_LN (a : IArgs T GA) (g : G T) (_vs : List (BitVec 32)) : SepProp := HsRO (g.w.getD 4 0#64) (RFt.fts T a)

def gl_RN {a : IArgs T GA} (W : GlW T a) (_g : G T) (_vs : List (BitVec 32)) : SepProp :=
  gl_nfsChunk a.a.toGenA W.hdr W.mw a.a.msA W.msw

/-- `ZN`: `xcells` and the rest of `madeC .ft` (the entry's bytes, formerTys' block's tail up to the top). -/
def gl_ZN (nd : Nat) (a : IArgs T GA) (g : G T) (vs : List (BitVec 32)) : SepProp :=
  ⌜vs.length = kM T a ∧ a.rt.toNat ≤ (g.w.getD 4 0#64).toNat ∧
      (g.w.getD 4 0#64).toNat + 4 * kM T a ≤ g.rt.toNat ∧ WrOK (g.w.getD 4 0#64) (4 * kM T a)⌝ ∗
    ((P0C T nd).sig.xcells a.a ∗ memRegion a.rt ((g.w.getD 4 0#64).toNat - a.rt.toNat) ∗
      memRegion (g.w.getD 4 0#64 + BitVec.ofNat 64 (4 * kM T a))
        (g.rt.toNat - ((g.w.getD 4 0#64).toNat + 4 * kM T a)))

/-- **`inN` at `P0C`**. -/
theorem gl_inN_P0C (nd : Nat) {a : IArgs T GA} (W : GlW T a) : ∀ g : G T, g.j = kM T a → EntOK T (P0C T nd) a →
    RFt.SatImp ((P0C T nd).sig.xcells a.a ∗ (P0C T nd).made .ft a g)
      (∃∗ z, (gl_ON T a g z ∗ gl_RN T W g z) ∗ gl_ZN T nd a g z) := by
  intro g hj hent
  obtain ⟨hin, -, -, hacc⟩ := gl_ent T hent
  have hacc32 := gl_ent_acc32 T hent
  refine RFt.SatImp.of_entails ?_
  show _ ∗ ftPart T a g g.j g.rt ⊢ _
  rw [hj]
  unfold ftPart
  rw [sepConj_sepExists]
  refine sepExists_elim fun vs => ?_
  rw [sepConj_pure_left_comm]
  refine pure_elim fun ⟨hl, hm, _, hrt, hhi, hwr⟩ => ?_
  simp only [slotW] at hrt hhi hwr ⊢
  have hk : (ftsM T a).length = kM T a := gl_fts_length a.a.toGenA
  have hm' : vs.map BitVec.toNat = RFt.fts T a := by
    rw [hm, List.take_of_length_le (by omega)]; rfl
  have hr : RdOK (g.w.getD 4 0#64) (4 * vs.length) := by rw [hl]; exact RdOK.of_wr hwr
  refine entails_trans (sepConj_mono_left (gl_W_nfs_lend T nd (madeC T) W hin hacc hacc32)) ?_
  refine entails_trans ?_ (sepExists_intro vs)
  unfold gl_ON gl_RN gl_ZN
  refine entails_trans ?_ (sepConj_mono (sepConj_mono_left (pure_intro ⟨hm', hr⟩)) (pure_intro ⟨hl, hrt, hhi, hwr⟩))
  exact Entails.of_eq (by ac_rfl)

/-- **`lendN` at `P0C`**: formerTys owned lends its `HsRO`. -/
theorem gl_lendN_P0C (a : IArgs T GA) (g : G T) (vs : List (BitVec 32)) : Lends (gl_ON T a g vs) (gl_LN T a g vs) := by
  unfold gl_ON gl_LN
  refine Lends.mono (Lends.sepConj (Lends.pure _) (gl_lends_w32 _ vs)) ?_
  refine pure_elim fun ⟨hm, hr⟩ => entails_trans (pure_intro ⟨hm, hr⟩) (sepExists_intro (P := fun vs =>
    ⌜vs.map BitVec.toNat = RFt.fts T a ∧ RdOK (g.w.getD 4 0#64) (4 * vs.length)⌝ ∗ (g.w.getD 4 0#64 ↦₃₂ᵣ* vs)) vs)

/-- **`roN` at `P0C`**. -/
theorem gl_roN_P0C {a : IArgs T GA} (W : GlW T a) (g : G T) (vs : List (BitVec 32)) : ROPlain (gl_RN T W g vs) :=
  gl_roPlain_nfsChunk _ _ _ _ _

/-- **`viewInN` at `P0C`** (`sN` = `ClassesNfs.sig n`, `xN` = `gl_xN W`). -/
theorem gl_viewInN_P0C (n : Nat) {a : IArgs T GA} (W : GlW T a) (g : G T) (vs : List (BitVec 32)) :
    gl_LN T a g vs ∗ gl_RN T W g vs ⊢ (G4.P3.ClassesNfs.sig n).xcells (gl_xN W (g.w.getD 4 0#64)) :=
  Entails.of_eq (gl_W_nfs_cells T n W (g.w.getD 4 0#64)).symm

omit [XHost] in
/-- `classCtorsOf` makes one constructor per constructor. -/
theorem gl_classCtorsOf_len {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {rd : ClassRead} {ms : List TargetMajor} {c : Nat} :
    ∀ (cs : List (CValH × Nat)) (σ σ' : RState) (xs : List ClassCtor),
      @classCtorsOfF2 RState T.I mode fe p fts rd ms c cs σ = .ok (xs, σ') → xs.length = cs.length
  | [], σ, σ', xs, h => by
    simp only [classCtorsOfF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    rfl
  | ctor :: cs, σ, σ', xs, h => by
    simp only [classCtorsOfF2] at h
    obtain ⟨y, s1, -, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨ys, s2, h3, h4⟩ := ConLecheX86.Link.RM.bind_ok.mp h2
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h4
    have := gl_classCtorsOf_len cs s1 _ ys h3
    simp [this]

omit [XHost] in
/-- `classesCtors` makes, for class `i`, as many constructors as it has. -/
theorem gl_classesCtors_len {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {rd : ClassRead} {ms : List TargetMajor} :
    ∀ (ms' : List TargetMajor) (c : Nat) (σ σ' : RState) (u : List (List ClassCtor)),
      @classesCtorsF2 RState T.I mode fe p fts rd ms c ms' σ = .ok (u, σ') →
      u.length = ms'.length ∧ ∀ i (hi : i < ms'.length), (u.getD i []).length = ms'[i].ctors.length
  | [], c, σ, σ', u, h => by
    simp only [classesCtorsF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    exact ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | m :: rest, c, σ, σ', u, h => by
    simp only [classesCtorsF2] at h
    obtain ⟨xs, s1, h1, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨xss, s2, h3, h4⟩ := ConLecheX86.Link.RM.bind_ok.mp h2
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h4
    obtain ⟨l1, l2⟩ := gl_classesCtors_len rest (c + 1) s1 _ xss h3
    refine ⟨by simp [l1], fun i hi => ?_⟩
    cases i with
    | zero => exact gl_classCtorsOf_len T m.ctors σ s1 xs h1
    | succ i =>
      have := l2 i (by simp at hi; omega)
      simpa using this

/-! ### [64]'s callee and the cut's class facts at `P0C`: `noRO_C`, `live`, `ctors_fit` -/

omit [XHost] in
/-- `ib_classes_ctors`' room records own every cell. -/
theorem gl_noRO_roomRecs : ∀ (a b : BitVec 64) (rs : List (BitVec 64 × List (BitVec 64))),
    SepProp.NoRO (G4T.ClassesCtors.RoomRecs a b rs)
  | a, b, [] => by unfold G4T.ClassesCtors.RoomRecs; exact SepProp.NoRO.memRegion _ _
  | a, b, r :: rs => by
    unfold G4T.ClassesCtors.RoomRecs
    exact (SepProp.NoRO.pure _).sepConj ((SepProp.NoRO.memRegion _ _).sepConj
      ((SepProp.NoRO.pointsToWords64 _ _).sepConj (gl_noRO_roomRecs _ b rs)))

/-- **`noRO_C`** at `ClassesCtors.ccSig n`: what `ib_classes_ctors` made holds no read-only cell. -/
theorem gl_noRO_C (n : Nat) :
    ∀ x v s rt rt', SepProp.NoRO ((G4T.ClassesCtors.ccSig n).out x v s rt rt') := by
  intro x v s rt rt'
  show SepProp.NoRO (G4T.ClassesCtors.ctorsOut v s rt rt')
  unfold G4T.ClassesCtors.ctorsOut
  exact SepProp.NoRO.sepExists fun rs => (SepProp.NoRO.pure _).sepConj (gl_noRO_roomRecs _ _ rs)

/-- **`live`** at `P0C`: the parameters and the classes are live at the entry (`genSig`'s `GenLive`). -/
theorem gl_live_P0C (nd : Nat) (a : IArgs T GA) (h : EntOK T (P0C T nd) a) :
    (∀ e ∈ a.a.params, LiveE a.σ.store e) ∧ ∀ M ∈ a.a.ms, G4.P2.TmLiveD a.σ.store M := by
  obtain ⟨-, hl, -, -⟩ := gl_ent T h
  exact ⟨hl.2.2.2.2.2.1, fun M hM => gm_TmLiveD_of (hl.2.2.2.2.2.2.2.1 M hM)⟩

/-- **`ctors_fit`** at `P0C`: the constructor counts' sum is within 64 bits (`GenIn`). -/
theorem gl_ctors_fit_P0C (nd : Nat) (a : IArgs T GA) (h : EntOK T (P0C T nd) a) :
    (a.a.ms.map (·.ctors.length)).sum < 2 ^ 64 :=
  gl_ctors_sum_lt (gl_ent T h).1

end P0C

end ConLecheX86.F2.Prove.F11.Dgen
