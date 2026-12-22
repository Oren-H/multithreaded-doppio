import ConLecheX86.F2.Prove.F11.DgenInst
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.M4b.Ovl
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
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
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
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
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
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

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.REd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen

/-- **`classFeR.go`**: the environment is the entry's with `|xs|` constants consed on the overlay; the displaced
rows grow by `|xs|`. -/
theorem feR_go (p : BlockShape) : ∀ (xs : List (CValH × Nat)) (m : Nat) (fe : EnvV)
    (prevs : List (Handle × Option CInfoH)),
    ∃ news : List CInfoH, (classFeR.go p m xs fe prevs).1 = { fe with ovl := news ++ fe.ovl } ∧
      news.length = xs.length ∧ (classFeR.go p m xs fe prevs).2.length = prevs.length + xs.length
  | [], m, fe, prevs => ⟨[], by simp [classFeR.go], rfl, by simp [classFeR.go]⟩
  | (cvF2, c) :: rest, m, fe, prevs => by
    obtain ⟨news, h1, h2, h3⟩ := feR_go p rest (m + 1)
      (fe.push (.recInfo cvF2 (p.majorIdxAt m) (p.rulePrefixAt m) false [])) (prevs ++ [(cvF2.name, none)])
    refine ⟨news ++ [.recInfo cvF2 (p.majorIdxAt m) (p.rulePrefixAt m) false []], ?_, ?_, ?_⟩
    · rw [classFeR.go, h1]
      simp only [EnvV.push, EnvV.pushOvl, List.append_assoc, List.singleton_append]
    · simp [h2]
    · rw [classFeR.go, h3]; simp; omega

theorem feR_shape (p : BlockShape) (cvGs : List CValH) (recCls : List Nat) (fe : EnvV) :
    ∃ news : List CInfoH, (classFeR p cvGs recCls fe).1 = { fe with ovl := news ++ fe.ovl } ∧
      news.length = (cvGs.zip recCls).length ∧
      (classFeR p cvGs recCls fe).2.length = (cvGs.zip recCls).length := by
  obtain ⟨news, h1, h2, h3⟩ := feR_go p (cvGs.zip recCls) 0 fe []
  refine ⟨news, h1, h2, ?_⟩
  rw [show classFeR p cvGs recCls fe = classFeR.go p 0 (cvGs.zip recCls) fe [] from rfl, h3]
  simp

theorem feR_ovl_length (p : BlockShape) (cvGs : List CValH) (recCls : List Nat) (fe : EnvV) :
    (classFeR p cvGs recCls fe).1.ovl.length = fe.ovl.length + (cvGs.zip recCls).length := by
  obtain ⟨news, h1, h2, -⟩ := feR_shape p cvGs recCls fe
  rw [h1]; simp [h2]; omega

theorem feR_fe2 (p : BlockShape) (cvGs : List CValH) (recCls : List Nat) (fe : EnvV) :
    (((classFeR p cvGs recCls fe).2.foldr (fun (n, prev) acc => acc.popTemp n prev)
      (classFeR p cvGs recCls fe).1).setFlags fe.natLit fe.strLit) = fe := by
  obtain ⟨news, h1, h2, h3⟩ := feR_shape p cvGs recCls fe
  rw [EnvV.foldr_popTemp, h1, h3, ← h2]
  simp [EnvV.setFlags]

theorem feR_popOvlTo (p : BlockShape) (cvGs : List CValH) (recCls : List Nat) (fe : EnvV) :
    (classFeR p cvGs recCls fe).1.popOvlTo fe.ovl.length = fe := by
  obtain ⟨news, h1, -, -⟩ := feR_shape p cvGs recCls fe
  rw [h1]
  simp [EnvV.popOvlTo]

/-- **A successful `classRecTysOk`** answers one constant per recursor and needs a class for each. -/
theorem rto_len (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) :
    ∀ (rcs : List RecShape) (cvs : List CValH) (cs : List Nat) (σ σ' : RState) (v : List CValH),
      @classRecTysOkF2 RState I mode fe g k rcs cvs cs σ = .ok (v, σ') →
        v.length = rcs.length ∧ rcs.length ≤ cs.length
  | [], cvs, cs, σ, σ', v, h => by
    have h' : (Except.ok ([], σ) : Except Stop (List CValH × RState)) = .ok (v, σ') := by
      rw [← h]; cases cvs <;> cases cs <;> rfl
    cases h'; simp
  | rc :: rcs, [], cs, σ, σ', v, h => by
    have h' : (@classRecTysOkF2 RState I mode fe g k (rc :: rcs) [] cs σ) =
        (fail (.internal "generated recursor: recursor list") : RM (List CValH)) σ := by
      cases cs <;> rfl
    rw [h'] at h; cases h
  | rc :: rcs, cvF2 :: cvs, [], σ, σ', v, h => by cases h
  | rc :: rcs, cvF2 :: cvs, c :: cs, σ, σ', v, h => by
    have e : @classRecTysOkF2 RState I mode fe g k (rc :: rcs) (cvF2 :: cvs) (c :: cs) = (do
        let x ← @classRecTyOkF2 RState I mode fe g k rc cvF2 c
        let xs ← @classRecTysOkF2 RState I mode fe g k rcs cvs cs
        pure (x :: xs)) := rfl
    rw [e] at h
    cases h1 : @classRecTyOkF2 RState I mode fe g k rc cvF2 c σ with
    | error e => rw [RM.bind_err h1] at h; cases h
    | ok q =>
      obtain ⟨x, σ1⟩ := q
      rw [RM.bind_ok h1] at h
      cases h2 : @classRecTysOkF2 RState I mode fe g k rcs cvs cs σ1 with
      | error e => rw [RM.bind_err h2] at h; cases h
      | ok r =>
        obtain ⟨xs, σ2⟩ := r
        rw [RM.bind_ok h2] at h
        obtain ⟨l1, l2⟩ := rto_len I mode fe g k rcs cvs cs σ1 σ2 xs h2
        have h' : (Except.ok (x :: xs, σ2) : Except Stop (List CValH × RState)) = .ok (v, σ') := h
        cases h'
        simp [l1]; omega

/-! ## The model at `ed` -/

variable (T : TierI)

/-- The class generator with its prefix (the model's `g`). -/
def gOf (x : GA) (ms2 : List TargetMajor) (ctors : List (List ClassCtor)) (ftc : List Handle) (elim : Handle)
    (pre : List Handle) : ClassGen :=
  { g0Of x ms2 ctors ftc elim with pre := pre }

/-- One run of `bumpLGenN n`: no answer, the state bumped `n` times. -/
theorem bumpLGenN_run (n : Nat) (σ : RState) :
    (@bumpLGenN RState T.I n) σ = .ok ((), Nat.repeat (@IndCtx.bumpGen RState T.I) n σ) := rfl

/-- The model's state after the pushes' bumps. -/
abbrev pushBumped (a : IArgs T GA) (cvGs : List CValH) (σ : RState) : RState :=
  Nat.repeat (@IndCtx.bumpGen RState T.I) (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2.length σ

abbrev popBumped (a : IArgs T GA) (cvGs : List CValH) (σ : RState) : RState :=
  Nat.repeat (@IndCtx.bumpGen RState T.I)
    (if (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2.isEmpty then 0 else 1) σ

theorem ed_model (a : IArgs T GA) {ms2 : List TargetMajor} {ctors : List (List ClassCtor)} {ftc : List Handle}
    {elim : Handle} {σ : RState} (hD : EdDone T a ms2 ctors ftc elim σ)
    {pre : List Handle} {σ4 : RState}
    (hP : @ClassGen.prefixBindersF2 RState T.I (g0Of a.a ms2 ctors ftc elim) σ = .ok (some pre, σ4))
    {cvGs : List CValH} {σ5 : RState}
    (hR : @classRecTysOkF2 RState T.I a.a.mode a.fe (gOf a.a ms2 ctors ftc elim pre) a.a.p.k a.a.p.recs
      (a.a.p.recs.map (·.cvR)) a.a.rd.recCls σ4 = .ok (cvGs, σ5))
    {out : List (CValH × TargetMajor × List Handle)} {σ6 : RState}
    (hO : @classRecsRulesOkF2 RState T.I a.a.mode (classFeR a.a.p cvGs a.a.rd.recCls a.fe).1 (cvGs.map (·.name))
      (gOf a.a ms2 ctors ftc elim pre) a.a.rd.recCls cvGs cvGs a.a.rd.recCls (pushBumped T a cvGs σ5)
      = .ok (out, σ6)) :
    model T a.a a.fe a.σ = .ok ((a.fe, out), popBumped T a cvGs σ6) := by
  apply hD.2 pre σ4 hP
  dsimp only [restRec]
  dsimp only [gOf, g0Of, pushBumped] at hR hO
  dsimp only [popBumped]
  rw [RM.bind_ok hR]
  have hfe := feR_fe2 a.a.p cvGs a.a.rd.recCls a.fe
  dsimp only at hfe
  rw [RM.bind_ok (bumpLGenN_run T _ σ5),
    RM.bind_ok (show (@flushCaches RState : RM Unit) (Nat.repeat (@IndCtx.bumpGen RState T.I)
      (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2.length σ5) = .ok ((), Nat.repeat
        (@IndCtx.bumpGen RState T.I) (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2.length σ5) from rfl),
    RM.bind_ok hO, RM.bind_ok (bumpLGenN_run T _ σ6),
    RM.bind_ok (show (@flushCaches RState : RM Unit) (Nat.repeat (@IndCtx.bumpGen RState T.I)
      (if (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2.isEmpty then 0 else 1) σ6) = .ok ((), Nat.repeat
        (@IndCtx.bumpGen RState T.I) (if (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2.isEmpty then 0 else 1)
        σ6) from rfl), hfe]
  rfl

/-! ## Part 2: the machine helpers (memory forms, no model) -/

section Helpers

open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits RdCellsRO)

variable [XHost]

theorem wpS_pure_front' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {ψ : Prop} {B : SepProp} (h : ψ → wpS p Q E s (Satisfies B)) : wpS p Q E s (Satisfies (⌜ψ⌝ ∗ B)) := by
  intro m hm
  rw [pure_sepConj] at hm
  obtain ⟨hh, ⟨hψ, hp⟩, hk⟩ := hm
  exact h hψ m ⟨hh, hp, hk⟩

theorem wpS_mono_mem {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) := by
  intro m hm
  exact h m (Satisfies.mono he hm)

theorem wpS_sepExists {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {B : α → SepProp} (h : ∀ y, wpS p Q E s (Satisfies (B y))) :
    wpS p Q E s (Satisfies (∃∗ y, B y)) := by
  intro m ⟨hh, ⟨y, hy⟩, hk⟩
  exact h y m ⟨hh, hy, hk⟩

omit [XHost] in
theorem memRegion_split' (a : BitVec 64) (i j n : Nat) (h : i + j = n) (hn : n ≤ 2 ^ 64) :
    memRegion a n = memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j := by
  subst h; exact memRegion_split a i j hn

omit [XHost] in
/-- A G's 64 bytes at the fields' widths (u32 u32, five u64, u32 u32, u64). -/
theorem region64_split (A : BitVec 64) :
    memRegion A 64 = memRegion A 4 ∗ memRegion (A + 4#64) 4 ∗ memRegion (A + 8#64) 8 ∗ memRegion (A + 16#64) 8 ∗
      memRegion (A + 24#64) 8 ∗ memRegion (A + 32#64) 8 ∗ memRegion (A + 40#64) 8 ∗ memRegion (A + 48#64) 4 ∗
      memRegion (A + 52#64) 4 ∗ memRegion (A + 56#64) 8 := by
  rw [memRegion_split' A 4 60 64 rfl (by decide), memRegion_split' _ 4 56 60 rfl (by decide),
    memRegion_split' _ 8 48 56 rfl (by decide), memRegion_split' _ 8 40 48 rfl (by decide),
    memRegion_split' _ 8 32 40 rfl (by decide), memRegion_split' _ 8 24 32 rfl (by decide),
    memRegion_split' _ 8 16 24 rfl (by decide), memRegion_split' _ 4 12 16 rfl (by decide),
    memRegion_split' _ 4 8 12 rfl (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

omit [XHost] in
theorem pointsTo64RO_halves (a v : BitVec 64) :
    (a ↦₆₄ᵣ v) = ((a ↦₃₂ᵣ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ᵣ v.extractLsb' 32 32)) := by
  rw [pointsTo64RO_eq, pointsTo32RO_eq, pointsTo32RO_eq]
  have e := pointsToBytesRO_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega

omit [XHost] in
theorem lo32_extract (w : BitVec 64) : w.extractLsb' 0 32 = BitVec.setWidth 32 w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]

omit [XHost] in
theorem hi32_extract (w : BitVec 64) : w.extractLsb' 32 32 = BitVec.setWidth 32 (w >>> 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

omit [XHost] in
/-- The SHAPE's words with word 1 opened at its halves (`SH_NR` at byte 8, `SH_NP` at byte 12). -/
theorem hdr_open (a : BitVec 64) (hdr : List (BitVec 64)) (h : 2 ≤ hdr.length) :
    (a ↦₆₄ᵣ* hdr) = (a ↦₆₄ᵣ hdr.getD 0 0#64) ∗ ((a + 8#64) ↦₃₂ᵣ lo32 hdr 1) ∗ ((a + 12#64) ↦₃₂ᵣ hi32 hdr 1) ∗
      ((a + 16#64) ↦₆₄ᵣ* hdr.drop 2) := by
  match hdr, h with
  | h0 :: h1 :: rest, _ =>
    simp only [pointsToWords64RO, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero,
      lo32, hi32]
    rw [pointsTo64RO_halves (a + 8#64) h1, lo32_extract, hi32_extract]
    have e1 : a + 8#64 + 4#64 = a + 12#64 := by bv_omega
    have e2 : a + 8#64 + 8#64 = a + 16#64 := by bv_omega
    rw [e1, e2, sepConj_assoc]

omit [XHost] in
theorem app_lo (x y : BitVec 32) : (x ++ y).extractLsb' 0 32 = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftRight_zero]
  have hy := y.isLt
  rw [Nat.shiftLeft_eq, Nat.or_mod_two_pow, Nat.mul_mod_left, Nat.zero_or, Nat.mod_eq_of_lt hy]

omit [XHost] in
theorem app_hi (x y : BitVec 32) : (x ++ y).extractLsb' 32 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_append]
  have hx := x.isLt
  have hy := y.isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hy, Nat.zero_add,
    Nat.mod_eq_of_lt hx]

omit [XHost] in
/-- Two adjacent u32 cells are one 64-bit cell (low half first). -/
theorem cells32_join (a : BitVec 64) (x y : BitVec 32) :
    ((a ↦₃₂ x) ∗ ((a + 4#64) ↦₃₂ y)) = (a ↦₆₄ (y ++ x)) := by
  rw [pointsTo64_halves, app_lo, app_hi]

omit [XHost] in
theorem lo32_app (x y : BitVec 32) : BitVec.setWidth 32 (x ++ y) = y := by
  rw [← lo32_extract, app_lo]

omit [XHost] in
theorem hi32_app (x y : BitVec 32) : BitVec.setWidth 32 ((x ++ y) >>> 32) = x := by
  rw [← hi32_extract, app_hi]

/-- **The 64 bytes of a G written field by field** (rows G_*: `G_NP`, `G_NCLS` u32; params, MS, formers, RD,
CTORS u64; `G_ELIM`, `G_NPRE` u32; pre u64). -/
def Gcells (A : BitVec 64) (x0 x1 : BitVec 32) (q1 q2 q3 q4 q5 : BitVec 64) (x12 x13 : BitVec 32) (q7 : BitVec 64) :
    SepProp :=
  (A ↦₃₂ x0) ∗ ((A + 4#64) ↦₃₂ x1) ∗ ((A + 8#64) ↦₆₄ q1) ∗ ((A + 16#64) ↦₆₄ q2) ∗ ((A + 24#64) ↦₆₄ q3) ∗
    ((A + 32#64) ↦₆₄ q4) ∗ ((A + 40#64) ↦₆₄ q5) ∗ ((A + 48#64) ↦₃₂ x12) ∗ ((A + 52#64) ↦₃₂ x13) ∗
      ((A + 56#64) ↦₆₄ q7)

/-- A G's 8 words. -/
def gWords (x0 x1 : BitVec 32) (q1 q2 q3 q4 q5 : BitVec 64) (x12 x13 : BitVec 32) (q7 : BitVec 64) :
    List (BitVec 64) :=
  [x1 ++ x0, q1, q2, q3, q4, q5, x13 ++ x12, q7]

omit [XHost] in
theorem Gcells_words (A : BitVec 64) (x0 x1 : BitVec 32) (q1 q2 q3 q4 q5 : BitVec 64) (x12 x13 : BitVec 32)
    (q7 : BitVec 64) :
    Gcells A x0 x1 q1 q2 q3 q4 q5 x12 x13 q7 = (A ↦₆₄* gWords x0 x1 q1 q2 q3 q4 q5 x12 x13 q7) := by
  simp only [gWords, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  rw [← cells32_join A x0 x1, ← cells32_join _ x12 x13]
  simp only [Gcells, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

omit [XHost] in
theorem lends_Gcells (A : BitVec 64) (x0 x1 : BitVec 32) (q1 q2 q3 q4 q5 : BitVec 64) (x12 x13 : BitVec 32)
    (q7 : BitVec 64) :
    Lends (Gcells A x0 x1 q1 q2 q3 q4 q5 x12 x13 q7) (A ↦₆₄ᵣ* gWords x0 x1 q1 q2 q3 q4 q5 x12 x13 q7) := by
  rw [Gcells_words]; exact Lends.pointsToWords64 _ _

/-- An empty handle list read-only, anywhere. -/
theorem hsRO_nil (L : BitVec 64) : SepProp.emp ⊢ HsRO L [] := by
  unfold HsRO
  refine entails_trans ?_ (sepExists_intro ([] : List (BitVec 32)))
  rw [pure_sepConj_of_true ⟨rfl, fun j hj => absurd hj (by simp)⟩]
  exact entails_refl _

end Helpers

/-! ## Part 3: the region's laws and the callees' ghosts -/

section Laws

open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits RdCellsRO slotArrRO)

/-- The callees' stack needs (`ib_class_prefix_binders`, `ib_class_rec_tys_ok`, `ib_class_fe_r`,
`ib_class_rules_ok`, `ovl_pop_to`). -/
structure Nds where
  pb : Nat
  rto : Nat
  fe : Nat
  ru : Nat
  pop : Nat

variable [XHost]

def MemImp (A B : SepProp) : Prop := ∀ (m : DataMem) (F : SepProp), m ⊨ A ∗ F → m ⊨ B ∗ F

theorem MemImp.of_entails {A B : SepProp} (h : A ⊢ B) : MemImp A B :=
  fun _ _ hm => Satisfies.mono (sepConj_mono_left h) hm

theorem wpS_memImp {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M A B F : SepProp} (hAB : MemImp A B) (hM : M ⊢ A ∗ F) (h : wpS p Q E s (Satisfies (B ∗ F))) :
    wpS p Q E s (Satisfies M) :=
  wpS_conseq (fun m hm => hAB m F (Satisfies.mono hM hm)) h

/-- What the cut `ed` has of its ghost that the laws read: the model's progress (`EdDone`) and the lengths of
`Regs .ed`. -/
def EdG (a : IArgs T GA) (g : G T) : Prop :=
  Prog T a .ed g ∧ g.ms2.length = nCls T a ∧ g.ftc.length = nCls T a ∧ g.ctors.length = nCls T a

/-- The cut `ed`'s link of MS' and CTORS to the input classes and the table (`EdDone`'s first part, C(2)). -/
theorem EdG.link {a : IArgs T GA} {g : G T} (h : EdG T a g) : CtorsLink a.a.ms a.a.tbl g.ms2 g.ctors := h.1.1

/-- **`PbSz` over the classes**: the `ClassGen` has the block's counts, its constructors are linked to the classes `x.ms` (`CtorsLink`,
whose `nF_cases` is `pbSz_of_genIn_cls`' `hct`), and C(1)'s conjunct `hPbSzCls` (GenIn v9's text) bounds every
class's constructors. At GenIn v9's landing the body is `pbSz_of_genIn_cls hnP hsl hlt hL.nF_cases hPbSzCls`. -/
theorem pbSz_of_cls {x : GenA} {g : ClassGen} {tbl : List NestCtorNf} {ms2 : List TargetMajor}
    (hnP : g.nP = x.p.nP) (hsl : g.slots = x.rd.slots) (hlt : x.p.nP + x.rd.slots.length < 2 ^ 32)
    (hL : CtorsLink x.ms tbl ms2 g.ctors)
    (hPbSzCls : ∀ M ∈ x.ms, ∀ c ∈ M.ctors, x.p.nP + x.rd.slots.length + 2 * c.2 < 2 ^ 32) :
    ∀ c j, g.nP + g.slots.length + 2 * ((g.ctors.getD c []).getD j default).nF < 2 ^ 32 := by
  intro c j
  rw [hnP, hsl]
  rcases hL.nF_cases c j with h0 | ⟨M, hM, cc, hcc, he⟩
  · rw [h0]; omega
  · have := hPbSzCls M hM cc hcc; omega

structure LawsEd (P : Ph T) (a : IArgs T GA) (nd : Nds) where
  hdr : List (BitVec 64)
  rs : List (BitVec 64)
  b : Blk
  R : RO
  SA : BitVec 64
  RC : BitVec 64
  Ps : List (BitVec 64)
  X : SepProp
  xcells_open : P.sig.xcells a.a ⊢ (a.a.pa ↦₆₄ᵣ* hdr) ∗ (shRecs hdr ↦₆₄ᵣ* rs) ∗ b.cells ∗ ROCells R ∗
    RdRO a.a.rdA a.a.rd (nCls T a) SA RC Ps ∗ HsRO RC a.a.rd.recCls ∗ HsRO a.a.pL a.a.params ∗ X
  xacc : P.sig.xacc a.a → RdOK a.a.pa (8 * hdr.length) ∧ RdOK (shRecs hdr) (8 * rs.length) ∧ b.acc ∧
    ROAcc R ∧ RdOK a.a.rdA 24 ∧ RdOK SA (24 * a.a.rd.slots.length)
  hdr_len : hdr.length = shWords
  shnp : (hi32 hdr 1).toNat = a.a.p.nP
  nparams : a.a.params.length = a.a.p.nP
  fits : RdFits a.a.rd Ps
  ncls32 : nCls T a < 2 ^ 32
  npre32 : a.a.p.nP + a.a.rd.slots.length < 2 ^ 32
  hPbSzCls : ∀ M ∈ a.a.ms, ∀ c ∈ M.ctors, a.a.p.nP + a.a.rd.slots.length + 2 * c.2 < 2 ^ 32
  /-- GenIn's BLOCK fact `x.b.top ≤ x.b.bw.length` at the BLOCK `b` (`a.a.b` at `P0C`): `rtoSig.regs` asks it of
  the BLOCK `ib_class_rec_tys_ok` reads. -/
  btop : b.top ≤ b.bw.length
  /-- GenIn v5's size fact at the arguments: every recursor class's indices fit after the prefix (`rtoSig.regs`'
  nIdx bound, with `pre.length = nP + |rd.slots|` and `CtorsLink.cls`). -/
  nidx32 : ∀ c ∈ a.a.rd.recCls, ∀ M, a.a.ms[c]? = some M → a.a.p.nP + a.a.rd.slots.length + M.nIdx + 1 < 2 ^ 32
  shk : ShK a.a.p hdr
  shnr : ShNR a.a.p hdr
  rscv : StreamRecs.RsCv a.a.p rs b
  rstgt : RsTgt a.a.p rs
  rsmirp : G4.P5.RsMiRp a.a.p rs
  c3 : a.a.rd.recCls.length = a.a.p.recs.length
  c1 : ∀ c ∈ a.a.rd.recCls, c < nCls T a
  recs_live : ∀ rc ∈ a.a.p.recs, G2.CVLiveN a.σ.store rc.cvR
  /-- The input classes live at the entry (`GenLive`'s `TmLiveG`), each with fewer than `2 ^ 32` constructors
  (`GenIn`'s `GRd` → `GMs` → `GTm`: `TmOK.nctors`, the u32 `TMAJ_NCTORS`). With `CtorsLink` they give P7's
  `RkA.regs` C4 and the `TmLiveG` of MS' at segment E. -/
  ms_live : ∀ M ∈ a.a.ms, TmLiveG a.σ.store M ∧ M.ctors.length < 2 ^ 32
  /-- The table's entries live at the entry (`GenLive`'s `NfLive`): MS' takes its `nfs` from them (`CtorsLink`). -/
  tbl_live : ∀ e ∈ a.a.tbl, NfLive a.σ.store e
  lps_in : ∀ j (hj : j < a.a.p.recs.length),
    LpsIn ((b.bb, b.bw) :: R) (rs.getD (6 * j + 3) 0#64) (a.a.p.recs[j]).cvR.lps
  MO : G T → List (List (BitVec 64)) → SepProp
  MR : G T → List (List (BitVec 64)) → SepProp
  MV : G T → List (List (BitVec 64)) → SepProp
  made_in : ∀ g : G T, EdG T a g → MemImp (P.made .ed a g) (∃∗ z : List (List (BitVec 64)), MO g z ∗ MR g z)
  mo_lends : ∀ (g : G T) (z : List (List (BitVec 64))), EdG T a g → Lends (MO g z) (MV g z)
  mr_ro : ∀ (g : G T) (z : List (List (BitVec 64))), EdG T a g → ROPlain (MR g z)
  xcells_close : ∀ (g : G T) (z : List (List (BitVec 64))), EdG T a g → (a.a.pa ↦₆₄ᵣ* hdr) ∗ (shRecs hdr ↦₆₄ᵣ* rs) ∗ b.cells ∗ ROCells R ∗
    RdRO a.a.rdA a.a.rd (nCls T a) SA RC Ps ∗ HsRO RC a.a.rd.recCls ∗ HsRO a.a.pL a.a.params ∗ X ∗ MR g z ⊢
      P.sig.xcells a.a
  /-- The views of G's lists the callees read (GRO's MS', formerTysC, CTORS). -/
  m_views : ∀ (g : G T) (z : List (List (BitVec 64))), EdG T a g → MV g z ∗ MR g z ⊢
    msRO (g.w.getD 5 0#64) g.ms2 ∗ HsRO (g.w.getD 7 0#64) g.ftc ∗ CtorsRO (g.w.getD 6 0#64) g.ctors
  pb_len : ∀ (gg : ClassGen) (σ σ' : RState) (pre : List Handle), a.σ.store.Ext σ.store → G4.P2.GLive σ.store gg →
    @ClassGen.prefixBindersF2 RState T.I gg σ = .ok (some pre, σ') → pre.length = gg.params.length + gg.slots.length
  rto_lps : ∀ (gg : ClassGen) (σ σ' : RState) (cvGs : List CValH), a.σ.store.Ext σ'.store → G4.P2.GLive σ'.store gg →
    @classRecTysOkF2 RState T.I a.a.mode a.fe gg a.a.p.k a.a.p.recs (a.a.p.recs.map (·.cvR)) a.a.rd.recCls σ =
      .ok (cvGs, σ') →
      ∀ j (hj : j < cvGs.length) (hj' : j < a.a.p.recs.length), (cvGs[j]).lps = (a.a.p.recs[j]).cvR.lps
  ovl_cell : ∀ (x : KImg T.V) (σ : RState), KRep T.V a.fe x σ →
    ∃ Q, KCells T.V a.S a.B x = ((a.S + 536#64) ↦₆₄ BitVec.ofNat 64 a.fe.ovl.length) ∗ Q
  ovl_acc : ∀ x : KImg T.V, KAcc T.V a.S a.B x → RdOK (a.S + 536#64) 8
  ovl_len : a.fe.ovl.length < 2 ^ 64
  need_pb : 128 + (48 + nd.pb) ≤ P.sig.need
  need_rto : 128 + (nd.rto + 144) ≤ P.sig.need
  need_fe : 128 + (nd.fe + 48) ≤ P.sig.need
  need_ru : 128 + (nd.ru + 400) ≤ P.sig.need
  need_pop : 128 + nd.pop ≤ P.sig.need
  view_ret : ∀ out, P.sig.view a.a a.fe (a.fe, out) = a.fe
  res_ret : ∀ out (σ' : RState) (s : MachineData), GenRes σ'.store out → P.sig.res (a.fe, out) σ' s
  out_ret : ∀ (g : G T) (z : List (List (BitVec 64))) (pre : List Handle) (σ4 : RState) (cvGs : List CValH) (σ5 : RState)
    (out : List (CValH × TargetMajor × List Handle)) (σ6 : RState) (yR : G4.P7.RkA) (s : MachineData)
    (rO rt' : BitVec 64), EdG T a g →
    @ClassGen.prefixBindersF2 RState T.I (g0Of a.a g.ms2 g.ctors g.ftc g.elim) g.σ = .ok (some pre, σ4) →
    @classRecTysOkF2 RState T.I a.a.mode a.fe (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) a.a.p.k a.a.p.recs
      (a.a.p.recs.map (·.cvR)) a.a.rd.recCls σ4 = .ok (cvGs, σ5) →
    @classRecsRulesOkF2 RState T.I a.a.mode (classFeR a.a.p cvGs a.a.rd.recCls a.fe).1 (cvGs.map (·.name))
      (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) a.a.rd.recCls cvGs cvGs a.a.rd.recCls (pushBumped T a cvGs σ5)
      = .ok (out, σ6) →
    yR.g = gOf a.a g.ms2 g.ctors g.ftc g.elim pre → yR.q.rd = a.a.rd → gMS yR.q.gw = g.w.getD 5 0#64 →
    yR.cvGs = cvGs → G4.P5.CvgRep cvGs rs yR.cvw → g.rt.toNat ≤ rO.toNat →
    MO g z ∗ memRegion g.rt (rO.toNat - g.rt.toNat) ∗ (G4.P7.rulesOkSig nd.ru).out yR out s rO rt' ⊢
      P.sig.out a.a (a.fe, out) s a.rt rt'

/-- The ghost of the call of `ib_class_prefix_binders`: G0 at `A` with the words `gw`. -/
def pbY (a : IArgs T GA) (g : G T) (A : BitVec 64) (gw : List (BitVec 64)) (SA RC : BitVec 64)
    (Ps : List (BitVec 64)) : IArgs T G4.P6.PbA :=
  ⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt + 64#64, a.rl,
    ⟨A, g0Of a.a g.ms2 g.ctors g.ftc g.elim, ⟨gw, a.a.rd, SA, RC, Ps⟩⟩⟩

end Laws

/-! ## Part 4: small machine lemmas -/

section Small

variable [XHost]

omit [XHost] in
theorem gWords_lo0 (x0 x1 : BitVec 32) (q1 q2 q3 q4 q5 : BitVec 64) (x12 x13 : BitVec 32) (q7 : BitVec 64) :
    lo32 (gWords x0 x1 q1 q2 q3 q4 q5 x12 x13 q7) 0 = x0 := lo32_app x1 x0

omit [XHost] in
theorem gWords_hi0 (x0 x1 : BitVec 32) (q1 q2 q3 q4 q5 : BitVec 64) (x12 x13 : BitVec 32) (q7 : BitVec 64) :
    hi32 (gWords x0 x1 q1 q2 q3 q4 q5 x12 x13 q7) 0 = x1 := hi32_app x1 x0

omit [XHost] in
theorem gWords_lo6 (x0 x1 : BitVec 32) (q1 q2 q3 q4 q5 : BitVec 64) (x12 x13 : BitVec 32) (q7 : BitVec 64) :
    lo32 (gWords x0 x1 q1 q2 q3 q4 q5 x12 x13 q7) 6 = x12 := lo32_app x13 x12

omit [XHost] in
theorem gWords_hi6 (x0 x1 : BitVec 32) (q1 q2 q3 q4 q5 : BitVec 64) (x12 x13 : BitVec 32) (q7 : BitVec 64) :
    hi32 (gWords x0 x1 q1 q2 q3 q4 q5 x12 x13 q7) 6 = x13 := hi32_app x13 x12

omit [XHost] in
theorem sw3264 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := x.isLt
  omega

omit [XHost] in
theorem end_any' {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
theorem ent_add_right {P Q E : SepProp} (he : SepProp.emp ⊢ E) (h : P ∗ E ⊢ Q) : P ⊢ Q := by
  have h1 : P ⊢ P ∗ E := by
    have := sepConj_mono_right (P := P) he
    rwa [sepConj_emp] at this
  exact SepProp.entails_trans h1 h

omit [XHost] in
/-- The room after an allocation of `n` bytes (`n` a multiple of 8 within the room). -/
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

omit [XHost] in
/-- Words as owned bytes. -/
theorem words64_region (A : BitVec 64) (ws : List (BitVec 64)) (hb : 8 * ws.length ≤ 2 ^ 64) :
    (A ↦₆₄* ws) ⊢ memRegion A (8 * ws.length) := by
  induction ws generalizing A with
  | nil => rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [pointsToWords64_cons, List.length_cons, show 8 * (vs.length + 1) = 8 + 8 * vs.length by omega,
      memRegion_split _ _ _ (by simp only [List.length_cons] at hb; omega)]
    exact sepConj_mono (pointsTo64_memRegion A v) (ih _ (by simp only [List.length_cons] at hb; omega))

omit [XHost] in
/-- A G's cells as owned bytes. -/
theorem Gcells_region (A : BitVec 64) (x0 x1 : BitVec 32) (q1 q2 q3 q4 q5 : BitVec 64) (x12 x13 : BitVec 32)
    (q7 : BitVec 64) : Gcells A x0 x1 q1 q2 q3 q4 q5 x12 x13 q7 ⊢ memRegion A 64 := by
  rw [Gcells_words]
  exact words64_region A _ (by show 8 * 8 ≤ 2 ^ 64; decide)

theorem pbOut_noRO (nd : Nat) : ∀ (y : G4.P6.PbA) (v : Option (List Handle)) (s : MachineData)
    (rt rt' : BitVec 64), SepProp.NoRO ((G4.P6.pbSig nd).out y v s rt rt') := by
  intro y v s rt rt'
  show SepProp.NoRO (G4.P6.pbOut y v s rt rt')
  cases v with
  | none => exact SepProp.NoRO.memRegion _ _
  | some hs => exact (SepProp.NoRO.pure _).sepConj ((words32_noRO _ _).sepConj (SepProp.NoRO.memRegion _ _))

theorem rtoOut_noRO (nd : Nat) : ∀ (y : G4.P5.RtoA) (v : List CValH) (s : MachineData)
    (rt rt' : BitVec 64), SepProp.NoRO ((G4.P5.rtoSig nd).out y v s rt rt') := by
  intro y v s rt rt'
  exact SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj
    ((SepProp.NoRO.pointsToWords64 _ _).sepConj (SepProp.NoRO.memRegion _ _))

theorem feOut_noRO (nd : Nat) : ∀ (y : G4.P3.ClassFeR.Args) (v : List (Handle × Option CInfoH))
    (s : MachineData) (rt rt' : BitVec 64), SepProp.NoRO ((G4.P3.ClassFeR.sig nd).out y v s rt rt') := by
  intro y v s rt rt'
  exact SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj ((words32_noRO _ _).sepConj
    ((SepProp.NoRO.memRegion _ _).sepConj (SepProp.NoRO.memRegion _ _)))

/-- The rules_of segments after the OUT record hold no read-only cell. -/
theorem rhsSegs_noRO (ws : List (BitVec 64)) : ∀ (gs : List (CValH × TargetMajor × List Handle)) (j : Nat)
    (r r' : BitVec 64), SepProp.NoRO (G4.P7.rhsSegs ws gs j r r')
  | [], _, _, _ => (SepProp.NoRO.pure _).sepConj (SepProp.NoRO.memRegion _ _)
  | _ :: gs, j, _, r' => SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj
      (((SepProp.NoRO.pure _).sepConj ((SepProp.NoRO.memRegion _ _).sepConj
        (((SepProp.NoRO.pure _).sepConj ((SepProp.NoRO.sepExists fun _ =>
          (SepProp.NoRO.pure _).sepConj (words32_noRO _ _)).sepConj (SepProp.NoRO.memRegion _ _))).sepConj
          (SepProp.NoRO.memRegion _ _)))).sepConj (rhsSegs_noRO ws gs (j + 1) _ r'))

theorem ruOut_noRO (nd : Nat) : ∀ (y : G4.P7.RkA) (v : List (CValH × TargetMajor × List Handle))
    (s : MachineData) (rt rt' : BitVec 64), SepProp.NoRO ((G4.P7.rulesOkSig nd).out y v s rt rt') := by
  intro y v s rt rt'
  exact (SepProp.NoRO.pure _).sepConj (SepProp.NoRO.sepExists fun ws => (SepProp.NoRO.pure _).sepConj
    ((SepProp.NoRO.pointsToWords64 _ _).sepConj (rhsSegs_noRO ws v 0 _ _)))

end Small

section ROPl
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits RdCellsRO slotArrRO slotCellsRO SlotCellsRO)

theorem roPlain_HsRO [XHost] (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) := by
  unfold HsRO
  exact ROPlain.sepExists fun vs => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

theorem roPlain_SlotCellsRO (o : BitVec 64) (kind m a b : BitVec 32) (P : BitVec 64) :
    ROPlain (SlotCellsRO o kind m a b P) := by
  unfold SlotCellsRO
  exact (ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj
    ((ROPlain.pointsTo32RO _ _).sepConj (ROPlain.pointsTo64RO _ _))))

theorem roPlain_slotCellsRO (o : BitVec 64) (sl : ClassSlot) (P : BitVec 64) : ROPlain (slotCellsRO o sl P) := by
  cases sl <;> exact roPlain_SlotCellsRO _ _ _ _ _ _

theorem roPlain_slotArrRO : ∀ (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)),
    ROPlain (slotArrRO A sls Ps)
  | A, sl :: sls, P :: Ps => by
    unfold slotArrRO; exact (roPlain_slotCellsRO _ _ _).sepConj (roPlain_slotArrRO _ _ _)
  | A, [], Ps => by unfold slotArrRO; exact ROPlain.emp
  | A, _ :: _, [] => by unfold slotArrRO; exact ROPlain.emp

theorem roPlain_RdRO (o : BitVec 64) (rd : ClassRead) (ncls : Nat) (SA RC : BitVec 64) (Ps : List (BitVec 64)) :
    ROPlain (RdRO o rd ncls SA RC Ps) := by
  unfold RdRO RdCellsRO
  exact ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj
    (ROPlain.pointsTo64RO _ _)))).sepConj (roPlain_slotArrRO _ _ _)

theorem roPlain_ROCells : ∀ R : RO, ROPlain (ROCells R)
  | [] => by unfold ROCells; exact ROPlain.emp
  | c :: R => by unfold ROCells; exact (ROPlain.pointsToWords64RO _ _).sepConj (roPlain_ROCells R)

end ROPl

end ConLecheX86.F2.Prove.F11.Dgen.REd
