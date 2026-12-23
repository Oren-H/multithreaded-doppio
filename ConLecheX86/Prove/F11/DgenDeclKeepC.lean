import ConLecheX86.Prove.F11.DgenDeclKeepB

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.DgenDeclKeepB

namespace ConLecheX86.Prove.F11.DgenDeclKeepC

variable (T : TierI)

/-! ## The two callees that need no row -/

/-- **`flushCaches` declares nothing**: it is `pure ()`. -/
theorem dk_flushCaches : DK (@flushCaches RState) := by
  unfold flushCaches; dkA

/-- **`structElimLevel` declares nothing**: both of its branches are a level intern
(`internLNode (.param elim)` at the large eliminator, `internLNode .zero` at the small one). -/
theorem dk_structElimLevel (elim : Handle) (large : Bool) :
    DK (@structElimLevel RState T.I elim large) := by
  unfold structElimLevel; dkA

theorem dk_bumpLGenN (n : Nat) : DK (@bumpLGenN RState T.I n) := by
  intro σ v σ' h
  have h' : (Except.ok ((), Nat.repeat (@IndCtx.bumpGen RState T.I) n σ) : Except Exit (Unit × RState))
      = .ok (v, σ') := h
  cases h'
  have hs : ∀ (k : Nat) (s : RState),
      (Nat.repeat (@IndCtx.bumpGen RState T.I) k s).store = s.store := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      show (T.I.bumpGen (Nat.repeat (@IndCtx.bumpGen RState T.I) k s)).store = s.store
      rw [T.bumpGen_eq]
      exact ih s
  rw [hs n σ]
  try rfl

theorem dk_classesNfs (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys : List Handle) (tbl : List NestCtorNf) (ms : List TargetMajor) :
    DK (@classesNfs RState T.I mode fe p formerTys tbl ms) := by
  intro σ v σ' h
  exact dk_of_T T (@classesNfs_dk RState T.I (law_T T hT) mode fe p formerTys tbl ms) h

/-! ## The stage -/

/-- **`ib_gen_rec_check`'s model declares nothing**, given the tier's law and its four recursive callees.

Every successful run of `genRecCheck` leaves the store's three declaration numbers as it found them. The six
callees that are proved are discharged here; the four that recurse over the block's classes are the
hypotheses `h_ctors`, `h_pre`, `h_rtys`, `h_rules`, in the shape their own lemma will have. -/
theorem dk_genRecCheck (hT : KeepsFlags T)
    (h_ctors : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
        (rd : ClassRead) (ms : List TargetMajor) (c : Nat) (rest : List TargetMajor),
        DK (@classesCtors RState T.I mode fe p formerTys rd ms c rest))
    (h_pre : ∀ (g : ClassGen), DK (@ClassGen.prefixBinders RState T.I g))
    (h_rtys : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat)
        (rcs : List RecShape) (cvs : List CValH) (cs : List Nat),
        DK (@classRecTysOk RState T.I mode fe g k rcs cvs cs))
    (h_rules : ∀ (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen)
        (recCls : List Nat) (cvGs cvs : List CValH) (cs : List Nat),
        DK (@classRecsRulesOk RState T.I mode feR pushed g recCls cvGs cvs cs))
    (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (nestedBit : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor)
    (block : List CInfoH) :
    DK (@genRecCheck RState T.I mode fe p nestedBit params tbl rd ms block) := by
  have h_pins := dk_targetRecPins T
  have h_stream := dk_classStreamRecs T hT
  have h_large := dk_blockLargeElimAllowed T
  have h_fty := dk_classFormerTy T hT
  have h_nfs := dk_classesNfs T hT
  have h_elim := dk_structElimLevel T
  have h_flush := dk_flushCaches
  have h_bump := dk_bumpLGenN T
  unfold genRecCheck
  dkA

theorem gen_rec_check_decl (hT : KeepsFlags T)
    (h_ctors : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
        (rd : ClassRead) (ms : List TargetMajor) (c : Nat) (rest : List TargetMajor),
        DK (@classesCtors RState T.I mode fe p formerTys rd ms c rest))
    (h_pre : ∀ (g : ClassGen), DK (@ClassGen.prefixBinders RState T.I g))
    (h_rtys : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat)
        (rcs : List RecShape) (cvs : List CValH) (cs : List Nat),
        DK (@classRecTysOk RState T.I mode fe g k rcs cvs cs))
    (h_rules : ∀ (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen)
        (recCls : List Nat) (cvGs cvs : List CValH) (cs : List Nat),
        DK (@classRecsRulesOk RState T.I mode feR pushed g recCls cvGs cvs cs))
    {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {nestedBit : Bool}
    {params : List Handle} {tbl : List NestCtorNf} {rd : ClassRead} {ms : List TargetMajor}
    {block : List CInfoH} {σ σ' : RState} {v : EnvV × List (CValH × TargetMajor × List Handle)}
    (h : @genRecCheck RState T.I mode fe p nestedBit params tbl rd ms block σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  dk_genRecCheck T hT h_ctors h_pre h_rtys h_rules mode fe p nestedBit params tbl rd ms block σ v σ' h

end ConLecheX86.Prove.F11.DgenDeclKeepC
