import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockModel2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo mSort mElim mRecs ipOf
  parts_len)

variable [XHost] (T : TierI)

/-! ## The block's level parameters are member 0's -/

theorem lps0_eq {a : IArgs T RbA} {cv : CValH} (hcv : (RbCut.cvTs a)[0]? = some cv) :
    RbCut.lps0 a = cv.levelParams := by
  have h : (RbCut.cvTs a).head? = some cv := by
    rw [List.head?_eq_getElem?]; exact hcv
  simp only [RbCut.lps0, h, Option.map_some, Option.getD_some]

/-! ## The large test answers `none`: the three small arms -/

/-- The large test of `mElim`, as `Psmall.small` states it. -/
abbrev largeTest (lps rlps : List Handle) : Option Handle :=
  match rlps with
  | [] => none
  | elim :: relps => if relps == lps && !lps.contains elim then some elim else none

/-- **(a) no level parameter**: recursor 0's list is empty. -/
theorem large_of_nil {lps rlps : List Handle} (h : rlps.length = 0) : largeTest lps rlps = none := by
  cases rlps with
  | nil => rfl
  | cons _ _ => simp at h

/-- **(b) the tail differs**: everything after the head is not the block's list. -/
theorem large_of_tail_ne {lps rlps : List Handle} (h : rlps.drop 1 ≠ lps) : largeTest lps rlps = none := by
  cases rlps with
  | nil => rfl
  | cons e r =>
    have hne : r ≠ lps := by simpa using h
    have hb : (r == lps) = false := by simpa using hne
    simp [largeTest, hb]

/-- **(c) the head is taken**: recursor 0's first level parameter is already one of the block's. -/
theorem large_of_head_mem {lps rlps : List Handle} (hne : rlps.length ≠ 0) (h : rlps.headD 0 ∈ lps) :
    largeTest lps rlps = none := by
  cases rlps with
  | nil => rfl
  | cons e r =>
    have hc : lps.contains e = true := by simpa using h
    show (if (r == lps && !lps.contains e) = true then some e else none) = none
    rw [hc]
    simp

theorem zSmallArm {a : IArgs T RbA} {cv : CValH} (hcv : (RbCut.cvTs a)[0]? = some cv)
    (h : ∀ r, (RbCut.recs a)[0]? = some r →
      r.1.levelParams.length = 0 ∨ r.1.levelParams.drop 1 ≠ RbCut.lps0 a ∨
        (r.1.levelParams.length ≠ 0 ∧ r.1.levelParams.headD 0 ∈ RbCut.lps0 a)) :
    ∀ r, (RbCut.recs a)[0]? = some r →
      (match r.1.levelParams with
        | [] => none
        | elim :: relps => if relps == cv.levelParams && !cv.levelParams.contains elim then some elim
          else none) = (none : Option Handle) := by
  intro r hr
  have hl := lps0_eq T hcv
  rcases h r hr with h0 | htl | ⟨hne, hmem⟩
  · exact large_of_nil h0
  · exact large_of_tail_ne (by rw [← hl]; exact htl)
  · exact large_of_head_mem hne (by rw [← hl]; exact hmem)

/-- **`mElim` takes the large arm**: recursor 0's level parameters are `elim :: relps` with `relps` the block's
list and `elim` not in it, so the test answers `some elim` and the shape is `large`. -/
theorem mElim_large {lps relps : List Handle} {elim : Handle} {members : List MemberShape}
    {recsL : List RecShape} {nP : Nat} {sv : Handle} {isProp : Bool} {σ0 : RState}
    (hrel : relps = lps) (hfresh : elim ∉ lps) :
    (@mElim RState T.I lps (elim :: relps) members recsL nP sv isProp) σ0
      = .ok (⟨members, recsL, nP, elim, sv, true, isProp, none⟩, σ0) := by
  letI : IndCtx RState := T.I
  have hc : lps.contains elim = false := by simpa using hfresh
  subst hrel
  unfold mElim
  simp only [beq_self_eq_true, hc, Bool.not_false, Bool.and_true, ite_true]
  rfl

theorem zReadBlockRun {a : IArgs T RbA} {g : G T} {cv : CValH}
    {r : CValH × Nat × Nat × Bool × List RecRuleH} {sv lvls elim : Handle} {relps : List Handle}
    {eq : Option Bool} {groups : List (List (CValH × Nat))} {recsL : List RecShape}
    (hsplit : blockSplit a.a.block = some (RbCut.cvTs a, RbCut.ctors a, RbCut.recs a))
    (hcv : (RbCut.cvTs a)[0]? = some cv) (hr : (RbCut.recs a)[0]? = some r)
    (htlen : (RbCut.cvTs a).length = a.a.nT) (hclen : (RbCut.ctors a).length = a.a.nC)
    (hcnt : RbCut.CountsOK T a g.ns)
    (htl : RbCut.TlUpTo a a.a.nT) (hcp : RbCut.CpUpTo a a.a.nC) (hcl : RbCut.ClUpTo a a.a.nC)
    (hrun : MRun T a g cv sv lvls eq groups recsL)
    (hlps : r.1.levelParams = elim :: relps) (hrel : relps = RbCut.lps0 a)
    (hfresh : elim ∉ RbCut.lps0 a) :
    (@readBlockF2 RState T.I a.a.nPd a.a.block) a.σ
      = .ok (.ok ⟨membersOf T a g.ns groups, recsL, a.a.nPd, elim, sv, true, ipOf eq,
          blockFlagsOf a.a.block⟩, g.σ) := by
  letI : IndCtx RState := T.I
  obtain ⟨s1, s2, s3, z, hsort, hzero, heq, hpl⟩ := hrun.mid
  have hlv : RbCut.lps0 a = cv.levelParams := lps0_eq T hcv
  rcases hcs : RbCut.cvTs a with _ | ⟨cvT0, cvTs'⟩
  · rw [hcs] at hcv; simp at hcv
  rcases hrs : RbCut.recs a with _ | ⟨r0, rs'⟩
  · rw [hrs] at hr; simp at hr
  have hcv0 : cvT0 = cv := by rw [hcs] at hcv; simpa using hcv
  have hr0 : r0 = r := by rw [hrs] at hr; simpa using hr
  subst hcv0; subst hr0
  have htake1 : (RbCut.cvTs a).take a.a.nT = RbCut.cvTs a := by
    rw [← htlen]; exact List.take_length
  have htake2 : (RbCut.ctors a).take a.a.nC = RbCut.ctors a := by
    rw [← hclen]; exact List.take_length
  have htl' : ((cvT0 :: cvTs').all fun c => c.levelParams == cvT0.levelParams) = true := by
    have h := htl
    simp only [RbCut.TlUpTo] at h
    rw [htake1, hlv, hcs] at h
    exact h
  have hcp' : ((RbCut.ctors a).all fun c => c.2.1 == a.a.nPd) = true := by
    have h := hcp
    simp only [RbCut.CpUpTo, htake2] at h
    exact h
  have hcl' : ((RbCut.ctors a).all fun c => c.1.levelParams == cvT0.levelParams) = true := by
    have h := hcl
    simp only [RbCut.ClUpTo, htake2, hlv] at h
    exact h
  have hmem : (((cvT0 :: cvTs').zip g.ns).zip groups).map
      (fun q => (⟨q.1.1, q.1.1, q.1.2, q.2⟩ : MemberShape)) = membersOf T a g.ns groups := by
    simp only [membersOf, hcs]
  rw [hcs] at htlen
  refine RbCut.readBlock_run
      (shape := ⟨membersOf T a g.ns groups, recsL, a.a.nPd, elim, sv, true, ipOf eq, none⟩)
      (s5 := g.σ) (recsL := recsL) (groups := groups)
      (by rw [hsplit, hcs, hrs]) ?_ htl' hcp' hcl' hsort hzero heq hpl ?_ ?_ ?_
  ·
    have h := hcnt
    simp only [RbCut.CountsOK, RbCut.names, hcs, ← htlen, ← hclen, hrs] at h ⊢
    exact h
  ·
    have h := hrun.groups
    simp only [RbCut.names, RbCut.ctors, hcs, ← htlen] at h ⊢
    exact h
  ·
    have h := hrun.recsL
    simp only [RbCut.names, hcs, hrs] at h ⊢
    exact h
  ·
    rw [hlps, hmem]
    exact mElim_large T (hrel.trans hlv) (by rw [← hlv]; exact hfresh)

end ConLecheX86.F2.Prove.F11.Blk.RbTail
