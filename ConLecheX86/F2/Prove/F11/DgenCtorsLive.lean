import ConLecheX86.F2.Prove.F11.DgenRFt
import ConLecheX86.F2.Prove.F11.DgenRFcP0
import ConLecheX86.F2.Prove.F11.DgenRFcMade
import ConLecheX86.F2.Prove.F11.DgenCtorsLink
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
import ConLecheX86.F2.Prove.Store.FixMakers2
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

/-! ## Where a generated constructor's name and recorded type come from -/

section Src

variable {I : IndCtx RState}

/-- **One generated constructor**: its `cv` is the constructor it was read for, and its `tyN` is the type of an
entry of ITS CLASS's table entries -- and the class is the one at index `c` of `ms` (the default class has no
entries, so the out-of-range arm of `targetMajorAt` cannot answer). -/
theorem ctorOf_src {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {rd : ClassRead} {ms : List TargetMajor} {c : Nat} {ctor : CValH × Nat} {s s' : RState} {x : ClassCtor}
    (h : @classCtorOfF2 RState I mode fe p fts rd ms c ctor s = .ok (x, s')) :
    ∃ m, ms[c]? = some m ∧ x.cv = ctor.1 ∧ ∃ e0 ∈ m.nfs, x.tyN = e0.ty := by
  simp only [classCtorOfF2] at h
  obtain ⟨m, s1, hm, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
  have hms : ms[c]? = some m := by
    rcases hc : ms[c]? with _ | m'
    · exfalso
      simp only [targetMajorAtF2, hc, targetMajorDefaultMkF2] at hm
      obtain ⟨anon, sa, -, hm⟩ := ConLecheX86.Link.RM.bind_ok.mp hm
      obtain ⟨ls, sb, -, hm⟩ := ConLecheX86.Link.RM.bind_ok.mp hm
      obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp hm
      simp only [List.filter_nil] at h
      exact nomatch h
    · simp only [targetMajorAtF2, hc] at hm
      obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp hm
      rfl
  refine ⟨m, hms, ?_⟩
  cases hes : List.filter (fun y => y.ctor == ctor.fst.name) m.nfs with
  | nil => rw [hes] at h; exact nomatch h
  | cons e0 tl =>
    rw [hes] at h
    dsimp only at h
    obtain ⟨q, s2, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨o, s3, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    rcases o with _ | ⟨fvs, snd⟩
    · exact nomatch h
    · dsimp only at h
      obtain ⟨kinds, s4, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
      obtain ⟨uu, s5, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
      obtain ⟨t0, s6, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
      obtain ⟨o2, s7, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
      rcases o2 with _ | tyD
      · exact nomatch h
      · obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
        have he0 : e0 ∈ m.nfs := by
          have hmem : e0 ∈ List.filter (fun y => y.ctor == ctor.fst.name) m.nfs := by
            rw [hes]; exact List.mem_cons_self
          exact (List.mem_filter.mp hmem).1
        exact ⟨rfl, e0, he0, rfl⟩

/-- **A class's generated constructors**: each one's `cv` is one of the constructors it was read for, and its
`tyN` is the type of an entry of class `c` of `ms`. -/
theorem ctorsOf_src {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {rd : ClassRead} {ms : List TargetMajor} {c : Nat} :
    ∀ (cs : List (CValH × Nat)) (s s' : RState) (xs : List ClassCtor),
    @classCtorsOfF2 RState I mode fe p fts rd ms c cs s = .ok (xs, s') →
    ∀ x ∈ xs, ∃ m, ms[c]? = some m ∧ (∃ ct ∈ cs, x.cv = ct.1) ∧ ∃ e0 ∈ m.nfs, x.tyN = e0.ty
  | [], s, s', xs, h => by
    simp only [classCtorsOfF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    intro x hx
    cases hx
  | ctor :: cs, s, s', xs, h => by
    simp only [classCtorsOfF2] at h
    obtain ⟨x0, s1, h1, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨ys, s2, h2, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨m, hm, hcv, he⟩ := ctorOf_src h1
      exact ⟨m, hm, ⟨ctor, List.mem_cons_self, hcv⟩, he⟩
    · obtain ⟨m, hm, ⟨ct, hct, hcv⟩, he⟩ := ctorsOf_src cs s1 _ ys h2 x hx
      exact ⟨m, hm, ⟨ct, List.mem_cons.2 (Or.inr hct), hcv⟩, he⟩

/-- **Every class's generated constructors**: each one's `cv` is a constructor of a class of the walked list, and
its `tyN` the type of an entry of a class of `ms`. -/
theorem ctors_src {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {rd : ClassRead} {ms : List TargetMajor} :
    ∀ (L : List TargetMajor) (c : Nat) (s s' : RState) (u : List (List ClassCtor)),
    @classesCtorsF2 RState I mode fe p fts rd ms c L s = .ok (u, s') →
    ∀ xs ∈ u, ∀ x ∈ xs, (∃ M ∈ ms, ∃ e0 ∈ M.nfs, x.tyN = e0.ty) ∧ ∃ M ∈ L, ∃ ct ∈ M.ctors, x.cv = ct.1
  | [], c, s, s', u, h => by
    simp only [classesCtorsF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    intro xs hxs
    cases hxs
  | m :: rest, c, s, s', u, h => by
    simp only [classesCtorsF2] at h
    obtain ⟨xs0, s1, h1, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨xss, s2, h2, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    intro xs hxs x hx
    rcases List.mem_cons.mp hxs with rfl | hxs
    · obtain ⟨M, hM, ⟨ct, hct, hcv⟩, e0, he0, hty⟩ := ctorsOf_src m.ctors s s1 xs h1 x hx
      exact ⟨⟨M, List.mem_of_getElem? hM, e0, he0, hty⟩, m, List.mem_cons_self, ct, hct, hcv⟩
    · obtain ⟨hA, M, hM, hB⟩ := ctors_src rest (c + 1) s1 _ xss h2 xs hxs x hx
      exact ⟨hA, M, List.mem_cons.2 (Or.inr hM), hB⟩

end Src

/-! ## The field -/

variable [XHost] (T : TierI)

/-- **`RFt.FtOpen.ctors_live`**: every generated constructor of the two runs is live in the store the second ends
in. `hx2` and `htyD` are the caller's two facts at the call (see the module doc). -/
theorem ctors_live_P0C (nd : Nat) (a : IArgs T GA) (σ0 σ1 σ2 : RState) (x0 : KImg T.V)
    (v : List TargetMajor) (u : List (List ClassCtor)) (hent : EntOK T (P0C T nd) a)
    (hx0 : a.σ.store.Ext σ0.store) (hrep : KRep T.V a.fe x0 σ0)
    (hN : @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.tbl a.a.ms σ0 = .ok (v, σ1))
    (hC : @classesCtorsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.rd v 0 v σ1 = .ok (u, σ2))
    (hx2 : a.σ.store.Ext σ2.store)
    (htyD : ∀ xs ∈ u, ∀ y ∈ xs, LiveE σ2.store y.tyD) :
    ∀ xs ∈ u, ∀ y ∈ xs, G4.P2.CctLive σ2.store y := by
  obtain ⟨-, hL, -⟩ := RFc.entry_facts T hent
  have htbl : ∀ e ∈ a.a.tbl, NfLive a.σ.store e := hL.2.2.2.2.2.2.1
  have hcls : ∀ M ∈ a.a.ms, TmLiveG a.σ.store M := hL.2.2.2.2.2.2.2.1
  obtain ⟨-, hvk⟩ := nfs_link (I := T.I) a.a.ms σ0 σ1 v hN
  intro xs hxs y hy
  obtain ⟨⟨M, hMv, e0, he0, hty⟩, M2, hM2v, ct, hct, hcv⟩ :=
    ctors_src (I := T.I) v 0 σ1 σ2 u hC xs hxs y hy
  refine ⟨?_, htyD xs hxs y hy, ?_⟩
  ·
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hM2v
    obtain ⟨⟨M0, hM0, hM2eq⟩, -⟩ := hvk j M2 hj
    have hctors : M2.ctors = M0.ctors := by rw [hM2eq]
    have hct0 : ct ∈ M0.ctors := hctors ▸ hct
    have hlive := (hcls M0 (List.mem_of_getElem? hM0)).2.2.2.2.2.1 ct hct0
    have hnm : Leaf.LiveNm a.σ.store ct.1.name := hlive.2.1
    rw [hcv]
    exact Leaf.LiveNm.ext hx2 hnm
  ·
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hMv
    obtain ⟨-, hsub⟩ := hvk i M hi
    have he : e0 ∈ a.a.tbl := hsub e0 he0
    have hlive : LiveE a.σ.store e0.ty := (htbl e0 he).2.2.1
    rw [hty]
    exact hlive.ext hx2

end ConLecheX86.F2.Prove.F11.Dgen
