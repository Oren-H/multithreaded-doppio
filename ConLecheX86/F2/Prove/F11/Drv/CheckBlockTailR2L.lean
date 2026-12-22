import ConLecheX86.M4b.BlockTail
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Drv.CheckBlockTailR2L

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2L
open_if_ns ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlockTail ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L

variable {σ : Type}

/-! ## Running an `AM` block, inverted -/

variable [IndCtx σ]

/-! ## 1. `classRecTysOk` -/

theorem classRecTysOk_length {mode : ConLeche.CheckMode} {fe : EnvV} {g : ClassGen} {k : Nat} :
    ∀ {rcs : List RecShape} {cvs : List CValH} {cs : List Nat} {s s' : σ} {xs : List CValH},
      classRecTysOkF2 mode fe g k rcs cvs cs s = .ok (xs, s') → xs.length ≤ rcs.length := by
  intro rcs
  induction rcs with
  | nil =>
    intro cvs cs s s' xs h
    rw [classRecTysOkF2.eq_2] at h
    obtain ⟨rfl, _⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.pure_ok h
    exact Nat.le_refl 0
  | cons rc rcs ih =>
    intro cvs cs s s' xs h
    cases cvs with
    | nil =>
      rw [classRecTysOkF2.eq_3 mode fe g k (rc :: rcs) [] cs (fun hh => nomatch hh)
        (fun _ _ _ _ _ _ _ hh _ => nomatch hh)] at h
      exact (ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.fail_ok h).elim
    | cons cvRi cvs =>
      cases cs with
      | nil =>
        rw [classRecTysOkF2.eq_3 mode fe g k (rc :: rcs) (cvRi :: cvs) [] (fun hh => nomatch hh)
          (fun _ _ _ _ _ _ _ _ hh => nomatch hh)] at h
        exact (ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.fail_ok h).elim
      | cons c cs =>
        rw [classRecTysOkF2.eq_1] at h
        obtain ⟨x, s₁, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
        obtain ⟨xs', s₂, h2, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
        obtain ⟨rfl, _⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.pure_ok h
        have := ih h2
        simp only [List.length_cons]
        omega

/-! ## 2. `classRecsRulesOk` -/

theorem classRecsRulesOk_length {mode : ConLeche.CheckMode} {feR : EnvV} {pushed : List Handle} {g : ClassGen}
    {recCls : List Nat} {cvGs : List CValH} :
    ∀ {cvs : List CValH} {cs : List Nat} {s s' : σ} {out : List (CValH × TargetMajor × List Handle)},
      classRecsRulesOkF2 mode feR pushed g recCls cvGs cvs cs s = .ok (out, s') → out.length ≤ cvs.length := by
  intro cvs
  induction cvs with
  | nil =>
    intro cs s s' out h
    rw [classRecsRulesOkF2.eq_2 mode feR pushed g recCls cvGs [] cs (fun _ _ _ _ hh _ => nomatch hh)] at h
    obtain ⟨rfl, _⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.pure_ok h
    exact Nat.le_refl 0
  | cons cvG cvs ih =>
    intro cs s s' out h
    cases cs with
    | nil =>
      rw [classRecsRulesOkF2.eq_2 mode feR pushed g recCls cvGs (cvG :: cvs) [] (fun _ _ _ _ _ hh => nomatch hh)] at h
      obtain ⟨rfl, _⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.pure_ok h
      exact Nat.zero_le _
    | cons c cs =>
      rw [classRecsRulesOkF2.eq_1] at h
      obtain ⟨rhss, s₁, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
      obtain ⟨m, s₂, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
      obtain ⟨rest, s₃, h3, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
      obtain ⟨rfl, _⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.pure_ok h
      have := ih h3
      simp only [List.length_cons]
      omega

/-! ## 3. `genRecCheck` and `checkBlockRec` -/

theorem genRecCheck_length {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {nb : Bool}
    {params : List Handle} {tbl : List NestCtorNf} {rd : ClassRead} {ms : List TargetMajor}
    {block : List CInfoH} {s s' : σ} {fe2 : EnvV} {out : List (CValH × TargetMajor × List Handle)}
    (h : genRecCheckF2 mode fe p nb params tbl rd ms block s = .ok ((fe2, out), s')) :
    out.length ≤ p.recs.length := by
  unfold genRecCheckF2 at h
  obtain ⟨_, s₁, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
  obtain ⟨cvRis, s₂, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
  have h := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.jp_if_fail h
  obtain ⟨s₃, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.jp_if_unless_fail h
  obtain ⟨ms2, s₄, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
  obtain ⟨ctors, s₅, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
  have h := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.jp_unless_fail h
  obtain ⟨formerTysC, s₆, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
  obtain ⟨elim, s₇, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
  obtain ⟨pre?, s₈, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
  cases pre? with
  | none => exact (ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.fail_ok h).elim
  | some pre =>
    obtain ⟨cvGs, s₉, hG, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
    generalize classFeR p cvGs rd.recCls fe = q at h
    obtain ⟨feR, prevs⟩ := q
    obtain ⟨_, s₁₀, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
    obtain ⟨_, s₁₁, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
    obtain ⟨out', s₁₂, hO, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
    obtain ⟨_, s₁₃, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
    obtain ⟨_, s₁₄, _, h⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.bind_ok h
    obtain ⟨he, _⟩ := ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L.pure_ok h
    have hout : out = out' := congrArg Prod.snd he
    rw [hout]
    exact Nat.le_trans (classRecsRulesOk_length hO) (classRecTysOk_length hG)

/-- The same for `checkBlockRec` (it is `genRecCheck`). -/
theorem checkBlockRec_length {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {nested : Bool}
    {params : List Handle} {tbl : List NestCtorNf} {rd : ClassRead} {ms : List TargetMajor}
    {block : List CInfoH} {s s' : σ} {fe2 : EnvV} {out : List (CValH × TargetMajor × List Handle)}
    (h : checkBlockRecF2 mode fe p nested params tbl rd ms block s = .ok ((fe2, out), s')) :
    out.length ≤ p.recs.length :=
  genRecCheck_length h

/-- The form `ib_rule_out_all`'s contract asks (`OutAll.roC`: `x.out.length < 2 ^ 40`), from the tail's bound on
the stream's recursors. -/
theorem checkBlockRec_length_lt {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {nested : Bool}
    {params : List Handle} {tbl : List NestCtorNf} {rd : ClassRead} {ms : List TargetMajor}
    {block : List CInfoH} {s s' : σ} {fe2 : EnvV} {out : List (CValH × TargetMajor × List Handle)}
    (h : checkBlockRecF2 mode fe p nested params tbl rd ms block s = .ok ((fe2, out), s'))
    (hr : p.recs.length < 2 ^ 32) : out.length < 2 ^ 40 :=
  Nat.lt_of_le_of_lt (checkBlockRec_length h) (Nat.lt_trans hr (by decide))

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2L
