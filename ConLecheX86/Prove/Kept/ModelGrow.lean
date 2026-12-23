import ConLecheX86.Prove.Kept.ModelLink

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept

/-- An expression node of a store is one of every larger store. -/
theorem IsE.ext {st st' : Store} (hext : st ≤ st') {h : Nat} (hE : IsE st h) : IsE st' h := by
  obtain ⟨n, hn⟩ := (IsE_def st h).mp hE
  refine (IsE_def st' h).mpr ⟨n, ?_⟩
  change st.nodes[h]?.map Entry.node = some (.e n) at hn
  show st'.nodes[h]?.map Entry.node = _
  cases he : st.nodes[h]? with
  | none => rw [he] at hn; cases hn
  | some ent => rw [hext.nodes h ent he]; rw [he] at hn; exact hn

theorem T12Rel.grow {s s' : RState} {ws ws' : List (BitVec 64)} (hr : T12Rel s ws) (h1 : s'.t1 = s.t1)
    (h2 : s'.t2 = s.t2) (hext : s.store ≤ s'.store)
    (hold : ∀ h, IsE s.store h → ws'.getD (h + 2) 0#64 = ws.getD (h + 2) 0#64)
    (hnew : ∀ h, IsE s'.store h → ¬ IsE s.store h → ws'.getD (h + 2) 0#64 = 0#64) : T12Rel s' ws' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hE'
    rw [h1]
    by_cases hE : IsE s.store h
    · rw [hold h hE]; exact hr.t1 h hE
    · rw [hnew h hE' hE]
      cases hg : s.t1.get? h with
      | none => rfl
      | some _ => exact absurd (hr.t1dom h (by rw [hg]; rfl)) hE
  · intro h hE'
    rw [h2]
    by_cases hE : IsE s.store h
    · rw [hold h hE]; exact hr.t2 h hE
    · rw [hnew h hE' hE]
      cases hg : s.t2.get? h with
      | none => rfl
      | some _ => exact absurd (hr.t2dom h (by rw [hg]; rfl)) hE
  · intro h hs; rw [h1] at hs; exact (hr.t1dom h hs).ext hext
  · intro h hs; rw [h2] at hs; exact (hr.t2dom h hs).ext hext

/-- The X-records' relation reads only `xrec`, `xLog` and `xRecLim` (cap16; the last is closed by `rfl` or an
assumption at the call). -/
theorem XRel.congr {s s' : RState} {t : XImg} (hr : XRel s t) (hx : s'.xrec = s.xrec) (hl : s'.xLog = s.xLog)
    (hq : s'.xRecLim = s.xRecLim := by first | rfl | assumption) :
    XRel s' t := by
  obtain ⟨hok, hinv, hlg, hlim, htop, hrlim, hsize, hmap, hbig⟩ := hr
  exact ⟨hok, hinv, by rw [hl]; exact hlg, by rw [hl]; exact hlim, htop, by rw [hq]; exact hrlim,
    by rw [hx]; exact hsize, fun h hh => by rw [hx]; exact hmap h hh, fun h hh => by rw [hx]; exact hbig h hh⟩

/-- The PAIR's relation reads only `pair` and `pairLog`. -/
theorem PairRel.congr {s s' : RState} {p : PairImg} (hr : PairRel s p) (hp : s'.pair = s.pair)
    (hl : s'.pairLog = s.pairLog) : PairRel s' p := by
  obtain ⟨hok, hlg, hsets, hbig, hvals⟩ := hr
  exact ⟨hok, by rw [hl]; exact hlg, fun j hj => by rw [hp]; exact hsets j hj, fun j hj => by rw [hp]; exact hbig j hj,
    hvals⟩

/-- **The kept tables through a step of the other tables or of the store.** -/
theorem KRel.grow {s s' : RState} {ws ws' : List (BitVec 64)} {t : XImg} {p : PairImg} (hr : KRel s ws t p)
    (h1 : s'.t1 = s.t1) (h2 : s'.t2 = s.t2) (hx : s'.xrec = s.xrec) (hxl : s'.xLog = s.xLog)
    (hp : s'.pair = s.pair) (hpl : s'.pairLog = s.pairLog) (hext : s.store ≤ s'.store)
    (hold : ∀ h, IsE s.store h → ws'.getD (h + 2) 0#64 = ws.getD (h + 2) 0#64)
    (hnew : ∀ h, IsE s'.store h → ¬ IsE s.store h → ws'.getD (h + 2) 0#64 = 0#64)
    (hxr : s'.xRecLim = s.xRecLim := by first | rfl | assumption) : KRel s' ws' t p :=
  ⟨hr.t12.grow h1 h2 hext hold hnew, hr.x.congr hx hxl hxr, hr.pair.congr hp hpl⟩

end ConLecheX86.Prove.Kept
