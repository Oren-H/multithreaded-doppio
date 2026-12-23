import ConLecheX86.Prove.F11.Drv.PassRec

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.PassShape

open ConLecheX86.Prove.F11.Drv

/-- The new header `hdr1` is `hdr0` with the result sort `s` (word 2's high half) and `isProp` (word 3's bit 1). -/
def HdrCopy (hdr0 hdr1 : List (BitVec 64)) (s : Handle) (ip : Bool) : Prop :=
  hdr1.length = 9 ∧ (∀ j, j ≠ 2 → j ≠ 3 → hdr1.getD j 0#64 = hdr0.getD j 0#64) ∧ lo32 hdr1 2 = lo32 hdr0 2 ∧
    (hi32 hdr1 2).toNat = s ∧ hi32 hdr1 3 = hi32 hdr0 3 ∧ (lo32 hdr1 3).getLsbD 1 = ip ∧
    (∀ i, i ≠ 1 → (lo32 hdr1 3).getLsbD i = (lo32 hdr0 3).getLsbD i)

/-! ## The chunk facts are monotone -/

section Mono

variable {R R' : RO} (hsub : ∀ c ∈ R, c ∈ R')
include hsub

theorem InRO.mono {a : BitVec 64} {w : List (BitVec 64)} (h : InRO R a w) : InRO R' a w := by
  obtain ⟨c, hc, o, ha, hl, hw⟩ := h
  exact ⟨c, hsub c hc, o, ha, hl, hw⟩

theorem LpsIn.mono {L : BitVec 64} {l : List Handle} (h : LpsIn R L l) : LpsIn R' L l := by
  obtain ⟨lw, hin, hat⟩ := h
  exact ⟨lw, InRO.mono hsub hin, hat⟩

theorem CsIn.mono {b : Blk} {a : BitVec 64} {c : CValH × Nat} (h : G2.CsIn R b a c) : G2.CsIn R' b a c := by
  obtain ⟨cw, hin, h⟩ := h
  exact ⟨cw, InRO.mono hsub hin, h⟩

theorem MsIn.mono {b : Blk} {cs a : BitVec 64} {ms : MemberShape} (h : G2.MsIn R b cs a ms) :
    G2.MsIn R' b cs a ms := by
  obtain ⟨e, hin, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨e, InRO.mono hsub hin, h1, h2, h3, h4, h5, h6, h7, fun j hj => CsIn.mono hsub (h8 j hj)⟩

theorem RsIn.mono {a : BitVec 64} {rc : RecShape} (h : RsIn R a rc) : RsIn R' a rc := by
  obtain ⟨e, rw, hin, h1, h2, h3, h4, h5, h6, hrin, h7⟩ := h
  exact ⟨e, rw, InRO.mono hsub hin, h1, h2, h3, h4, h5, h6, InRO.mono hsub hrin, h7⟩

theorem MsEntry.mono {mw cw : List (BitVec 64)} {t : Nat} {ms : MemberShape} (h : MsEntry R mw cw t ms) :
    MsEntry R' mw cw t ms :=
  { h with lps := LpsIn.mono hsub h.lps }

end Mono

/-! ## The copy -/

section Copy

variable {hdr0 hdr1 : List (BitVec 64)} {s : Handle} {ip : Bool}

theorem copy_getD (hc : HdrCopy hdr0 hdr1 s ip) {j : Nat} (h2 : j ≠ 2) (h3 : j ≠ 3) :
    hdr1.getD j 0#64 = hdr0.getD j 0#64 := hc.2.1 j h2 h3

theorem copy_lo (hc : HdrCopy hdr0 hdr1 s ip) {j : Nat} (h2 : j ≠ 2) (h3 : j ≠ 3) : lo32 hdr1 j = lo32 hdr0 j := by
  unfold lo32; rw [copy_getD hc h2 h3]

theorem copy_hi (hc : HdrCopy hdr0 hdr1 s ip) {j : Nat} (h2 : j ≠ 2) (h3 : j ≠ 3) : hi32 hdr1 j = hi32 hdr0 j := by
  unfold hi32; rw [copy_getD hc h2 h3]

end Copy

/-- **The readers' view of the new SHAPE.** `ShapeRd` of `p0` at `pa` in `R`, its header `hdr0` (every header of
length 9 at `pa` in `R` is `hdr0`: `huniq`), a copy `hdr1` at `a1` in a larger chunk list `R'`: `ShapeRd` of
`{p0 with resSort := s, isProp := ip}` at `a1` in `R'`. -/
theorem shapeRd_copy {R R' : RO} {b : Blk} {pa a1 : BitVec 64} {p0 : BlockShape} {hdr0 hdr1 : List (BitVec 64)}
    {s : Handle} {ip : Bool} (hsub : ∀ c ∈ R, c ∈ R') (h0 : ShapeRd R b pa p0)
    (huniq : ∀ h, InRO R pa h → h.length = 9 → h = hdr0) (hin1 : InRO R' a1 hdr1)
    (hc : HdrCopy hdr0 hdr1 s ip) :
    ShapeRd R' b a1 { p0 with resSort := s, isProp := ip } := by
  obtain ⟨hdr, mw, cw, hS, hG, ⟨rs, hrs, hRT⟩, hNR, hK⟩ := h0
  have hh : hdr = hdr0 := huniq hdr hS.hdrIn hS.hlen
  subst hh
  have e6 : hdr1.getD 6 0#64 = hdr.getD 6 0#64 := copy_getD hc (by decide) (by decide)
  have e7 : hdr1.getD 7 0#64 = hdr.getD 7 0#64 := copy_getD hc (by decide) (by decide)
  have e8 : hdr1.getD 8 0#64 = hdr.getD 8 0#64 := copy_getD hc (by decide) (by decide)
  have e4 : hdr1.getD 4 0#64 = hdr.getD 4 0#64 := copy_getD hc (by decide) (by decide)
  have b0 : (lo32 hdr1 3).getLsbD 0 = (lo32 hdr 3).getLsbD 0 := hc.2.2.2.2.2.2 0 (by decide)
  have b2 : (lo32 hdr1 3).getLsbD 2 = (lo32 hdr 3).getLsbD 2 := hc.2.2.2.2.2.2 2 (by decide)
  obtain ⟨hl, hK0, hNP, hRS, hLg, hLps, hMs⟩ := hG
  refine ⟨hdr1, mw, cw, ?_, ?_, ⟨rs, ?_, hRT⟩, ?_, ?_⟩
  · exact
      { hdrIn := hin1
        hlen := hc.1
        mwIn := by
          show InRO R' (hdr1.getD 6 0#64) mw
          rw [e6]; exact InRO.mono hsub hS.mwIn
        mlen := hS.mlen
        cwIn := by
          show InRO R' (hdr1.getD 7 0#64) cw
          rw [e7]; exact InRO.mono hsub hS.cwIn
        k := by
          have := hS.k; unfold ShK at this ⊢; rw [copy_lo hc (by decide) (by decide)]; exact this
        nc := by
          have := hS.nc; unfold ShNC at this ⊢; rw [copy_hi hc (by decide) (by decide)]; exact this
        np := by
          have := hS.np; unfold ShNP at this ⊢; rw [copy_hi hc (by decide) (by decide)]; exact this
        nr := by
          have := hS.nr; unfold ShNR at this ⊢; rw [copy_lo hc (by decide) (by decide)]; exact this
        resSort := hc.2.2.2.1
        large := by
          have := hS.large; unfold ShLarge at this ⊢; rw [b0]; exact this
        isProp := hc.2.2.2.2.2.1
        flags := by
          have := hS.flags; unfold ShFlags at this ⊢; rw [b2]; exact this
        mem := fun t ht => MsEntry.mono hsub (hS.mem t ht)
        fl := hS.fl
        recs := fun j hj => by
          show RsIn R' (hdr1.getD 8 0#64 + _) _
          rw [e8]; exact RsIn.mono hsub (hS.recs j hj) }
  · refine ⟨hc.1, ?_, ?_, hc.2.2.2.1, ?_, ?_, ?_⟩
    · unfold ShK at hK0 ⊢; rw [copy_lo hc (by decide) (by decide)]; exact hK0
    · rw [copy_hi hc (by decide) (by decide)]; exact hNP
    · unfold ShLarge at hLg ⊢; rw [b0]; exact hLg
    · show LpsIn R' (hdr1.getD 4 0#64) _
      rw [e4]; exact LpsIn.mono hsub hLps
    · intro i hi
      show G2.MsIn R' b (hdr1.getD 7 0#64) (hdr1.getD 6 0#64 + _) _
      rw [e6, e7]; exact MsIn.mono hsub (hMs i hi)
  · show InRO R' (hdr1.getD 8 0#64) rs
    rw [e8]; exact InRO.mono hsub hrs
  · rw [b0, b2]; exact hNR
  · intro j hj
    obtain ⟨e, hin, hel, h1, h2⟩ := hK j hj
    refine ⟨e, ?_, hel, h1, h2⟩
    show InRO R' (hdr1.getD 8 0#64 + _) e
    rw [e8]; exact InRO.mono hsub hin

end ConLecheX86.Prove.F11.Drv.PassShape
