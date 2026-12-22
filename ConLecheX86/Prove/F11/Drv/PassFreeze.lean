import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.NestState.Freeze
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.DreadSpec

set_option autoImplicit false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.PassFreeze

open ConLecheX86.Prove.F11.Drv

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

theorem LpsBoth.mono {b : Blk} {L : BitVec 64} {l : List Handle} (h : Dgen.LpsBoth R b L l) :
    Dgen.LpsBoth R' b L l :=
  ⟨h.1, LpsIn.mono hsub h.2⟩

end Mono

/-- `R` is a part of `Rn ++ R`. -/
theorem sub_append (Rn R : RO) : ∀ c ∈ R, c ∈ Rn ++ R := fun _ hc => List.mem_append_right _ hc

/-! ## (a) The new SHAPE -/

section Copy

def HdrCopy (hdr0 hdr1 : List (BitVec 64)) (s : Handle) (ip : Bool) : Prop :=
  hdr1.length = 9 ∧ (∀ j, j ≠ 2 → j ≠ 3 → hdr1.getD j 0#64 = hdr0.getD j 0#64) ∧ lo32 hdr1 2 = lo32 hdr0 2 ∧
    (hi32 hdr1 2).toNat = s ∧ hi32 hdr1 3 = hi32 hdr0 3 ∧ (lo32 hdr1 3).getLsbD 1 = ip ∧
    (∀ i, i ≠ 1 → (lo32 hdr1 3).getLsbD i = (lo32 hdr0 3).getLsbD i)

variable {hdr0 hdr1 : List (BitVec 64)} {s : Handle} {ip : Bool}

theorem copy_getD (hc : HdrCopy hdr0 hdr1 s ip) {j : Nat} (h2 : j ≠ 2) (h3 : j ≠ 3) :
    hdr1.getD j 0#64 = hdr0.getD j 0#64 := hc.2.1 j h2 h3

theorem copy_lo (hc : HdrCopy hdr0 hdr1 s ip) {j : Nat} (h2 : j ≠ 2) (h3 : j ≠ 3) : lo32 hdr1 j = lo32 hdr0 j := by
  unfold lo32; rw [copy_getD hc h2 h3]

theorem copy_hi (hc : HdrCopy hdr0 hdr1 s ip) {j : Nat} (h2 : j ≠ 2) (h3 : j ≠ 3) : hi32 hdr1 j = hi32 hdr0 j := by
  unfold hi32; rw [copy_getD hc h2 h3]

end Copy

/-- **The readers' view of the new SHAPE**. -/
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

theorem gshape_copy {R R' : RO} {b : Blk} {pa a1 : BitVec 64} {p0 : BlockShape} {lv : Handle}
    {block : List CInfoH} {hdr0 hdr1 mw cw rw : List (BitVec 64)} {s : Handle} {ip : Bool}
    (hsub : ∀ c ∈ R, c ∈ R') (h0 : Dgen.GShape R b pa p0 lv block hdr0 mw cw rw) (hin1 : InRO R' a1 hdr1)
    (hc : HdrCopy hdr0 hdr1 s ip) :
    Dgen.GShape R' b a1 { p0 with resSort := s, isProp := ip } lv block hdr1 mw cw rw := by
  have e4 : hdr1.getD 4 0#64 = hdr0.getD 4 0#64 := copy_getD hc (by decide) (by decide)
  have e5 : hdr1.getD 5 0#64 = hdr0.getD 5 0#64 := copy_getD hc (by decide) (by decide)
  have e6 : hdr1.getD 6 0#64 = hdr0.getD 6 0#64 := copy_getD hc (by decide) (by decide)
  have e7 : hdr1.getD 7 0#64 = hdr0.getD 7 0#64 := copy_getD hc (by decide) (by decide)
  have e8 : hdr1.getD 8 0#64 = hdr0.getD 8 0#64 := copy_getD hc (by decide) (by decide)
  have b0 : (lo32 hdr1 3).getLsbD 0 = (lo32 hdr0 3).getLsbD 0 := hc.2.2.2.2.2.2 0 (by decide)
  exact
    { hdrIn := hin1
      hlen := hc.1
      k := by have := h0.k; unfold ShK at this ⊢; rw [copy_lo hc (by decide) (by decide)]; exact this
      nc := by have := h0.nc; unfold ShNC at this ⊢; rw [copy_hi hc (by decide) (by decide)]; exact this
      nr := by have := h0.nr; unfold ShNR at this ⊢; rw [copy_lo hc (by decide) (by decide)]; exact this
      np := by have := h0.np; unfold ShNP at this ⊢; rw [copy_hi hc (by decide) (by decide)]; exact this
      elim := by have := h0.elim; unfold Dgen.GShElim at this ⊢; rw [hc.2.2.1]; exact this
      resSort := hc.2.2.2.1
      large := by have := h0.large; unfold ShLarge at this ⊢; rw [b0]; exact this
      lvls := by have := h0.lvls; unfold ShLvls at this ⊢; rw [hc.2.2.2.2.1]; exact this
      lps := by rw [e4]; exact LpsBoth.mono hsub h0.lps
      blockAt := by rw [e5]; exact h0.blockAt
      mwIn := by show InRO R' (hdr1.getD 6 0#64) mw; rw [e6]; exact InRO.mono hsub h0.mwIn
      mlen := h0.mlen
      mem := fun t ht => { h0.mem t ht with lps := LpsBoth.mono hsub (h0.mem t ht).lps }
      cwIn := by show InRO R' (hdr1.getD 7 0#64) cw; rw [e7]; exact InRO.mono hsub h0.cwIn
      cs := h0.cs
      csLps := fun j hj => LpsBoth.mono hsub (h0.csLps j hj)
      rwIn := by show InRO R' (hdr1.getD 8 0#64) rw; rw [e8]; exact InRO.mono hsub h0.rwIn
      rlen := h0.rlen
      recs := fun j hj => by
        show Dgen.GRec R' b (hdr1.getD 8 0#64) rw j _
        rw [e8]
        exact { h0.recs j hj with rsIn := RsIn.mono hsub (h0.recs j hj).rsIn,
                                  lps := LpsBoth.mono hsub (h0.recs j hj).lps } }

/-! ## Chunks: read-only cells with the facts they carry at every larger chunk list -/

/-- `A`'s elements are elements of `B`. -/
def Sub {α : Type} (A B : List α) : Prop := ∀ c ∈ A, c ∈ B

theorem Sub.append_left {α : Type} {A B C : List α} (h : Sub (A ++ B) C) : Sub A C :=
  fun c hc => h c (List.mem_append_left _ hc)

theorem Sub.append_right {α : Type} {A B C : List α} (h : Sub (A ++ B) C) : Sub B C :=
  fun c hc => h c (List.mem_append_right _ hc)

theorem Sub.refl_append {α : Type} (A B : List α) : Sub A (A ++ B) := fun _ hc => List.mem_append_left _ hc

theorem ROCells_append (R1 R2 : RO) : ROCells (R1 ++ R2) = ROCells R1 ∗ ROCells R2 := by
  induction R1 with
  | nil => simp only [List.nil_append, ROCells, emp_sepConj]
  | cons c R ih => simp only [List.cons_append, ROCells, ih, sepConj_assoc]

theorem ROCells32_append (R1 R2 : Dgen.RO32) :
    Dgen.ROCells32 (R1 ++ R2) = Dgen.ROCells32 R1 ∗ Dgen.ROCells32 R2 := by
  induction R1 with
  | nil => simp only [List.nil_append, Dgen.ROCells32, emp_sepConj]
  | cons c R ih => simp only [List.cons_append, Dgen.ROCells32, ih, sepConj_assoc]

variable [XHost]

theorem ROAcc_append {R1 R2 : RO} (h1 : ROAcc R1) (h2 : ROAcc R2) : ROAcc (R1 ++ R2) := by
  induction R1 with
  | nil => simpa using h2
  | cons c R ih => exact ⟨h1.1, ih h1.2⟩

theorem ROAcc32_append {R1 R2 : Dgen.RO32} (h1 : Dgen.ROAcc32 R1) (h2 : Dgen.ROAcc32 R2) :
    Dgen.ROAcc32 (R1 ++ R2) := by
  induction R1 with
  | nil => simpa using h2
  | cons c R ih => exact ⟨h1.1, ih h1.2⟩

omit [XHost] in
theorem roPlain_ROCells (R : RO) : ROPlain (ROCells R) := by
  induction R with
  | nil => exact ROPlain.emp
  | cons c R ih => exact (ROPlain.pointsToWords64RO _ _).sepConj ih

omit [XHost] in
theorem roPlain_ROCells32 (R : Dgen.RO32) : ROPlain (Dgen.ROCells32 R) := by
  induction R with
  | nil => exact ROPlain.emp
  | cons c R ih => exact (NestSt.RO.words32RO _ _).sepConj ih

/-- **Read-only chunks** `Rc` (64-bit words) and `Rc32` (u32 words), readable, with the fact `Φ` at every pair of
chunk lists that holds them. -/
def Chunks (Φ : RO → Dgen.RO32 → Prop) : SepProp :=
  ∃∗ Rc : RO, ∃∗ Rc32 : Dgen.RO32,
    ⌜ROAcc Rc ∧ Dgen.ROAcc32 Rc32 ∧ ∀ R R32, Sub Rc R → Sub Rc32 R32 → Φ R R32⌝ ∗
      (ROCells Rc ∗ Dgen.ROCells32 Rc32)

theorem Chunks.intro {Φ : RO → Dgen.RO32 → Prop} (Rc : RO) (Rc32 : Dgen.RO32) (h1 : ROAcc Rc)
    (h2 : Dgen.ROAcc32 Rc32) (h3 : ∀ R R32, Sub Rc R → Sub Rc32 R32 → Φ R R32) :
    ROCells Rc ∗ Dgen.ROCells32 Rc32 ⊢ Chunks Φ := fun h hh =>
  ⟨Rc, Rc32, by dsimp only; rw [pure_sepConj]; exact ⟨⟨h1, h2, h3⟩, hh⟩⟩

theorem Chunks.mono {Φ Ψ : RO → Dgen.RO32 → Prop} (hΦ : ∀ R R32, Φ R R32 → Ψ R R32) : Chunks Φ ⊢ Chunks Ψ := by
  rintro h ⟨Rc, Rc32, hh⟩
  dsimp only at hh; rw [pure_sepConj] at hh
  exact ⟨Rc, Rc32, by dsimp only; rw [pure_sepConj]; exact ⟨⟨hh.1.1, hh.1.2.1, fun R R32 h1 h2 => hΦ _ _ (hh.1.2.2 R R32 h1 h2)⟩, hh.2⟩⟩

theorem Chunks.emp : SepProp.emp ⊢ Chunks (fun _ _ => True) := by
  intro h hh
  refine ⟨[], [], ?_⟩
  dsimp only; rw [pure_sepConj]
  refine ⟨⟨trivial, trivial, fun _ _ _ _ => trivial⟩, ?_⟩
  simp only [ROCells, Dgen.ROCells32, sepConj_emp]
  exact hh

/-- **Two chunk sets are one**, with both facts. -/
theorem Chunks.join {Φ1 Φ2 : RO → Dgen.RO32 → Prop} :
    Chunks Φ1 ∗ Chunks Φ2 ⊢ Chunks (fun R R32 => Φ1 R R32 ∧ Φ2 R R32) := by
  rintro h ⟨h1, h2, hd, rfl, ⟨Rc1, Rc1', hp1⟩, ⟨Rc2, Rc2', hp2⟩⟩
  dsimp only at hp1 hp2; rw [pure_sepConj] at hp1 hp2
  obtain ⟨⟨a1, b1, c1⟩, hc1⟩ := hp1
  obtain ⟨⟨a2, b2, c2⟩, hc2⟩ := hp2
  refine ⟨Rc1 ++ Rc2, Rc1' ++ Rc2', ?_⟩
  dsimp only; rw [pure_sepConj]
  refine ⟨⟨ROAcc_append a1 a2, ROAcc32_append b1 b2, fun R R32 hs hs' =>
    ⟨c1 R R32 hs.append_left hs'.append_left, c2 R R32 hs.append_right hs'.append_right⟩⟩, ?_⟩
  have e : (ROCells (Rc1 ++ Rc2) ∗ Dgen.ROCells32 (Rc1' ++ Rc2')) =
      ((ROCells Rc1 ∗ Dgen.ROCells32 Rc1') ∗ (ROCells Rc2 ∗ Dgen.ROCells32 Rc2')) := by
    rw [ROCells_append, ROCells32_append]; ac_rfl
  rw [e]
  exact ⟨h1, h2, hd, rfl, hc1, hc2⟩

/-- One 64-bit chunk. -/
theorem chunk64 {a : BitVec 64} {ws : List (BitVec 64)} (hr : RdOK a (8 * ws.length)) :
    (a ↦₆₄ᵣ* ws) ⊢ Chunks (fun R _ => (a, ws) ∈ R) := by
  intro h hh
  refine Chunks.intro [(a, ws)] [] ⟨hr, trivial⟩ trivial (fun R _ hs _ => hs _ (List.mem_singleton_self _)) h ?_
  simp only [ROCells, Dgen.ROCells32, sepConj_emp]
  exact hh

/-- `ROCells` of one chunk list is its chunks. -/
theorem chunksRO {Rc : RO} (hr : ROAcc Rc) : ROCells Rc ⊢ Chunks (fun R _ => Sub Rc R) := by
  intro h hh
  refine Chunks.intro Rc [] hr trivial (fun R _ hs _ => hs) h ?_
  simp only [Dgen.ROCells32, sepConj_emp]
  exact hh

/-! ## (d) PARAMS: a u32 list read-only is a u32 chunk -/

/-- **`HsRO L hs` is a u32 chunk** holding the list: `Dgen.U32In` at every larger u32 chunk list. -/
theorem hsRO_chunks (L : BitVec 64) (hs : List Handle) : HsRO L hs ⊢ Chunks (fun _ R32 => Dgen.U32In R32 L hs) := by
  rintro h ⟨vs, hh⟩
  dsimp only at hh; rw [pure_sepConj] at hh
  obtain ⟨⟨hm, hrd⟩, hc⟩ := hh
  refine Chunks.intro [] [(L, vs)] trivial ⟨hrd, trivial⟩ (fun _ R32 _ hs' => ?_) h ?_
  · exact ⟨vs, ⟨(L, vs), hs' _ (List.mem_singleton_self _), 0, by simp, by simp, by simp⟩, hm⟩
  · simp only [ROCells, Dgen.ROCells32, sepConj_emp, emp_sepConj]
    exact hc

/-! ## (c) TABLE: the table's words and its NFS cells -/

/-- One NFS cell read-only is its chunks, with `Dgen.GNfs`. -/
theorem nfsRO_chunks (a : BitVec 64) (e : NestCtorNf) : F11.NfsRO a e ⊢ Chunks (fun R R32 => Dgen.GNfs R R32 a e) := by
  rintro h ⟨nw, hh⟩
  dsimp only at hh; rw [pure_sepConj] at hh
  obtain ⟨⟨hok, hrd⟩, hc⟩ := hh
  have hrd' : RdOK a (8 * nw.length) := by rw [hok.len]; exact hrd
  have := Chunks.join (Φ1 := fun R _ => (a, nw) ∈ R) (Φ2 := fun _ R32 => Dgen.U32In R32 (nw.getD 2 0#64) e.ds) h
    (sepConj_mono (chunk64 hrd') (hsRO_chunks _ _) h hc)
  exact Chunks.mono (fun R R32 ⟨h1, h2⟩ => ⟨nw, ⟨(a, nw), h1, 0, by simp, by simp, by simp⟩, hok, h2⟩) h this

/-- The NFS cells at `as` for `es` are their chunks, with `Dgen.GNfs` at each. -/
theorem nfsCellsRO_chunks : ∀ (as : List (BitVec 64)) (es : List NestCtorNf), as.length = es.length →
    F11.nfsCellsRO as es ⊢ Chunks (fun R R32 => ∀ i (hi : i < es.length), Dgen.GNfs R R32 (as.getD i 0#64) es[i])
  | [], [], _ => by
    intro h hh
    exact Chunks.mono (fun _ _ _ i hi => absurd hi (Nat.not_lt_zero _)) h (Chunks.emp h hh)
  | a :: as, e :: es, hl => by
    have hl' : as.length = es.length := by simpa using hl
    intro h hh
    have := Chunks.join h (sepConj_mono (nfsRO_chunks a e) (nfsCellsRO_chunks as es hl') h hh)
    refine Chunks.mono (fun R R32 ⟨h1, h2⟩ i hi => ?_) h this
    cases i with
    | zero => exact h1
    | succ i => exact h2 i (by simpa using hi)
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

/-- **The table frozen**: its words read-only (the owned words frozen) and its NFS cells are chunks with
`Dgen.GTbl`. -/
theorem table_chunks {Lt : BitVec 64} {as : List (BitVec 64)} {tbl : List NestCtorNf}
    (hrd : RdOK Lt (8 * as.length)) (hl : as.length = tbl.length) :
    (Lt ↦₆₄ᵣ* as) ∗ F11.nfsCellsRO as tbl ⊢ Chunks (fun R R32 => Dgen.GTbl R R32 Lt as tbl) := by
  intro h hh
  have := Chunks.join h (sepConj_mono (chunk64 hrd) (nfsCellsRO_chunks as tbl hl) h hh)
  exact Chunks.mono (fun R R32 ⟨h1, h2⟩ => ⟨⟨(Lt, as), h1, 0, by simp, by simp, by simp⟩, hl, h2⟩) h this

omit [XHost] in
theorem app_ext_lo (x y : BitVec 32) (i : Nat) (hi : i + 8 ≤ 32) :
    (y ++ x).extractLsb' i 8 = x.extractLsb' i 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h1 : i + j < 32 := by omega
  simp [hj, h1]

omit [XHost] in
theorem app_ext_hi (x y : BitVec 32) (i : Nat) (hi : i + 8 ≤ 32) :
    (y ++ x).extractLsb' (32 + i) 8 = y.extractLsb' i 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h1 : ¬ (32 + i + j < 32) := by omega
  have h2 : 32 + i + j - 32 = i + j := by omega
  simp [hj, h1, h2]

omit [XHost] in
/-- Two adjacent read-only u32 cells are one read-only u64 cell (little endian: `x` low, `y` high). -/
theorem pts32_pair (o : BitVec 64) (x y : BitVec 32) :
    ((o ↦₃₂ᵣ x) ∗ ((o + 4#64) ↦₃₂ᵣ y)) = (o ↦₆₄ᵣ (y ++ x)) := by
  rw [pointsTo32RO_eq, pointsTo32RO_eq, pointsTo64RO_eq]
  rw [app_ext_lo x y 0 (by omega), app_ext_lo x y 8 (by omega), app_ext_lo x y 16 (by omega),
    app_ext_lo x y 24 (by omega), app_ext_hi x y 0 (by omega), app_ext_hi x y 8 (by omega),
    app_ext_hi x y 16 (by omega), app_ext_hi x y 24 (by omega)]
  have e := pointsToBytesRO_append o [x.extractLsb' 0 8, x.extractLsb' 8 8, x.extractLsb' 16 8, x.extractLsb' 24 8]
    [y.extractLsb' 0 8, y.extractLsb' 8 8, y.extractLsb' 16 8, y.extractLsb' 24 8]
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at e
  rw [e]

omit [XHost] in
theorem lo32_app (x y : BitVec 32) : BitVec.setWidth 32 (y ++ x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hj]

omit [XHost] in
theorem hi32_app (x y : BitVec 32) : BitVec.setWidth 32 ((y ++ x) >>> 32) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  have h1 : ¬ (32 + j < 32) := by omega
  have h2 : 32 + j - 32 = j := by omega
  simp [hj, h1, h2]

omit [XHost] in
theorem lo32_cons_app (x y : BitVec 32) (ws : List (BitVec 64)) : lo32 ((y ++ x) :: ws) 0 = x :=
  lo32_app x y

omit [XHost] in
theorem hi32_cons_app (x y : BitVec 32) (ws : List (BitVec 64)) : hi32 ((y ++ x) :: ws) 0 = y :=
  hi32_app x y

omit [XHost] in
/-- An owned region freezes to nothing kept. -/
theorem frz_memRegion (a : BitVec 64) (n : Nat) : NestSt.Freezes (memRegion a n) anyHeap := by
  rintro h ⟨f, hf⟩
  have e : h = regionHeap a n f := hf
  subst e
  exact ⟨Lend.Plain.of_mapped rfl, trivial⟩

omit [XHost] in
theorem ent_eq {P Q : SepProp} (e : P = Q) : P ⊢ Q := e ▸ entails_refl P

/-- `Dread.chunks` with `m ≤ w` added to each cons arm's pieces (GAP 5). -/
def chunksB : List ClassSlot → List (BitVec 64) → BitVec 64 → BitVec 64 → SepProp
  | sl :: sls, P :: Ps, u, w => ∃∗ m : BitVec 64, ⌜m.toNat ≤ w.toNat⌝ ∗ (Dread.chunk sl u m P ∗ chunksB sls Ps m w)
  | _, _, u, w => memRegion u (w.toNat - u.toNat)

/-- `Dread.SlotsReg` with `chunksB` for `Dread.chunks`. -/
def SlotsRegB (sls : List ClassSlot) (A M w : BitVec 64) : SepProp :=
  ∃∗ Ps : List (BitVec 64),
    ⌜Ps.length = sls.length ∧ M.toNat = A.toNat + 24 * sls.length ∧
      M.toNat + round8 (4 * sls.length) ≤ w.toNat ∧ sls.length < 2 ^ 32⌝ ∗
    (Dread.slotArr A sls Ps ∗ X86WP.Heap.pointsToWords32 M (G4T.MinorSlot.u32s (Dread.motPosOf sls)) ∗
      memRegion (M + BitVec.ofNat 64 (4 * (Dread.motPosOf sls).length))
        (round8 (4 * sls.length) - 4 * (Dread.motPosOf sls).length) ∗
      chunksB sls Ps (M + BitVec.ofNat 64 (round8 (4 * sls.length))) w)

omit [XHost] in
theorem slotsReg_B (hP5 : ∀ sls Ps u w, Dread.chunks sls Ps u w ⊢ chunksB sls Ps u w)
    (sls : List ClassSlot) (A M w : BitVec 64) :
    Dread.SlotsReg sls A M w ⊢ ⌜A.toNat ≤ w.toNat ∧ sls.length < 2 ^ 32⌝ ∗ SlotsRegB sls A M w := by
  intro h hh
  obtain ⟨Ps, hh⟩ := hh
  dsimp only at hh; rw [pure_sepConj] at hh
  obtain ⟨⟨hl, hM, hMw, h32⟩, hb⟩ := hh
  rw [pure_sepConj]
  refine ⟨⟨by omega, h32⟩, Ps, ?_⟩
  dsimp only; rw [pure_sepConj]
  exact ⟨⟨hl, hM, hMw, h32⟩,
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (hP5 _ _ _ _)))) h hb⟩

omit [XHost] in
/-- The RD cells and the RD_MS word freeze to one read-only run of four words. -/
theorem hdr_freeze (RD SA RC O : BitVec 64) (n c : Nat) :
    NestSt.Freezes (Dread.RdCells RD n c SA RC ∗ ((RD + 24#64) ↦₆₄ O))
      (RD ↦₆₄ᵣ* [BitVec.ofNat 32 c ++ BitVec.ofNat 32 n, SA, RC, O]) := by
  unfold Dread.RdCells
  refine (((NestSt.Freezes.pointsTo32 _ _).sepConj ((NestSt.Freezes.pointsTo32 _ _).sepConj
    ((NestSt.Freezes.pointsTo64 _ _).sepConj (NestSt.Freezes.pointsTo64 _ _)))).sepConj
    (NestSt.Freezes.pointsTo64 _ _)).mono ?_
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  rw [← pts32_pair]
  exact ent_eq (by ac_rfl)

/-- A read-only u32 run is one u32 chunk. -/
theorem chunk32 {a : BitVec 64} {vs : List (BitVec 32)} (hr : RdOK a (4 * vs.length)) :
    ConLecheX86.Prove.F9.pointsToWords32RO a vs ⊢ Chunks (fun _ R32 => (a, vs) ∈ R32) := by
  intro h hh
  refine Chunks.intro [] [(a, vs)] trivial ⟨hr, trivial⟩
    (fun _ _ _ hs => hs _ (List.mem_singleton_self _)) h ?_
  simp only [ROCells, Dgen.ROCells32, sepConj_emp, emp_sepConj]
  exact hh

omit [XHost] in
theorem u32In_of_mem {R32 : Dgen.RO32} {a : BitVec 64} {hs : List Nat}
    (hm : (a, G4T.MinorSlot.u32s hs) ∈ R32) (hb : ∀ c ∈ hs, c < 2 ^ 32) : Dgen.U32In R32 a hs := by
  refine ⟨G4T.MinorSlot.u32s hs, ⟨(a, G4T.MinorSlot.u32s hs), hm, 0, by simp, by simp,
    (List.take_of_length_le (by simp)).symm⟩, ?_⟩
  simp only [G4T.MinorSlot.u32s, List.map_map]
  refine List.ext_getElem (by simp) ?_
  intro i h1 h2
  simp only [List.getElem_map, Function.comp_apply, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem _))

theorem rdok_in {lo hi a : BitVec 64} {n : Nat} (hwr : WrOK lo (hi.toNat - lo.toNat))
    (h1 : lo.toNat ≤ a.toNat) (h2 : a.toNat + n ≤ hi.toNat) : RdOK a n := by
  refine RdOK.within_wr hwr ?_
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]
  omega

omit [XHost] in
theorem rd_rearr (p q R mr1 S Ib mr2 X : SepProp) :
    ((p ∗ (R ∗ (mr1 ∗ ((q ∗ S) ∗ (Ib ∗ mr2))))) ∗ X) = (p ∗ (q ∗ ((R ∗ X) ∗ (S ∗ (Ib ∗ (mr1 ∗ mr2)))))) := by
  ac_rfl

omit [XHost] in
theorem rd_rearr2 (Ch Cs Ci A1 A2 A3 : SepProp) :
    (Ch ∗ ((Cs ∗ A1) ∗ (Ci ∗ (A2 ∗ A3)))) = ((Ch ∗ (Cs ∗ Ci)) ∗ (A1 ∗ (A2 ∗ A3))) := by
  ac_rfl

/-! ### The slot region: the SLOT array, the motive positions, the payload chunks -/

omit [XHost] in
theorem slotCells_eq (o : BitVec 64) (sl : ClassSlot) (P : BitVec 64) :
    Dread.slotCells o sl P = Dread.SlotCells o (G4T.MinorSlot.slotKind sl) (G4T.MinorSlot.slotM sl)
      (G4T.MinorSlot.slotA sl) (G4T.MinorSlot.slotB sl) P := by
  cases sl <;> rfl

omit [XHost] in
/-- One SLOT freezes to three read-only words. -/
theorem slot_freeze (o : BitVec 64) (k m a b : BitVec 32) (P : BitVec 64) :
    NestSt.Freezes (Dread.SlotCells o k m a b P) (o ↦₆₄ᵣ* [m ++ k, b ++ a, P]) := by
  unfold Dread.SlotCells
  refine ((NestSt.Freezes.pointsTo32 _ _).sepConj ((NestSt.Freezes.pointsTo32 _ _).sepConj
    ((NestSt.Freezes.pointsTo32 _ _).sepConj ((NestSt.Freezes.pointsTo32 _ _).sepConj
    (NestSt.Freezes.pointsTo64 _ _))))).mono ?_
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  rw [← pts32_pair, ← pts32_pair]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact ent_eq (by ac_rfl)

/-- The words of the SLOT array. -/
def slotWords : List ClassSlot → List (BitVec 64) → List (BitVec 64)
  | sl :: sls, P :: Ps => (G4T.MinorSlot.slotM sl ++ G4T.MinorSlot.slotKind sl) ::
      (G4T.MinorSlot.slotB sl ++ G4T.MinorSlot.slotA sl) :: P :: slotWords sls Ps
  | _, _ => []

omit [XHost] in
theorem slotArr_freeze (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)) :
    NestSt.Freezes (Dread.slotArr A sls Ps) (A ↦₆₄ᵣ* slotWords sls Ps) := by
  induction sls generalizing A Ps with
  | nil => exact NestSt.Freezes.emp
  | cons sl sls ih =>
    cases Ps with
    | nil => exact NestSt.Freezes.emp
    | cons P Ps =>
      simp only [Dread.slotArr, slotWords]
      rw [slotCells_eq]
      refine ((slot_freeze _ _ _ _ _ _).sepConj (ih (A + 24#64) Ps)).mono ?_
      simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, BitVec.add_assoc,
        BitVec.reduceAdd, sepConj_assoc]
      exact entails_refl _

omit [XHost] in
theorem slotWords_length (sls : List ClassSlot) (Ps : List (BitVec 64)) (h : Ps.length = sls.length) :
    (slotWords sls Ps).length = 3 * sls.length := by
  induction sls generalizing Ps with
  | nil => cases Ps <;> simp [slotWords]
  | cons sl sls ih =>
    cases Ps with
    | nil => simp at h
    | cons P Ps =>
      simp only [slotWords, List.length_cons]
      rw [ih Ps (by simpa using h)]
      omega

omit [XHost] in
theorem slotWords_get (sls : List ClassSlot) (Ps : List (BitVec 64)) (h : Ps.length = sls.length)
    (j : Nat) (hj : j < sls.length) :
    (slotWords sls Ps).getD (3 * j) 0#64 = G4T.MinorSlot.slotM sls[j] ++ G4T.MinorSlot.slotKind sls[j] ∧
    (slotWords sls Ps).getD (3 * j + 1) 0#64 = G4T.MinorSlot.slotB sls[j] ++ G4T.MinorSlot.slotA sls[j] ∧
    (slotWords sls Ps).getD (3 * j + 2) 0#64 = Ps[j]'(by omega) := by
  induction sls generalizing Ps j with
  | nil => simp at hj
  | cons sl sls ih =>
    cases Ps with
    | nil => simp at h
    | cons P Ps =>
      cases j with
      | zero => simp [slotWords]
      | succ j =>
        have e1 : 3 * (j + 1) = 3 * j + 1 + 1 + 1 := by omega
        simp only [slotWords, e1, List.getD_cons_succ, List.getElem_cons_succ]
        exact ih Ps (by simpa using h) j (by simpa using hj)

omit [XHost] in
theorem ihWords_length (ihs : List (Nat × Nat)) : (G4T.MinorSlot.ihWords ihs).length = 2 * ihs.length := by
  induction ihs with
  | nil => rfl
  | cons q r ih =>
    obtain ⟨f, t⟩ := q
    simp only [G4T.MinorSlot.ihWords, List.length_cons, ih]
    omega

omit [XHost] in
theorem ihWords_toNat (ihs : List (Nat × Nat)) (hb : ∀ q ∈ ihs, q.1 < 2 ^ 32 ∧ q.2 < 2 ^ 32) :
    (G4T.MinorSlot.ihWords ihs).map BitVec.toNat = ihs.flatMap fun q => [q.1, q.2] := by
  induction ihs with
  | nil => rfl
  | cons q r ih =>
    obtain ⟨f, t⟩ := q
    have h1 := hb (f, t) (by simp)
    simp only [G4T.MinorSlot.ihWords, List.map_cons, List.flatMap_cons, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h1.2, List.cons_append, List.nil_append]
    rw [ih (fun q hq => hb q (by simp [hq]))]

omit [XHost] in
theorem u32In_of_mem' {R32 : Dgen.RO32} {a : BitVec 64} {ws : List (BitVec 32)} {hs : List Nat}
    (hm : (a, ws) ∈ R32) (he : ws.map BitVec.toNat = hs) : Dgen.U32In R32 a hs :=
  ⟨ws, ⟨(a, ws), hm, 0, by simp, by simp, (List.take_of_length_le (by simp)).symm⟩, he⟩

theorem payload_freeze {lo hi : BitVec 64} (hwr : WrOK lo (hi.toNat - lo.toNat)) (sl : ClassSlot)
    (P : BitVec 64) (h1 : lo.toNat ≤ P.toNat) (h2 : P.toNat + Dread.payloadBytes sl ≤ hi.toNat)
    (hf : G4T.MinorSlot.SlotFits sl) :
    NestSt.Freezes (Dread.payloadCells sl P) (Chunks (fun _ R32 => Dgen.GPayload R32 sl P)) := by
  cases sl with
  | motive k =>
    refine (NestSt.Freezes.words32 P (G4T.MinorSlot.u32s k.ds)).mono
      (entails_trans (chunk32 (rdok_in hwr h1 ?_)) (Chunks.mono ?_))
    · simp only [G4T.MinorSlot.u32s, List.length_map]
      simpa [Dread.payloadBytes] using h2
    · intro R R32 hm
      exact u32In_of_mem hm hf.2.2.2
  | minor c cn ihs =>
    refine (NestSt.Freezes.words32 P (G4T.MinorSlot.ihWords ihs)).mono
      (entails_trans (chunk32 (rdok_in hwr h1 ?_)) (Chunks.mono ?_))
    · rw [ihWords_length]
      simp only [Dread.payloadBytes] at h2
      omega
    · intro R R32 hm
      exact u32In_of_mem' hm (ihWords_toNat ihs hf.2.2.2)

theorem anyHeap_chunks {Φ : RO → Dgen.RO32 → Prop} (hΦ : ∀ R R32, Φ R R32) : anyHeap ⊢ Chunks Φ ∗ anyHeap := by
  refine entails_trans ?_ (sepConj_mono_left (entails_trans Chunks.emp (Chunks.mono fun R R32 _ => hΦ R R32)))
  rw [emp_sepConj]
  exact entails_refl _

theorem chunk_freeze {lo hi : BitVec 64} (hwr : WrOK lo (hi.toNat - lo.toNat)) (sl : ClassSlot)
    (u m P : BitVec 64) (hu : lo.toNat ≤ u.toNat) (hm : m.toNat ≤ hi.toNat) :
    NestSt.Freezes (Dread.chunk sl u m P)
      (Chunks (fun _ R32 => G4T.MinorSlot.SlotFits sl ∧ Dgen.GPayload R32 sl P) ∗ anyHeap) := by
  intro h hh
  unfold Dread.chunk at hh
  rw [pure_sepConj] at hh
  obtain ⟨⟨h1, h2, hf⟩, hh⟩ := hh
  have hF := (frz_memRegion u (P.toNat - u.toNat)).sepConj
    (((payload_freeze hwr sl P (by omega) (by omega) hf).mono (Chunks.mono (Ψ := fun _ R32 => G4T.MinorSlot.SlotFits sl ∧ Dgen.GPayload R32 sl P)
      fun _ _ hp => ⟨hf, hp⟩)).sepConj
      (frz_memRegion (P + BitVec.ofNat 64 (Dread.payloadBytes sl)) (m.toNat - P.toNat - Dread.payloadBytes sl)))
  obtain ⟨hpl, hro⟩ := hF h hh
  refine ⟨hpl, ?_⟩
  rw [sepConj_left_comm] at hro
  exact (sepConj_mono_right (entails_anyHeap _)) _ hro

omit [XHost] in
theorem rd_rearr4 (C1 A1 C2 A2 : SepProp) : ((C1 ∗ A1) ∗ (C2 ∗ A2)) = ((C1 ∗ C2) ∗ (A1 ∗ A2)) := by
  ac_rfl

theorem chunksB_freeze {lo hi : BitVec 64} (hwr : WrOK lo (hi.toNat - lo.toNat)) :
    ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64), lo.toNat ≤ u.toNat → w.toNat ≤ hi.toNat →
    NestSt.Freezes (chunksB sls Ps u w)
      (Chunks (fun _ R32 => ∀ j (hj : j < sls.length) (hj' : j < Ps.length),
        G4T.MinorSlot.SlotFits sls[j] ∧ Dgen.GPayload R32 sls[j] Ps[j]) ∗ anyHeap)
  | [], Ps, u, w, _, _ =>
    (show NestSt.Freezes (memRegion u (w.toNat - u.toNat)) _ from
      (frz_memRegion u _).mono (anyHeap_chunks fun _ _ j hj => absurd hj (by simp)))
  | _ :: _, [], u, w, _, _ =>
    (show NestSt.Freezes (memRegion u (w.toNat - u.toNat)) _ from
      (frz_memRegion u _).mono (anyHeap_chunks fun _ _ j _ hj' => absurd hj' (by simp)))
  | sl :: sls, P :: Ps, u, w, hu, hw => by
    intro h hh
    simp only [chunksB] at hh
    obtain ⟨m, hh⟩ := hh
    dsimp only at hh
    rw [pure_sepConj] at hh
    obtain ⟨hmw, hh⟩ := hh
    have hum : u.toNat ≤ m.toNat := by
      obtain ⟨_, _, _, _, hc, _⟩ := hh
      unfold Dread.chunk at hc
      rw [pure_sepConj] at hc
      obtain ⟨⟨a1, a2, _⟩, _⟩ := hc
      omega
    have hF := (chunk_freeze hwr sl u m P hu (by omega)).sepConj (chunksB_freeze hwr sls Ps m w (by omega) hw)
    obtain ⟨hpl, hro⟩ := hF h hh
    refine ⟨hpl, ?_⟩
    rw [rd_rearr4] at hro
    refine (sepConj_mono (entails_trans Chunks.join (Chunks.mono ?_)) (entails_anyHeap _)) _ hro
    rintro R R32 ⟨⟨hf, hp⟩, hr⟩ j hj hj'
    cases j with
    | zero => exact ⟨hf, hp⟩
    | succ j => exact hr j (by simpa using hj) (by simpa using hj')

omit [XHost] in
theorem rd_rearr5 (X W A1 C A2 : SepProp) : (X ∗ (W ∗ (A1 ∗ (C ∗ A2)))) = ((X ∗ C) ∗ (W ∗ (A1 ∗ A2))) := by
  ac_rfl

/-- **The slot region frozen** (with GAP 5's bound in `chunksB`). -/
theorem slots_freeze {lo hi : BitVec 64} (hwr : WrOK lo (hi.toNat - lo.toNat)) (sls : List ClassSlot)
    (SA M RC : BitVec 64) (hSA : lo.toNat ≤ SA.toNat) (hRC : RC.toNat ≤ hi.toNat) :
    NestSt.Freezes (SlotsRegB sls SA M RC) (Chunks (fun R R32 => Dgen.GSlots R R32 SA sls) ∗ anyHeap) := by
  intro h hh
  obtain ⟨Ps, hh⟩ := hh
  dsimp only at hh
  rw [pure_sepConj] at hh
  obtain ⟨⟨hl, hM, hMw, h32⟩, hh⟩ := hh
  have hRCl := RC.isLt
  have hrS : RdOK SA (8 * (slotWords sls Ps).length) :=
    rdok_in hwr hSA (by rw [slotWords_length sls Ps hl]; omega)
  have hr1 : round8 (4 * sls.length) < 2 ^ 64 := by omega
  have hr2 : M.toNat + round8 (4 * sls.length) < 2 ^ 64 := by omega
  have hMr : (M + BitVec.ofNat 64 (round8 (4 * sls.length))).toNat = M.toNat + round8 (4 * sls.length) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2]
  have hF := (slotArr_freeze SA sls Ps).sepConj
    ((NestSt.Freezes.words32 M (G4T.MinorSlot.u32s (Dread.motPosOf sls))).sepConj
      ((frz_memRegion (M + BitVec.ofNat 64 (4 * (Dread.motPosOf sls).length))
          (round8 (4 * sls.length) - 4 * (Dread.motPosOf sls).length)).sepConj
        (chunksB_freeze hwr sls Ps (M + BitVec.ofNat 64 (round8 (4 * sls.length))) RC (by omega) hRC)))
  obtain ⟨hpl, hro⟩ := hF h hh
  refine ⟨hpl, ?_⟩
  rw [rd_rearr5] at hro
  refine (sepConj_mono (entails_trans (sepConj_mono_left (chunk64 hrS))
    (entails_trans Chunks.join (Chunks.mono ?_))) (entails_anyHeap _)) _ hro
  rintro R R32 ⟨hm, hc⟩
  refine ⟨slotWords sls Ps, ⟨_, hm, 0, by simp, by simp, by simp⟩, slotWords_length sls Ps hl, fun j hj => ?_⟩
  obtain ⟨g0, g1, g2⟩ := slotWords_get sls Ps hl j hj
  obtain ⟨hf, hp⟩ := hc j hj (by omega)
  unfold lo32 hi32
  rw [g0, g1, g2]
  exact ⟨lo32_app _ _, hi32_app _ _, lo32_app _ _, hi32_app _ _, hf, hp⟩

/-- The RD record frozen, the slot region's freezing as `hSlots` (discharged by `slots_freeze`). -/
theorem rd_freeze_of {RD O q1 lo hi : BitVec 64} {rd : ClassRead}
    (hwr : WrOK lo (hi.toNat - lo.toNat)) (hlo : lo.toNat ≤ RD.toNat) (hq : q1.toNat ≤ hi.toNat)
    (hRq : RD.toNat + 32 ≤ q1.toNat)
    (hP5 : ∀ sls Ps u w, Dread.chunks sls Ps u w ⊢ chunksB sls Ps u w)
    (hSlots : ∀ SA M RC : BitVec 64, lo.toNat ≤ SA.toNat → RC.toNat ≤ hi.toNat →
      NestSt.Freezes (SlotsRegB rd.slots SA M RC)
        (Chunks (fun R R32 => Dgen.GSlots R R32 SA rd.slots) ∗ anyHeap)) :
    NestSt.Freezes (Dread.readOut RD (some rd) (RD + 32#64) q1 ∗ ((RD + 24#64) ↦₆₄ O))
      (Chunks (fun R R32 => ∃ rw, InRO R RD rw ∧ rw.length = 4 ∧ (lo32 rw 0).toNat = rd.slots.length ∧
        (hi32 rw 0).toNat = (Dread.motPosOf rd.slots).length ∧ Dgen.GSlots R R32 (rw.getD 1 0#64) rd.slots ∧
        Dgen.U32In R32 (rw.getD 2 0#64) rd.recCls ∧ rw.getD 3 0#64 = O) ∗ anyHeap) := by
  intro h hh
  simp only [Dread.readOut] at hh
  rw [sepExists_sepConj] at hh
  obtain ⟨SA, hh⟩ := hh
  dsimp only at hh; rw [sepExists_sepConj] at hh
  obtain ⟨M, hh⟩ := hh
  dsimp only at hh; rw [sepExists_sepConj] at hh
  obtain ⟨RC, hh⟩ := hh
  dsimp only at hh
  have hk := (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (slotsReg_B hP5 rd.slots SA M RC)))))) h hh
  rw [rd_rearr, pure_sepConj] at hk
  obtain ⟨⟨hSA, hRCq, hmot, hcls⟩, hk⟩ := hk
  rw [pure_sepConj] at hk
  obtain ⟨⟨hSARC, hn32⟩, hk⟩ := hk
  have hq1 := q1.isLt
  have hR32 : (RD + 32#64).toNat = RD.toNat + 32 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have hrRD : RdOK RD (8 * [BitVec.ofNat 32 (Dread.motPosOf rd.slots).length ++ BitVec.ofNat 32 rd.slots.length,
      SA, RC, O].length) :=
    rdok_in hwr hlo (by simp only [List.length_cons, List.length_nil]; omega)
  have hrRC : RdOK RC (4 * (G4T.MinorSlot.u32s rd.recCls).length) :=
    rdok_in hwr (by omega) (by simp only [G4T.MinorSlot.u32s, List.length_map]; omega)
  have hF := ((hdr_freeze RD SA RC O rd.slots.length (Dread.motPosOf rd.slots).length).mono (chunk64 hrRD)).sepConj
    ((hSlots SA M RC (by omega) (by omega)).sepConj
      (((NestSt.Freezes.words32 RC _).mono (chunk32 hrRC)).sepConj
        ((frz_memRegion (RD + 32#64) (SA.toNat - (RD + 32#64).toNat)).sepConj
          (frz_memRegion (RC + BitVec.ofNat 64 (4 * rd.recCls.length))
            (q1.toNat - RC.toNat - 4 * rd.recCls.length)))))
  obtain ⟨hpl, hro⟩ := hF h hk
  refine ⟨hpl, ?_⟩
  rw [rd_rearr2] at hro
  refine (sepConj_mono (entails_trans (sepConj_mono_right Chunks.join) (entails_trans Chunks.join
    (Chunks.mono ?_))) (entails_anyHeap _)) _ hro
  rintro R R32 ⟨h1, h2, h3⟩
  refine ⟨[BitVec.ofNat 32 (Dread.motPosOf rd.slots).length ++ BitVec.ofNat 32 rd.slots.length, SA, RC, O],
    ⟨_, h1, 0, by simp, by simp, by simp⟩, rfl, ?_, ?_, h2, u32In_of_mem h3 hcls, rfl⟩
  · rw [lo32_cons_app, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32]
  · rw [hi32_cons_app, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmot]

/-- **The RD record frozen, given that `Dread.chunks` entails `chunksB`** (`rd_freeze` below discharges the premise
by `chunks_le`). -/
theorem rd_freeze_P5 {RD O q1 lo hi : BitVec 64} {rd : ClassRead}
    (hwr : WrOK lo (hi.toNat - lo.toNat)) (hlo : lo.toNat ≤ RD.toNat) (hq : q1.toNat ≤ hi.toNat)
    (hRq : RD.toNat + 32 ≤ q1.toNat)
    (hP5 : ∀ sls Ps u w, Dread.chunks sls Ps u w ⊢ chunksB sls Ps u w) :
    NestSt.Freezes (Dread.readOut RD (some rd) (RD + 32#64) q1 ∗ ((RD + 24#64) ↦₆₄ O))
      (Chunks (fun R R32 => ∃ rw, InRO R RD rw ∧ rw.length = 4 ∧ (lo32 rw 0).toNat = rd.slots.length ∧
        (hi32 rw 0).toNat = (Dread.motPosOf rd.slots).length ∧ Dgen.GSlots R R32 (rw.getD 1 0#64) rd.slots ∧
        Dgen.U32In R32 (rw.getD 2 0#64) rd.recCls ∧ rw.getD 3 0#64 = O) ∗ anyHeap) :=
  rd_freeze_of hwr hlo hq hRq hP5 (fun SA M RC h1 h2 => slots_freeze hwr rd.slots SA M RC h1 h2)

omit [XHost] in
theorem pure_drop {φ : Prop} {B : SepProp} : (⌜φ⌝ ∗ B) ⊢ B := fun h hh => by
  rw [pure_sepConj] at hh
  exact hh.2

omit [XHost] in
theorem chunks_leB : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64),
    Dread.chunks sls Ps u w ⊢ ⌜u.toNat ≤ w.toNat⌝ ∗ chunksB sls Ps u w
  | [], _, _, _ => fun _ hh => hh
  | _ :: _, [], _, _ => fun _ hh => hh
  | sl :: sls, P :: Ps, u, w => by
    intro h hh
    simp only [Dread.chunks] at hh
    obtain ⟨m, hh⟩ := hh
    dsimp only at hh
    have hh2 := (sepConj_mono_right (chunks_leB sls Ps m w)) h hh
    have hum : u.toNat ≤ m.toNat := by
      obtain ⟨_, _, _, _, hc, _⟩ := hh2
      unfold Dread.chunk at hc
      rw [pure_sepConj] at hc
      obtain ⟨⟨a1, a2, _⟩, _⟩ := hc
      omega
    have hmw : m.toNat ≤ w.toNat := by
      obtain ⟨_, _, _, _, _, hr⟩ := hh2
      rw [pure_sepConj] at hr
      exact hr.1
    rw [pure_sepConj]
    refine ⟨by omega, ?_⟩
    simp only [chunksB]
    refine ⟨m, ?_⟩
    dsimp only
    rw [pure_sepConj]
    exact ⟨hmw, (sepConj_mono_right pure_drop) h hh2⟩

omit [XHost] in
/-- GAP 5 closed: `Dread.chunks` entails `chunksB`. -/
theorem chunks_le (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64) :
    Dread.chunks sls Ps u w ⊢ chunksB sls Ps u w :=
  entails_trans (chunks_leB sls Ps u w) pure_drop

/-- **(b1) The RD record frozen**: the RD's words (slot count, class count, SLOT array, recCls, `RD_MS = O`), the
SLOT array with its payloads (`GSlots`) and recCls (`U32In`) in the chunks, every byte in the room `[lo, hi)`. -/
theorem rd_freeze {RD O q1 lo hi : BitVec 64} {rd : ClassRead}
    (hwr : WrOK lo (hi.toNat - lo.toNat)) (hlo : lo.toNat ≤ RD.toNat) (hq : q1.toNat ≤ hi.toNat)
    (hRq : RD.toNat + 32 ≤ q1.toNat) :
    NestSt.Freezes (Dread.readOut RD (some rd) (RD + 32#64) q1 ∗ ((RD + 24#64) ↦₆₄ O))
      (Chunks (fun R R32 => ∃ rw, InRO R RD rw ∧ rw.length = 4 ∧ (lo32 rw 0).toNat = rd.slots.length ∧
        (hi32 rw 0).toNat = (Dread.motPosOf rd.slots).length ∧ Dgen.GSlots R R32 (rw.getD 1 0#64) rd.slots ∧
        Dgen.U32In R32 (rw.getD 2 0#64) rd.recCls ∧ rw.getD 3 0#64 = O) ∗ anyHeap) :=
  rd_freeze_P5 hwr hlo hq hRq chunks_le

omit [XHost] in
/-- **`GRd` gives `RdMsIn`**. -/
theorem rdMsIn_of_gRd {R : RO} {R32 : Dgen.RO32} {b : Blk} {E : ConLecheX86.Prove.Env.EnvImg} {o : BitVec 64}
    {rd : ClassRead} {ms : List TargetMajor} (h : Dgen.GRd R R32 b E o rd ms) : BlockFlagsCheck.RdMsIn R o ms := by
  obtain ⟨rw, hin, hl, -, hn, -, -, hms⟩ := h
  refine ⟨rw, hin, hl, hn, fun j hj => ?_⟩
  obtain ⟨tm, cw, nw, htm, hok, -, -, hcw, hcs, -, -, -, -, -⟩ := hms j hj
  refine ⟨tm, cw, htm, hok.len, hok.ind, ?_, hok.nctors, hcw, hcs.1, fun i hi => ⟨(hcs.2 i hi).1, (hcs.2 i hi).2.2⟩⟩
  have hm := hok.member
  unfold TmMember at hm
  unfold TmMemberS
  cases hmem : ms[j].member with
  | none => rw [hmem] at hm; exact hm
  | some i =>
    rw [hmem] at hm
    obtain ⟨hne, heq⟩ := hm
    have hlt := (lo32 tm 2).isLt
    have hne' : (lo32 tm 2).toNat ≠ 4294967295 := fun e => hne (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    exact ⟨heq, by omega⟩

omit [XHost] in
/-- The motives' positions are as many as the classes. -/
theorem motPosOf_length (sls : List ClassSlot) :
    (Dread.motPosOf sls).length = (ClassRead.classes sls).length := by
  induction sls with
  | nil => rfl
  | cons x sls ih =>
    simp only [Dread.motPosOf, ClassRead.classes, List.length_cons, List.range_succ_eq_map, List.filter_cons,
      List.filter_map, Function.comp_def, List.getElem?_cons_succ, List.getElem?_cons_zero] at ih ⊢
    cases x <;> simp [ih]

end ConLecheX86.Prove.F11.Drv.PassFreeze
