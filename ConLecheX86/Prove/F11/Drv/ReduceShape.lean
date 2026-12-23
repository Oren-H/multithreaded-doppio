import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Drv.ROCoh

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv

/-! ## Monotonicity in the chunks -/

theorem InRO.mono {R R' : RO} (hs : ∀ c ∈ R, c ∈ R') {a : BitVec 64} {x : List (BitVec 64)}
    (h : InRO R a x) : InRO R' a x := by
  obtain ⟨c, hc, o, h1, h2, h3⟩ := h
  exact ⟨c, hs c hc, o, h1, h2, h3⟩

theorem LpsIn.mono {R R' : RO} (hs : ∀ c ∈ R, c ∈ R') {L : BitVec 64} {lps : List Handle}
    (h : LpsIn R L lps) : LpsIn R' L lps := by
  obtain ⟨lw, h1, h2⟩ := h
  exact ⟨lw, InRO.mono hs h1, h2⟩

theorem RsIn.mono {R R' : RO} (hs : ∀ c ∈ R, c ∈ R') {a : BitVec 64} {rc : RecShape}
    (h : RsIn R a rc) : RsIn R' a rc := by
  obtain ⟨e, rw, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨e, rw, InRO.mono hs h1, h2, h3, h4, h5, h6, h7, InRO.mono hs h8, h9⟩

theorem CsIn.mono {R R' : RO} (hs : ∀ c ∈ R, c ∈ R') {b : Blk} {a : BitVec 64} {c : CValH × Nat}
    (h : G2.CsIn R b a c) : G2.CsIn R' b a c := by
  obtain ⟨cw, h1, h2⟩ := h
  exact ⟨cw, InRO.mono hs h1, h2⟩

/-! ## Runs -/

/-- A whole chunk is a run of the chunks. -/
theorem InRO.chunk {R : RO} {a : BitVec 64} {ws : List (BitVec 64)} (h : (a, ws) ∈ R) : InRO R a ws :=
  ⟨(a, ws), h, 0, by simp, by simp, by simp⟩

/-- A run of a run is a run. -/
theorem InRO.sub {R : RO} {a : BitVec 64} {x : List (BitVec 64)} (h : InRO R a x) (o n : Nat)
    (hn : o + n ≤ x.length) : InRO R (a + BitVec.ofNat 64 (8 * o)) ((x.drop o).take n) := by
  obtain ⟨c, hc, o', rfl, h2, h3⟩ := h
  refine ⟨c, hc, o' + o, ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add]
  · simp only [List.length_take, List.length_drop]
    omega
  · have hl : ((x.drop o).take n).length = n := by simp only [List.length_take, List.length_drop]; omega
    rw [hl]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro j h1 h2
      simp only [List.length_take, List.length_drop] at h1 h2
      simp only [List.getElem_take, List.getElem_drop]
      rw [List.getElem_of_eq h3 (show o + j < x.length by omega)]
      simp only [List.getElem_take, List.getElem_drop]
      congr 1
      omega

theorem getD_take_drop {α : Type} (l : List α) (o n j : Nat) (d : α) (hj : j < n) :
    ((l.drop o).take n).getD j d = l.getD (o + j) d := by
  simp [List.getD_eq_getElem?_getD, hj, List.getElem?_drop]

/-! ## The constructor count and the level parameters depend only on the members' constructors / lists -/

theorem numCtorsOf_congr : ∀ (l1 l2 : List MemberShape), l1.length = l2.length →
    (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i].ctors.length = l2[i].ctors.length) →
    numCtorsOf l1 = numCtorsOf l2
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: l1, b :: l2, hl, h => by
      simp only [numCtorsOf]
      have h0 := h 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      rw [h0, numCtorsOf_congr l1 l2 (by simpa using hl)
        (fun i h1 h2 => h (i + 1) (by simp; omega) (by simp; omega))]

/-! ## One member's entry, its type replaced -/

theorem MsEntry.reduce {R R' : RO} (hs : ∀ c ∈ R, c ∈ R') {mw mw' cw : List (BitVec 64)} {t : Nat}
    {ms : MemberShape} {T : Handle}
    (hj : ∀ j, j % 5 ≠ 0 → mw'.getD j 0#64 = mw.getD j 0#64)
    (h0 : lo32 mw' (5 * t) = lo32 mw (5 * t)) (hT : (hi32 mw' (5 * t)).toNat = T)
    (h : MsEntry R mw cw t ms) :
    MsEntry R' mw' cw t { ms with cvT := { ms.cvT with type := T } } := by
  have e1 : mw'.getD (5 * t + 1) 0#64 = mw.getD (5 * t + 1) 0#64 := hj _ (by omega)
  have e2 : mw'.getD (5 * t + 2) 0#64 = mw.getD (5 * t + 2) 0#64 := hj _ (by omega)
  have e3 : mw'.getD (5 * t + 3) 0#64 = mw.getD (5 * t + 3) 0#64 := hj _ (by omega)
  have c0 : msCtor0 mw' t = msCtor0 mw t := by simp only [msCtor0, lo32, e2]
  exact
    { name := by simp only [msName]; rw [h0]; exact h.name
      dname := h.dname
      type := hT
      dtype := by simp only [msDType, lo32, e1]; exact h.dtype
      nidx := by simp only [msNIdx, hi32, e1]; exact h.nidx
      nctors := by simp only [msNCtors, hi32, e2]; exact h.nctors
      cbound := by rw [c0]; exact h.cbound
      ctor := by rw [c0]; exact h.ctor
      lps := by simp only [msLps, e3]; exact LpsIn.mono hs h.lps
      dlps := h.dlps }

/-! ## The theorem -/

/-- **`hPS` at `PS := ShapeRd ∧ RcLive`** (with the three added hypotheses `hhl`, `hmwl`, `hco`). -/
theorem shapeRd_reduce [XHost] (st st' : Store) (R R1 : RO) (b : Blk) (pa rt : BitVec 64) (p : BlockShape)
    (hdr mw hdr' mw' : List (BitVec 64)) (v : List MemberShape)
    (hps : ShapeRd R b pa p ∧ ∀ rc ∈ p.recs, RcLive st rc)
    (hhdr : InRO R pa hdr) (hmw : InRO R (G2.shMembers hdr) mw)
    (hhl : hdr.length = 9) (hmwl : mw.length = 5 * p.k) (hco : ROCoh R) (hext : st.Ext st')
    (h9 : hdr'.length = 9) (h6 : hdr'.getD 6 0#64 = rt + 72#64) (hj : ∀ j, j ≠ 6 → hdr'.getD j 0#64 = hdr.getD j 0#64)
    (hml : mw'.length = 5 * p.k) (hmj : ∀ j, j % 5 ≠ 0 → mw'.getD j 0#64 = mw.getD j 0#64)
    (hm0 : ∀ i, i < p.k → lo32 mw' (5 * i) = lo32 mw (5 * i) ∧ (hi32 mw' (5 * i)).toNat = (v.getD i default).cvT.type)
    (hvl : v.length = p.members.length)
    (hv : ∀ i (h : i < p.members.length),
      v[i]? = some { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } })
    (hlive : ∀ ms ∈ v, LiveE st' ms.cvT.type) :
    ShapeRd (R1 ++ (rt, hdr') :: (rt + 72#64, mw') :: R) b rt { p with members := v } ∧
      ∀ rc ∈ ({ p with members := v } : BlockShape).recs, RcLive st' rc := by
  obtain ⟨⟨hdr0, mw0, cw, hSI, hSH, ⟨rs, hrs, hrsT⟩, hnoR, hRS⟩, hlive0⟩ := hps
  have ehdr : hdr = hdr0 := (hco pa hdr0 hdr hSI.hdrIn hhdr (by rw [hSI.hlen, hhl]; rfl)).symm
  subst ehdr
  have emw : mw = mw0 := (hco _ mw0 mw hSI.mwIn hmw (by rw [hSI.mlen, hmwl])).symm
  subst emw
  obtain ⟨-, -, -, -, -, hLps, hMs⟩ := hSH
  have hsub : ∀ c ∈ R, c ∈ R1 ++ (rt, hdr') :: (rt + 72#64, mw') :: R := by
    intro c hc; simp [hc]
  have hw : ∀ j, j ≠ 6 → lo32 hdr' j = lo32 hdr j := fun j h => by simp only [lo32, hj j h]
  have hwh : ∀ j, j ≠ 6 → hi32 hdr' j = hi32 hdr j := fun j h => by simp only [hi32, hj j h]
  have hvi : ∀ i (h : i < p.members.length), v[i]'(by omega) =
      { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } } := by
    intro i h
    have := hv i h
    rw [List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have hnc : numCtorsOf v = numCtorsOf p.members := by
    refine numCtorsOf_congr v p.members hvl (fun i h1 h2 => ?_)
    rw [hvi i h2]
  have hlps : ({ p with members := v } : BlockShape).lps = p.lps := by
    simp only [BlockShape.lps]
    rcases hpm : p.members with _ | ⟨m, ms⟩
    · have : v = [] := List.eq_nil_of_length_eq_zero (by rw [hvl, hpm]; rfl)
      subst this; rfl
    · rcases v with _ | ⟨m', vs⟩
      · simp [hpm] at hvl
      · have := hvi 0 (by simp [hpm])
        simp only [List.getElem_cons_zero, hpm] at this
        rw [this]
        rfl
  have hK : ShK { p with members := v } hdr' := by
    show (lo32 hdr' 0).toNat = v.length
    rw [hw 0 (by decide), hvl]; exact hSI.k
  have hNP : (hi32 hdr' 1).toNat = ({ p with members := v } : BlockShape).nP := by
    show (hi32 hdr' 1).toNat = p.nP
    rw [hwh 1 (by decide)]; exact hSI.np
  have hRSo : ShResSort { p with members := v } hdr' := by
    show (hi32 hdr' 2).toNat = p.resSort
    rw [hwh 2 (by decide)]; exact hSI.resSort
  have hL : ShLarge { p with members := v } hdr' := by
    show (lo32 hdr' 3).getLsbD 0 = p.large
    rw [hw 3 (by decide)]; exact hSI.large
  have hrecs : shRecs hdr' = shRecs hdr := hj 8 (by decide)
  have hctors : shCtors hdr' = shCtors hdr := hj 7 (by decide)
  refine ⟨⟨hdr', mw', cw, ?_, ?_, ⟨rs, ?_, hrsT⟩, ?_, ?_⟩, ?_⟩
  ·
    exact
      { hdrIn := InRO.chunk (by simp)
        hlen := h9
        mwIn := by
          show InRO _ (hdr'.getD 6 0#64) mw'
          rw [h6]; exact InRO.chunk (by simp)
        mlen := by
          show mw'.length = 5 * v.length
          rw [hvl]; exact hml
        cwIn := by rw [hctors]; exact InRO.mono hsub hSI.cwIn
        k := hK
        nc := by
          show (hi32 hdr' 0).toNat = numCtorsOf v
          rw [hwh 0 (by decide), hnc]; exact hSI.nc
        np := hNP
        nr := by
          show (lo32 hdr' 1).toNat = p.recs.length
          rw [hw 1 (by decide)]; exact hSI.nr
        resSort := hRSo
        large := hL
        isProp := by
          show (lo32 hdr' 3).getLsbD 1 = p.isProp
          rw [hw 3 (by decide)]; exact hSI.isProp
        flags := by
          show (lo32 hdr' 3).getLsbD 2 = p.flags.isSome
          rw [hw 3 (by decide)]; exact hSI.flags
        mem := by
          intro t ht
          have ht2 : t < v.length := ht
          have ht' : t < p.members.length := by omega
          show MsEntry _ mw' cw t v[t]
          rw [hvi t ht']
          exact MsEntry.reduce hsub hmj (hm0 t ht').1 (hm0 t ht').2 (hSI.mem t ht')
        fl := by
          intro fl hfl
          obtain ⟨h1, h2⟩ := hSI.fl fl hfl
          refine ⟨?_, fun t ht => ?_⟩
          · rw [h1]; exact hvl.symm
          · have e4 : mw'.getD (5 * t + 4) 0#64 = mw.getD (5 * t + 4) 0#64 := hmj _ (by omega)
            simp only [msFlags, lo32, e4]
            exact h2 t ht
        recs := by
          intro j hj'
          rw [hrecs]; exact RsIn.mono hsub (hSI.recs j hj') }
  ·
    refine ⟨h9, hK, hNP, hRSo, hL, ?_, ?_⟩
    · rw [hj 4 (by decide), hlps]; exact LpsIn.mono hsub hLps
    · intro i hi
      have hi2 : i < v.length := hi
      have hi' : i < p.members.length := by omega
      have hik : 5 * i + 5 ≤ 5 * p.k := by
        show 5 * i + 5 ≤ 5 * p.members.length
        omega
      obtain ⟨e, heIn, he5, hn, hty, hdt, hni, hnct, hlp, hcs⟩ := hMs i hi'
      have hsl : InRO R (G2.shMembers hdr + BitVec.ofNat 64 (40 * i)) ((mw.drop (5 * i)).take 5) := by
        have := InRO.sub hmw (5 * i) 5 (by omega)
        rwa [show 8 * (5 * i) = 40 * i by omega] at this
      have ee : e = (mw.drop (5 * i)).take 5 :=
        hco _ _ _ heIn hsl (by rw [he5]; simp only [List.length_take, List.length_drop]; omega)
      subst ee
      have hnew : InRO (R1 ++ (rt, hdr') :: (rt + 72#64, mw') :: R) (rt + 72#64 + BitVec.ofNat 64 (40 * i))
          ((mw'.drop (5 * i)).take 5) := by
        have := InRO.sub (InRO.chunk (R := R1 ++ (rt, hdr') :: (rt + 72#64, mw') :: R) (a := rt + 72#64)
          (ws := mw') (by simp)) (5 * i) 5 (by omega)
        rwa [show 8 * (5 * i) = 40 * i by omega] at this
      have g : ∀ j, j < 5 → j ≠ 0 →
          ((mw'.drop (5 * i)).take 5).getD j 0#64 = ((mw.drop (5 * i)).take 5).getD j 0#64 := by
        intro j hj5 hj0
        rw [getD_take_drop mw' (5 * i) 5 j 0#64 hj5, getD_take_drop mw (5 * i) 5 j 0#64 hj5]
        exact hmj _ (by omega)
      have g0 : lo32 ((mw'.drop (5 * i)).take 5) 0 = lo32 ((mw.drop (5 * i)).take 5) 0 := by
        simp only [lo32]
        rw [getD_take_drop mw' (5 * i) 5 0 0#64 (by decide), getD_take_drop mw (5 * i) 5 0 0#64 (by decide)]
        exact (hm0 i hi').1
      have gt : (hi32 ((mw'.drop (5 * i)).take 5) 0).toNat = (v.getD i default).cvT.type := by
        simp only [hi32]
        rw [getD_take_drop mw' (5 * i) 5 0 0#64 (by decide)]
        exact (hm0 i hi').2
      have g1 := g 1 (by decide) (by decide)
      have g2 := g 2 (by decide) (by decide)
      have g3 := g 3 (by decide) (by decide)
      show G2.MsIn _ b (G2.shCtors hdr') (G2.shMembers hdr' + BitVec.ofNat 64 (40 * i)) v[i]
      rw [hvi i hi']
      have hm6 : G2.shMembers hdr' = rt + 72#64 := h6
      have hc7 : G2.shCtors hdr' = G2.shCtors hdr := hj 7 (by decide)
      rw [hm6, hc7]
      refine ⟨(mw'.drop (5 * i)).take 5, hnew, ?_, ?_, gt, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_take, List.length_drop]; omega
      · rw [g0]; exact hn
      · simp only [lo32] at hdt ⊢; rw [g1]; exact hdt
      · simp only [hi32] at hni ⊢; rw [g1]; exact hni
      · simp only [hi32] at hnct ⊢; rw [g2]; exact hnct
      · rw [g3]; exact hlp
      · intro j hj2
        have c2 : lo32 ((mw'.drop (5 * i)).take 5) 2 = lo32 ((mw.drop (5 * i)).take 5) 2 := by
          simp only [lo32, g2]
        rw [c2]
        exact CsIn.mono hsub (hcs j hj2)
  ·
    rw [hrecs]; exact InRO.mono hsub hrs
  ·
    rw [hw 3 (by decide)]; exact hnoR
  ·
    intro j hj'
    obtain ⟨e, h1, h2, h3, h4⟩ := hRS j hj'
    refine ⟨e, ?_, h2, h3, h4⟩
    rw [hrecs]; exact InRO.mono hsub h1
  ·
    intro rc hrc
    obtain ⟨h1, h2⟩ := hlive0 rc hrc
    exact ⟨LiveE.ext hext h1, fun r hr => LiveE.ext hext (h2 r hr)⟩

def hPS' [XHost] : Prop :=
  ∀ (st st' : Store) (R R1 : RO) (b : Blk) (block : List CInfoH) (pa rt : BitVec 64) (p : BlockShape)
      (hdr mw hdr' mw' : List (BitVec 64)) (v : List MemberShape),
      (fun st R b _ pa p => ShapeRd R b pa p ∧ ∀ rc ∈ p.recs, RcLive st rc : PassShapeB) st R b block pa p →
      InRO R pa hdr → InRO R (G2.shMembers hdr) mw →
      hdr.length = 9 → mw.length = 5 * p.k → (∀ a x y, InRO R a x → InRO R a y → x.length = y.length → x = y) →
      st.Ext st' →
      hdr'.length = 9 → hdr'.getD 6 0#64 = rt + 72#64 → (∀ j, j ≠ 6 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
      mw'.length = 5 * p.k → (∀ j, j % 5 ≠ 0 → mw'.getD j 0#64 = mw.getD j 0#64) →
      (∀ i, i < p.k → lo32 mw' (5 * i) = lo32 mw (5 * i) ∧ (hi32 mw' (5 * i)).toNat = (v.getD i default).cvT.type) →
      v.length = p.members.length →
      (∀ i (h : i < p.members.length),
        v[i]? = some { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } }) →
      (∀ ms ∈ v, LiveE st' ms.cvT.type) →
      (fun st R b _ pa p => ShapeRd R b pa p ∧ ∀ rc ∈ p.recs, RcLive st rc : PassShapeB)
        st' (R1 ++ (rt, hdr') :: (rt + 72#64, mw') :: R) b block rt { p with members := v }

example [XHost] : hPS' :=
  fun st st' R R1 b _ pa rt p hdr mw hdr' mw' v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
    shapeRd_reduce st st' R R1 b pa rt p hdr mw hdr' mw' v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16

end ConLecheX86.Prove.F11.Drv
