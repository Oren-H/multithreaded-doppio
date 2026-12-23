import ConLecheX86.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.Prove.F11.TierLend

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

/-- **The frame's thirteen slots, given up.** `LoopSlots` is seven named cells and the aggregate
`cellsDown (sp + 56#64) 6`; `cellsDown sp 13` is the same thirteen words with their contents forgotten. The
seven `rw`s are only the addresses: `cellsDown` nests them as `sp + 8#64 + 8#64 + …` and the slots are named
`16(%rsp)`, `24(%rsp)`, … -/
theorem loopSlots_cellsDown (a : IArgs T MtA) (p : Pre4) (sp : BitVec 64) :
    LoopSlots T a p sp ⊢ cellsDown sp 13 := by
  have e1 : sp + 8#64 + 8#64 = sp + 16#64 := by bv_omega
  have e2 : sp + 16#64 + 8#64 = sp + 24#64 := by bv_omega
  have e3 : sp + 24#64 + 8#64 = sp + 32#64 := by bv_omega
  have e4 : sp + 32#64 + 8#64 = sp + 40#64 := by bv_omega
  have e5 : sp + 40#64 + 8#64 = sp + 48#64 := by bv_omega
  have e6 : sp + 48#64 + 8#64 = sp + 56#64 := by bv_omega
  unfold LoopSlots
  simp only [cellsDown, e1, e2, e3, e4, e5, e6]
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  exact sepConj_mono (pointsTo64_memRegion _ _) (Entails.refl _)

/-- The same with nothing to the right. -/
theorem span_join' {lo mid hi : BitVec 64} (h1 : lo.toNat ≤ mid.toNat) (h2 : mid.toNat ≤ hi.toNat) :
    memRegion lo (mid.toNat - lo.toNat) ∗ memRegion mid (hi.toNat - mid.toNat) ⊢
      memRegion lo (hi.toNat - lo.toNat) := by
  rw [memRegion_join h1 h2]
  exact Entails.refl _

/-- A pure fact of the memory assertion, taken out (the assertion first brought to `⌜φ⌝ ∗ P'`). -/
theorem w238_wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem w238_cellsDown13 (sp : BitVec 64) :
    cellsDown sp 13 =
      (memRegion sp 8 ∗
      (memRegion (sp + 8#64) 8 ∗
        (memRegion (sp + 16#64) 8 ∗
        (memRegion (sp + 24#64) 8 ∗
        (memRegion (sp + 32#64) 8 ∗
        (memRegion (sp + 40#64) 8 ∗
        (memRegion (sp + 48#64) 8 ∗
        (memRegion (sp + 56#64) 8 ∗
        (memRegion (sp + 64#64) 8 ∗
        (memRegion (sp + 72#64) 8 ∗
        (memRegion (sp + 80#64) 8 ∗
        (memRegion (sp + 88#64) 8 ∗
        (memRegion (sp + 96#64) 8))))))))))))) := by
  have e1 : sp + 8#64 + 8#64 = sp + 16#64 := by bv_omega
  have e2 : sp + 16#64 + 8#64 = sp + 24#64 := by bv_omega
  have e3 : sp + 24#64 + 8#64 = sp + 32#64 := by bv_omega
  have e4 : sp + 32#64 + 8#64 = sp + 40#64 := by bv_omega
  have e5 : sp + 40#64 + 8#64 = sp + 48#64 := by bv_omega
  have e6 : sp + 48#64 + 8#64 = sp + 56#64 := by bv_omega
  have e7 : sp + 56#64 + 8#64 = sp + 64#64 := by bv_omega
  have e8 : sp + 64#64 + 8#64 = sp + 72#64 := by bv_omega
  have e9 : sp + 72#64 + 8#64 = sp + 80#64 := by bv_omega
  have e10 : sp + 80#64 + 8#64 = sp + 88#64 := by bv_omega
  have e11 : sp + 88#64 + 8#64 = sp + 96#64 := by bv_omega
  simp only [cellsDown, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, sepConj_emp]

/-- **The frame's thirteen words, from the open block to the cut's aggregate.** The block holds the seven
named slots as cells (their contents are the ghost's), the three scratch words the body has written as cells,
and the three it has not as `memRegion`s; the cut asks for `cellsDown sp 13`. A cell is a region of eight
bytes (`pointsTo64_memRegion`), so the step is thirteen weakenings under one permutation. -/
theorem w238_frame13 (sp : BitVec 64) (c d ci fv rs ws ihs v64 v88 v96 : BitVec 64) :
    ((sp + 64#64) ↦₆₄ v64) ∗ ((sp + 96#64) ↦₆₄ v96) ∗ ((sp + 88#64) ↦₆₄ v88) ∗
      ((sp ↦₆₄ c) ∗ ((sp + 8#64) ↦₆₄ d) ∗ ((sp + 16#64) ↦₆₄ ci) ∗ ((sp + 24#64) ↦₆₄ fv) ∗
        ((sp + 32#64) ↦₆₄ rs) ∗ ((sp + 40#64) ↦₆₄ ws) ∗ ((sp + 48#64) ↦₆₄ ihs) ∗
        memRegion (sp + 56#64) 8 ∗ memRegion (sp + 72#64) 8 ∗ memRegion (sp + 80#64) 8)
      ⊢ cellsDown sp 13 := by
  have hperm : ((sp + 64#64) ↦₆₄ v64) ∗ ((sp + 96#64) ↦₆₄ v96) ∗ ((sp + 88#64) ↦₆₄ v88) ∗
      ((sp ↦₆₄ c) ∗ ((sp + 8#64) ↦₆₄ d) ∗ ((sp + 16#64) ↦₆₄ ci) ∗ ((sp + 24#64) ↦₆₄ fv) ∗
        ((sp + 32#64) ↦₆₄ rs) ∗ ((sp + 40#64) ↦₆₄ ws) ∗ ((sp + 48#64) ↦₆₄ ihs) ∗
        memRegion (sp + 56#64) 8 ∗ memRegion (sp + 72#64) 8 ∗ memRegion (sp + 80#64) 8)
      = (sp ↦₆₄ c) ∗ (((sp + 8#64) ↦₆₄ d) ∗ (((sp + 16#64) ↦₆₄ ci) ∗ (((sp + 24#64) ↦₆₄ fv) ∗
          (((sp + 32#64) ↦₆₄ rs) ∗ (((sp + 40#64) ↦₆₄ ws) ∗ (((sp + 48#64) ↦₆₄ ihs) ∗
          (memRegion (sp + 56#64) 8 ∗ (((sp + 64#64) ↦₆₄ v64) ∗ (memRegion (sp + 72#64) 8 ∗
          (memRegion (sp + 80#64) 8 ∗ (((sp + 88#64) ↦₆₄ v88) ∗ ((sp + 96#64) ↦₆₄ v96)))))))))))) := by
    ac_rfl
  rw [hperm, w238_cellsDown13]
  repeat' first
    | exact pointsTo64_memRegion _ _
    | exact Entails.refl _
    | refine sepConj_mono ?_ ?_

theorem w238_none_mem {sp : BitVec 64} {c d ci fv rs ws ihs v64 v88 v96 : BitVec 64}
    {K Kn Ib G Lo CC KK Room Out Rr Sv RoomT : SepProp}
    (hroom : Room ∗ Out ⊢ RoomT) :
    K ∗ Kn ∗ Ib ∗ (G ∗ Out) ∗ Lo ∗ ((sp + 64#64) ↦₆₄ v64) ∗ ((sp + 96#64) ↦₆₄ v96) ∗
        ((sp + 88#64) ↦₆₄ v88) ∗ Sv ∗
        ((sp ↦₆₄ c) ∗ ((sp + 8#64) ↦₆₄ d) ∗ ((sp + 16#64) ↦₆₄ ci) ∗ ((sp + 24#64) ↦₆₄ fv) ∗
          ((sp + 32#64) ↦₆₄ rs) ∗ ((sp + 40#64) ↦₆₄ ws) ∗ ((sp + 48#64) ↦₆₄ ihs) ∗
          memRegion (sp + 56#64) 8 ∗ memRegion (sp + 72#64) 8 ∗ memRegion (sp + 80#64) 8) ∗
        CC ∗ KK ∗ Room ∗ Rr
      ⊢ Sv ∗ cellsDown sp 13 ∗ K ∗ Kn ∗ Ib ∗ (G ∗ CC ∗ KK) ∗ RoomT ∗ Lo ∗ Rr := by
  have h1 : K ∗ Kn ∗ Ib ∗ (G ∗ Out) ∗ Lo ∗ ((sp + 64#64) ↦₆₄ v64) ∗ ((sp + 96#64) ↦₆₄ v96) ∗
        ((sp + 88#64) ↦₆₄ v88) ∗ Sv ∗
        ((sp ↦₆₄ c) ∗ ((sp + 8#64) ↦₆₄ d) ∗ ((sp + 16#64) ↦₆₄ ci) ∗ ((sp + 24#64) ↦₆₄ fv) ∗
          ((sp + 32#64) ↦₆₄ rs) ∗ ((sp + 40#64) ↦₆₄ ws) ∗ ((sp + 48#64) ↦₆₄ ihs) ∗
          memRegion (sp + 56#64) 8 ∗ memRegion (sp + 72#64) 8 ∗ memRegion (sp + 80#64) 8) ∗
        CC ∗ KK ∗ Room ∗ Rr
      = (((sp + 64#64) ↦₆₄ v64) ∗ ((sp + 96#64) ↦₆₄ v96) ∗ ((sp + 88#64) ↦₆₄ v88) ∗
          ((sp ↦₆₄ c) ∗ ((sp + 8#64) ↦₆₄ d) ∗ ((sp + 16#64) ↦₆₄ ci) ∗ ((sp + 24#64) ↦₆₄ fv) ∗
            ((sp + 32#64) ↦₆₄ rs) ∗ ((sp + 40#64) ↦₆₄ ws) ∗ ((sp + 48#64) ↦₆₄ ihs) ∗
            memRegion (sp + 56#64) 8 ∗ memRegion (sp + 72#64) 8 ∗ memRegion (sp + 80#64) 8)) ∗
        ((Room ∗ Out) ∗ (Sv ∗ K ∗ Kn ∗ Ib ∗ G ∗ CC ∗ KK ∗ Lo ∗ Rr)) := by
    ac_rfl
  have h2 : Sv ∗ cellsDown sp 13 ∗ K ∗ Kn ∗ Ib ∗ (G ∗ CC ∗ KK) ∗ RoomT ∗ Lo ∗ Rr
      = cellsDown sp 13 ∗ (RoomT ∗ (Sv ∗ K ∗ Kn ∗ Ib ∗ G ∗ CC ∗ KK ∗ Lo ∗ Rr)) := by
    ac_rfl
  rw [h1, h2]
  exact sepConj_mono (w238_frame13 sp c d ci fv rs ws ihs v64 v88 v96)
    (sepConj_mono hroom (Entails.refl _))

/-! ## Lending the hypothesis parts' argument array to `mk_app_n` -/

theorem w238_lends_hsOut (L : BitVec 64) (hs : List Handle) : Lends (P1.HsOut L hs) (HsRO L hs) :=
  Lends.sepExists fun vs => (Lends.pure _).sepConj (lends_words32 L vs)

omit [XHost] in
/-- A bind on a failed step of the model is that failure (the `Except` of `AM`). -/
theorem w238_bind_error {α β : Type} {ε : Type} (e : ε) (k : α → Except ε β) :
    ((Except.error e : Except ε α) >>= k) = Except.error e := rfl

/-- **`mapM` answers a list as long as the one it was given.** Call 7 (`ib_close_tele`) asks for
`rsi.toNat = |bs|`, where `bs` is what the model's `xs.mapM g.binder` produced in call 6 and the block
passes the field's `tele`; this is the step that ties the two. Proved by induction on the list, inverting
each bind of `AM` with `StateT.run_bind` and a case split on the step's `Except`. -/
theorem w238_mapM_length {α β : Type} {σ : Type} (f : α → AM σ β) :
    ∀ (xs : List α) (s0 s1 : σ) (bs : List β),
      (xs.mapM f).run s0 = .ok (bs, s1) → bs.length = xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro s0 s1 bs hrun
    have h0 : (Except.ok (([] : List β), s0) : Except Exit (List β × σ)) = .ok (bs, s1) := hrun
    have h1 := Except.ok.inj h0
    rw [Prod.ext_iff] at h1
    obtain ⟨rfl, -⟩ := h1
    rfl
  | cons x xs ih =>
    intro s0 s1 bs hrun
    rw [List.mapM_cons, StateT.run_bind] at hrun
    cases hb : (f x).run s0 with
    | error e =>
      rw [hb, w238_bind_error] at hrun
      exact absurd hrun (by simp)
    | ok p =>
      rw [hb] at hrun
      have hrun2 : ((xs.mapM f).run p.2 >>=
          fun q => (Except.ok ((p.1 :: q.1 : List β), q.2) : Except Exit (List β × σ)))
          = .ok (bs, s1) := hrun
      cases hc : (xs.mapM f).run p.2 with
      | error e =>
        rw [hc, w238_bind_error] at hrun2
        exact absurd hrun2 (by simp)
      | ok q =>
        rw [hc] at hrun2
        have h4 : (Except.ok ((p.1 :: q.1 : List β), q.2) : Except Exit (List β × σ))
            = .ok (bs, s1) := hrun2
        have h5 := Except.ok.inj h4
        rw [Prod.ext_iff] at h5
        obtain ⟨rfl, -⟩ := h5
        rw [List.length_cons, List.length_cons, ih p.2 q.2 q.1 hc]

/-! ## Giving the room back at the loop cut (the recursive path) -/

/-- **An owned handle list is its bytes.** `P1.HsOut L hs` is `4 |hs|` owned u32 cells at
`L` with their read access; given back as junk it is `4 |hs|` owned bytes. The existential over the cells'
values and the pure part are both dropped on the left. -/
theorem w238_hsOut_memRegion (L : BitVec 64) (hs : List Handle) (hb : 4 * hs.length ≤ 2 ^ 64) :
    P1.HsOut L hs ⊢ memRegion L (4 * hs.length) := by
  unfold P1.HsOut
  refine Entails.sepExists_elim fun vs => Entails.pure_left fun hφ => ?_
  have hlen : vs.length = hs.length := by rw [← hφ.1, List.length_map]
  rw [← hlen] at hb ⊢
  exact ibList_memRegion vs L hb

/-- **The six scratch words of the frame, given up.** The body has written all six by the end of the
recursive path, so the block holds six cells where the cut asks for `cellsDown (sp + 56#64) 6` opened - six
regions of eight bytes, whose addresses `cellsDown` nests as `sp + 56 + 8 + 8 + …`. -/
theorem w238_slots6 (sp : BitVec 64) (v56 v64 v72 v80 v88 v96 : BitVec 64) :
    ((sp + 56#64) ↦₆₄ v56) ∗ ((sp + 64#64) ↦₆₄ v64) ∗ ((sp + 72#64) ↦₆₄ v72) ∗
        ((sp + 80#64) ↦₆₄ v80) ∗ ((sp + 88#64) ↦₆₄ v88) ∗ ((sp + 96#64) ↦₆₄ v96)
      ⊢ memRegion (sp + 56#64) 8 ∗ memRegion (sp + 56#64 + 8#64) 8 ∗
        memRegion (sp + 56#64 + 16#64) 8 ∗ memRegion (sp + 56#64 + 24#64) 8 ∗
        memRegion (sp + 56#64 + 32#64) 8 ∗ memRegion (sp + 56#64 + 40#64) 8 := by
  have e1 : sp + 56#64 + 8#64 = sp + 64#64 := by bv_omega
  have e2 : sp + 56#64 + 16#64 = sp + 72#64 := by bv_omega
  have e3 : sp + 56#64 + 24#64 = sp + 80#64 := by bv_omega
  have e4 : sp + 56#64 + 32#64 = sp + 88#64 := by bv_omega
  have e5 : sp + 56#64 + 40#64 = sp + 96#64 := by bv_omega
  rw [e1, e2, e3, e4, e5]
  repeat' first
    | exact pointsTo64_memRegion _ _
    | exact Entails.refl _
    | refine sepConj_mono ?_ ?_

theorem w238_junk_join {base rt rt2 rt4 rt7 rt8 recA Lx Li : BitVec 64} {b : Nat}
    {i0 i1 i2 : BitVec 64} {xs idx bs : List Handle} {J : SepProp}
    (hJ : ((recA ↦₆₄* [i0, i1, i2]) ∗ P1.HsOut Lx xs ∗ P1.HsOut Li idx) ∗ J
        ⊢ memRegion rt (rt2.toNat - rt.toNat))
    (hbase : base.toNat = b) (hbsl : bs.length = xs.length)
    (hrt7 : rt7.toNat = rt4.toNat + round8 (4 * xs.length))
    (hb1 : b ≤ rt.toNat) (h12 : rt.toNat ≤ rt2.toNat) (h24 : rt2.toNat ≤ rt4.toNat)
    (h78 : rt7.toNat ≤ rt8.toNat) :
    memRegion base (rt.toNat - b) ∗
        ((P1.HsOut rt4 bs ∗ memRegion rt7 (rt8.toNat - rt7.toNat)) ∗ P1.HsOut Lx xs ∗
          memRegion (rt4 + BitVec.ofNat 64 (4 * xs.length)) (round8 (4 * xs.length) - 4 * xs.length) ∗
          P1.HsOut Li idx ∗ memRegion rt2 (rt4.toNat - rt2.toNat) ∗
          (recA ↦₆₄ i0) ∗ ((recA + 8#64) ↦₆₄ i1) ∗ ((recA + 16#64) ↦₆₄ i2) ∗ J)
      ⊢ memRegion base (rt8.toNat - b) := by
  have hr8 : 4 * xs.length ≤ round8 (4 * xs.length) := by unfold round8; omega
  have h47 : rt4.toNat ≤ rt7.toNat := by omega
  have hrt8 := rt8.isLt
  have h4x : (rt4 + BitVec.ofNat 64 (4 * xs.length)).toNat = rt4.toNat + 4 * xs.length :=
    toNat_add_ofNat (by omega)
  have hB : P1.HsOut rt4 bs ∗ memRegion (rt4 + BitVec.ofNat 64 (4 * xs.length))
      (round8 (4 * xs.length) - 4 * xs.length) ⊢ memRegion rt4 (rt7.toNat - rt4.toNat) := by
    refine Entails.trans (sepConj_mono (w238_hsOut_memRegion rt4 bs (by omega)) (Entails.refl _)) ?_
    rw [show 4 * bs.length = (rt4 + BitVec.ofNat 64 (4 * xs.length)).toNat - rt4.toNat from by omega,
      show round8 (4 * xs.length) - 4 * xs.length
        = rt7.toNat - (rt4 + BitVec.ofNat 64 (4 * xs.length)).toNat from by omega]
    exact span_join' (by omega) (by omega)
  have hA : ((recA ↦₆₄ i0) ∗ ((recA + 8#64) ↦₆₄ i1) ∗ ((recA + 16#64) ↦₆₄ i2)) ∗
      P1.HsOut Lx xs ∗ P1.HsOut Li idx ∗ J ⊢ memRegion rt (rt2.toNat - rt.toNat) := by
    refine Entails.trans (Entails.of_eq ?_) hJ
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    ac_rfl
  refine Entails.trans (Entails.of_eq (show _ = memRegion base (rt.toNat - b) ∗
      ((((recA ↦₆₄ i0) ∗ ((recA + 8#64) ↦₆₄ i1) ∗ ((recA + 16#64) ↦₆₄ i2)) ∗
          P1.HsOut Lx xs ∗ P1.HsOut Li idx ∗ J) ∗
        (memRegion rt2 (rt4.toNat - rt2.toNat) ∗
          ((P1.HsOut rt4 bs ∗ memRegion (rt4 + BitVec.ofNat 64 (4 * xs.length))
              (round8 (4 * xs.length) - 4 * xs.length)) ∗
            memRegion rt7 (rt8.toNat - rt7.toNat)))) from by ac_rfl)) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hA (sepConj_mono (Entails.refl _)
    (sepConj_mono hB (Entails.refl _))))) ?_
  rw [← hbase]
  rw [memRegion_join (lo := rt4) h47 h78, memRegion_join (lo := rt2) h24 (by omega),
    memRegion_join (lo := rt) h12 (by omega), memRegion_join (lo := base) (by omega) (by omega)]
  exact Entails.refl _

theorem w238_loop_mem {sp : BitVec 64} {v56 v64 v72 v80 v88 v96 : BitVec 64}
    {Cl K Kn Ib O7 R78 Lo OX Pd OI G R24 I0 I1 I2 Jj : SepProp}
    {S1 S2 S3 S4 S5 N0 N1 N2 N3 N4 N5 N6 : SepProp}
    {C0 C1 C2 C3 KT KA KB KD Tm TR : SepProp}
    {Fc Ft Fd Fv FR Wc Wt Wd Ws WR Ih IR Tp TpN Rr : SepProp}
    (hfv : Fc ∗ (Ft ∗ Fd) ⊢ Fv) (hws : Wc ∗ (Wt ∗ Wd) ⊢ Ws)
    (hjunk : Tp ∗ ((O7 ∗ R78) ∗ OX ∗ Pd ∗ OI ∗ R24 ∗ I0 ∗ I1 ∗ I2 ∗ Jj) ⊢ TpN) :
    Cl ∗ K ∗ Kn ∗ Ib ∗ (O7 ∗ R78) ∗ Lo ∗ OX ∗ Pd ∗ ((sp + 80#64) ↦₆₄ v80) ∗ OI ∗ G ∗ R24 ∗
        ((sp + 72#64) ↦₆₄ v72) ∗ ((sp + 56#64) ↦₆₄ v56) ∗ I0 ∗ I1 ∗ I2 ∗ Jj ∗
        ((sp + 64#64) ↦₆₄ v64) ∗ ((sp + 96#64) ↦₆₄ v96) ∗ ((sp + 88#64) ↦₆₄ v88) ∗
        S1 ∗ S2 ∗ S3 ∗ S4 ∗ S5 ∗ N0 ∗ N1 ∗ N2 ∗ N3 ∗ N4 ∗ N5 ∗ N6 ∗
        C0 ∗ C1 ∗ C2 ∗ C3 ∗ KT ∗ KA ∗ KB ∗ KD ∗ Tm ∗ TR ∗ Fc ∗ Ft ∗ Fd ∗ FR ∗ Wc ∗ Wt ∗ Wd ∗ WR ∗
        Ih ∗ IR ∗ Tp ∗ Rr
      ⊢ (S1 ∗ S2 ∗ S3 ∗ S4 ∗ S5) ∗
        (N0 ∗ N1 ∗ N2 ∗ N3 ∗ N4 ∗ N5 ∗ N6 ∗ memRegion (sp + 56#64) 8 ∗
          memRegion (sp + 56#64 + 8#64) 8 ∗ memRegion (sp + 56#64 + 16#64) 8 ∗
          memRegion (sp + 56#64 + 24#64) 8 ∗ memRegion (sp + 56#64 + 32#64) 8 ∗
          memRegion (sp + 56#64 + 40#64) 8) ∗
        K ∗ Kn ∗ Ib ∗ (G ∗ ((C0 ∗ C1) ∗ C2 ∗ C3) ∗ KT ∗ ((KA ∗ KB) ∗ KD)) ∗
        (Tm ∗ TR ∗ Fv ∗ FR ∗ Ws ∗ WR ∗ (Ih ∗ Cl) ∗ IR ∗ TpN) ∗ Lo ∗ Rr := by
  refine Entails.trans (Entails.of_eq (show _ =
      (((sp + 56#64) ↦₆₄ v56) ∗ ((sp + 64#64) ↦₆₄ v64) ∗ ((sp + 72#64) ↦₆₄ v72) ∗
          ((sp + 80#64) ↦₆₄ v80) ∗ ((sp + 88#64) ↦₆₄ v88) ∗ ((sp + 96#64) ↦₆₄ v96)) ∗
        ((Fc ∗ (Ft ∗ Fd)) ∗ ((Wc ∗ (Wt ∗ Wd)) ∗
          ((Tp ∗ ((O7 ∗ R78) ∗ OX ∗ Pd ∗ OI ∗ R24 ∗ I0 ∗ I1 ∗ I2 ∗ Jj)) ∗
            (Cl ∗ K ∗ Kn ∗ Ib ∗ Lo ∗ G ∗ S1 ∗ S2 ∗ S3 ∗ S4 ∗ S5 ∗
              N0 ∗ N1 ∗ N2 ∗ N3 ∗ N4 ∗ N5 ∗ N6 ∗ C0 ∗ C1 ∗ C2 ∗ C3 ∗
              KT ∗ KA ∗ KB ∗ KD ∗ Tm ∗ TR ∗ FR ∗ WR ∗ Ih ∗ IR ∗ Rr)))) from by ac_rfl))
    (Entails.trans ?_ (Entails.of_eq (show
      (memRegion (sp + 56#64) 8 ∗ memRegion (sp + 56#64 + 8#64) 8 ∗
          memRegion (sp + 56#64 + 16#64) 8 ∗ memRegion (sp + 56#64 + 24#64) 8 ∗
          memRegion (sp + 56#64 + 32#64) 8 ∗ memRegion (sp + 56#64 + 40#64) 8) ∗
        (Fv ∗ (Ws ∗ (TpN ∗
          (Cl ∗ K ∗ Kn ∗ Ib ∗ Lo ∗ G ∗ S1 ∗ S2 ∗ S3 ∗ S4 ∗ S5 ∗
            N0 ∗ N1 ∗ N2 ∗ N3 ∗ N4 ∗ N5 ∗ N6 ∗ C0 ∗ C1 ∗ C2 ∗ C3 ∗
            KT ∗ KA ∗ KB ∗ KD ∗ Tm ∗ TR ∗ FR ∗ WR ∗ Ih ∗ IR ∗ Rr)))) = _ from by ac_rfl)))
  exact sepConj_mono (w238_slots6 sp v56 v64 v72 v80 v88 v96)
    (sepConj_mono hfv (sepConj_mono hws (sepConj_mono hjunk (Entails.refl _))))

end ConLecheX86.Prove.F11.G4.Part144.MinorTy
