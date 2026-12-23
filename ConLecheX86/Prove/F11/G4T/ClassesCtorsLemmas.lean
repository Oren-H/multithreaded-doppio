import ConLecheX86.Prove.F11.G4T.ClassesCtorsCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO)

variable [XHost]

/-! ## Addresses -/

omit [XHost] in
/-- `a + 64 + 64 c = a + 64 (c + 1)`. -/
theorem cc_addr64 (a : BitVec 64) (c : Nat) :
    a + 64#64 + BitVec.ofNat 64 (64 * c) = a + BitVec.ofNat 64 (64 * (c + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- No wrap: `(a + n).toNat = a.toNat + n` when the sum is below `2^64`. -/
theorem cc_toNat_add {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## The MS split at a class, `Cc.cells` opened -/

/-- **An MS split at class `c`**: the TMAJs before it, `c`'s, the ones after (at any place predicate `Loc` of the CS
entries' LPS words). -/
theorem msRO_split {Loc : BitVec 64 → List Handle → Prop} :
    ∀ (ms : List TargetMajor) (a : BitVec 64) (c : Nat) (M : TargetMajor), ms[c]? = some M →
    msRO a ms Loc = msRO a (ms.take c) Loc ∗ (TmajRO (a + BitVec.ofNat 64 (64 * c)) M Loc ∗
      msRO (a + BitVec.ofNat 64 (64 * (c + 1))) (ms.drop (c + 1)) Loc)
  | [], _, _, _, h => by simp at h
  | N :: ms, a, 0, M, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have e0 : a + BitVec.ofNat 64 (64 * 0) = a := by simp
      have e1 : a + BitVec.ofNat 64 (64 * (0 + 1)) = a + 64#64 := by simp
      rw [e0, e1]
      simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, msRO, emp_sepConj]
  | N :: ms, a, c + 1, M, h => by
      simp only [List.getElem?_cons_succ] at h
      rw [List.take_succ_cons, List.drop_succ_cons]
      simp only [msRO]
      rw [msRO_split ms (a + 64#64) c M h, cc_addr64, cc_addr64, sepConj_assoc]

/-- **An MS split at class `c`**, each class's LPS lists placed by `LocOf E` (`msROc`). -/
theorem msROc_split {E : ConLecheX86.Prove.Env.EnvImg} :
    ∀ (ms : List TargetMajor) (a : BitVec 64) (c : Nat) (M : TargetMajor), ms[c]? = some M →
    msROc E a ms = msROc E a (ms.take c) ∗ (TmajRO (a + BitVec.ofNat 64 (64 * c)) M (LocOf E M) ∗
      msROc E (a + BitVec.ofNat 64 (64 * (c + 1))) (ms.drop (c + 1)))
  | [], _, _, _, h => by simp at h
  | N :: ms, a, 0, M, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have e0 : a + BitVec.ofNat 64 (64 * 0) = a := by simp
      have e1 : a + BitVec.ofNat 64 (64 * (0 + 1)) = a + 64#64 := by simp
      rw [e0, e1]
      simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, msROc, emp_sepConj]
  | N :: ms, a, c + 1, M, h => by
      simp only [List.getElem?_cons_succ] at h
      rw [List.take_succ_cons, List.drop_succ_cons]
      simp only [msROc]
      rw [msROc_split ms (a + 64#64) c M h, cc_addr64, cc_addr64, sepConj_assoc]

/-- **`Cc.cells` with class `c`'s TMAJ opened** (equal assertions). -/
theorem cells_open_eq {x : Cc} {c : Nat} {M : TargetMajor} (h : x.ms[c]? = some M) :
    x.cells = ∃∗ tm, ∃∗ as, CcCellsOpen x c M tm as := by
  simp only [Cc.cells, CcCellsOpen]
  rw [msROc_split x.ms x.msa c M h]
  simp only [TmajRO, TmajROw, NfsTblRO, sepConj_sepExists, sepExists_sepConj]

/-- Close `CcCellsOpen` back into `Cc.cells`. -/
theorem cells_close {x : Cc} {c : Nat} {M : TargetMajor} {tm as : List (BitVec 64)} (h : x.ms[c]? = some M) :
    CcCellsOpen x c M tm as ⊢ x.cells := by
  rw [cells_open_eq h]
  exact entails_trans (sepExists_intro (P := fun as => CcCellsOpen x c M tm as) as)
    (sepExists_intro (P := fun tm => ∃∗ as, CcCellsOpen x c M tm as) tm)

/-! ## CCTLs -/

/-! ## The room's records -/

omit [XHost] in
/-- **Two adjacent regions are one.** -/
theorem cc_region_join {a m b : BitVec 64} (h1 : a.toNat ≤ m.toNat) (h2 : m.toNat ≤ b.toNat) :
    memRegion a (m.toNat - a.toNat) ∗ memRegion m (b.toNat - m.toNat) = memRegion a (b.toNat - a.toNat) := by
  have hb := b.isLt
  have e : b.toNat - a.toNat = (m.toNat - a.toNat) + (b.toNat - m.toNat) := by omega
  have ea : a + BitVec.ofNat 64 (m.toNat - a.toNat) = m := by
    apply BitVec.eq_of_toNat_eq
    rw [cc_toNat_add (by omega)]
    omega
  rw [e, memRegion_split a _ _ (by omega), ea]

omit [XHost] in
/-- **Two adjacent `RoomRecs` are one**: the records `rs1` in `[a, m)` and `rs2` in `[m, b)` are `rs1 ++ rs2` in
`[a, b)`. -/
theorem roomRecs_append : ∀ (rs1 rs2 : Recs) {a m b : BitVec 64}, a.toNat ≤ m.toNat → m.toNat ≤ b.toNat →
    RoomRecs a m rs1 ∗ RoomRecs m b rs2 ⊢ RoomRecs a b (rs1 ++ rs2)
  | [], [], a, m, b, h1, h2 => by
      simp only [RoomRecs, List.nil_append]
      rw [cc_region_join h1 h2]
      exact entails_refl _
  | [], r :: rs, a, m, b, h1, h2 => by
      simp only [RoomRecs, List.nil_append]
      rw [sepConj_left_comm]
      apply pure_elim
      intro hp
      refine entails_trans ?_ (pure_intro ⟨by omega, hp.2⟩)
      rw [← sepConj_assoc, cc_region_join h1 hp.1]
      exact entails_refl _
  | r :: rs1, rs2, a, m, b, h1, h2 => by
      simp only [RoomRecs, List.cons_append]
      rw [sepConj_assoc]
      apply pure_elim
      intro hp
      refine entails_trans ?_ (pure_intro ⟨hp.1, by omega⟩)
      simp only [sepConj_assoc]
      apply sepConj_mono_right
      apply sepConj_mono_right
      have hm := m.isLt
      exact roomRecs_append rs1 rs2 (by rw [cc_toNat_add (by omega)]; omega) h2

/-! ## Growing the records -/

omit [XHost] in
/-- A CCTL's facts hold in a larger record list. -/
theorem CctlPart.mono {rs rs' : Recs} {ys : List ClassCtor} {nc : Nat} {lw : List (BitVec 64)}
    (h : CctlPart rs ys nc lw) (hs : ∀ r ∈ rs, r ∈ rs') : CctlPart rs' ys nc lw :=
  ⟨h.1, h.2.1, fun j hj =>
    let ⟨ka, h1, h2, h3, h4⟩ := h.2.2 j hj
    ⟨ka, h1, hs _ h2, h3, h4⟩⟩

omit [XHost] in
/-- `CctlOK` holds in a larger record list. -/
theorem CctlOK.mono {rs rs' : Recs} {ys : List ClassCtor} {lw : List (BitVec 64)}
    (h : CctlOK rs ys lw) (hs : ∀ r ∈ rs, r ∈ rs') : CctlOK rs' ys lw :=
  CctlPart.mono (nc := ys.length) h hs

omit [XHost] in
/-- The CTORS facts hold in a larger record list. -/
theorem CtorsDone.mono {rs rs' : Recs} {yss : List (List ClassCtor)} {cw : List (BitVec 64)}
    (h : CtorsDone rs yss cw) (hs : ∀ r ∈ rs, r ∈ rs') : CtorsDone rs' yss cw :=
  ⟨h.1, fun c hc =>
    let ⟨lw, h1, h2⟩ := h.2.1 c hc
    ⟨lw, hs _ h1, CctlOK.mono h2 hs⟩, h.2.2⟩

omit [XHost] in
/-- **One more class done**: its CCTL `(L, lw)` a record, `CctlOK`, `L` none of the earlier words; `CTORS[c] = L`. -/
theorem CtorsDone.snoc {rs : Recs} {yss : List (List ClassCtor)} {cw : List (BitVec 64)} {ys : List ClassCtor}
    {L : BitVec 64} {lw : List (BitVec 64)} (h : CtorsDone rs yss cw) (hL : (L, lw) ∈ rs)
    (hl : CctlOK rs ys lw) (hn : L ∉ cw) : CtorsDone rs (yss ++ [ys]) (cw ++ [L]) := by
  obtain ⟨hlen, hc, hnd⟩ := h
  refine ⟨by simp [hlen], fun c hc' => ?_, ?_⟩
  rotate_left
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact fun he => hn (he ▸ ha)
  by_cases hlt : c < yss.length
  · obtain ⟨lw', h1, h2⟩ := hc c hlt
    refine ⟨lw', ?_, ?_⟩
    · have e : (cw ++ [L]).getD c 0#64 = cw.getD c 0#64 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
      rw [e]; exact h1
    · simp only [List.getElem_append_left hlt]; exact h2
  · have e1 : c = yss.length := by simp at hc'; omega
    subst e1
    refine ⟨lw, ?_, ?_⟩
    · have e : (cw ++ [L]).getD yss.length 0#64 = L := by
        simp [List.getD_eq_getElem?_getD, ← hlen]
      rw [e]; exact hL
    · simp only [List.getElem_concat_length]; exact hl

omit [XHost] in
/-- **Every record of `RoomRecs A B rs` ends at or below `B`**. -/
theorem roomRecs_holds_le {B : BitVec 64} : ∀ {rs : Recs} {A : BitVec 64} {h : Heap},
    (RoomRecs A B rs).holds h → ∀ r ∈ rs, r.1.toNat + 8 * r.2.length ≤ B.toNat
  | [], _, _, _ => fun _ hr => absurd hr List.not_mem_nil
  | r :: rs, A, h, hh => by
    simp only [RoomRecs, SepProp.pure_sepConj] at hh
    obtain ⟨⟨_, hle⟩, _, _, _, _, _, _, _, _, _, _, hrr⟩ := hh
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | hm
    · exact hle
    · exact roomRecs_holds_le hrr r' hm

omit [XHost] in
/-- **Every record of `RoomRecs A B rs` starts at or above `A`** (in address order; no record wraps, each ends at or
below `B`). -/
theorem roomRecs_holds_ge {B : BitVec 64} : ∀ {rs : Recs} {A : BitVec 64} {h : Heap},
    (RoomRecs A B rs).holds h → ∀ r ∈ rs, A.toNat ≤ r.1.toNat
  | [], _, _, _ => fun _ hr => absurd hr List.not_mem_nil
  | r :: rs, A, h, hh => by
    simp only [RoomRecs, SepProp.pure_sepConj] at hh
    obtain ⟨⟨hge, hle⟩, _, _, _, _, _, _, _, _, _, _, hrr⟩ := hh
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | hm
    · exact hge
    · have h1 := roomRecs_holds_ge hrr r' hm
      rw [cc_toNat_add (Nat.lt_of_le_of_lt hle B.isLt)] at h1
      omega

omit [XHost] in
theorem CtorsDone.rt_not_mem {rs : Recs} {yss : List (List ClassCtor)} {cw : List (BitVec 64)} {rt e : BitVec 64}
    {n : Nat} (h : CtorsDone rs yss cw) (hcn : cw.length = n) (hle : rt.toNat + 8 * n ≤ e.toNat)
    (hge : ∀ r ∈ rs, (rt + BitVec.ofNat 64 (8 * n)).toNat ≤ r.1.toNat) : rt ∉ cw := by
  intro hL
  obtain ⟨c, hc, hcL⟩ := List.getElem_of_mem hL
  obtain ⟨lw, hm, -⟩ := h.2.1 c (h.1 ▸ hc)
  have e1 : cw.getD c 0#64 = rt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some, hcL]
  have h2 : (rt + BitVec.ofNat 64 (8 * n)).toNat ≤ rt.toNat := by
    have := hge _ hm; rw [e1] at this; exact this
  rw [cc_toNat_add (Nat.lt_of_le_of_lt hle e.isLt)] at h2
  omega

omit [XHost] in
/-- **A word at or above the end of every record is none of the CTORS words**: each CTORS word is a CCTL record of
`rs`, at least its count word long. -/
theorem CtorsDone.not_mem {rs : Recs} {yss : List (List ClassCtor)} {cw : List (BitVec 64)} {L : BitVec 64}
    (h : CtorsDone rs yss cw) (hb : ∀ r ∈ rs, r.1.toNat + 8 * r.2.length ≤ L.toNat) : L ∉ cw := by
  intro hL
  obtain ⟨c, hc, hcL⟩ := List.getElem_of_mem hL
  obtain ⟨lw, hm, hok⟩ := h.2.1 c (h.1 ▸ hc)
  have hl : lw.length = 1 + 3 * (yss[c]'(h.1 ▸ hc)).length := hok.1
  have e : cw.getD c 0#64 = L := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some, hcL]
  have hle : L.toNat + 8 * lw.length ≤ L.toNat := by
    have := hb _ hm; rw [e] at this; exact this
  omega

omit [XHost] in
/-- **One more CCT written**: its three words `w` stand for `y`, its KIND words a record. -/
theorem CctlPart.snoc {rs : Recs} {ys : List ClassCtor} {nc : Nat} {lw w : List (BitVec 64)} {y : ClassCtor}
    {ka : BitVec 64} (h : CctlPart rs ys nc lw) (hw : CctOK y w ka) (hk : (ka, y.kinds.map kindWord) ∈ rs)
    (hn : y.kinds.length = y.nF) (hK : KindsOK y.kinds) : CctlPart rs (ys ++ [y]) nc (lw ++ w) := by
  obtain ⟨hl, h0, hj⟩ := h
  have hw3 : w.length = 3 := hw.1
  refine ⟨by simp [hl, hw3]; omega, ?_, fun j hj' => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    rwa [List.getD_eq_getElem?_getD] at h0
  · by_cases hlt : j < ys.length
    · obtain ⟨ka', h1, h2, h3, h4⟩ := hj j hlt
      have e : ((lw ++ w).drop (1 + 3 * j)).take 3 = (lw.drop (1 + 3 * j)).take 3 := by
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
      refine ⟨ka', ?_, ?_, ?_, ?_⟩ <;> simp only [List.getElem_append_left hlt, e] <;> assumption
    · have e1 : j = ys.length := by simp at hj'; omega
      subst e1
      have e : ((lw ++ w).drop (1 + 3 * ys.length)).take 3 = w := by
        rw [← hl, List.drop_left, List.take_of_length_le (by omega)]
      refine ⟨ka, ?_, ?_, ?_, ?_⟩ <;> simp only [List.getElem_concat_length, e] <;> assumption

/-! ## `tyD` liveness (`TyDsLive`, the last conjunct of `ClsRegs` and `CtorFacts`) -/

omit [XHost] in
theorem TyDsLive.ext {st st' : Store} {yss : List (List ClassCtor)} (hx : st.Ext st') (h : TyDsLive st yss) :
    TyDsLive st' yss :=
  fun ys hys c hc => LiveE.ext hx (h ys hys c hc)

omit [XHost] in
theorem TyDsLive.nil (st : Store) : TyDsLive st [] := fun _ h => by simp at h

omit [XHost] in
/-- A class's constructors begun (`ys = []`). -/
theorem TyDsLive.cons_nil {st : Store} {yss : List (List ClassCtor)} (h : TyDsLive st yss) :
    TyDsLive st ([] :: yss) := by
  intro ys hys c hc
  rcases List.mem_cons.mp hys with rfl | hys
  · simp at hc
  · exact h ys hys c hc

omit [XHost] in
/-- Class `c` done: its constructors `ys` join the classes done. -/
theorem TyDsLive.fold {st : Store} {ys : List ClassCtor} {yss : List (List ClassCtor)}
    (h : TyDsLive st (ys :: yss)) : TyDsLive st (yss ++ [ys]) := by
  intro xs hxs c hc
  rcases List.mem_append.mp hxs with hxs | hxs
  · exact h xs (List.mem_cons_of_mem _ hxs) c hc
  · rw [List.mem_singleton] at hxs; subst hxs; exact h _ List.mem_cons_self c hc

omit [XHost] in
/-- Constructor `j` made (`x`, its `tyD` live: `ib_inst_pis_with`'s `resOH`). -/
theorem TyDsLive.snoc {st : Store} {ys : List ClassCtor} {yss : List (List ClassCtor)} {x : ClassCtor}
    (h : TyDsLive st (ys :: yss)) (hx : LiveE st x.tyD) : TyDsLive st ((ys ++ [x]) :: yss) := by
  intro xs hxs c hc
  rcases List.mem_cons.mp hxs with rfl | hxs
  · rcases List.mem_append.mp hc with hc | hc
    · exact h _ List.mem_cons_self c hc
    · rw [List.mem_singleton] at hc; subst hc; exact hx
  · exact h xs (List.mem_cons_of_mem _ hxs) c hc

end ConLecheX86.Prove.F11.G4T.ClassesCtors
