import ConLecheX86.F2.Prove.F10.BiInit.StepMk
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.BiInit
open_if_ns ConLecheX86.Prove.F10.BiInit

private theorem ll_mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ y ∈ l, (f y).isSome
  | [], _, _, y, hy => by cases hy
  | a :: l, r, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs', rfl⟩ := h
    cases hy with
    | head => rw [hb]; rfl
    | tail _ hy => exact ll_mapM_isSome hbs' y hy

private theorem ll_mapM_rd {H : Nat → Option Handle} {hs : List (BitVec 32)}
    (hh : ∀ i h, H i = some h → (hs.getD i 0).toNat = h) (a : Nat) :
    ∀ (l : List Nat) (r : List Handle), l.mapM (fun j => rdS H (a + j)) = some r →
      r = l.map (fun j => (hs.getD (a + j) 0).toNat)
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | j :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, r', hr', rfl⟩ := h
    have e : (hs.getD (a + j) 0).toNat = v := by
      unfold rdS at hv
      split at hv
      · exact hh _ _ hv
      · cases hv
    rw [List.map_cons, e, ← ll_mapM_rd hh a l r' hr']

private theorem ll_range_getD (hs : List (BitVec 32)) (a b : Nat) (h : a + b ≤ hs.length) :
    (List.range b).map (fun j => hs.getD (a + j) 0) = (hs.drop a).take b := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]; lia
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem?_getD]
    have hi : a + i < hs.length := by
      simp only [List.length_map, List.length_range] at h1; lia
    rw [List.getElem?_eq_getElem hi, Option.getD_some]

/-- The u32 cells `vs` at `A` as the first `off` cells, the window of `n` cells at `A + 4 off` and the rest. -/
private theorem ll_window0 (A : BitVec 64) (vs : List (BitVec 32)) (off n : Nat) (h : off + n ≤ vs.length) :
    ConLecheX86.Prove.Store.pointsToWords32 A vs =
      ConLecheX86.Prove.Store.pointsToWords32 (A + BitVec.ofNat 64 (4 * off)) ((vs.drop off).take n) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 A (vs.take off) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (A + BitVec.ofNat 64 (4 * off) + BitVec.ofNat 64 (4 * n))
            (vs.drop (off + n))) := by
  have e1 : vs = vs.take off ++ ((vs.drop off).take n ++ vs.drop (off + n)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [e1]
  rw [ConLecheX86.Prove.Store.pointsToWords32_append, ConLecheX86.Prove.Store.pointsToWords32_append]
  have l1 : (vs.take off).length = off := by rw [List.length_take]; lia
  have l2 : ((vs.drop off).take n).length = n := by rw [List.length_take, List.length_drop]; lia
  rw [l1, l2, sepConj_left_comm]

/-- The same, the window at any `X = A + 4 off`, as the equation the call's split and join use. -/
private theorem ll_window (A X : BitVec 64) (vs : List (BitVec 32)) (off n : Nat) (h : off + n ≤ vs.length)
    (hX : X = A + BitVec.ofNat 64 (4 * off)) :
    (ConLecheX86.Prove.Store.pointsToWords32 X ((vs.drop off).take n) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 A (vs.take off) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (X + BitVec.ofNat 64 (4 * n)) (vs.drop (off + n)))) =
      ConLecheX86.Prove.Store.pointsToWords32 A vs := by
  subst hX; exact (ll_window0 A vs off n h).symm

/-- The call's memory split: the window `Xm` goes to the maker, the two other pieces `HJ` lead the frame. -/
private theorem ll_hmem {P M1 M2 SC VC Xm HJ H G : SepProp} (he : (Xm ∗ HJ) = H)
    (h : P ⊢ M1 ∗ M2 ∗ ((SC ∗ VC ∗ H) ∗ G)) : P ⊢ M1 ∗ M2 ∗ ((SC ∗ VC ∗ Xm) ∗ HJ ∗ G) := by
  subst he
  have e : (M1 ∗ M2 ∗ ((SC ∗ VC ∗ Xm) ∗ HJ ∗ G)) = (M1 ∗ M2 ∗ ((SC ∗ VC ∗ Xm ∗ HJ) ∗ G)) := by
    simp only [sepConj_assoc]
  rw [e]; exact h

/-- After the call: the window and the two other pieces joined again. -/
private theorem ll_hret [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M1 M2 SC VC Xm HJ H G : SepProp} (he : (Xm ∗ HJ) = H)
    (h : wpS p Q E s (Satisfies (M1 ∗ M2 ∗ ((SC ∗ VC ∗ H) ∗ G)))) :
    wpS p Q E s (Satisfies (M1 ∗ M2 ∗ ((SC ∗ VC ∗ Xm) ∗ HJ ∗ G))) := by
  subst he
  have e : (M1 ∗ M2 ∗ ((SC ∗ VC ∗ Xm) ∗ HJ ∗ G)) = (M1 ∗ M2 ∗ ((SC ∗ VC ∗ Xm ∗ HJ) ∗ G)) := by
    simp only [sepConj_assoc]
  rw [e]; exact h

variable {T : BiTabs}

/-- **LLIST's model step** (op 8), from the ghost's: the slots `a .. a + b` are inside H and each holds a level;
after `internLsC2` of their handles the step writes its handle to `dst`. -/
theorem llist_model {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) (hkN : k < x.ws.length)
    (hop : (decStep (x.mws.getD k 0)).op = 8) :
    (decStep (x.mws.getD k 0)).a + (decStep (x.mws.getD k 0)).b ≤ cBIH ∧
      (∀ u ∈ (c.hs.drop (decStep (x.mws.getD k 0)).a).take (decStep (x.mws.getD k 0)).b,
        (c.r.st.decodeL u.toNat).isSome) ∧
      ∀ h st', c.r.st.internLsC2
          (((c.hs.drop (decStep (x.mws.getD k 0)).a).take (decStep (x.mws.getD k 0)).b).map (·.toNat)) =
          some (h, st') →
        stepHMkF2 x.bs c.r (decStep (x.mws.getD k 0)) =
          some { c.r with st := st', H := upd c.r.H (decStep (x.mws.getD k 0)).dst h } := by
  obtain ⟨g', hg, -⟩ := ghost_step hinv hkN
  generalize decStep (x.mws.getD k 0) = s at hg hop ⊢
  obtain ⟨op, dst, a, b⟩ := s
  simp only at hop
  subst hop
  unfold stepG at hg
  by_cases hd : cBIH ≤ dst
  · simp only [hd, ↓reduceIte] at hg; cases hg
  by_cases hab : a + b ≤ cBIH
  case neg =>
    simp only [hd, hab, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    simp at hg
  simp only [hd, hab, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
  obtain ⟨us, hus, -⟩ := hg
  obtain ⟨hl, hhl, hdl⟩ := rdList_relL hinv.rel hus
  have hlen : a + b ≤ c.hs.length := by rw [hinv.hrel.1]; exact hab
  have heq : hl = ((c.hs.drop a).take b).map (·.toNat) := by
    rw [ll_mapM_rd hinv.hrel.2 a _ hl hhl, ← ll_range_getD c.hs a b hlen, List.map_map]
    rfl
  subst heq
  refine ⟨hab, ?_, fun h st' hmk => ?_⟩
  · intro u hu
    exact ll_mapM_isSome hdl _ (List.mem_map_of_mem hu)
  · unfold stepHMkF2
    simp only [hd, hab, ↓reduceIte, hhl, hmk, Option.bind_eq_bind, Option.bind_some, Option.map_some]

variable [XHost]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem r_llist {k0 : Nat} (hk : XInfixAt code k0) {T : BiTabs} (hmk : BiMakers T) (x : Args T) (R : SepProp)
    (ra : Int64) (t : MachineData) (k : Nat) (c : LoopG T) :
    (cuts x R ra t).Region (Post x R ra t) (.arm .llist k c) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hdf, hkept, h14, h15, hbx, h13, h12⟩, hkN, hop, hdst, hbp, hdi, hsi⟩, hinv, hacc, hal⟩ := hpre
  have hacc0 := hacc
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hstk⟩ := hacc
  simp only [LoopMem, StackCells, BiCells, HCells, RoCells, stepsA, nstepsA, strlenA, strsA] at hmem ⊢
  rw [← h14, ← h15] at hA1; rw [← h14] at hA2 hA3
  have hhl : c.hs.length = 4096 := hinv.hrel.1
  have hbpl : s.regs.rbp.toBitVec.toNat < c.hs.length := by
    rw [hhl]; simp only [rg] at hbp; rw [hbp]; exact hdst
  simp only [rg] at hbp hdi hsi
  xrunH hk
  · obtain ⟨hab, hdl0, hmod⟩ := llist_model hinv hkN hop
    have ha20 : (decStep (x.mws.getD k 0)).a < 2 ^ 20 := by simp only [decStep]; lia
    have hb20 : (decStep (x.mws.getD k 0)).b < 2 ^ 20 := by simp only [decStep]; lia
    have hbl : (decStep (x.mws.getD k 0)).a + (decStep (x.mws.getD k 0)).b ≤ c.hs.length := by
      rw [hhl]; exact hab
    have hX : s.regs.r14.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8192#64 =
        s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * (decStep (x.mws.getD k 0)).a) := by
      rw [h32_ix_addr, hdi]
    have he := ll_window _ _ c.hs _ _ hbl hX
    clear hX
    xcallHe (hmk.llist ((c.hs.drop (decStep (x.mws.getD k 0)).a).take (decStep (x.mws.getD k 0)).b))
      with (⟨c.r.st, c.img, c.vi⟩ : MkArgs2 T.V) (frame := F)
    case' F =>
      refine ((ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64)
          (c.hs.take (decStep (x.mws.getD k 0)).a)) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8192#64 +
          BitVec.ofNat 64 (4 * (decStep (x.mws.getD k 0)).b))
          (c.hs.drop ((decStep (x.mws.getD k 0)).a + (decStep (x.mws.getD k 0)).b)))) ∗ ?G
    case hd => lia
    case hmem =>
      simp only [mkVC2]
      refine ll_hmem he ?_
      simp only [callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero, SepProp.emp_sepConj]
      have e1 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
      rw [e1]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨hinv.img, hinv.vok, hdl0, ?_⟩
      show s.regs.rsi.toBitVec.toNat = _
      rw [hsi, List.length_take, List.length_drop]
      lia
    case hacc =>
      refine ⟨hA1, hA2, ?_⟩
      show RdOK (s.regs.r14.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8192#64) _
      rw [h32_ix_addr]
      refine RdOK.within_wr hA3 ?_
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, hdi, List.length_take, List.length_drop]
      lia
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      have hs := hstk
      unfold StackOK StackAt at hs
      refine ⟨hs.1.within ?_, hs.2.within ?_⟩ <;> (rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, -, h14', h15', hdf', hkp⟩ := hends
      subst ha
      exact Runs.done (Or.inl (bi_exh (h14'.trans h14) (h15'.trans h15) hdf'
        ⟨hkp.1.trans hkept.1, hkp.2.1.trans hkept.2.1, hkp.2.2.1.trans hkept.2.2.1, hkp.2.2.2.trans hkept.2.2.2⟩
        (any_absorb (any_absorb hm'))))
    case hret =>
      intro s' _
      simp only [mkVC2]
      refine wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk', hok', hvok', hvacc', hgr, hfw, hpz⟩ := hφ
      have hmk2 : c.r.st.internLsC2 (((c.hs.drop (decStep (x.mws.getD k 0)).a).take
          (decStep (x.mws.getD k 0)).b).map (·.toNat)) = some (s'.regs.rax.toBitVec.toNat, st') := hmk'
      refine ll_hret he ?_
      xrunH hk
      have hstep := hmod _ _ hmk2
      have h32 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := intern_lt32C2 hmk2 hok'.wf
      have hdl : (decStep (x.mws.getD k 0)).dst < c.hs.length := by rw [hhl]; exact hdst
      have hv32 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
      obtain ⟨g', hinv'⟩ := inv_succ hinv hkN hstep (img' := img') (vi' := vi')
        (hs' := c.hs.set (decStep (x.mws.getD k 0)).dst (BitVec.setWidth 32 s'.regs.rax.toBitVec))
        hok' hvok' (Geom.of_grow hgr) (hrel_upd hinv.hrel hdl hv32)
        (w2_internC2 hmk2 hinv.img hgr (fun ⟨_, h⟩ => nomatch h) hinv.w2 (frel_names hinv.frel))
        (e2_internC2 hmk2 hinv.img hgr (fun h _ => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h) hinv.e2)
        (c3_internC2 hmk2 hinv.img hgr (fun ⟨_, _, h⟩ => nomatch h) hinv.c3) hinv.fl
        (hpz hinv.pads)
      xcut (.loop (k + 1) ⟨img', vi', c.hs.set (decStep (x.mws.getD k 0)).dst (BitVec.setWidth 32 s'.regs.rax.toBitVec),
        { c.r with st := st', H := upd c.r.H (decStep (x.mws.getD k 0)).dst s'.regs.rax.toBitVec.toNat }, g'⟩)
      · refine ⟨⟨hsp, rfl, hkept, h14, h15, hbx, h13, ?_⟩, hinv', ?_, hal⟩
        · show s.regs.r12.toBitVec + 1#64 = _
          rw [h12, ofNat_succ64]
        · obtain ⟨hB1, -, hB3, hB4, hB5, hB6, hB7, hB8⟩ := hacc0
          refine ⟨StoreAcc2.of_grow hB1 hgr, ?_, hB3, hB4, hB5, hB6, hB7, hB8⟩
          rw [← h14]; exact hvacc'
      · have hb20 : s.regs.rbp.toBitVec.toNat < 2 ^ 62 := by lia
        rw [idx4_eq _ _ hb20, hbp] at hm
        simp only [LoopMem, StackCells, BiCells, HCells, RoCells, stepsA, nstepsA, strlenA, strsA]
        xsep hm
      · lia
  all_goals (xend; exact bi_exh h14 h15 hdf hkept hm)

end ConLecheX86.F2.Prove.F10.BiInit
