import ConLecheX86.F2.Prove.F10.BiInit.StepMk
import X86WP.Heap.Window

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.BiInit
open_if_ns ConLecheX86.Prove.F10.BiInit

private theorem fromUTF8_bytes {l : List UInt8} {s : String} (h : String.fromUTF8? ⟨l.toArray⟩ = some s) :
    utf8Bytes s = l := by
  unfold String.fromUTF8? at h
  split at h
  · cases h; rfl
  · cases h

/-- The read-only bytes `bs` at `A` as the window of `n` bytes at `X = A + off`, the first `off` bytes and the
rest. -/
private theorem str_window (A X : BitVec 64) (bs : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length)
    (hX : X = A + BitVec.ofNat 64 off) :
    ((X ↦ᵣ (bs.drop off).take n) ∗ ((A ↦ᵣ bs.take off) ∗ ((X + BitVec.ofNat 64 n) ↦ᵣ bs.drop (off + n)))) =
      (A ↦ᵣ bs) := by
  subst hX; exact (pointsToBytesRO_window A bs off n h).symm

/-- The call's memory split: the window `Xm` goes to the maker, the two other pieces `HJ` lead the frame. -/
private theorem str_hmem {P M1 M2 SC VC Xm HJ H G : SepProp} (he : (Xm ∗ HJ) = H)
    (h : P ⊢ M1 ∗ M2 ∗ ((SC ∗ VC ∗ H) ∗ G)) : P ⊢ M1 ∗ M2 ∗ ((SC ∗ VC ∗ Xm) ∗ HJ ∗ G) := by
  subst he
  have e : (M1 ∗ M2 ∗ ((SC ∗ VC ∗ Xm) ∗ HJ ∗ G)) = (M1 ∗ M2 ∗ ((SC ∗ VC ∗ Xm ∗ HJ) ∗ G)) := by
    simp only [sepConj_assoc]
  rw [e]; exact h

/-- After the call: the window and the two other pieces joined again. -/
private theorem str_hret [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M1 M2 SC VC Xm HJ H G : SepProp} (he : (Xm ∗ HJ) = H)
    (h : wpS p Q E s (Satisfies (M1 ∗ M2 ∗ ((SC ∗ VC ∗ H) ∗ G)))) :
    wpS p Q E s (Satisfies (M1 ∗ M2 ∗ ((SC ∗ VC ∗ Xm) ∗ HJ ∗ G))) := by
  subst he
  have e : (M1 ∗ M2 ∗ ((SC ∗ VC ∗ Xm) ∗ HJ ∗ G)) = (M1 ∗ M2 ∗ ((SC ∗ VC ∗ Xm ∗ HJ) ∗ G)) := by
    simp only [sepConj_assoc]
  rw [e]; exact h

variable {T : BiTabs}

/-- **STR's model step** (op 1), from the ghost's: the slice `a .. a + b` is inside the string table, its bytes
are the UTF-8 bytes of a string `xs`; after `internSC2 xs` (pad-first: a chunk maker) the step writes its handle to `dst`. -/
theorem str_model {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) (hkN : k < x.ws.length)
    (hop : (decStep (x.mws.getD k 0)).op = 1) :
    ∃ xs : String, (decStep (x.mws.getD k 0)).a + (decStep (x.mws.getD k 0)).b ≤ x.bs.length ∧
      utf8Bytes xs = (x.bs.drop (decStep (x.mws.getD k 0)).a).take (decStep (x.mws.getD k 0)).b ∧
      ∀ h st', c.r.st.internSC2 xs = some (h, st') →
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
  simp only [hd, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
  obtain ⟨xs, hxs, -⟩ := hg
  have hab : a + b ≤ x.bs.length := by
    unfold strOf at hxs
    split at hxs
    · assumption
    · cases hxs
  have hu : utf8Bytes xs = (x.bs.drop a).take b := by
    unfold strOf at hxs
    simp only [hab, ↓reduceIte] at hxs
    exact fromUTF8_bytes hxs
  refine ⟨xs, hab, hu, fun h st' hmk => ?_⟩
  unfold stepHMkF2
  simp only [hd, ↓reduceIte, hxs, hmk, Option.bind_eq_bind, Option.bind_some, Option.map_some]

variable [XHost]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem r_str {k0 : Nat} (hk : XInfixAt code k0) {T : BiTabs} (hmk : BiMakers T) (x : Args T) (R : SepProp)
    (ra : Int64) (t : MachineData) (k : Nat) (c : LoopG T) :
    (cuts x R ra t).Region (Post x R ra t) (.arm .str k c) := by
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
  xrun hk
  · obtain ⟨xs, hab, hu, hmod⟩ := ConLecheX86.F2.Prove.F10.BiInit.str_model hinv hkN hop
    have ha20 : (decStep (x.mws.getD k 0)).a < 2 ^ 20 := by simp only [decStep]; lia
    have hb20 : (decStep (x.mws.getD k 0)).b < 2 ^ 20 := by simp only [decStep]; lia
    have hbl : (decStep (x.mws.getD k 0)).a + (decStep (x.mws.getD k 0)).b ≤
        (List.map UInt8.toBitVec x.bs).length := by
      rw [List.length_map]; exact hab
    have hX : (Kraken.Labels.label! "bi_init__strs").toBitVec + s.regs.rdi.toBitVec =
        (Kraken.Labels.label! "bi_init__strs").toBitVec + BitVec.ofNat 64 (decStep (x.mws.getD k 0)).a := by
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have he := str_window _ _ (List.map UInt8.toBitVec x.bs) _ _ hbl hX
    clear hX
    xcallHe (hmk.str xs (((List.map UInt8.toBitVec x.bs).drop (decStep (x.mws.getD k 0)).a).take
        (decStep (x.mws.getD k 0)).b)) with (⟨c.r.st, c.img, c.vi⟩ : MkArgs2 T.V) (frame := F)
    case' F =>
      refine (((Kraken.Labels.label! "bi_init__strs").toBitVec ↦ᵣ
          (List.map UInt8.toBitVec x.bs).take (decStep (x.mws.getD k 0)).a) ∗
        (((Kraken.Labels.label! "bi_init__strs").toBitVec + s.regs.rdi.toBitVec +
          BitVec.ofNat 64 (decStep (x.mws.getD k 0)).b) ↦ᵣ
          (List.map UInt8.toBitVec x.bs).drop ((decStep (x.mws.getD k 0)).a + (decStep (x.mws.getD k 0)).b))) ∗ ?G
    case hd => lia
    case hmem =>
      simp only [mkVC2]
      refine str_hmem he ?_
      simp only [callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero, SepProp.emp_sepConj]
      have e1 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
      rw [e1]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨hinv.img, hinv.vok, ?_, ?_⟩
      · rw [hu, List.map_take, List.map_drop]
      · show s.regs.rsi.toBitVec.toNat = _
        rw [hsi, List.length_take, List.length_drop, List.length_map]
        lia
    case hacc =>
      refine ⟨hA1, hA2, ?_⟩
      show RdOK ((Kraken.Labels.label! "bi_init__strs").toBitVec + s.regs.rdi.toBitVec) _
      refine RdOK.within hA7 ?_
      rw [X86WP.bv_add_sub_cancel_left, hdi, List.length_take, List.length_drop, List.length_map]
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
      have hmk2 : c.r.st.internSC2 xs = some (s'.regs.rax.toBitVec.toNat, st') := hmk'
      have hmkC : c.r.st.internC2 (.s xs) = some (s'.regs.rax.toBitVec.toNat, st') := hmk2
      refine str_hret he ?_
      xrun hk
      have hstep := hmod _ _ hmk2
      have h32 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := intern_lt32C2 hmkC hok'.wf
      have hdl : (decStep (x.mws.getD k 0)).dst < c.hs.length := by rw [hhl]; exact hdst
      have hv32 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
      obtain ⟨g', hinv'⟩ := inv_succ hinv hkN hstep (img' := img') (vi' := vi')
        (hs' := c.hs.set (decStep (x.mws.getD k 0)).dst (BitVec.setWidth 32 s'.regs.rax.toBitVec))
        hok' hvok' (Geom.of_grow hgr) (hrel_upd hinv.hrel hdl hv32)
        (w2_internC2 hmkC hinv.img hgr (fun ⟨_, h⟩ => nomatch h) hinv.w2 (frel_names hinv.frel))
        (e2_internC2 hmkC hinv.img hgr (fun h _ => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h) hinv.e2)
        (c3_internC2 hmkC hinv.img hgr (fun ⟨_, _, h⟩ => nomatch h) hinv.c3) hinv.fl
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
