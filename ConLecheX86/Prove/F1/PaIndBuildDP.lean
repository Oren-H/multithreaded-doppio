import ConLecheX86.Prove.F1.PaIndBuildFacts
import ConLecheX86.Prove.F1.PaIndBuildFactsL
import ConLecheX86.Prove.F1.GivenStep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (Bnd Look lpCv lpTy lpCt lpRc end_mem wn Rsv namesR exprsR rawR TysAt CtsAt RcsAt TyAt CtAt RcAt ListAt CountsOK
  OptBoolAt flagsMask)

namespace ConLecheX86.Prove.F1.PaIndBuild

open ConLecheX86.Prove.F1.Apply

variable [XHost]

/-! ## The block's members: kinds, the header, the first TYPE -/

omit [XHost] in
theorem dp_ty_ok {p : PState} {w : Nat → Nat} {t : IndTypeRec} {m : CInfoH} (h : tyInfo p w t = .ok m) :
    ∃ cv, cvH p (lpCv w t.cv) = .ok cv ∧ m = CInfoH.indInfo cv { flags := t.flags } := by
  unfold tyInfo at h
  cases hc : cvH p (lpCv w t.cv) with
  | error e => rw [hc] at h; cases h
  | ok cv => rw [hc] at h; cases h; exact ⟨cv, rfl, rfl⟩

omit [XHost] in
theorem dp_ct_kind {p : PState} {w : Nat → Nat} {c : IndCtorRec × Handle} {m : CInfoH} (h : ctInfo p w c = .ok m) :
    ciKind m = 2 := by
  obtain ⟨c, T⟩ := c
  unfold ctInfo at h
  cases hc : cvH p (lpCv w c.cv) with
  | error e => simp only [hc] at h; cases h
  | ok cv => simp only [hc] at h; cases h; rfl

omit [XHost] in
theorem dp_rc_kind {p : PState} {w : Nat → Nat} {r : IndRecRec} {m : CInfoH} (h : rcInfo p w r = .ok m) : ciKind m = 3 := by
  unfold rcInfo at h
  cases hr : r.rules.mapM (ruInfo p) with
  | error e => simp only [hr] at h; cases h
  | ok rules =>
    simp only [hr] at h
    cases hc : cvH p (lpCv w r.cv) with
    | error e => simp only [hc] at h; cases h
    | ok cv => simp only [hc] at h; cases h; rfl

omit [XHost] in
theorem dp_ty_kind {p : PState} {w : Nat → Nat} {t : IndTypeRec} {m : CInfoH} (h : tyInfo p w t = .ok m) : ciKind m = 1 := by
  obtain ⟨cv, -, rfl⟩ := dp_ty_ok h; rfl

omit [XHost] in
/-- Every result of a `mapM` whose function makes members of one kind has that kind. -/
theorem dp_mapM_kind {α : Type} {f : α → Except Exit CInfoH} {K : Nat} (hf : ∀ a m, f a = .ok m → ciKind m = K)
    {l : List α} {r : List CInfoH} (h : l.mapM f = .ok r) : ∀ i (hi : i < r.length), ciKind r[i] = K := by
  obtain ⟨hlen, hget⟩ := mapM_ok_get h
  intro i hi
  exact hf _ _ (hget i (by lia) hi)

omit [XHost] in
theorem dp_mapM_length {α : Type} {f : α → Except Exit CInfoH} {l : List α} {r : List CInfoH}
    (h : l.mapM f = .ok r) : r.length = l.length := (mapM_ok_get h).1

omit [XHost] in
/-- **The block of the three member lists** at the old BLOCK top, read from the member loops' BLOCK. -/
theorem dp_blockAt {x : Args} {ws : List (BitVec 64)} {tp : Nat} {types ctors recs : List CInfoH}
    (a1 : x.tys.length < 2 ^ 16) (a2 : x.cts.length < 2 ^ 16) (a3 : x.rcs.length < 2 ^ 16)
    (hty : x.tys.mapM (tyInfo x.p x.w) = .ok types) (hct : x.ord.mapM (ctInfo x.p x.w) = .ok ctors)
    (hrc : x.rcs.mapM (rcInfo x.p x.w) = .ok recs) (hord : x.ord.length = x.cts.length)
    (hmw : membersWords (types ++ ctors ++ recs) + 1 = nW x) (hblk : Blk x ws tp (types ++ ctors ++ recs)) :
    BlockAt ws tp x.d.top (types ++ ctors ++ recs) := by
  have l1 := dp_mapM_length hty
  have l2 := dp_mapM_length hct
  have l3 := dp_mapM_length hrc
  have k1 := dp_mapM_kind (fun _ _ h => dp_ty_kind h) hty
  have k2 := dp_mapM_kind (fun _ _ h => dp_ct_kind h) hct
  have k3 := dp_mapM_kind (fun _ _ h => dp_rc_kind h) hrc
  obtain ⟨-, -, hh, hn, -, hms, -⟩ := hblk
  refine ⟨x.tys.length, x.cts.length, x.rcs.length, a1, a2, a3, by simp only [List.length_append]; lia, ?_, ?_,
    by lia, hms⟩
  · rw [hh, hdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  · intro i hi
    simp only [List.getElem_append]
    split
    · rename_i h1
      split
      · rename_i h2
        rw [if_pos (by lia)]; exact k1 i h2
      · rename_i h2
        rw [if_neg (by lia), if_pos (by simp only [List.length_append] at h1; lia)]
        exact k2 _ (by simp only [List.length_append] at h1; lia)
    · rename_i h1
      simp only [List.length_append] at h1
      rw [if_neg (by lia), if_neg (by lia)]
      exact k3 _ (by simp only [List.length_append] at hi ⊢; lia)

omit [XHost] in
/-- No TYPE first: no first type. -/
theorem dp_firstType_none {b : List CInfoH} (h : ∀ i (hi : i < b.length), ciKind b[i] ≠ 1) : firstType b = none := by
  cases b with
  | nil => rfl
  | cons m ms =>
    have := h 0 (by simp)
    cases m <;> first | rfl | exact absurd rfl this

omit [XHost] in
/-- The model's block, from the three `mapM`s. -/
theorem dp_indBlock {x : Args} {types ctors recs : List CInfoH}
    (hty : x.tys.mapM (tyInfo x.p x.w) = .ok types) (hct : x.ord.mapM (ctInfo x.p x.w) = .ok ctors)
    (hrc : x.rcs.mapM (rcInfo x.p x.w) = .ok recs) :
    indBlockH x.p (x.tys.map (lpTy x.w)) (x.ord.map fun q => (lpCt x.w q.1, q.2)) (x.rcs.map (lpRc x.w)) (nPdOf x.tys) = .ok (.indDecl (types ++ ctors ++ recs) (nPdOf x.tys)) := by
  rw [indBlockH_eq, hty, hct, hrc]; rfl

omit [XHost] in
theorem dp_firstType_some {b : List CInfoH} {cv : CValH} {caps : IndCapsH} (h : 0 < b.length)
    (hb : b[0] = CInfoH.indInfo cv caps) : firstType b = some cv := by
  cases b with
  | nil => simp at h
  | cons m ms => simp only [List.getElem_cons_zero] at hb; subst hb; rfl

omit [XHost] in
/-- **The IND record decodes to the block**: `w0` = 6 | nP << 32, `w2` = 0, `w3` = the block's
offset, `w1` as `firstType` asks. -/
theorem dp_declAt {ws : List (BitVec 64)} {tp top nP : Nat} {block : List CInfoH} {w1 : BitVec 64}
    (htop : top < 2 ^ 64) (hnP : nP < 2 ^ 32) (hb : BlockAt ws tp top block)
    (h1 : match firstType block with
      | some cv => w1.toNat % 2 ^ 32 = cv.name ∧ LpsAt ws tp (w1.toNat / 2 ^ 32) cv.lps
      | none => LpsAt ws tp (w1.toNat / 2 ^ 32) []) :
    DeclAt ws tp (BitVec.ofNat 64 (6 + 2 ^ 32 * nP)) w1 0#64 (BitVec.ofNat 64 top) (.indDecl block nP) := by
  refine ⟨?_, rfl, ?_, h1⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop]; exact hb

omit [XHost] in
theorem dp_first_member {ws : List (BitVec 64)} {tp p : Nat} {b : List CInfoH} (h : MembersAt ws tp p b)
    (hb : 0 < b.length) : MemberAt ws tp p b[0] := by
  cases b with
  | nil => simp at hb
  | cons m ms => exact h.1

omit [XHost] in
theorem dp_nPd {tys : List IndTypeRec} (h : 0 < tys.length) : nPdOf tys = tys[0].numParams := by
  cases tys with
  | nil => simp at h
  | cons t ts => rfl

omit [XHost] in
/-- No TYPE: the block starts with a CTOR or a REC, or is empty, so it has no first type. -/
theorem dp_noType {x : Args} {types ctors recs : List CInfoH} (hT : x.tys.length = 0)
    (hty : x.tys.mapM (tyInfo x.p x.w) = .ok types) (hct : x.ord.mapM (ctInfo x.p x.w) = .ok ctors)
    (hrc : x.rcs.mapM (rcInfo x.p x.w) = .ok recs) : firstType (types ++ ctors ++ recs) = none := by
  have h0 : types = [] := List.eq_nil_of_length_eq_zero (by rw [dp_mapM_length hty]; exact hT)
  subst h0
  have k2 := dp_mapM_kind (fun _ _ h => dp_ct_kind h) hct
  have k3 := dp_mapM_kind (fun _ _ h => dp_rc_kind h) hrc
  apply dp_firstType_none
  intro i hi
  simp only [List.nil_append, List.getElem_append]
  split
  · rename_i h; rw [k2 i h]; decide
  · rename_i h; simp only [List.nil_append, List.length_append] at hi; rw [k3 _ (by lia)]; decide

omit [XHost] in
theorem dp_nPd0 {tys : List IndTypeRec} (h : tys.length = 0) : nPdOf tys = 0 := by
  cases tys with
  | nil => rfl
  | cons t ts => simp at h

set_option maxHeartbeats 8000000 in
theorem r_decl {k : Nat} (hk : XInfixAt code k) (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (ws : List (BitVec 64)) (tp : Nat) :
    (cuts x R ra t).Region (buildC.Outcome 48 x R ra t) (.decl ws tp) := by
  xenter hk
  obtain ⟨hc, hrl, types, ctors, recs, hty, hct, hrc, hmw, hblk⟩ := hpre
  have hc0 := hc
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc, a1, a2, a3⟩ := hc
  have hacc0 := hacc
  obtain ⟨hDA, hNM, hLR, hOW, hIW, hLW, hUW, hNA⟩ := hacc
  have hSW : WrOK (t.regs.rsp.toBitVec - 48#64) 56 := hstk.2
  have hSW' : WrOK s.regs.rsp.toBitVec 8 := hSW.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hlrl := hin.lrl
  have hLR' : RdOK s.regs.r13.toBitVec (8 * x.LR.length) := by rw [h13]; exact hLR
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hDA.1
  have hBA := dp_blockAt a1 a2 a3 hty hct hrc hin.ord.len hmw hblk
  have hIB := dp_indBlock hty hct hrc
  simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
  rw [← h14, ← h13, ← hsp]
  have hbl := hblk.1
  have hnW := hblk.2.2.2.1
  have htpc := hblk.2.2.2.2.1
  have hb32 := hin.decls.bcap32
  have hbb := hin.bb64
  have hnWe : nW x = 1 + 4 * (x.tys.length + x.cts.length + x.rcs.length) + 2 * rulesBefore x x.rcs.length := rfl
  have htop32 : x.d.top < 2 ^ 32 := by lia
  xnorm
  refine Given.wpS_frame (A := s.regs.r13.toBitVec ↦₆₄* x.LR) (by xent) (fun F0 hF0 => ?_)
  xstep 4
  focus xrun hk
  rotate_left 1
  all_goals subst hF0
  ·
    rename_i hb
    have hT : 0 < x.tys.length := by
      rcases Nat.eq_zero_or_pos x.tys.length with h | h
      · rw [hin.w3, h] at hb; simp at hb
      · exact h
    have hty0 := hin.tys.2 0 hT
    have htyl := hin.tys.1
    have hib := hin.ib64
    have hraxn : (x.LR.getD 2 0#64).toNat = x.ib.toNat + 8 * x.o := by
      rw [hin.w2, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have htn : (BitVec.ofNat 64 x.d.top).toNat = x.d.top := by rw [BitVec.toNat_ofNat]; lia
    have hts : x.d.top + 2 < ws.length := by lia
    have hBR : RdOK x.d.bb (8 * ws.length) := by
      rw [hbl, ← hin.decls.blen]; exact RdOK.of_wr hDA.2.2
    xnorm
    refine Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄ _) ∗ ((s.regs.r14.toBitVec + 1112#64) ↦₆₄ x.d.bb) ∗ (x.ib ↦₆₄* x.IW) ∗ (x.d.bb ↦₆₄* ws)) (by xent) (fun F0 hF0 => ?_)
    xrun hk
    subst hF0
    have hi2 : (BitVec.ofNat 64 x.d.top * 8#64 + 16#64).toNat / 8 = x.d.top + 2 := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    have hi13 : (x.LR.getD 2 0#64 + 104#64 - x.ib).toNat / 8 = x.o + 13 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    rw [hi2, hi13]
    have hnP := dp_nPd hT
    have hnp32 : nPdOf x.tys < 2 ^ 32 := by
      rw [hnP]; exact (hin.counts.1 x.tys[0] (List.getElem_mem _)).1
    obtain ⟨hl1, hget1⟩ := mapM_ok_get hty
    have h0t : 0 < types.length := by lia
    obtain ⟨cv, hcv, hm0⟩ := dp_ty_ok (hget1 0 hT h0t)
    have hb0 : (types ++ ctors ++ recs)[0]'(by simp only [List.length_append]; lia) =
        CInfoH.indInfo cv { flags := x.tys[0].flags } := by
      rw [List.getElem_append_left (by simp only [List.length_append]; lia), List.getElem_append_left h0t]
      exact hm0
    have hft := dp_firstType_some (by simp only [List.length_append]; lia) hb0
    have hmem0 := dp_first_member hblk.2.2.2.2.2.1 (by simp only [List.length_append]; lia)
    rw [hb0] at hmem0
    obtain ⟨-, -, hCV, -⟩ := hmem0
    xcut (.push ws tp)
    · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, rfl, ?_, hnp32, hbl,
        hblk.2.1, by lia, htpc, _, hIB, dp_declAt (by lia) hnp32 hBA ?_⟩
      · show (x.IW.getD (x.o + 13) 0#64).toNat = nPdOf x.tys
        rw [hnP]; have := hty0.numParams; simp only [wn, Nat.mul_zero, Nat.add_zero] at this; exact this
      · rw [hft]
        exact ⟨hCV.1, hCV.2.1⟩
    · simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
      rw [← h14, ← h13, ← hsp]
      xsep hm
  ·
    rename_i hb _
    have hT : x.tys.length = 0 := by
      have h3 := hin.w3
      rw [hb] at h3
      have := congrArg BitVec.toNat h3
      simp only [BitVec.toNat_ofNat] at this
      have := hin.tys.1; have := hin.ib64
      lia
    have hSR' : RdOK s.regs.rsp.toBitVec 8 := (RdOK.of_wr hSW).within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xcallHe hlps with (⟨x.m, dImg x ws tp, [], x.p.names⟩ : PaLps.Args) (frame := F)
    case hd => lia
    case hmem =>
      simp only [PaLps.lpsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, IdCells, DeclCells, dImg,
        pointsToWords64_nil]
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨?_, hin.names.len, hbl, htpc, hb32, hin.cap32, hin.tab⟩
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rfl
    case hacc =>
      refine ⟨⟨hS, hDA.2.1, ?_⟩, hNM, RdOK.zero _, by rw [← h14] at hNA; exact hNA⟩
      show WrOK x.d.bb (8 * ws.length); rw [hbl, ← hin.decls.blen]; exact hDA.2.2
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact ib_stk48 hstk
    case hend =>
      intro ra' a' s' hends hm'
      simp only [← SepProp.sepConj_assoc] at hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
        ib_kept_trans hkept hends.2.2.2.2⟩, give_mem hm'⟩))
    case hret =>
      intro s' _
      simp only [PaLps.lpsC]
      refine ib_wpS_lps (fun own hφ => ?_)
      obtain ⟨-, hrax, hk32, hroom, -⟩ := hφ
      simp only [afterCall, dImg] at hrax hroom
      have hcap0 : 0 < x.m.nm.cells.length := by
        have := hin.names.len; have := hin.cap0; lia
      have hNM4 : RdOK x.m.nm.base (4 * x.m.cap) := hNM
      have hcapA := hin.cap0
      simp only [IdCells]
      xrun hk
      have hwN1 : PaLps.wN ⟨x.m, dImg x ws tp, [], x.p.names⟩ = 1 := by simp [PaLps.wN, lpsWords]
      simp only [PaLps.wN, lpsWords, List.length_nil] at hroom
      have hroom' : (dImg x ws tp).top + PaLps.wN ⟨x.m, dImg x ws tp, [], x.p.names⟩ ≤ (dImg x ws tp).bw.length := by
        show tp + _ ≤ ws.length; rw [hwN1]; lia
      have hkp := PaLps.lpsOut_keep ⟨x.m, dImg x ws tp, [], x.p.names⟩ hroom'
      have hat := PaLps.lpsOut_at ⟨x.m, dImg x ws tp, [], x.p.names⟩ hroom' hk32
      have htp32 : tp < 2 ^ 32 := by lia
      have hc32 : (BitVec.setWidth 64 (x.m.nm.cells.getD 0 0#32)).toNat < 2 ^ 32 := by
        rw [BitVec.toNat_setWidth]; have := (x.m.nm.cells.getD 0 0#32).isLt; lia
      have hw1 := w1_toNat hrax htp32 hc32
      have hnp0 := dp_nPd0 hT
      xcut (.push (PaLps.lpsOut ⟨x.m, dImg x ws tp, [], x.p.names⟩)
        (tp + PaLps.wN ⟨x.m, dImg x ws tp, [], x.p.names⟩))
      · refine ⟨⟨hsp, h13, h14, h15, (by first | rfl | exact hdf), hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, rfl,
          ?_, by lia, by rw [hkp.1]; exact hbl, hblk.2.1.trans hkp (show x.d.top ≤ tp by lia), by lia, by lia, _, hIB,
          dp_declAt (by lia) (by lia) (hBA.keep hkp (by lia)) ?_⟩
        · show (0#64 : BitVec 64).toNat = nPdOf x.tys
          rw [hnp0]; rfl
        · rw [dp_noType hT hty hct hrc]
          show LpsAt _ _ ((s'.regs.rax.toBitVec <<< 32 ||| BitVec.setWidth 64 (x.m.nm.cells.getD 0 0#32)).toNat / 2 ^ 32) []
          rw [hw1, show ((BitVec.setWidth 64 (x.m.nm.cells.getD 0 0#32)).toNat + 2 ^ 32 * tp) / 2 ^ 32 = tp by lia]
          exact hat
      · rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
        simp only [pointsToWords64_nil, SepProp.sepConj_emp] at hm
        simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg, PaLps.lpsD] at hm ⊢
        rw [← h14, ← h13, ← hsp]
        xsep hm

omit [XHost] in
/-- The five pieces below the return cell at the return (the callee's return cell, the slot, the four saved
words) are the reservation of 48 bytes. -/
theorem dp_frame48 (r a b c d e : BitVec 64) :
    (memRegion (r - 48#64) 8 ∗ ((r - 40#64) ↦₆₄ e) ∗ ((r - 32#64) ↦₆₄ a) ∗ ((r - 24#64) ↦₆₄ b) ∗
      ((r - 16#64) ↦₆₄ c) ∗ ((r - 8#64) ↦₆₄ d)) ⊢ memRegion (r - 48#64) 48 := by
  have e0 := memRegion_split (r - 48#64) 8 40 (by decide)
  have e1 := memRegion_split (r - 40#64) 8 32 (by decide)
  have e2 := memRegion_split (r - 32#64) 8 24 (by decide)
  have e3 := memRegion_split (r - 24#64) 8 16 (by decide)
  have e4 := memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e0
  rw [show r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e1
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e2
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e3
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e4
  rw [show (48 : Nat) = 8 + 40 from rfl, e0, show (40 : Nat) = 8 + 32 from rfl, e1, show (32 : Nat) = 8 + 24 from rfl,
    e2, show (24 : Nat) = 8 + 16 from rfl, e3, show (16 : Nat) = 8 + 8 from rfl, e4]
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))))

omit [XHost] in
theorem dp_w0 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) :
    (r <<< 32 ||| 6#64) = BitVec.ofNat 64 (6 + 2 ^ 32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [w1_toNat hr hn (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by lia)).symm

/-- A return of `pa_ind_build`: what the contract's outcome asks, from the step and the memory. -/
theorem dp_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {d' : DeclImg}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : BuildOK x d')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗
      ((IdCells t.regs.r14.toBitVec x.m ∗ DeclCells t.regs.r14.toBitVec d' ∗
        Bufs x t.regs.r14.toBitVec t.regs.rdi.toBitVec) ∗ R)) :
    buildC.Outcome 48 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  simp only [buildC, MachineData.noMem]
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro d')
  exact SepProp.pure_intro hok

set_option maxHeartbeats 8000000 in
theorem r_push {k : Nat} (hk : XInfixAt code k) (hpush : PaPush.pushC.Meets 0 (Kraken.Labels.label! "pa_push"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (ws : List (BitVec 64)) (tp : Nat) :
    (cuts x R ra t).Region (buildC.Outcome 48 x R ra t) (.push ws tp) := by
  xenter hk
  obtain ⟨hc, hcx, hdi, hnp, hwl, hkeep, htp1, htp2, dh, hdh, hdat⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc, a1, a2, a3⟩ := hc
  obtain ⟨hDA, hNM, hLR, hOW, hIW, hLW, hUW, -⟩ := hacc
  have hDS := hin.decls
  have hstk' := hstk
  obtain ⟨hsr, hsw⟩ := hstk'
  simp only [LMem, Fr, Slot]
  xrun hk
  xcallHe hpush with (⟨dImg x ws tp⟩ : PaPush.Args) (frame := F)
  case hd => lia
  case hmem =>
    simp only [PaPush.pushC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14]
    simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨hDS.dlen, hDS.nle, hDS.cap58⟩
  case hacc =>
    show DeclAcc s.regs.r14.toBitVec (dImg x ws tp)
    rw [h14]
    refine ⟨hDA.1, hDA.2.1, ?_⟩
    show WrOK x.d.bb (8 * ws.length)
    rw [hwl, ← hDS.blen]; exact hDA.2.2
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ib_stk48 hstk
  case hend =>
    intro ra' a' s' hends hm'
    simp only [← SepProp.sepConj_assoc] at hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
      ib_kept_trans hkept hends.2.2.2.2⟩, give_mem hm'⟩))
  case hret =>
    intro s' _
    simp only [PaPush.pushC]
    refine ib_wpS_pure (fun hφ => ?_)
    obtain ⟨hrax, hn⟩ := hφ
    xrun hk
    rw [hsp]
    xrun hk
    xend
    have hw0 := dp_w0 hdi hnp
    rw [← hw0, ← hcx] at hdat
    refine dp_ret (d' := PaPush.pushed (dImg x ws tp) (s.regs.rdi.toBitVec <<< 32 ||| 6#64) s.regs.rsi.toBitVec
      (0#64) s.regs.rcx.toBitVec) rfl (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨dh, hdh, DeclsOK.push hDS hn hkeep htp1 htp2 hdat, rfl, rfl, rfl, rfl,
        fun st h => ConLecheX86.F2.Prove.F1.Masks.OwnW.push h (by have h1 : x.d.dw.length = 4 * x.d.cap := hDS.dlen; have h2 : x.d.n < x.d.cap := hn; lia) hkeep htp1
          (.ind (by rw [hw0, BitVec.toNat_ofNat]; lia))⟩ ?_
    rw [h14] at hm
    refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
      (dp_frame48 t.regs.rsp.toBitVec t.regs.r13.toBitVec t.regs.r12.toBitVec t.regs.rbp.toBitVec
        t.regs.rbx.toBitVec (BitVec.ofNat 64 x.d.top))))) hm
    xent

end ConLecheX86.Prove.F1.PaIndBuild
