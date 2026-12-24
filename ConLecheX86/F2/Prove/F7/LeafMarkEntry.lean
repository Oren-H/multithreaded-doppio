import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Prove.F7.LeafMarkProof
import ConLecheX86.F2.Prove.Walk.WkFullAsk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F11 (KWalkCells)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc IsPlace Place keyP keyP_le nKey nRes wnSlots)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Has SeenLE KeepA ParS Same Memo putK has_at memo_iff)

variable [XHost]

omit [XHost] in
/-- A unit zero-extended to 64 bits and cut back to 32 is the unit. -/
theorem sw64 (u : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 u) = u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  omega

omit [XHost] in
/-- The header unit's low 32 bits are the unit. -/
theorem sw_hdr (us : List (BitVec 32)) (h : Nat) : BitVec.setWidth 32 (hdrAt us h) = us.getD h 0#32 := by
  unfold hdrAt
  exact sw64 _

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts3 N x R ra t).Region (MarkFin N x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdit, h8t, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨hdi, heN, hpre0, hlo, hmT, hr8, hc0⟩ := id hargs
  obtain ⟨himg, hdec, hbok, hnok, hN1, hmemo, hlim⟩ := id hpre0
  obtain ⟨hB, hS, hN, hWs, hSA⟩ := id hacc
  have hr8 : s.regs.r8.toBitVec.toNat = x.b.c := hr8
  have hdi : s.regs.rdi.toBitVec.toNat = x.e := hdi
  have hRB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB
  have hS : WrOK s.regs.r14.toBitVec 4096 := hS
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨he32, hix⟩ := e_bounds himg hdec
  try simp only [Handle] at he32 hix
  have hix0 : s.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi]; omega
  have har := himg.arena
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hdec
  obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Kept.Fresh.nodes_of_viewE hv
  have hfc := fv_clear har hent
  rw [sw_hdr] at hfc
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by
    have := hSA.guard (slack := 0) (by have := hSA.1; omega)
    simpa using this.1
  have hstatic : x.st.hasFV x.e = true → Static0 N x t := fun hfvT =>
    ⟨⟨by rw [← hdit]; exact hdi, heN, hpre0, by rw [← hsp]; exact hlo, hmT, by rw [← h8t]; exact hr8, hc0⟩,
      ⟨by rw [← h15]; exact hB, by rw [← h14]; exact hS, by rw [← h14]; exact hN, by rw [← hbp]; exact hWs, by rw [← hsp]; exact hSA⟩, by rw [← hsp]; exact hal, hfvT⟩
  rw [show (leafMarkC N).pre x t.noMem = GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec x.c x.b from rfl]
  simp only [GoMem, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  xstep 4
  ·
    rename_i hz
    rw [hdi] at hz
    xrun hk
    xend
    have hnf : x.st.hasFV x.e = false := hfc.mp hz
    refine go_ret x.b x.c ?_ hdf hsaved hkept ⟨hbok, ?_, ?_, hnok, .refl _, hmemo, KeepA.refl _ _ _⟩ hr8 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · rw [Lf_nofv hnf]; exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _
    · rw [Lf_nofv hnf]; exact Done.nil _ _
    · simp only [GoMem, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  rename_i hz
  rw [hdi] at hz
  have hfvT : x.st.hasFV x.e = true := by
    have h1 := (not_congr hfc).mp (beq_eq_false_iff_ne.mp hz)
    simpa using h1
  refine ConLecheX86.F2.Prove.Walk.Wn.Key.wpS_ask0 (c := x.c) (e := x.e) (F := ?F) (S := s.regs.r14.toBitVec) rfl hnok hN1 hdi he32 (RdOK.of_wr (hS.sub 3640 4 (by decide))) hN.1 ?hP fun j hj => ?_
  case hP => xent
  xstep 1
  ·
    rename_i hkey
    xrun hk
    xend
    have hd : Done x.A x.m x.b (Lf x.st x.e) := SeenLE.hit hmemo (has_at hj hkey) he32
    refine go_ret x.b x.c ?_ hdf hsaved hkept ⟨hbok, ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, hd, hnok, .refl _, hmemo, KeepA.refl _ _ _⟩ hr8 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · simp only [GoMem, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  xstep 1
  ·
    xcut (Cut3.over j)
    · exact ⟨hsp, hsaved, hr8, hdf, hkept, hstatic hfvT, hdi, rfl, hj, rfl⟩
    · simp only [GoMem, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  ·
    xrun hk
    xcut (Cut3.enter x.c (.own j))
    · exact ⟨hsp, hsaved, hr8, hdf, hkept, hstatic hfvT, hdi, by rw [← hdi]; rfl, rfl, hj, rfl, hnok, .refl _, hmemo, KeepA.refl _ _ _⟩
    · simp only [GoMem, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm

omit [XHost] in
theorem area_over {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 32#64) 24 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat)) := by
  have h2 := memRegion_split_top (d := 32) (n := 8) (r := r) (by decide) (by decide)
  rw [memRegion_split_below (n := 32) h, show memRegion (r - BitVec.ofNat 64 32) 32 = memRegion (r - 8#64) 8 ∗ memRegion (r - 32#64) 24 from h2, sepConj_assoc,
    show (r - 32#64).toNat = r.toNat - 32 by have := r.isLt; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]

open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)

set_option maxHeartbeats 4000000 in
theorem r_over {k : Nat} (hk : XInfixAt code k) (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts3 N x R ra t).Region (MarkFin N x R ra t) (.over j) := by
  xenter hk
  obtain ⟨hsp, hsaved, hr8, hdf, hkept, hstatic, hdi, hdx, hj, hcx⟩ := hpre
  obtain ⟨hargs, hacc, hal, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, hpre0, hlo, hmT, h8t, hc0⟩ := id hargs
  obtain ⟨himg, hdec, hbok, hnok, hN1, hmemo, hlim⟩ := id hpre0
  obtain ⟨hB, hS, hN, hWs, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨he32, hix⟩ := e_bounds himg hdec
  try simp only [Handle] at he32 hix
  have hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := hlo
  have hS : WrOK t.regs.r14.toBitVec 4096 := hS
  have hN : NumAcc t.regs.r14.toBitVec := hN
  have hB : RdOK t.regs.r15.toBitVec (4 * x.img.us.length) := hB
  have hSA : StackArea x.lo t.regs.rsp.toBitVec := hSA
  have hN' : x.c.num < 2 ^ 16 := hnok.num
  obtain ⟨g32r, g32w⟩ := hSA.guard (slack := 32) (by omega)
  rw [← h14] at hS hN
  rw [← h15] at hB
  rw [← hsp] at g32r g32w hlo
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have h := g32w.sub 24 8 (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 + BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 8#64 by bv_omega] at h
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by
    have h := g32r.sub 32 8 (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 + BitVec.ofNat 64 32 = s.regs.rsp.toBitVec by bv_omega] at h
  simp only [GoMem, KWalkCells]
  rw [← h14, ← h15, ← hsp, area_over hlo]
  xstep 2
  refine ConLecheX86.F2.Prove.Walk.Wn.Key.wpS_lookK look (Q := Has x.c) (N := x.c.num) (k := keyP x.e 0 x.c.num) (c := x.c) (i := .own j) (F := ?F)
    (memo_iff.mpr ⟨hnok, rfl, hN1, fun _ _ h => h⟩) (keyP_le he32 (by decide) hN1 (Nat.le_refl _) hN') hdx hj hcx hS hN.2.2 hdf ?hs ?hP ?_
  case hs =>
    show StackAt 16 (s.regs.rsp.toBitVec - 8#64 - 8#64)
    have e : s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by bv_omega
    unfold StackAt
    rw [e]
    have h1 := g32r.sub 0 24 (by omega)
    have h2 := g32w.sub 0 24 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1 h2
    exact ⟨h1, h2⟩
  case hP =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24) 24 ∗ _
    rw [show s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
    xent
  intro j' hj' s' v hmem' hmark hsp1 hsv1 hdf1 hdi1 hdx1 hans hm1
  have hrs1 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by rw [hsp1]
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv1
  have hdi2 : s'.regs.rdi = s.regs.rdi := hdi1
  have hdx2 : s'.regs.rdx = s.regs.rdx := hdx1
  have g5' : s'.regs.r14 = s.regs.r14 := g5
  have g6' : s'.regs.r15 = s.regs.r15 := g6
  have hsaved1 : Kraken.X64.SysV.SavedRegs t s' := ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
  have hsec : ConLecheX86.F2.Prove.Walk.Wn.Key.Second (Has x.c) v := hmem'.second
  have hok1 : NumOK (setWk x.c v) := hmem'.ok
  have hseen1 := hmemo.look hsec
  have hkeep1 := KeepA.look (N := x.c.num) hsec x.e
  have hsame1 : Same x.c (setWk x.c v) := .look x.c hmark
  change s'.dmem ⊨ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec (setWk x.c v) ∗ _) at hm1
  rw [show s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 32#64 by bv_omega] at hm1
  have hrsB : s.regs.rsp.toBitVec = s'.regs.rsp.toBitVec + 8#64 := by rw [hrs1]; bv_omega
  have hrs1' : RdOK s'.regs.rsp.toBitVec 8 := by
    rw [hrs1]
    have h := g32r.sub 24 8 (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 + BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 8#64 by bv_omega] at h
  have hrs0' : RdOK (s'.regs.rsp.toBitVec + 8#64) 8 := by rw [← hrsB]; exact hr0
  have hB' : RdOK s'.regs.r15.toBitVec (4 * x.img.us.length) := by rw [g6']; exact hB
  have hix' : s'.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi2, hdi]; omega
  generalize hM1 : memRegion x.lo ((s.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat) = M1 at hm1
  generalize hM2 : memRegion (s.regs.rsp.toBitVec - 32#64) 24 = M2 at hm1
  rw [← hrs1, ← g5', ← g6'] at hm1
  rw [hrsB] at hm1
  have hfold : ∀ m : DataMem, (m ⊨ (s'.regs.rsp.toBitVec ↦₆₄ s.regs.r8.toBitVec) ∗ (((s'.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ M1 ∗ M2 ∗
      X86WP.Heap.pointsToWords32 s'.regs.r15.toBitVec x.img.us ∗ KWalkCells s'.regs.r14.toBitVec x.lim (setWk x.c v) ∗
      BlkCore t.regs.rbp.toBitVec x.m x.b ∗ R)) →
      m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec (setWk x.c v) x.b ∗ R) := by
    intro m hm
    unfold GoMem
    rw [← hsp, ← h14, ← h15, area_over hlo, hM1, hM2]
    rw [← hrsB, hrs1, g5', g6'] at hm
    refine Satisfies.mono ?_ hm
    refine entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) (Entails.of_eq ?_)
    ac_rfl
  refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj' hm1 ?_
  clear hM1 hM2
  xstep 3
  ·
    xrun hk
    xend
    have hh : Has x.c (keyP x.e 0 x.c.num) (BitVec.setWidth 32 s'.regs.rax.toBitVec) := by
      rcases hans with ⟨r, hr, -, hh⟩ | ⟨hz, -⟩
      · rw [hr, show BitVec.setWidth 32 (BitVec.setWidth 64 r) = r by bv_omega]; exact hh
      · have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
        rw [hz] at hb
        exact absurd hb (by decide)
    refine go_ret x.b (setWk x.c v) (by show s'.regs.rsp.toBitVec + 16#64 = _; rw [hrs1, hsp]; bv_omega) hdf1 hsaved1 Kept.intro
      ⟨hbok, ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, hmemo.hit hh he32, hok1, hsame1, hseen1, hkeep1⟩ hr8 (hfold _ ?_)
    simp only [KWalkCells]
    xsep hm
  ·
    have h0 : s'.regs.rax.toBitVec = 0#64 ∧ ∃ i', IsPlace i' ∧ s'.regs.rcx.toBitVec = i'.off := by
      rcases hans with ⟨r, hr, hne, -⟩ | h
      · have hb : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
        rw [hr] at hb
        exact absurd (show r = 0#32 by bv_omega) hne
      · exact h
    obtain ⟨-, i', hi', hci⟩ := h0
    refine ConLecheX86.F2.Prove.F11.wpS_fullWay (c := setWk x.c v) (F := ?Ff) (S := s'.regs.r14.toBitVec) rfl (by rw [g5']; exact hS) ?hFf (fun f => ?_) (fun f => ?_)
    case hFf => xent
    · refine exitS_mono (M' := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec (setWk x.c v) x.b ∗ R))) (fun m hm => hfold m ?_)
        (leaf_exit (x := x) (R := R) (ra := ra) (b := x.b) (c := setWk x.c v) (fun st h => Or.inl (Or.inr h)) hsaved1.2.2.2.2.1 hsaved1.2.2.2.2.2 hdf1 Kept.intro ⟨hbok, hok1, hsame1⟩ (entails_refl _))
      simp only [KWalkCells]
      xsep hm
    xrun hk stops ["leaf_mark__enter"]
    xcut (Cut3.enter (setWk x.c v) i')
    · exact ⟨(UInt64.toBitVec_inj.mp hrsB.symm).trans hsp, hsaved1, hr8, hdf1, Kept.intro, hstatic, (congrArg (fun r : UInt64 => r.toBitVec.toNat) hdi2).trans hdi,
        by show BitVec.setWidth 64 (x.img.us.getD s'.regs.rdi.toBitVec.toNat 0#32) = _; rw [hdi2, hdi]; rfl, (congrArg UInt64.toBitVec hdx2).trans hdx, hi', hci, hok1, hsame1, hseen1, hkeep1⟩
    · refine hfold _ ?_
      simp only [KWalkCells]
      xsep hm

end ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
