import ConLecheX86.F2.Prove.F7.LeafGoCall
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP keyP_le nKey)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Same SeenLE KeepA ParS putK Has has_at memo_iff)
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)
open ConLecheX86.F2.Prove.F11 (KWalkCells)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

omit [XHost] in
/-- A unit zero-extended to 64 bits and cut back to 32 is the unit. -/
theorem sw64 (u : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 u) = u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  lia

omit [XHost] in
/-- The header unit's low 32 bits are the unit. -/
theorem sw_hdr (us : List (BitVec 32)) (h : Nat) : BitVec.setWidth 32 (hdrAt us h) = us.getD h 0#32 := by
  unfold hdrAt
  exact sw64 _

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 N x R ra t).Region (GoFin N x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdit, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨hdi, heN, hpre0, hQd, hlo, hmd⟩ := id hargs
  obtain ⟨himg, hdec, hbok, hnok, hN1, hmemo, hlim⟩ := id hpre0
  obtain ⟨hB, hS, hN, hWs, hWq, hSA⟩ := id hacc
  have hdi : s.regs.rdi.toBitVec.toNat = x.e := hdi
  have hRB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB
  have hS : WrOK s.regs.r14.toBitVec 4096 := hS
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨he32, hix⟩ := e_bounds himg hdec
  try simp only [Handle] at he32 hix
  have hix0 : s.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi]; lia
  have har := himg.arena
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hdec
  obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Kept.Fresh.nodes_of_viewE hv
  have hfc := fv_clear har hent
  rw [sw_hdr] at hfc
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by
    have := hSA.guard (slack := 0) (by have := hSA.1; lia)
    simpa using this.1
  have hstatic : x.st.hasFV x.e = true → Static0 N x t := fun hfvT =>
    ⟨⟨by rw [← hdit]; exact hdi, heN, hpre0, hQd, by rw [← hsp]; exact hlo, hmd⟩,
      ⟨by rw [← h15]; exact hB, by rw [← h14]; exact hS, by rw [← h14]; exact hN, by rw [← hbp]; exact hWs, hWq, by rw [← hsp]; exact hSA⟩, by rw [← hsp]; exact hal, hfvT⟩
  rw [show ((leafGoC N).pre x t.noMem ∗ R) = GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec x.c x.b ∗ FrQ x t R from sepConj_assoc _ _ _]
  simp only [GoMem, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  xstep 4
  ·
    rename_i hz
    rw [hdi] at hz
    xrun hk
    xend
    have hnf : x.st.hasFV x.e = false := hfc.mp hz
    refine go_ret x.b x.c ?_ hdf hsaved hkept ⟨hbok, ?_, ?_, hnok, .refl _, hmemo, KeepA.refl _ _ _⟩ ?_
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
    refine go_ret x.b x.c ?_ hdf hsaved hkept ⟨hbok, ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, hd, hnok, .refl _, hmemo, KeepA.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · simp only [GoMem, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  xstep 1
  ·
    xcut (Cut2.over j)
    · exact ⟨hsp, hsaved, hdf, hkept, hstatic hfvT, hdi, rfl, hj, rfl⟩
    · simp only [GoMem, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  ·
    xrun hk
    xcut (Cut2.enter x.c (.own j))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hstatic hfvT, hdi, rfl, rfl, hnok, .refl _, hmemo, KeepA.refl _ _ _, hj⟩, by rw [← hdi]; rfl⟩
    · simp only [GoMem, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm

theorem over_infix {k : Nat} (hk : XInfixAt code k) : ∃ k2, XInfixAt (lo ++ li) k2 := by
  have h := hk
  unfold code at h
  refine ⟨_, XInfixAt.append_right (a := gt ++ g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ go ++ gi ++ g13 ++ g14 ++ g14n1 ++ g14n1F ++ l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10)
    (XInfixAt.append_left (b := k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ k6 ++ k7 ++ k8 ++ k9 ++ ko) (k := k) ?_)⟩
  simpa only [List.append_assoc] using h

omit [XHost] in
theorem area_look {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 24#64) 24 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 24) (show lo.toNat + 24 ≤ r.toNat by lia), show (r - 24#64).toNat = r.toNat - 24 by have := r.isLt; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia]

theorem wpS_at_label {l : String} {rest : Program} {Q : MachineData → Prop} {post : MachineState → Prop} {s : MachineData} {M : DataMem → Prop}
    (h : ExitS (fun a s' => Runs a s' post) (Kraken.Labels.label! l) s M) : wpS (.label l :: rest) Q (fun a s' => Runs a s' post) s M := by
  intro m hm k hk
  refine Eventually.done _ (Or.inr ?_)
  have h1 := h m hm
  rw [label_head hk rfl] at h1
  exact h1

set_option maxHeartbeats 4000000 in
theorem r_over {k : Nat} (hk : XInfixAt code k) (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts2 N x R ra t).Region (GoFin N x R ra t) (.over j) := by
  intro s hpre m0 hmem
  obtain ⟨k2, hb⟩ := over_infix hk
  obtain ⟨hsp, hsaved, hdf, hkept, hstatic, hdi, hdx, hj, hcx⟩ := hpre
  obtain ⟨hargs, hacc, hal, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, hpre0, hQd, hlo, hmd⟩ := id hargs
  obtain ⟨himg, hdec, hbok, hnok, hN1, hmemo, hlim⟩ := id hpre0
  obtain ⟨hB, hS, hN, hWs, hWq, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨he32, hix⟩ := e_bounds himg hdec
  try simp only [Handle] at he32 hix
  have hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := hlo
  have hS : WrOK t.regs.r14.toBitVec 4096 := hS
  have hN : NumAcc t.regs.r14.toBitVec := hN
  have hSA : StackArea x.lo t.regs.rsp.toBitVec := hSA
  have hN' : x.c.num < 2 ^ 16 := hnok.num
  obtain ⟨g32r, g32w⟩ := hSA.guard (slack := 24) (by lia)
  rw [← h14] at hS hN
  rw [← hsp] at g32r g32w hlo
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by
    have h := g32r.sub 24 8 (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 24 + BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  replace hmem : m0 ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec x.c x.b ∗ FrQ x t R) := hmem
  simp only [GoMem, KWalkCells, FrQ, QArea] at hmem
  rw [← h14, ← h15, ← hsp, area_look hlo] at hmem
  refine region_enter (M := Satisfies _) hb (label_head hb rfl) hmem ?_
  simp only [lo, li, List.cons_append, List.nil_append]
  xstep 1
  refine ConLecheX86.F2.Prove.Walk.Wn.Key.wpS_lookK look (Q := Has x.c) (N := x.c.num) (k := keyP x.e 0 x.c.num) (c := x.c) (i := .own j) (F := ?F)
    (memo_iff.mpr ⟨hnok, rfl, hN1, fun _ _ h => h⟩) (keyP_le he32 (by decide) hN1 (Nat.le_refl _) hN') hdx hj hcx hS hN.2.2 hdf ?hs ?hP ?_
  case hs =>
    show StackAt 16 (s.regs.rsp.toBitVec - 8#64)
    have e : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - BitVec.ofNat 64 24 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    unfold StackAt
    rw [e]
    have h1 := g32r.sub 0 24 (by lia)
    have h2 := g32w.sub 0 24 (by lia)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1 h2
    exact ⟨h1, h2⟩
  case hP =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ _
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 24#64 from rfl]
    xent
  intro j' hj' s' v hmem' hmark hsp1 hsv1 hdf1 hdi1 hdx1 hans hm1
  have hrs1 : s'.regs.rsp = s.regs.rsp := hsp1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv1
  have hsaved1 : Kraken.X64.SysV.SavedRegs t s' := ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
  have hsec : ConLecheX86.F2.Prove.Walk.Wn.Key.Second (Has x.c) v := hmem'.second
  have hok1 : NumOK (setWk x.c v) := hmem'.ok
  have hseen1 := hmemo.look hsec
  have hkeep1 := KeepA.look (N := x.c.num) hsec x.e
  have hsame1 : Same x.c (setWk x.c v) := .look x.c hmark
  change s'.dmem ⊨ memRegion (s.regs.rsp.toBitVec - 24#64) 24 ∗ (NumCells s.regs.r14.toBitVec (setWk x.c v) ∗ _) at hm1
  have hS' : WrOK s'.regs.r14.toBitVec 4096 := by rw [g5]; exact hS
  have hrs0' : RdOK s'.regs.rsp.toBitVec 8 := by rw [hrs1]; exact hr0
  generalize hM1 : memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat) = M1 at hm1
  generalize hM2 : memRegion (s.regs.rsp.toBitVec - 24#64) 24 = M2 at hm1
  rw [← hrs1, ← g5, ← g6] at hm1
  have hfold : ∀ m : DataMem, (m ⊨ (s'.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (M1 ∗ M2 ∗
      X86WP.Heap.pointsToWords32 s'.regs.r15.toBitVec x.img.us ∗ KWalkCells s'.regs.r14.toBitVec x.lim (setWk x.c v) ∗
      BlkCore t.regs.rbp.toBitVec x.m x.b ∗ QArea s'.regs.r14.toBitVec x.wb x.ws ∗ R)) →
      m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec (setWk x.c v) x.b ∗ FrQ x t R) := by
    intro m hm
    unfold GoMem FrQ
    rw [← hsp, ← h14, ← h15, area_look hlo, hM1, hM2]
    rw [hrs1, g5, g6] at hm
    refine Satisfies.mono (Entails.of_eq ?_) hm
    ac_rfl
  refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj' hm1 ?_
  clear hM1 hM2
  xstep 2
  ·
    xrun hk
    xend
    have hh : Has x.c (keyP x.e 0 x.c.num) (BitVec.setWidth 32 s'.regs.rax.toBitVec) := by
      rcases hans with ⟨r, hr, -, hh⟩ | ⟨hz, -⟩
      · rw [hr, show BitVec.setWidth 32 (BitVec.setWidth 64 r) = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hh
      · have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
        rw [hz] at hb
        exact absurd hb (by decide)
    refine go_ret x.b (setWk x.c v) (by show s'.regs.rsp.toBitVec + 8#64 = _; rw [hrs1, hsp]) hdf1 hsaved1 Kept.intro
      ⟨hbok, ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, hmemo.hit hh he32, hok1, hsame1, hseen1, hkeep1⟩ (hfold _ ?_)
    simp only [KWalkCells, QArea]
    xsep hm
  ·
    have h0 : s'.regs.rax.toBitVec = 0#64 ∧ ∃ i', IsPlace i' ∧ s'.regs.rcx.toBitVec = i'.off := by
      rcases hans with ⟨r, hr, hne, -⟩ | h
      · have hb : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
        rw [hr] at hb
        exact absurd (show r = 0#32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hne
      · exact h
    obtain ⟨-, i', hi', hci⟩ := h0
    xstep 1
    refine wpS_at_label ?_
    xcut (Cut2.inq (setWk x.c v) i' 0)
    · exact ⟨⟨hrs1.trans hsp, hsaved1, hdf1, Kept.intro, hstatic, (congrArg (fun r : UInt64 => r.toBitVec.toNat) hdi1).trans hdi, hci,
        (congrArg UInt64.toBitVec hdx1).trans hdx, hok1, hsame1, hseen1, hkeep1, hi'⟩, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · refine hfold _ ?_
      simp only [KWalkCells, QArea]
      xsep hm

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
