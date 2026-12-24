import ConLecheX86.F2.Prove.F7.LeafGuardPut
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.KeyDownTo
import ConLecheX86.F2.Prove.F7.LeafGoEntry
import ConLecheX86.Hand.Memo.WkLookBase
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

open_if_ns ConLecheX86.F2.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumAcc NumCells Place IsPlace keyP numW oWn wnWords wnSlots nKey keyAt ansAt)
open ConLecheX86.F2.Prove.Walk.Wn.Key (putK place_reg place_cellsK)
open ConLecheX86.F2.Prove.F11 (KWalkCells KDoorAfter)
open ConLecheX86.Hand.Kept.WkTab (WkAcc)

variable [XHost]

theorem wpS_markAsk {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {e : Nat}
    (h14 : s.regs.r14.toBitVec = S) (hok : NumOK c) (hN1 : 1 ≤ c.num) (h11 : s.regs.r11.toBitVec = keyBase c.num) (hr8 : s.regs.r8.toBitVec.toNat = e) (he : e < 2 ^ 32)
    (hw : WrOK (S + oWn) (8 * wnWords)) (hwk : WkAcc S) (hP : P ⊢ NumCells S c ∗ F)
    (h : ∀ j K o, j < wnSlots → K = keyP e 0 c.num → o = (Place.own j).off → wpS rest Q E { s with regs := { s.regs with rax := ⟨K⟩, rcx := ⟨o⟩ }, status := Flags.sub (nKey c.wn j) K }
      (Satisfies (NumCells S c ∗ F))) :
    wpS (⸨prog|
      leaq (%r11,%r8), %rax
      imulq $-1640531535, %rax, %rcx
      shrq $29, %rcx
      andl $262142, %ecx
      cmpq %rax, 278921216(%r14,%rcx,8)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  have hk : s.regs.r11.toBitVec + s.regs.r8.toBitVec = keyP e 0 c.num := by
    rw [h11]
    unfold keyBase numW
    exact ConLecheX86.F2.Prove.Walk.Wn.keyP_reg0 hN1 hok.num he hr8
  simp only [List.cons_append, List.nil_append]
  xstep 1
  rw [hk]
  clear hk
  obtain ⟨j, hj, he⟩ := place_reg (keyP e 0 c.num)
  have h := h j _ _ hj rfl rfl
  generalize keyP e 0 c.num = K at h he ⊢
  xstep 3
  rw [he]
  obtain ⟨h0, -⟩ := ConLecheX86.F2.Prove.Walk.Wn.place_wr hw hj rfl
  have h2 : 2 * j + 1 < c.wn.length := by rw [hok.len]; simp only [wnWords, wnSlots] at *; lia
  have e1 : NumCells s.regs.r14.toBitVec c = (keyAt s.regs.r14.toBitVec (BitVec.ofNat 64 (2 * j)) ↦₆₄ nKey c.wn j) ∗ (ansAt s.regs.r14.toBitVec (BitVec.ofNat 64 (2 * j)) ↦₆₄ c.wn.getD (2 * j + 1) 0#64) ∗
      (((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW c.num) ∗ ((s.regs.r14.toBitVec + 3644#64) ↦₃₂ numW c.old) ∗ ((s.regs.r14.toBitVec + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗
        ConLecheX86.F2.Prove.Walk.Wn.wnHole (s.regs.r14.toBitVec + oWn) c.wn j ∗ ConLecheX86.Hand.Kept.WkTab.WkCells s.regs.r14.toBitVec c.wk) := by
    rw [NumCells, ConLecheX86.F2.Prove.Walk.Wn.table_open h2 rfl]; exact ConLecheX86.F2.Prove.Walk.Wn.out_own ..
  rw [e1] at hP h
  generalize (((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW c.num) ∗ ((s.regs.r14.toBitVec + 3644#64) ↦₃₂ numW c.old) ∗ ((s.regs.r14.toBitVec + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗
        ConLecheX86.F2.Prove.Walk.Wn.wnHole (s.regs.r14.toBitVec + oWn) c.wn j ∗ ConLecheX86.Hand.Kept.WkTab.WkCells s.regs.r14.toBitVec c.wk) = Z at h hP
  generalize c.wn.getD (2 * j + 1) 0#64 = v at h hP
  generalize nKey c.wn j = w at h hP
  refine ConLecheX86.F2.Prove.Kept.TagByte.wpS_front (A := ((s.regs.r14.toBitVec + BitVec.ofNat 64 (2 * j) * 8#64 + 278921216#64) ↦₆₄ w))
    (F := ((s.regs.r14.toBitVec + BitVec.ofNat 64 (2 * j) * 8#64 + 278921224#64) ↦₆₄ v) ∗ Z ∗ F) (entails_trans hP (Entails.of_eq (by rw [sepConj_assoc, sepConj_assoc]))) ?_
  xstep 1
  refine wpS_conseq (fun m hm => ?_) h
  xsep hm

theorem wpS_mark {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {i : Place}
    (h14 : s.regs.r14.toBitVec = S) (hok : NumOK c) (hi : IsPlace i) (hcx : s.regs.rcx.toBitVec = i.off)
    (hw : WrOK (S + oWn) (8 * wnWords)) (hwk : WkAcc S) (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E s (Satisfies (NumCells S (putK c i s.regs.rax.toBitVec 1#32) ∗ F))) :
    wpS (⸨prog|
      movq %rax, 278921216(%r14,%rcx,8)
      movl $1, 278921224(%r14,%rcx,8)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  obtain ⟨h0, h1, k, a, Z, e1, e2⟩ := place_cellsK hok hw hwk hi
  rw [e2] at h
  rw [e1] at hP
  rw [← hcx] at h0 h1 h hP
  have h1' : WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921224#64) 4 := by
    have h := h1.sub 0 4 (by lia)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  simp only [List.cons_append, List.nil_append]
  refine ConLecheX86.F2.Prove.Kept.TagByte.wpS_front (A := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921216#64) ↦₆₄ k))
    (F := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921224#64) ↦₆₄ a) ∗ Z ∗ F) (entails_trans hP (Entails.of_eq (by rw [sepConj_assoc, sepConj_assoc]))) ?_
  xstep 2
  refine wpS_conseq (fun m hm => ?_) h
  xsep hm

/-! ## The regions -/

set_option maxHeartbeats 2000000 in
theorem r_put {k : Nat} (hk : XInfixAt code k) (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (e q i n : Nat) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.put c ws F e q i n) := by
  xenter hk
  obtain ⟨hL, hnext, hr8, hG⟩ := hpre
  obtain ⟨hcom, hbp, hF, har, hmarks, hkp, hr10, hr11, hsi, hdx, hin, hn16, hq⟩ := id hL
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩ := id hcom
  obtain ⟨hwf0, hvfab, hvbase, hnum, holim, hwlen, hwb⟩ := id hargs
  obtain ⟨hB, hS, ⟨hwN, -, hwK⟩, hW, -⟩ := id hacc
  rw [← h15] at hB
  obtain ⟨he32, he3⟩ := hG.at hwf0
  have hr8B : s.regs.r8.toBitVec = BitVec.ofNat 64 e := reg_eq hr8
  have h4 : (s.regs.r8.toBitVec * 4#64).toNat = 4 * e := by
    rw [BitVec.toNat_mul, hr8]; simp only [BitVec.toNat_ofNat]; lia
  have hidx : (s.regs.r8.toBitVec * 4#64).toNat / 4 = e := by lia
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hG.1
  obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Kept.Fresh.nodes_of_viewE hv
  have hfc := ConLecheX86.F2.Prove.F7.IotaB.Leaf.fv_clear hwf0.arena hent
  rw [ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof.sw_hdr] at hfc
  simp only [GMem, KWalkCells, BlkCore]
  rw [← h15]
  xstep 3
  ·
    xcut (.second c ws F q i n)
    · exact ⟨hL.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hnext⟩
    · simp only [GMem, KWalkCells, BlkCore]
      rw [h15] at hm
      xsep hm
    · show 1000 * (16 - i) + left q + 1 < 1000 * (16 - i) + left q + 40; lia
  rename_i hfv
  have hfvT : x.st.hasFV e = true := by
    have h1 : ¬ (x.img.us.getD e 0#32 &&& 256#32 = 0#32) := by
      first
        | (rw [hidx] at hfv; exact beq_eq_false_iff_ne.mp hfv)
        | (rw [hr8] at hfv; exact beq_eq_false_iff_ne.mp hfv)
    simpa using (not_congr hfc).mp h1
  refine wpS_markAsk (c := c) (e := e) (F := ?F) (S := t.regs.r14.toBitVec) (by show s.regs.r14.toBitVec = _; rw [h14]) har hmarks.pos hr11 hr8 he32 hwN hwK ?hF (fun j K o hj hK ho => ?_)
  case hF => xent
  xstep 1
  ·
    xcut (.second c ws F q i n)
    · exact ⟨hL.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hnext⟩
    · simp only [GMem, KWalkCells, BlkCore]
      rw [h15] at hm
      xsep hm
    · show 1000 * (16 - i) + left q + 1 < 1000 * (16 - i) + left q + 40; lia
  xstep 1
  ·
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hk hm0
    xstep 3
    have hcx : s.regs.rdx.toBitVec <<< 4 = BitVec.ofNat 64 (16 * n) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, hdx, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; lia
    rw [hcx]
    xrun hk stops ["leaf_guard__in"]
    xcut (.scan c ws F e q i n n)
    · exact ⟨hL.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hnext, hr8, hG, hfvT, rfl, Nat.le_refl _⟩
    · simp only [GMem, KWalkCells, BlkCore]
      rw [h15] at hm
      xsep hm
    · show 1000 * (16 - i) + left q + 3 + n < 1000 * (16 - i) + left q + 40; lia
  ·
    refine wpS_mark (c := c) (i := .own j) (F := ?F) (S := t.regs.r14.toBitVec) (by show s.regs.r14.toBitVec = _; rw [h14]) har hj ho hwN hwK ?hF ?_
    case hF => xent
    xrun hk stops ["leaf_guard__new"]
    have hda' : KDoorAfter x.nst (putK c (.own j) K 1#32) := by rw [hK]; exact doorAfter_put (i := .own j) har hmarks hj he32 _
    have hmk' : Marks x.st t.regs.rsi.toBitVec.toNat (putK c (.own j) K 1#32) := by rw [hK]; exact hmarks.put (i := .own j) hj he32 hG.2 _
    have hr11' : s.regs.r11.toBitVec = keyBase (putK c (.own j) K 1#32).num := by rw [ConLecheX86.F2.Prove.Walk.Wn.Key.putK_num]; exact hr11
    clear hK
    xcut (.new (putK c (.own j) K 1#32) ws F e q i n)
    · exact ⟨⟨hcom.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hbp, hF, hda', hmk', hkp, hr10, hr11', hsi, hdx, hin, hn16, hq⟩, hnext, hr8, hG, hfvT⟩
    · simp only [GMem, KWalkCells, BlkCore]
      rw [h15] at hm
      xsep hm
    · show 1000 * (16 - i) + left q + 2 < 1000 * (16 - i) + left q + 40; lia

theorem wpS_qcmp {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h10 : s.regs.r10.toBitVec = a) (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * j)) (hl : ws.length = aWords) (hj : j < 17) (hw : WrOK a (8 * aWords)) (hP : P ⊢ (a ↦₆₄* ws) ∗ F)
    (h : wpS rest Q E { s with status := Flags.sub (qKey ws j) s.regs.r8.toBitVec } (Satisfies P)) :
    wpS (⸨prog| cmpq %r8, 12582912(%r10,%rcx)⸩ ++ rest) Q E s (Satisfies P) := by
  have hrd : MemRd (Satisfies P) (s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582912#64) .W64 (qKey ws j) := by rw [h10, hcx]; exact qrd hP hl hj
  have hok : RdOK (s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582912#64) 8 := by rw [h10, hcx]; exact RdOK.of_wr (q_ok hw hj)
  simp only [List.cons_append, List.nil_append]
  xstep 1
  exact h

set_option maxHeartbeats 2000000 in
theorem r_scan {k : Nat} (hk : XInfixAt code k) (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (e q i n j : Nat) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.scan c ws F e q i n j) := by
  xenter hk
  obtain ⟨hL, hnext, hr8, hG, hfv, hrcx, hjn⟩ := hpre
  obtain ⟨hcom, hbp, hF, har, hmarks, hkp, hr10, hr11, hsi, hdx, hin, hn16, hq⟩ := id hL
  obtain ⟨hwf0, hvfab, hvbase, hnum, holim, hwlen, hwb⟩ := id hcom.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, hW, -⟩ := id hcom.2.2.2.2.2.2.2.2.2.2.2
  have hwl : ws.length = aWords := hkp.len.trans hwlen
  simp only [GMem, QArea]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  ·
    xrun hk
    · xcut (.new c ws F e q i n)
      · exact ⟨hL.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hnext, hr8, hG, hfv⟩
      · simp only [GMem, QArea]; exact hm
      · show 1000 * (16 - i) + left q + 2 < 1000 * (16 - i) + left q + 3 + 0; lia
    all_goals exact absurd ‹BitVec.ult _ _ = false› (by rw [hrcx]; decide)
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by lia⟩
    have hj17 : j' < 17 := by lia
    have hsub : s.regs.rcx.toBitVec - 16#64 = BitVec.ofNat 64 (16 * j') := by
      rw [hrcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hnlt : BitVec.ult s.regs.rcx.toBitVec 16#64 = false := by
      rw [hrcx]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; lia
    xstep 3
    · exact absurd ‹BitVec.ult _ _ = true› (by rw [hnlt]; decide)
    refine wpS_qcmp (F := ?F) (a := x.wbase) (ws := ws) (j := j') hr10 (by exact hsub) hwl hj17 hW ?hF ?_
    case hF => xent
    xstep 1
    ·
      xcut (.scan c ws F e q i n j')
      · exact ⟨hL.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hnext, hr8, hG, hfv, hsub, by lia⟩
      · simp only [GMem, QArea]; exact hm
      · show 1000 * (16 - i) + left q + 3 + j' < 1000 * (16 - i) + left q + 3 + (j' + 1); lia
    ·
      xrun hk
      xcut (.second c ws F q i n)
      · exact ⟨hL.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hnext⟩
      · simp only [GMem, QArea]; exact hm
      · show 1000 * (16 - i) + left q + 1 < 1000 * (16 - i) + left q + 3 + (j' + 1); lia

set_option maxHeartbeats 2000000 in
theorem r_new {k : Nat} (hk : XInfixAt code k) (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (e q i n : Nat) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.new c ws F e q i n) := by
  xenter hk
  obtain ⟨hL, hnext, hr8, hG, hfv⟩ := hpre
  obtain ⟨hcom, hbp, hF, har, hmarks, hkp, hr10, hr11, hsi, hdx, hin, hn16, hq⟩ := id hL
  obtain ⟨hwf0, hvfab, hvbase, hnum, holim, hwlen, hwb⟩ := id hcom.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, hW, -⟩ := id hcom.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨he32, -⟩ := hG.at hwf0
  have hwl : ws.length = aWords := hkp.len.trans hwlen
  have hn17 : n < 17 := by lia
  have hr8B : s.regs.r8.toBitVec = BitVec.ofNat 64 e := reg_eq hr8
  have hcx : s.regs.rdx.toBitVec <<< 4 = BitVec.ofNat 64 (16 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hdx, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; lia
  have hn1 : (s.regs.rdx.toBitVec + 1#64).toNat = n + 1 := by
    rw [BitVec.toNat_add, hdx]; simp only [BitVec.toNat_ofNat]; lia
  have hqw : WrOK (s.regs.r10.toBitVec + BitVec.ofNat 64 (16 * n) + 12582912#64) 8 := by rw [hr10]; exact q_ok hW hn17
  have hwrq : ∀ P Fr : SepProp, (P ⊢ (x.wbase ↦₆₄* ws) ∗ Fr) → MemWr (Satisfies P) (s.regs.r10.toBitVec + BitVec.ofNat 64 (16 * n) + 12582912#64) .W64 s.regs.r8.toBitVec
      (Satisfies ((x.wbase ↦₆₄* qPut ws n (BitVec.ofNat 64 e)) ∗ Fr)) := fun P Fr h => by rw [hr10, hr8B]; exact qwr h hwl hn17 _
  have hq' := hq.push hwl hn16 he32 ⟨hG, hfv⟩
  have hkp' := hkp.trans (QKept.put ws hn17 (BitVec.ofNat 64 e))
  simp only [GMem, QArea]
  xstep 3
  rw [hcx]
  refine X86WP.wpS_mov (X86WP.OpRdM.rm X86WP.RdM.reg64) (X86WP.WrM.mem ConLecheX86.F2.Prove.Walk.Wn.Look.addr_one (hwrq _ _ (by xent)) hqw) ?_
  xnorm
  xrun hk
  ·
    rename_i hc
    have hn15 : n = 15 := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hn1, BitVec.toNat_ofNat] at hc
      lia
    xcut (.walk1 c (qPut ws n (BitVec.ofNat 64 e)) F)
    · exact ⟨hcom.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hbp, hF, har, hmarks, hkp', hr10, n + 1, by lia, hn1, hq'⟩
    · simp only [GMem, QArea]
      xsep hm
    · show 2 < 1000 * (16 - i) + left q + 2; unfold left; split <;> lia
  ·
    rename_i hc
    have hn15 : n + 1 < 16 := by
      simp only [BitVec.ult, decide_eq_true_eq, hn1, BitVec.toNat_ofNat] at hc
      lia
    xcut (.second c (qPut ws n (BitVec.ofNat 64 e)) F q i (n + 1))
    · exact ⟨⟨hcom.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hbp, hF, har, hmarks, hkp', hr10, hr11, hsi, hn1, by lia, hn15, hq'⟩, hnext⟩
    · simp only [GMem, QArea]
      xsep hm
    · show 1000 * (16 - i) + left q + 1 < 1000 * (16 - i) + left q + 2; lia

end ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
