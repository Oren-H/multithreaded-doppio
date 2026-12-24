import ConLecheX86.Prove.Lvl.LeqImax2
import ConLecheX86.F2.Prove.Lvl.LeqImax1
import ConLecheX86.F2.Prove.Lvl.LeqR1Steps
import ConLecheX86.F2.Prove.Lvl.LCall
import ConLecheX86.F2.Prove.Lvl.LvlIntern
import ConLecheX86.F2.Store.Link2WF2
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel

namespace ConLecheX86.F2.Prove.Lvl.Leq

open ConLecheX86.Hand.Prove.Lvl.LeqLlq (HasLlq)

theorem imax2_c4 {σ : RState} {vl vr : NodeL} (h : icase σ vl vr = .c4) :
    ∃ a b x y, vl = .imax a b ∧ σ.store.viewL? b = some (.max x y) ∧ isParam (rc σ vr) = false := by
  unfold icase at h
  split at h
  all_goals (first | (cases h; done) | skip)
  rename_i vr' _ _ _ _ a b x y n1 n2
  refine ⟨_, _, _, _, rfl, n1, ?_⟩
  rcases vr' with _ | _ | ⟨_, _⟩ | ⟨u, v⟩ | _ <;> try rfl
  simp only [rc] at n2 ⊢
  rcases hv : σ.store.viewL? v with _ | ((_ | _ | ⟨_, _⟩ | ⟨_, _⟩ | p)) <;> try rfl
  exact (n2 u v p rfl hv).elim

/-- A view whose tag is not 20 (`cmpb $20, 0(%r15,%rdx,4)` not taken), as a byte of its header unit. -/
theorem imax2_ne20 {us : List (BitVec 32)} {h : Nat} {w : NodeL}
    (ht : ConLecheX86.Prove.Store.fld (hdrAt us h) 0 8 = tagOf (.l w))
    (hw : ∀ p, w ≠ .param p) : BitVec.setWidth 8 (us.getD h 0#32) ≠ 20#8 := by
  rw [Imax1.tag8n ht]
  intro he
  have e := congrArg BitVec.toNat he
  have h1 := ConLecheX86.Prove.Lvl.Leq.Imax1.tagOf_lt w
  simp only [BitVec.toNat_ofNat] at e
  have : tagOf (.l w) = 20 := by lia
  cases w <;> simp [tagOf] at this
  exact hw _ rfl

open ConLecheX86.Prove.Lvl.Leq (imax2_kids_imax imax2_kids_max imax2_zx imax2_tag19 imax2_rot3 imax2_rot0 imax2_drop imax2_close)
open ConLecheX86.Prove.Lvl.Leq.Imax1 (eax_tag)

theorem imax2_rot9 {A1 A2 A3 A4 A5 A6 A7 A8 A9 L M R : SepProp} :
    A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ (L ∗ M ∗ R) ⊢
      L ∗ M ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ R) :=
  Entails.of_eq (by ac_rfl)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem imax2_r4do {k : Nat} {V : Tables2} (hk : XInfixAt code k) (cs : Callees V) (n : Nat) (x : LArgs V)
    (R : SepProp) (ra : Int64) (t s : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img)
    {a b xx yy : Handle} {vr : NodeL} (B32 : BitVec 32) (XS XD : BitVec 64) (fl : StatusFlags)
    (hfr : Fr x t s) (hst : St x t σ img vi) (hlp : Lp (n + 1) t s σ 1)
    (hvl : σ.store.viewL? s.regs.rbx.toBitVec.toNat = some (.imax a b))
    (hM : M0 x t = imaxRulesLHF2 s.regs.r13.toBitVec.toNat s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat
      (.imax a b) vr s.regs.r12.toBitVec.toInt σ)
    (hb : σ.store.viewL? b = some (.max xx yy)) (h2 : isParam (rc σ vr) = false)
    (hB : (BitVec.setWidth 64 B32).toNat = b) (hXD : XD.toNat = a) (hXS : XS.toNat = xx) :
    wpS (⸨prog|
          callq st_mk_limax
          movl %eax, 16(%rsp)
          movl 8(%rsp), %edx
          movl 8(%r15,%rbx,4), %edi
          movl 12(%r15,%rdx,4), %esi
          callq st_mk_limax
          movl %eax, %esi
          movl 16(%rsp), %edi
          callq st_mk_lmax
          movl %eax, %edi
          callq lvl_simplify
          movl %eax, %ebx
          jmp lvl_leq_core__top⸩)
      (fun s' => Runs (Host.addrOf (k + List.length b_leq + List.length b_core + List.length b_c_miss + List.length b_c_top + List.length b_c_c2 + List.length b_c_rest +
          List.length b_c_a2 + List.length b_c_a3 + List.length b_c_a4 + List.length b_c_a5 + List.length b_c_a6 +
          List.length b_c_a7 + List.length b_c_a9 + List.length b_c_r1 + List.length b_c_r2 + List.length b_c_r3 +
          List.length b_c_r5 + List.length b_c_r3do + List.length b_c_r4do)) s'
        ((cuts V (n + 1) x R ra t).Tgt ((leqBelow V (n + 1)).Outcome 0 x R ra t) (8 * s.regs.r13.toBitVec.toNat + 3)))
      (fun a s' => Runs a s'
        ((cuts V (n + 1) x R ra t).Tgt ((leqBelow V (n + 1)).Outcome 0 x R ra t) (8 * s.regs.r13.toBitVec.toNat + 3)))
      { s with regs := { s.regs with rdx := ⟨BitVec.setWidth 64 B32⟩, rsi := ⟨XS⟩, rdi := ⟨XD⟩ }, status := fl }
      (SepProp.Satisfies (((s.regs.rsp.toBitVec + 8#64) ↦₃₂ B32) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
        memRegion (s.regs.rsp.toBitVec + 12#64) 12 ∗ ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ KM t s.regs.rsp.toBitVec ∗
        (LCells V s.regs.r15.toBitVec s.regs.r14.toBitVec img vi x.lim ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R))) := by
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlim, hlimt, hsa, hrd64, hwr64, hke⟩ := hfr
  obtain ⟨hP, hsacc0⟩ := hst
  obtain ⟨hf1, hfn, hlx, hrx, hdiff⟩ := hlp
  have hok := hP.imgOK
  have hvok := hP.tabs
  have hls := hP.ls
  have hsacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img := by rw [h14, h15]; exact hsacc0
  have hva : V.acc s.regs.r14.toBitVec vi := by rw [h14]; exact hP.tacc
  obtain ⟨-, -, hfol, hl32⟩ := lnodeI hok hvl
  replace hfol : u64At img.us (s.regs.rbx.toBitVec.toNat + 2) = pack a b := hfol
  obtain ⟨la, lb, hdla, hdlb, -⟩ := imax2_kids_imax hvl hlx.2
  have ha32 : a < 2 ^ 32 := decodeL_lt32 hok hdla
  have hb32 : b < 2 ^ 32 := decodeL_lt32 hok hdlb
  obtain ⟨lx, ly, hdlx, hdly, -⟩ := imax2_kids_max hb (by rw [hdlb]; rfl)
  have hcs : cSlack = 331776 := rfl
  have hsN : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have e1 := hsa.2.1; have e2 := hlimt
    rw [hsp] at e1 e2 ⊢; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e1 e2 ⊢; lia
  have h64 := StackArea.below (n := 96) hsa (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h64
  simp only [LCells, StoreCells2]
  refine wpS_callMk X86WP.tgt_label cs.mkIMax ⟨σ.store, img, vi⟩ x.lim x.lo imax2_rot9 hok hvok ?hneed
    ?hlo8 hsacc hva ?harea hal hdf ?hret ?hend
  case hneed =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [hXD, hXS, hdla, hdlx]; exact ⟨rfl, rfl⟩
  case hlo8 => show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case harea => exact h64
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, ?_⟩))
    repeat (first | with_reducible exact hm' | replace hm' := SepProp.Satisfies.mono imax2_drop hm')
  intro s1 st1 img1 vi1 hmk hok1 hvok1 hva1 hg1 hfr1
  simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hmk hfr1 hva1
  rw [hXD, hXS] at hmk
  obtain ⟨hwf1, hext1, hdt1⟩ := ConLecheX86.Link.mkLIMax2_spec_WF2 hok.wf2 hdla hdlx hmk
  have hi1 : internLHF2 (.imax a xx) σ = .ok (_, { σ with store := st1 }) := internLH_ok hmk
  have hp1 : LPost V s.regs.r14.toBitVec σ { σ with store := st1 } img img1 vi1 :=
    LPost.intern (v := .imax a xx) hls hok ⟨by rw [hdla]; rfl, by rw [hdlx]; rfl⟩ hmk hok1 hvok1 hva1 hg1 hfr1
  have hsacc1 := LPost.acc hp1 hsacc
  have hrB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := hsacc1.2.1
  have hvl1 : st1.viewL? s.regs.rbx.toBitVec.toNat = some (.imax a b) := hext1.viewL? hvl
  have hb1 : st1.viewL? b = some (.max xx yy) := hext1.viewL? hb
  obtain ⟨hlenl1, -, hfol1, -⟩ := lnodeI hok1 hvl1
  replace hfol1 : u64At img1.us (s.regs.rbx.toBitVec.toNat + 2) = pack a b := hfol1
  obtain ⟨hlenb1, -, hfob1, -⟩ := lnodeI hok1 hb1
  replace hfob1 : u64At img1.us (b + 2) = pack xx yy := hfob1
  have hjl1 : s.regs.rbx.toBitVec.toNat + 2 < img1.us.length := by lia
  have hjl1' : s.regs.rbx.toBitVec.toNat + 3 < img1.us.length := by lia
  have hjb1 : (BitVec.setWidth 64 B32).toNat + 3 < img1.us.length := by rw [hB]; lia
  have hjb1' : (BitVec.setWidth 64 B32).toNat + 2 < img1.us.length := by rw [hB]; lia
  have hT1 : s1.regs.rax.toBitVec.toNat < 2 ^ 32 := decodeL_lt32 hok1 hdt1
  simp only [LAt, LCells, StoreCells2]
  xrun hk
  have ea1 : (BitVec.setWidth 64 (img1.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a :=
    Imax1.kid_lo hfol1 ha32 hb32
  have ey1 : (BitVec.setWidth 64 (img1.us.getD ((BitVec.setWidth 64 B32).toNat + 3) 0#32)).toNat = yy := by
    rw [hB]; exact Imax1.kid_hi hfob1 (decodeL_lt32 hok hdlx) (decodeL_lt32 hok hdly)
  have hdla1 := decodeL_ext hext1 hdla
  have hdly1 := decodeL_ext hext1 hdly
  refine wpS_callMk X86WP.tgt_label cs.mkIMax ⟨st1, img1, vi1⟩ x.lim x.lo imax2_rot3 hok1 hvok1 ?hneed2
    ?hlo82 hsacc1 hva1 ?harea2 hal rfl ?hret2 ?hend2
  case hneed2 =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [ea1, ey1, hdla1, hdly1]; exact ⟨rfl, rfl⟩
  case hlo82 => show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case harea2 => exact h64
  case hend2 =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, ?_⟩))
    repeat (first | with_reducible exact hm' | replace hm' := SepProp.Satisfies.mono imax2_drop hm')
  intro s2 st2 img2 vi2 hmk2 hok2 hvok2 hva2 hg2 hfr2
  simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hmk2 hfr2 hva2
  rw [ea1, ey1] at hmk2
  obtain ⟨hwf2, hext2, hdt2⟩ := ConLecheX86.Link.mkLIMax2_spec_WF2 hwf1 hdla1 hdly1 hmk2
  have hi2 : internLHF2 (.imax a yy) { σ with store := st1 } = .ok (_, { σ with store := st2 }) :=
    internLH_ok hmk2
  have hp2 : LPost V s.regs.r14.toBitVec { σ with store := st1 } { σ with store := st2 } img1 img2 vi2 :=
    LPost.intern (σ := { σ with store := st1 }) (v := .imax a yy) hp1.ls hok1
      ⟨by rw [hdla1]; rfl, by rw [hdly1]; rfl⟩ hmk2 hok2 hvok2 hva2 hg2 hfr2
  have hsacc2 := LPost.acc hp2 hsacc1
  have hT2 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := decodeL_lt32 hok2 hdt2
  have hdt1' := decodeL_ext hext2 hdt1
  simp only [LAt, LCells, StoreCells2]
  xrun hk
  have e3d : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = s1.regs.rax.toBitVec.toNat :=
    imax2_zx hT1
  have e3s : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = s2.regs.rax.toBitVec.toNat :=
    imax2_zx hT2
  refine wpS_callMk X86WP.tgt_label cs.mkMax ⟨st2, img2, vi2⟩ x.lim x.lo imax2_rot0 hok2 hvok2 ?hneed3
    ?hlo83 hsacc2 hva2 ?harea3 hal rfl ?hret3 ?hend3
  case hneed3 =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [e3d, e3s, hdt1', hdt2]; exact ⟨rfl, rfl⟩
  case hlo83 => show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case harea3 => exact h64
  case hend3 =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, ?_⟩))
    repeat (first | with_reducible exact hm' | replace hm' := SepProp.Satisfies.mono imax2_drop hm')
  intro s3 st3 img3 vi3 hmk3 hok3 hvok3 hva3 hg3 hfr3
  simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hmk3 hfr3 hva3
  rw [e3d, e3s] at hmk3
  obtain ⟨hwf3, hext3, hdt3⟩ := ConLecheX86.Link.mkLMax2_spec_WF2 hwf2 hdt1' hdt2 hmk3
  have hi3 : internLHF2 (.max s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat) { σ with store := st2 } =
      .ok (_, { σ with store := st3 }) := internLH_ok hmk3
  have hp3 : LPost V s.regs.r14.toBitVec { σ with store := st2 } { σ with store := st3 } img2 img3 vi3 :=
    LPost.intern (σ := { σ with store := st2 }) (v := .max s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat)
      hp2.ls hok2 ⟨by rw [hdt1']; rfl, by rw [hdt2]; rfl⟩ hmk3 hok3 hvok3 hva3 hg3 hfr3
  have hsacc3 := LPost.acc hp3 hsacc2
  have hM32 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := decodeL_lt32 hok3 hdt3
  simp only [LAt, LCells, StoreCells2]
  xrun hk
  have e4 : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = s3.regs.rax.toBitVec.toNat :=
    imax2_zx hM32
  refine wpS_callL X86WP.tgt_label cs.simp ⟨{ σ with store := st3 }, img3, vi3, x.lo, x.lim⟩ imax2_rot0 hok3 hvok3
    hp3.ls hlim ?hneed4 ?hargs4 hsacc3 hva3 ?harea4 hal rfl ?hret4 ?hend4
  case hneed4 => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hargs4 =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64, LArg]
    rw [e4, hdt3]; exact ⟨hM32, rfl⟩
  case harea4 => exact h64
  case hend4 =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, ?_⟩))
    repeat (first | with_reducible exact hm' | replace hm' := SepProp.Satisfies.mono imax2_drop hm')
  intro s4 σ4 img4 vi4 v hrun hres hp4
  simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hrun hres hp4
  rw [e4] at hrun hres
  obtain ⟨hv4, l4, -, hdv4⟩ := hres
  have hp4' : LPost V s.regs.r14.toBitVec { σ with store := st3 } σ4 img3 img4 vi4 := hp4
  have hpc0 := hp1.trans (hp2.trans (hp3.trans hp4'))
  have hpc : LPost V t.regs.r14.toBitVec x.σ σ4 x.img img4 vi4 := hP.trans (by rw [← h14]; exact hpc0)
  have hsacc4 : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img4 := by
    rw [← h14, ← h15]; exact LPost.acc hpc0 hsacc
  have hvx4 : v < 2 ^ 32 := decodeL_lt32 hp4'.imgOK hdv4
  have e5 : (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = v := by
    rw [imax2_zx (by rw [hv4]; exact hvx4), hv4]
  simp only [LAt, LCells, StoreCells2]
  xrun hk
  xcut (.top σ4 img4 vi4)
  · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlim, hlimt, hsa, hrd64, hwr64, hke⟩, ⟨hpc, hsacc4⟩,
      ⟨by dsimp only; lia, hfn, ?_, LeqR1.LArg.post hpc0 hrx, by dsimp only; lia⟩, ?_⟩
    · exact ⟨by rw [e5]; exact hvx4, by rw [e5, hdv4]; rfl⟩
    · rw [hM, LeqR1.step_r4do' s.regs.r13.toBitVec.toNat s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          s.regs.r12.toBitVec.toInt h2 hb hi1 hi2 hi3 hrun]
      rw [e5]
  · simp only [CM, LCells, StoreCells2]
    rw [← h14, ← h15]
    have hm2 := SepProp.Satisfies.mono imax2_close hm
    xsep hm2
  · lia

/-! ## The region -/

set_option maxHeartbeats 4000000 in
theorem r_r1_c4 {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.r1 .c4 σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hax, hcx, hic, hM⟩ := hpre
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlim, hlimt, hsa, hrd64, hwr64, hke⟩ := id hfr
  obtain ⟨hP, hsacc⟩ := id hst
  obtain ⟨hf1, hfn, hlx, hrx, hdiff⟩ := id hlp
  obtain ⟨a, b, xx, yy, rfl, hb, h2⟩ := imax2_c4 hic
  have hok := hP.imgOK
  rw [← h14, ← h15] at hsacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := hsacc.2.1
  have hvS := hvl
  have hlS := hlx
  have hea : BitVec.setWidth 32 s.regs.rax.toBitVec = 19#32 := by rw [eax_tag hax]; rfl
  obtain ⟨hlenS, htagS, hfoS, hS32⟩ := lnodeI hok hvS
  replace hfoS : u64At img.us (s.regs.rbx.toBitVec.toNat + 2) = pack a b := hfoS
  obtain ⟨la, lb, hdla, hdlb, -⟩ := imax2_kids_imax hvS hlS.2
  have ha32 : a < 2 ^ 32 := decodeL_lt32 hok hdla
  have hb32 : b < 2 ^ 32 := decodeL_lt32 hok hdlb
  obtain ⟨hlenb, htagb, hfob, -⟩ := lnodeI hok hb
  replace hfob : u64At img.us (b + 2) = pack xx yy := hfob
  replace htagb : ConLecheX86.Prove.Store.fld (hdrAt img.us b) 0 8 = 18 := htagb
  obtain ⟨lx, ly, hdlx, hdly, -⟩ := imax2_kids_max hb (by rw [hdlb]; rfl)
  have hx32 : xx < 2 ^ 32 := decodeL_lt32 hok hdlx
  have hy32 : yy < 2 ^ 32 := decodeL_lt32 hok hdly
  have hbn : (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = b :=
    Imax1.kid_hi hfoS ha32 hb32
  have hX8 : BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32) = 18#8 := by
    rw [hbn]; exact Imax1.tag8n htagb
  have n20 : BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32) ≠ 20#8 := by rw [hX8]; decide
  have hX32 : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32)) = 18#32 := by rw [hX8]; rfl
  have n19 : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32)) ≠ 19#32 := by rw [hX32]; decide
  have hjS : s.regs.rbx.toBitVec.toNat + 3 < img.us.length := by lia
  have hjS' : s.regs.rbx.toBitVec.toNat + 2 < img.us.length := by lia
  have hjb : (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat < img.us.length := by
    rw [hbn]; lia
  have hjb1 : (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat + 2 <
      img.us.length := by
    rw [hbn]; lia
  have ea : (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a :=
    Imax1.kid_lo hfoS ha32 hb32
  have ex : (BitVec.setWidth 64 (img.us.getD ((BitVec.setWidth 64
      (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat + 2) 0#32)).toNat = xx := by
    rw [hbn]; exact Imax1.kid_lo hfob hx32 hy32
  obtain ⟨hlenr, -, -, -⟩ := lnodeI hok hvr
  have hjr : s.regs.rbp.toBitVec.toNat + 3 < img.us.length := by lia
  simp only [CM, LCells, StoreCells2]
  rw [← h14, ← h15]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
  obtain ⟨rs3, as3⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl hjS
  obtain ⟨rb0, ab0⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) hjb
  obtain ⟨rr3, ar3⟩ := hU.unit s.regs.rbp.toBitVec 12 3 rfl hjr
  xrun hk
  have hc19 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 19#32 := ‹_›
  obtain ⟨x', q, rfl⟩ := imax2_tag19 hcx hc19
  obtain ⟨hlenO, -, hfoO, -⟩ := lnodeI hok hvr
  replace hfoO : u64At img.us (s.regs.rbp.toBitVec.toNat + 2) = pack x' q := hfoO
  obtain ⟨lx', lq, hdx', hdq, -⟩ := imax2_kids_imax hvr hrx.2
  have hx'32 : x' < 2 ^ 32 := decodeL_lt32 hok hdx'
  have hq32 : q < 2 ^ 32 := decodeL_lt32 hok hdq
  have hqn : (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat = q :=
    Imax1.kid_hi hfoO hx'32 hq32
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.Lvl.LeqR1.viewOf (st := σ.store) (by rw [hdq]; rfl)
  obtain ⟨hlenq, htagq, -, -⟩ := lnodeI hok hw
  have hjq : (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat < img.us.length := by
    rw [hqn]; lia
  have hwp : ∀ p, w ≠ .param p := by rintro p rfl; simp [rc, hw, isParam] at h2
  have n20q : BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat 0#32) ≠ 20#8 := by
    rw [hqn]; exact imax2_ne20 htagq hwp
  clear rb0 ab0 rs3 as3 rr3 ar3
  obtain ⟨rq0, aq0⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)) hjq
  obtain ⟨rs2, as2⟩ := hU.unit s.regs.rbx.toBitVec 8 2 rfl hjS'
  obtain ⟨rb2, ab2⟩ := hU.unit (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) 8 2 rfl hjb1
  xrun hk
  all_goals exact imax2_r4do hk cs n x R ra t s σ img vi _ _ _ _ hfr hst hlp hvl hM hb h2 hbn ea ex

end ConLecheX86.F2.Prove.Lvl.Leq
