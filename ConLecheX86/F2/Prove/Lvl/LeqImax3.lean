import ConLecheX86.Prove.Lvl.LeqImax3
import ConLecheX86.F2.Prove.Lvl.LeqImax1
import ConLecheX86.F2.Prove.Lvl.LeqR1Steps
import ConLecheX86.F2.Prove.Lvl.LvlIntern
import ConLecheX86.F2.Prove.Lvl.LCall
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

namespace Imax3

theorem icase_c6 {σ : RState} {vl vr : NodeL} (h : icase σ vl vr = .c6) :
    ∃ x k j kk, vr = .imax x k ∧ σ.store.viewL? k = some (.max j kk) ∧ taken (rc σ vl) = false := by
  unfold icase at h
  split at h
  all_goals (first | (cases h; done) | skip)
  rename_i vl' _ _ _ _ x k j kk n1 n3 n4 hk
  refine ⟨_, _, _, _, rfl, hk, ?_⟩
  rcases vl' with _ | _ | ⟨_, _⟩ | ⟨a, b⟩ | _ <;> try rfl
  simp only [rc] at n1 n3 n4 ⊢
  rcases hb : σ.store.viewL? b with _ | ((_ | _ | ⟨p1, p2⟩ | ⟨q1, q2⟩ | p)) <;> try rfl
  · exact (n4 a b p1 p2 rfl hb).elim
  · exact (n3 a b q1 q2 rfl hb).elim
  · exact (n1 a b p rfl hb).elim

end Imax3

open Imax1
open ConLecheX86.Prove.Lvl.Leq.Imax1 (kids_imax view_of_isSome tagOf_lt tag32_ne tag8_ne eax_tag tag19)
open ConLecheX86.Prove.Lvl.Leq.Imax3 (kidsI kidsM zx rot3 rot0 i6stops loc8412)
open ConLecheX86.Prove.Lvl.Leq.Imax3 renaming drop → i3drop, close → i3close

theorem Imax3.rot9 {A1 A2 A3 A4 A5 A6 A7 A8 A9 L M R : SepProp} :
    A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ (L ∗ M ∗ R) ⊢
      L ∗ M ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ R) :=
  Entails.of_eq (by ac_rfl)

variable [XHost]

/-! ## Rule 6: `imax u (max j kk)` on the right -/

set_option maxHeartbeats 4000000 in
theorem Imax3.r6do_tail {k : Nat} {V : Tables2} (hk : XInfixAt code k) (cs : Callees V) (n : Nat) (x : LArgs V)
    (R : SepProp) (ra : Int64) (t s : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img)
    {a b xx yy : Handle} {vl : NodeL} (B32 : BitVec 32) (XS XD : BitVec 64) (fl : StatusFlags) (RDX : UInt64)
    (Q : MachineData → Prop)
    (hfr : Fr x t s) (hst : St x t σ img vi) (hlp : Lp (n + 1) t s σ 1)
    (hvl : σ.store.viewL? s.regs.rbp.toBitVec.toNat = some (.imax a b))
    (hM : M0 x t = imaxRulesLHF2 s.regs.r13.toBitVec.toNat s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat
      vl (.imax a b) s.regs.r12.toBitVec.toInt σ)
    (hb : σ.store.viewL? b = some (.max xx yy)) (h2 : taken (rc σ vl) = false)
    (hB : (BitVec.setWidth 64 B32).toNat = b) (hXD : XD.toNat = a) (hXS : XS.toNat = xx) :
    wpS (⸨prog|
          callq st_mk_limax
          movl %eax, 16(%rsp)
          movl 8(%rsp), %edx
          movl 8(%r15,%rbp,4), %edi
          movl 12(%r15,%rdx,4), %esi
          callq st_mk_limax
          movl %eax, %esi
          movl 16(%rsp), %edi
          callq st_mk_lmax
          movl %eax, %edi
          callq lvl_simplify
          movl %eax, %ebp
          jmp lvl_leq_core__top⸩)
      Q
      (fun a s' => Runs a s'
        ((cuts V (n + 1) x R ra t).Tgt ((leqBelow V (n + 1)).Outcome 0 x R ra t) (8 * s.regs.r13.toBitVec.toNat + 3)))
      { s with regs := { s.regs with rdx := RDX, rsi := ⟨XS⟩, rdi := ⟨XD⟩ }, status := fl }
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
  obtain ⟨la, lb, hdla, hdlb, -⟩ := kidsI hvl hrx.2
  have ha32 : a < 2 ^ 32 := decodeL_lt32 hok hdla
  have hb32 : b < 2 ^ 32 := decodeL_lt32 hok hdlb
  obtain ⟨lx, ly, hdlx, hdly, -⟩ := kidsM hb (by rw [hdlb]; rfl)
  have hcs : cSlack = 331776 := rfl
  have hsN : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have e1 := hsa.2.1; have e2 := hlimt
    rw [hsp] at e1 e2 ⊢; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e1 e2 ⊢; lia
  have h64 := StackArea.below (n := 96) hsa (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h64
  simp only [LCells, StoreCells2]
  refine wpS_callMk X86WP.tgt_label cs.mkIMax ⟨σ.store, img, vi⟩ x.lim x.lo Imax3.rot9 hok hvok ?hneed
    ?hlo8 hsacc hva ?harea hal hdf ?hret ?hend
  case hneed =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [hXD, hXS, hdla, hdlx]; exact ⟨rfl, rfl⟩
  case hlo8 => show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case harea => exact h64
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, ?_⟩))
    repeat (first | with_reducible exact hm' | replace hm' := SepProp.Satisfies.mono i3drop hm')
  intro s1 st1 img1 vi1 hmk hok1 hvok1 hva1 hg1 hfr1
  simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hmk hfr1 hva1
  rw [hXD, hXS] at hmk
  obtain ⟨hwf1, hext1, hdt1⟩ := ConLecheX86.Link.mkLIMax2_spec_WF2 hok.wf2 hdla hdlx hmk
  have hz1 : σ.store.intern2 (.l (.imax a xx)) = some (s1.regs.rax.toBitVec.toNat, st1) := hmk
  have hi1 : internLHF2 (.imax a xx) σ = .ok (_, { σ with store := st1 }) := internLH_ok hz1
  have hp1 : LPost V s.regs.r14.toBitVec σ { σ with store := st1 } img img1 vi1 :=
    LPost.intern hls hok (by simp only [Store.KidsOK, hdla, hdlx, Option.isSome_some, and_self]) hz1 hok1 hvok1
      hva1 hg1 hfr1
  have hsacc1 := LPost.acc hp1 hsacc
  have hrB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := hsacc1.2.1
  have hvl1 : st1.viewL? s.regs.rbp.toBitVec.toNat = some (.imax a b) := hext1.viewL? hvl
  have hb1 : st1.viewL? b = some (.max xx yy) := hext1.viewL? hb
  obtain ⟨hlenl1, -, hfol1, -⟩ := lnodeI hok1 hvl1
  replace hfol1 : u64At img1.us (s.regs.rbp.toBitVec.toNat + 2) = pack a b := hfol1
  obtain ⟨hlenb1, -, hfob1, -⟩ := lnodeI hok1 hb1
  replace hfob1 : u64At img1.us ((BitVec.setWidth 64 B32).toNat + 2) = pack xx yy := by rw [hB]; exact hfob1
  have hjl1 : s.regs.rbp.toBitVec.toNat + 3 < img1.us.length := by lia
  have hjb1 : (BitVec.setWidth 64 B32).toNat + 3 < img1.us.length := by rw [hB]; lia
  have hT1 : s1.regs.rax.toBitVec.toNat < 2 ^ 32 := decodeL_lt32 hok1 hdt1
  simp only [LAt, LCells, StoreCells2]
  xrun hk
  have ea1 : (BitVec.setWidth 64 (img1.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = a :=
    kid_lo hfol1 ha32 hb32
  have ey1 : (BitVec.setWidth 64 (img1.us.getD ((BitVec.setWidth 64 B32).toNat + 3) 0#32)).toNat = yy :=
    kid_hi hfob1 (decodeL_lt32 hok hdlx) (decodeL_lt32 hok hdly)
  have hdla1 := decodeL_ext hext1 hdla
  have hdly1 := decodeL_ext hext1 hdly
  refine wpS_callMk X86WP.tgt_label cs.mkIMax ⟨st1, img1, vi1⟩ x.lim x.lo rot3 hok1 hvok1 ?hneed2
    ?hlo82 hsacc1 hva1 ?harea2 hal rfl ?hret2 ?hend2
  case hneed2 =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [ea1, ey1, hdla1, hdly1]; exact ⟨rfl, rfl⟩
  case hlo82 => show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case harea2 => exact h64
  case hend2 =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, ?_⟩))
    repeat (first | with_reducible exact hm' | replace hm' := SepProp.Satisfies.mono i3drop hm')
  intro s2 st2 img2 vi2 hmk2 hok2 hvok2 hva2 hg2 hfr2
  simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hmk2 hfr2 hva2
  rw [ea1, ey1] at hmk2
  obtain ⟨hwf2, hext2, hdt2⟩ := ConLecheX86.Link.mkLIMax2_spec_WF2 hwf1 hdla1 hdly1 hmk2
  have hz2 : st1.intern2 (.l (.imax a yy)) = some (s2.regs.rax.toBitVec.toNat, st2) := hmk2
  have hi2 : internLHF2 (.imax a yy) { σ with store := st1 } = .ok (_, { σ with store := st2 }) :=
    internLH_ok (σ := { σ with store := st1 }) hz2
  have hp2 : LPost V s.regs.r14.toBitVec { σ with store := st1 } { σ with store := st2 } img1 img2 vi2 :=
    LPost.intern (σ := { σ with store := st1 }) hp1.ls hok1
      (by simp only [Store.KidsOK, hdla1, hdly1, Option.isSome_some, and_self]) hz2 hok2 hvok2 hva2 hg2 hfr2
  have hsacc2 := LPost.acc hp2 hsacc1
  have hT2 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := decodeL_lt32 hok2 hdt2
  have hdt1' := decodeL_ext hext2 hdt1
  simp only [LAt, LCells, StoreCells2]
  xrun hk
  have e3d : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = s1.regs.rax.toBitVec.toNat :=
    zx hT1
  have e3s : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = s2.regs.rax.toBitVec.toNat :=
    zx hT2
  refine wpS_callMk X86WP.tgt_label cs.mkMax ⟨st2, img2, vi2⟩ x.lim x.lo rot0 hok2 hvok2 ?hneed3
    ?hlo83 hsacc2 hva2 ?harea3 hal rfl ?hret3 ?hend3
  case hneed3 =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [e3d, e3s, hdt1', hdt2]; exact ⟨rfl, rfl⟩
  case hlo83 => show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case harea3 => exact h64
  case hend3 =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, ?_⟩))
    repeat (first | with_reducible exact hm' | replace hm' := SepProp.Satisfies.mono i3drop hm')
  intro s3 st3 img3 vi3 hmk3 hok3 hvok3 hva3 hg3 hfr3
  simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hmk3 hfr3 hva3
  rw [e3d, e3s] at hmk3
  obtain ⟨hwf3, hext3, hdt3⟩ := ConLecheX86.Link.mkLMax2_spec_WF2 hwf2 hdt1' hdt2 hmk3
  have hz3 : st2.intern2 (.l (.max s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat)) =
      some (s3.regs.rax.toBitVec.toNat, st3) := hmk3
  have hi3 : internLHF2 (.max s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat) { σ with store := st2 } =
      .ok (_, { σ with store := st3 }) := internLH_ok (σ := { σ with store := st2 }) hz3
  have hp3 : LPost V s.regs.r14.toBitVec { σ with store := st2 } { σ with store := st3 } img2 img3 vi3 :=
    LPost.intern (σ := { σ with store := st2 }) hp2.ls hok2
      (by simp only [Store.KidsOK, hdt1', hdt2, Option.isSome_some, and_self]) hz3 hok3 hvok3 hva3 hg3 hfr3
  have hsacc3 := LPost.acc hp3 hsacc2
  have hM32 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := decodeL_lt32 hok3 hdt3
  simp only [LAt, LCells, StoreCells2]
  xrun hk
  have e4 : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = s3.regs.rax.toBitVec.toNat :=
    zx hM32
  refine wpS_callL X86WP.tgt_label cs.simp ⟨{ σ with store := st3 }, img3, vi3, x.lo, x.lim⟩ rot0 hok3 hvok3
    hp3.ls hlim ?hneed4 ?hargs4 hsacc3 hva3 ?harea4 hal rfl ?hret4 ?hend4
  case hneed4 => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hargs4 =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64, LArg]
    rw [e4, hdt3]; exact ⟨hM32, rfl⟩
  case harea4 => exact h64
  case hend4 =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, ?_⟩))
    repeat (first | with_reducible exact hm' | replace hm' := SepProp.Satisfies.mono i3drop hm')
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
    rw [zx (by rw [hv4]; exact hvx4), hv4]
  simp only [LAt, LCells, StoreCells2]
  xrun hk
  xcut (.top σ4 img4 vi4)
  · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlim, hlimt, hsa, hrd64, hwr64, hke⟩, ⟨hpc, hsacc4⟩,
      ⟨by dsimp only; lia, hfn, ConLecheX86.F2.Prove.Lvl.LeqR1.LArg.post hpc0 hlx, ?_, by dsimp only; lia⟩, ?_⟩
    · exact ⟨by rw [e5]; exact hvx4, by rw [e5, hdv4]; rfl⟩
    · rw [hM, ConLecheX86.F2.Prove.Lvl.LeqR1.step_r6do' s.regs.r13.toBitVec.toNat s.regs.rbx.toBitVec.toNat
          s.regs.rbp.toBitVec.toNat s.regs.r12.toBitVec.toInt h2 hb hi1 hi2 hi3 hrun]
      rw [e5]
  · simp only [CM, LCells, StoreCells2]
    rw [← h14, ← h15]
    have hm2 := SepProp.Satisfies.mono i3close hm
    xsep hm2
  · lia

set_option maxHeartbeats 4000000 in
theorem r6do_runs {k : Nat} {V : Tables2} (hk : XInfixAt code k) (cs : Callees V) {n : Nat} {x : LArgs V}
    {R : SepProp} {ra : Int64} {t : MachineData} {σ : RState} {img : StoreImg2} {vi : V.Img} {s : MachineData}
    {u kc j kk : Handle} {vl : NodeL}
    (hfr : Fr x t s) (hst : St x t σ img vi) (hlp : Lp (n + 1) t s σ 1)
    (hvr : σ.store.viewL? s.regs.rbp.toBitVec.toNat = some (.imax u kc))
    (hkc : σ.store.viewL? kc = some (.max j kk)) (h1 : taken (rc σ vl) = false)
    (hdx : s.regs.rdx.toBitVec.toNat = kc)
    (hM : M0 x t = imaxRulesLHF2 s.regs.r13.toBitVec.toNat s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat
      vl (.imax u kc) s.regs.r12.toBitVec.toInt σ)
    (hm0 : s.dmem ⊨ CM x t R ra img vi s.regs.rsp.toBitVec) :
    Runs (Kraken.Labels.label! "lvl_leq_core__r6do") s
      (Tg V (n + 1) x R ra t (8 * s.regs.r13.toBitVec.toNat + 3)) := by
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := id hfr
  have hok := hst.1.imgOK
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hst.2.2.1
  obtain ⟨hlenr, -, hfor, hr32⟩ := lnodeI hok hvr
  replace hfor : u64At img.us (s.regs.rbp.toBitVec.toNat + 2) = pack u kc := hfor
  obtain ⟨lu, lk, hdlu, hdlk, -⟩ := kidsI hvr hlp.2.2.2.1.2
  obtain ⟨lj, lkk, hdlj, hdlkk, -⟩ := kidsM hkc (by rw [hdlk]; rfl)
  have hu32 : u < 2 ^ 32 := decodeL_lt32 hok hdlu
  have hkc32 : kc < 2 ^ 32 := decodeL_lt32 hok hdlk
  have hj32 : j < 2 ^ 32 := decodeL_lt32 hok hdlj
  have hkk32 : kk < 2 ^ 32 := decodeL_lt32 hok hdlkk
  obtain ⟨hlenk, -, hfok, hk32⟩ := lnodeI hok hkc
  replace hfok : u64At img.us (s.regs.rdx.toBitVec.toNat + 2) = pack j kk := by rw [hdx]; exact hfok
  have hjr : s.regs.rbp.toBitVec.toNat + 3 < img.us.length := by lia
  have hjk : s.regs.rdx.toBitVec.toNat + 3 < img.us.length := by lia
  suffices h : ExitS (fun a s' => Runs a s' (Tg V (n + 1) x R ra t (8 * s.regs.r13.toBitVec.toNat + 3)))
      (Kraken.Labels.label! "lvl_leq_core__r6do") s
      (SepProp.Satisfies (CM x t R ra img vi s.regs.rsp.toBitVec)) from h s.dmem hm0
  simp only [Tg, CM, LCells, StoreCells2]
  rw [← h14, ← h15, loc8412 s.regs.rsp.toBitVec]
  xrun hk
  intro m hm
  refine Imax3.r6do_tail hk cs n x R ra t s σ img vi (BitVec.setWidth 32 s.regs.rdx.toBitVec) _ _ _ _ _
    hfr hst hlp hvr hM hkc h1 ?hB ?hXD ?hXS m ?hmm
  case hB =>
    simp only [BitVec.toNat_setWidth]; lia
  case hXD =>
    exact kid_lo hfor hu32 hkc32
  case hXS =>
    exact kid_lo hfok hj32 hkk32
  case hmm =>
    refine SepProp.Satisfies.mono ?_ hm
    simp only [LCells, StoreCells2]
    exact Entails.of_eq (by ac_rfl)

set_option maxHeartbeats 4000000 in
theorem r_r1_c6 {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.r1 .c6 σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hax, hcx, hic, hM⟩ := hpre
  obtain ⟨u, kc, j, kk, rfl, hkc, h1⟩ := Imax3.icase_c6 hic
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := id hfr
  have hok := hst.1.imgOK
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hst.2.2.1
  obtain ⟨hlenr, htagr, hfor, hr32⟩ := lnodeI hok hvr
  replace hfor : u64At img.us (s.regs.rbp.toBitVec.toNat + 2) = pack u kc := hfor
  have hkr := kids_imax hvr hlp.2.2.2.1.2
  have hu : @LT.lt Nat instLTNat u s.regs.rbp.toBitVec.toNat := hkr.1
  have hkb : @LT.lt Nat instLTNat kc s.regs.rbp.toBitVec.toNat := hkr.2.1
  obtain ⟨hlenk, htagk, -, hk32⟩ := lnodeI hok hkc
  have hec : BitVec.setWidth 32 s.regs.rcx.toBitVec = 19#32 := by rw [eax_tag hcx]; rfl
  have hkn := kid_hi hfor (by lia) (by lia)
  have hjr : s.regs.rbp.toBitVec.toNat + 3 < img.us.length := by lia
  have hjk : (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat < img.us.length := by
    rw [hkn]; lia
  have hXk : BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat 0#32) ≠ 20#8 := by
    rw [hkn]; exact tag8_ne (tag8n htagk) (by decide) (by simp [tagOf])
  have hX19 : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat 0#32)) ≠ 19#32 := by
    rw [hkn]; exact tag32b_ne htagk (by decide) (by simp [tagOf])
  have hX18 : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat 0#32)) = 18#32 := by
    rw [hkn, tag8n htagk]; rfl
  simp only [CM, LCells, StoreCells2]
  rw [← h14, ← h15]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
  obtain ⟨rr3, ar3⟩ := hU.unit s.regs.rbp.toBitVec 12 3 rfl hjr
  obtain ⟨rk0, ak0⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)) hjk
  by_cases hli : ∃ a b, vl = .imax a b
  · obtain ⟨a, b, rfl⟩ := hli
    have hea : BitVec.setWidth 32 s.regs.rax.toBitVec = 19#32 := by rw [eax_tag hax]; rfl
    obtain ⟨hjl, hjb, hXb, n19b, n18b⟩ := side_un hok hvl hlp.2.2.1.2 (untaken h1)
    obtain ⟨rl3, al3⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl hjl
    obtain ⟨rb0, ab0⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) hjb
    xrun hk stops i6stops
    intro m' hm'
    exact r6do_runs hk cs hfr hst hlp hvr hkc h1 hkn hM
      (by simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm')
  · have hne : BitVec.setWidth 32 s.regs.rax.toBitVec ≠ 19#32 :=
      tag32_ne (eax_tag hax) (by decide) (fun e => hli (tag19 e))
    xrun hk stops i6stops
    intro m' hm'
    exact r6do_runs hk cs hfr hst hlp hvr hkc h1 hkn hM
      (by simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm')

end ConLecheX86.F2.Prove.Lvl.Leq
