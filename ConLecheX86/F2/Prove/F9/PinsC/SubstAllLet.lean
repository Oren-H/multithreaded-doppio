import ConLecheX86.F2.Prove.F9.PinsC.SubstAllLetProjBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.F2.Prove.F9.PinsC.SCA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.SCA

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

theorem lp_unpack64_append32 (hi lo : BitVec 32) :
    unpack64 (hi ++ lo) = unpack32 lo ++ unpack32 hi := by
  simp only [unpack64, unpack32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext k hk
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
    split <;> first | (exfalso; omega) | rfl | (congr 1; omega)

theorem lp_pts32_pair_eq (a : BitVec 64) (lo hi : BitVec 32) :
    ((a ↦₃₂ lo) ∗ ((a + 4#64) ↦₃₂ hi)) = (a ↦₆₄ (hi ++ lo)) := by
  rw [pointsTo32_eq_pointsToBytes, pointsTo32_eq_pointsToBytes, pointsTo64_eq_pointsToBytes,
    lp_unpack64_append32, pointsToBytes_append]
  rfl

theorem lp_rd64 {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {j : Nat}
    (h : P ⊢ (X86WP.Heap.pointsToWords32 a vs) ∗ F) (hea : ea = a + BitVec.ofNat 64 (4 * j)) (hb : j + 1 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (u64At vs j) := by
  subst hea
  have hj : j < vs.length := by omega
  rw [WordList.words32_cell a vs j hj, List.drop_eq_getElem_cons hb, X86WP.Heap.pointsToWords32_cons,
    sepConj_left_comm (X86WP.Heap.pointsToWords32 a (vs.take j)), ← sepConj_assoc, lp_pts32_pair_eq, sepConj_assoc] at h
  have hv : u64At vs j = vs[j + 1] ++ vs.getD j 0#32 := by
    unfold u64At
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  rw [hv]
  exact MemRd.of_pts64 h

theorem lp_rd64_ix {P F : SepProp} {a idx : BitVec 64} {vs : List (BitVec 32)} {c j : Nat}
    (h : P ⊢ (X86WP.Heap.pointsToWords32 a vs) ∗ F) (hj : idx.toNat + c / 4 = j) (hc : c % 4 = 0) (hb : j + 1 < vs.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64 + BitVec.ofNat 64 c) .W64 (u64At vs j) :=
  lp_rd64 h (by rw [WordList.ix4_addr a idx c hc, hj]) hb

/-- A goal `X` proved from `G`, and `G` itself: `G` is found while `X` is proved. -/
theorem lp_join {X G : Prop} (f : (Unit → G) → X) (g : G) : X := f fun _ => g

/-- `4(%rsp)`, a 32-bit read: the upper half of the 64-bit cell at `rsp`. Given by its lemma where it stands in the code:
the search for the read would first try the address against the arena's and the tables' cells. -/
theorem lp_rd_hi {P F : SepProp} {a x : BitVec 64} (h : P ⊢ (a ↦₆₄ x) ∗ F) :
    X86WP.MemRd (Satisfies P) (a + 4#64) .W32 (BitVec.setWidth 32 (x >>> 32)) :=
  MemRd.of_pts64_in (off := 4) h (by rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl) (by decide)

variable [XHost]

theorem lp_wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} (a : BitVec 64) (w : Width) (v : w.type) (hr : MemRd (Satisfies P) a w v)
    (h : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := h hr

set_option maxHeartbeats 4000000 in
theorem r_let {k : Nat} (hk : XInfixAt code k) (T : Tables2) {dm : Nat} (hH : Hyps T dm) (N : Nat)
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (hrec : (scaB T x.a.e).Meets 0 (Kraken.Labels.label! "subst_const_all")) (ty v b : Nat) :
    (cuts T N x R ra t).Region ((scaB T N).Outcome 0 x R ra t) (.lett ty v b) := by
  xenter hk
  obtain ⟨⟨hsp, h14', h15', hdf, hkept, hbx, hbp, h12, ⟨hal, hargs0, hacc0, hlim⟩, hcomp⟩, hview⟩ := hpre
  have hargs1 := hargs0
  have hacc1 := hacc0
  obtain ⟨⟨h14, h15, ⟨⟨hdi, hsi, hdx, hn32, hr32, hen, hrv⟩, hnd, hrd, hmemo⟩, hq, hlo⟩, hN⟩ := hargs0
  obtain ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩ := hacc0
  have hS : s.regs.r14.toBitVec = x.x.S := by rw [h14']; exact h14
  have hB : s.regs.r15.toBitVec = x.x.B := by rw [h15']; exact h15
  have hT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by rw [hsp, BitVec.sub_add_cancel]
  simp only [Mem7, Pushed4, FrW, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
  rw [hT, ← hS, ← hB]
  xnormt
  have hnode : x.x.st.node? x.a.e = some (.e (.letE ty v b)) := node?_of_viewE hview
  obtain ⟨ent, hent, hentn⟩ := node?_eq_some hnode
  have hwf := hq.img.wf
  have hspan := hq.img.wf2.span _ _ hent
  rw [hentn] at hspan
  have hsp2 : x.a.e + 8 ≤ x.x.st.top := by
    have := hspan.2
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at this
    omega
  have hlen := hq.img.arena.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hfld := (hq.img.arena.node _ ent hent).2
  rw [hentn] at hfld
  obtain ⟨hw1, hw3⟩ := hfld
  have hw3' : u64At x.x.img.us (x.a.e + 6) = pack b 0 := hw3
  have he32 : x.a.e < 2 ^ 32 := lt32_of_ent hwf hent
  have hex3 : s.regs.r12.toBitVec.toNat + 7 < x.x.img.us.length := by omega
  have hsl : x.x.lo.toNat + 331776 ≤ x.x.lim.toNat := hq.slack
  have hT56 : 56 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsp' : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    rw [hsp]; exact toNat_subk (a := 56) hT56
  obtain ⟨hfR, hfW⟩ := harea.guard (slack := 64) (by omega)
  rw [hT] at hfR hfW
  xnorm_at hfR
  xnorm_at hfW
  have hsa0 := hsa
  rw [← hS, ← hB] at hsa
  have hS4 := hsa.state
  have hBw := hsa.arena
  obtain ⟨hty, hvv, hbb, hdty, hdv, hdb⟩ := lp_let_facts hwf hview
  have hty32 : ty < 2 ^ 32 := by omega
  have hv32 : v < 2 ^ 32 := by omega
  have hb32 : b < 2 ^ 32 := by omega
  have hlo64 : x.x.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hA8 : StackArea x.x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h := harea.below (n := 64) (by omega)
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 := by
      rw [hT]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rwa [e] at h
  have hqa0 : QAcc x.x := ⟨hsa0, hta, hea, hha, hwa⟩
  rw [below8 (T := s.regs.rsp.toBitVec) (by omega)]
  refine lp_wpS_rd _ .W64 _ (lp_rd64_ix (F := ?Fr) (a := s.regs.r15.toBitVec) (idx := s.regs.r12.toBitVec) (vs := x.x.img.us)
    (c := 24) (j := x.a.e + 6) ?hP (by rw [h12]) rfl (by omega))
    (fun hrd64 => ?_)
  case hP => xent
  have hr4 : RdOK (s.regs.rsp.toBitVec + 4#64) 4 := by xacc
  xstep 5
  · xend
    refine sc_give GiveUp.exhausted h14' h15' hdf hkept ?_
    lp_drop hm
  refine wpS_cmp (RdM.mem AddrEq.base_disp (lp_rd_hi (a := s.regs.rsp.toBitVec) (x := pack ty v) (by xent)) hr4)
    (OpRdM.of_rm RdM.reg32) ?_
  xnorm
  xrun hk
  · xend
    refine sc_give GiveUp.exhausted h14' h15' hdf hkept ?_
    lp_drop hm
  · xend
    refine sc_give GiveUp.exhausted h14' h15' hdf hkept ?_
    lp_drop hm
  rw [hw3']
  xcallHe hrec with (⟨x.x, ⟨x.a.n, x.a.r, ty⟩⟩ : QArgs T SC0Args) (frame := F1)
  case hd => omega
  case hmem =>
    rw [pre_eq]
    dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
    rw [memRegion_zero, SepProp.emp_sepConj, ← hS, ← hB]
    xent
  case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; omega
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨hS, hB, ⟨⟨?_, ?_, ?_, hn32, hr32, nodes_of_dec hdty, hrv⟩, hnd, hrd, hmemo⟩, hq, ?_⟩, hty⟩
    · exact zext32_toNat hbx hn32
    · exact zext32_toNat hbp hr32
    · exact lo_pack_toNat hty32 hv32
    · show x.x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8).toNat
      have := hA8.1; omega
  case hacc => exact ⟨hqa0, trivial, hA8⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    exact hA8.guard (slack := 0) (by have := hA8.1; omega)
  case hend =>
    intro ra' a' s'' hend hm'
    exact Runs.done (Or.inl (Or.inr ⟨hend.trans h14' h15' hkept, by lp_drop hm'⟩))
  case hret =>
    intro s1 _
    refine wpS_open1 (fun x1 hφ => ?_)
    obtain ⟨hms1, hq1, htv1, hgen1, hmemo1, hm1⟩ := hφ
    dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm1 ⊢
    have hms1' := hms1
    obtain ⟨hS1, hB1, ⟨hx1, hg1, -, -⟩, -, -, -, -, -, -, -, hlo1, -⟩ := hms1'
    obtain ⟨hwf1, -, hdr1⟩ := lp_scaM_dec hwf hnd hrd hdty hm1
    have hr1 := lp_lt32_of_dec hwf1 hdr1
    have hdv1 := isSome_decodeE_ext hx1 hdv
    have hdb1 := isSome_decodeE_ext hx1 hdb
    have hnd1 := isSome_decodeN_ext hx1 hnd
    have hrd1 := isSome_decodeE_ext hx1 hrd
    have hrv1 : ∃ w, x1.st.node? x.a.r = some (.e w) := by
      obtain ⟨w, hw⟩ := hrv; exact ⟨w, hx1.node? hw⟩
    have hqa1 : QAcc x1 := lp_qacc hms1 htv1 hqa0
    rw [memRegion_zero, SepProp.emp_sepConj]
    dsimp only [sigSCA]
    rw [SepProp.emp_sepConj]
    simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
    rw [hS1, hB1, ← hS, ← hB]
    xnormt
    xstep 3
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (lp_rd_hi (a := s.regs.rsp.toBitVec) (x := pack ty v) (by xent)) hr4))
      WrM.reg32 ?_
    xnorm
    xcallHe hrec with (⟨x1, ⟨x.a.n, x.a.r, v⟩⟩ : QArgs T SC0Args) (frame := F2)
    case hd => omega
    case hmem =>
      rw [pre_eq]
      dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
      rw [memRegion_zero, SepProp.emp_sepConj, hS1, hB1, hlo1, ← hS, ← hB]
      xent
    case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; omega
    case hdf => rfl
    case hargs =>
      refine ⟨⟨hS.trans hS1.symm, hB.trans hB1.symm, ⟨⟨?_, ?_, ?_, hn32, hr32, nodes_of_dec hdv1, hrv1⟩, hnd1, hrd1,
        hmemo1⟩, hq1, ?_⟩, hvv⟩
      · exact zext32_toNat hbx hn32
      · exact zext32_toNat hbp hr32
      · exact hi_pack_toNat hty32 hv32
      · show x1.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8).toNat
        rw [hlo1]; have := hA8.1; omega
    case hacc => exact ⟨hqa1, trivial, by rw [hlo1]; exact hA8⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      exact hA8.guard (slack := 0) (by have := hA8.1; omega)
    case hend =>
      intro ra' a' s'' hend hm'
      exact Runs.done (Or.inl (Or.inr ⟨hend.trans h14' h15' hkept, by lp_drop hm'⟩))
    case hret =>
      intro s2 _
      refine wpS_open1 (fun x2 hφ => ?_)
      obtain ⟨hms2, hq2, htv2, hgen2, hmemo2, hm2⟩ := hφ
      dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm2 ⊢
      have hms2' := hms2
      obtain ⟨hS2, hB2, ⟨hx2, hg2, -, -⟩, -, -, -, -, -, -, -, hlo2, -⟩ := hms2'
      obtain ⟨hwf2, -, hdr2⟩ := lp_scaM_dec hq1.img.wf hnd1 hrd1 hdv1 hm2
      have hr2 := lp_lt32_of_dec hwf2 hdr2
      have hdr12 := isSome_decodeE_ext hx2 hdr1
      have hdb2 := isSome_decodeE_ext hx2 hdb1
      have hnd2 := isSome_decodeN_ext hx2 hnd1
      have hrd2 := isSome_decodeE_ext hx2 hrd1
      have hrv2 : ∃ w, x2.st.node? x.a.r = some (.e w) := by
        obtain ⟨w, hw⟩ := hrv1; exact ⟨w, hx2.node? hw⟩
      have hqa2 : QAcc x2 := lp_qacc hms2 htv2 hqa1
      rw [memRegion_zero, SepProp.emp_sepConj]
      dsimp only [sigSCA]
      rw [SepProp.emp_sepConj]
      simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
      rw [hS2, hB2, hS1, hB1, hlo1, ← hS, ← hB]
      xnormt
      xrun hk
      xcallHe hrec with (⟨x2, ⟨x.a.n, x.a.r, b⟩⟩ : QArgs T SC0Args) (frame := F3)
      case hd => omega
      case hmem =>
        rw [pre_eq]
        dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
        rw [memRegion_zero, SepProp.emp_sepConj, hS2, hB2, hlo2, hS1, hB1, hlo1, ← hS, ← hB]
        xent
      case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; omega
      case hdf => rfl
      case hargs =>
        refine ⟨⟨hS.trans (hS2.trans hS1).symm, hB.trans (hB2.trans hB1).symm,
          ⟨⟨?_, ?_, ?_, hn32, hr32, nodes_of_dec hdb2, hrv2⟩, hnd2, hrd2, hmemo2⟩, hq2, ?_⟩, hbb⟩
        · exact zext32_toNat hbx hn32
        · exact zext32_toNat hbp hr32
        · exact lo_pack_toNat hb32 (by decide)
        · show x2.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8).toNat
          rw [hlo2, hlo1]; have := hA8.1; omega
      case hacc => exact ⟨hqa2, trivial, by rw [hlo2, hlo1]; exact hA8⟩
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8)
        exact hA8.guard (slack := 0) (by have := hA8.1; omega)
      case hend =>
        intro ra' a' s'' hend hm'
        exact Runs.done (Or.inl (Or.inr ⟨hend.trans h14' h15' hkept, by lp_drop hm'⟩))
      case hret =>
        intro s3 _
        refine wpS_open1 (fun x3 hφ => ?_)
        obtain ⟨hms3, hq3, htv3, hgen3, hmemo3, hm3⟩ := hφ
        dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm3 ⊢
        have hms3' := hms3
        obtain ⟨hS3, hB3, ⟨hx3, hg3, -, -⟩, -, -, -, -, -, -, -, hlo3, -⟩ := hms3'
        obtain ⟨hwf3, -, hdr3⟩ := lp_scaM_dec hq2.img.wf hnd2 hrd2 hdb2 hm3
        have hr3 := lp_lt32_of_dec hwf3 hdr3
        rw [memRegion_zero, SepProp.emp_sepConj]
        dsimp only [sigSCA]
        rw [SepProp.emp_sepConj]
        simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
        rw [hS3, hB3, hS2, hB2, hS1, hB1, hlo2, hlo1, ← hS, ← hB]
        xnormt
        have hdr13 := isSome_decodeE_ext hx3 hdr12
        have hdr23 := isSome_decodeE_ext hx3 hdr2
        have hnd3 := isSome_decodeN_ext hx3 hnd2
        have hrd3 := isSome_decodeE_ext hx3 hrd2
        have hqa3 : QAcc x3 := lp_qacc hms3 htv3 hqa2
        have hms03 : MakeStep x.x x3 := MakeStep.trans (MakeStep.trans hms1 hms2 hq1) hms3 hq2
        have hgen03 : x3.gen = x.x.gen := hgen3.trans (hgen2.trans hgen1)
        have hS3' : x3.S = s.regs.r14.toBitVec := hS3.trans (hS2.trans (hS1.trans hS.symm))
        have hB3' : x3.B = s.regs.r15.toBitVec := hB3.trans (hB2.trans (hB1.trans hB.symm))
        have hmod := lp_scaM_let hwf hnd hrd hview hm1 hm2 hm3
        apply lp_join
        · intro key
          xstep 4
          ·
            xrun hk
            rename_i hc
            have hne : ¬ (s1.regs.rax.toBitVec.toNat = ty ∧ s2.regs.rax.toBitVec.toNat = v ∧
                s3.regs.rax.toBitVec.toNat = b) := by
              rw [lo32_pack hty32 hv32] at hc
              exact fun h => lp_sw_ne hr1 hc h.1
            revert hne
            generalize Flags.sub (BitVec.setWidth 32 s1.regs.rax.toBitVec) (BitVec.setWidth 32 (pack ty v)) = fl
            generalize s3.regs.rcx = rc
            revert rc fl
            exact key ()
          refine wpS_cmp RdM.reg32 (OpRdM.of_rm
            (RdM.mem AddrEq.base_disp (lp_rd_hi (a := s.regs.rsp.toBitVec) (x := pack ty v) (by xent)) hr4)) ?_
          xnorm
          xrun hk
          ·
            rename_i he1 he2 he3
            rw [lo32_pack hty32 hv32] at he1
            rw [lp_hi32 hty32 hv32] at he2
            rw [lo32_pack hb32 (by decide)] at he3
            have e1 := lp_sw_eq hr1 hty32 he1
            have e2 := lp_sw_eq hr2 hv32 he2
            have e3 := lp_sw_eq hr3 hb32 he3
            rw [e1, e2, e3] at hmod
            simp only [beq_self_eq_true, Bool.and_self, ite_true] at hmod
            xcut (.put x3 x.a.e)
            · exact ⟨⟨hsp, h14', h15', rfl, hkept, hbx, hbp, h12, ⟨hal, hargs1, hacc1, hlim⟩, hcomp⟩,
                zext32_toNat h12 he32, he32, hms03, hq3, htv3, hgen03, hmemo3, hmod⟩
            · simp only [Mem7, Pushed4, FrM, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
                WalkArea]
              rw [hT, hS3', hB3']
              xnormt
              rw [below8 (T := s.regs.rsp.toBitVec) (by omega)]
              xsep hm
          ·
            rename_i hc
            rw [lp_hi32 hty32 hv32] at hc
            exact key () _ _ (fun h => lp_sw_ne hr2 hc h.2.1)
          ·
            rename_i hc
            rw [lo32_pack hb32 (by decide)] at hc
            exact key () _ _ (fun h => lp_sw_ne hr3 hc h.2.2)
        ·
          intro rc fl hne
          have hif : (s1.regs.rax.toBitVec.toNat == ty && s2.regs.rax.toBitVec.toNat == v &&
              s3.regs.rax.toBitVec.toNat == b) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
            by_cases c1 : s1.regs.rax.toBitVec.toNat = ty
            · by_cases c2 : s2.regs.rax.toBitVec.toNat = v
              · exact Or.inr (fun c3 => hne ⟨c1, c2, c3⟩)
              · exact Or.inl (Or.inr c2)
            · exact Or.inl (Or.inl c1)
          rw [hif] at hmod
          simp only [Bool.false_eq_true, ite_false] at hmod
          have hdm := hH.dm_le
          have hcs : cSlack = 331776 := rfl
          have hlodm : x.x.lo.toNat + dm ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by
            have := hA8.1; rw [toNat_subk (a := 8) (by omega)]; omega
          have hd1' : (x3.st.decodeE (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat).isSome := by
            rw [zext32_toNat rfl hr1]; exact hdr13
          have hd2' : (x3.st.decodeE (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat).isSome := by
            rw [zext32_toNat rfl hr2]; exact hdr23
          have hd3' : (x3.st.decodeE (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat).isSome := by
            rw [zext32_toNat rfl hr3]; exact hdr3
          obtain ⟨hsa3, hta3, -, -, -⟩ := hqa3
          rw [hS3', hB3'] at hsa3
          rw [hS3'] at hta3
          xcallHe hH.letE with (⟨x3.st, x3.img, x3.tv⟩ : MkArgs2 T) (frame := F4)
          case hd => omega
          case hmem =>
            rw [memRegion_split_below (n := dm) hlodm]
            simp only [mkLetVC2, mkVC2]
            dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            simp only [StoreCells2]
            xnormt
            xent
          case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; omega
          case hdf => rfl
          case hargs => exact ⟨hq3.img, hq3.tab, hd1', hd2', hd3'⟩
          case hacc => exact ⟨hsa3, hta3, trivial⟩
          case hstk =>
            show StackAt dm (s.regs.rsp.toBitVec - 8)
            exact hA8.guard (slack := dm) (by have := hA8.1; omega)
          case hend =>
            intro ra' a' s'' hend hm'
            exact Runs.done (Or.inl (Or.inr ⟨lp_mk_give hend h14' h15' hkept, by lp_drop hm'⟩))
          case hret =>
            intro s4 _
            refine lp_wpS_open3 (fun st' img' vi' hφ => ?_)
            obtain ⟨hmod4, hok4, htok4, hacc4, hg4, hfr4⟩ := hφ
            dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmod4 hacc4 hfr4 ⊢
            rw [zext32_toNat rfl hr1, zext32_toNat rfl hr2, zext32_toNat rfl hr3] at hmod4
            rw [hmod4] at hmod
            have hacc4' : T.acc x3.S vi' := by rw [hS3']; exact hacc4
            obtain ⟨hms4, hq4⟩ := lp_mk_step hH rfl hq3 hmod4 hok4 htok4 hg4
              (fun w hw => hfr4.1 w hw) hacc4' hfr4.2
            have hx4 : x3.st.Ext st' := hms4.2.2.1.1
            have hmemo4 := lp_memo_ext hwf3 hq4.img.wf hx4 hnd3 hrd3 hmemo3
            obtain ⟨-, -, hdr4⟩ := lp_scaM_dec hwf hnd hrd (decodeE_isSome_of_view hwf hview) hmod
            have hr4 := lp_lt32_of_dec hq4.img.wf hdr4
            xrun hk
            xcut (.put { x3 with st := st', img := img', tv := vi' } s4.regs.rax.toBitVec.toNat)
            · exact ⟨⟨hsp, h14', h15', rfl, hkept, hbx, hbp, h12, ⟨hal, hargs1, hacc1, hlim⟩, hcomp⟩, rfl, hr4,
                MakeStep.trans hms03 hms4 hq3, hq4, hacc4', hgen03, hmemo4, hmod⟩
            · simp only [Mem7, Pushed4, FrM, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
                WalkArea]
              rw [hT, hS3', hB3']
              xnormt
              rw [below8 (T := s.regs.rsp.toBitVec) (by omega), memRegion_split_below (n := dm) hlodm]
              simp only [StoreCells2] at hm
              xsep hm

end ConLecheX86.F2.Prove.F9.PinsC.SCA
