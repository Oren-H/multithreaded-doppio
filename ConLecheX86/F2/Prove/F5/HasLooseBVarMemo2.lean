import ConLecheX86.F2.Prove.F5.HasLooseBVarCuts2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.F2.Prove.F5.Read
open ConLecheX86.Prove (Store.fld)

open ConLecheX86.F2.Store.Given (wpS_rd rd_tag rd_unit rd_unit0 rd_pair rd_high16 acc_unit acc_unit0)
namespace ConLecheX86.F2.Prove.F5.HLB

variable [XHost]

/-- The probe's block (`has_loose_bvar_in_go_m__memo`) in the code. -/
theorem at_m5 {k : Nat} (hk : XInfixAt codeM k) : XInfixAt m5 (k + List.length m0 + List.length m1 + List.length m2 + List.length m3 + List.length m4) := by
  unfold codeM at hk
  iterate 5 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | rfl | simp only [List.length_append, Nat.add_assoc])

set_option maxHeartbeats 4000000 in
theorem m_memo {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (hgo : goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go"))
    (x : LbvArgs) (R : SepProp) (ra : Int64) (t s : MachineData) {mm : Nat} (hmm : 1 < mm)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false) (hkept : Kept t s)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdi : s.regs.rdi = t.regs.rdi) (hsi : s.regs.rsi = t.regs.rsi)
    (hdx : s.regs.rdx = t.regs.rdx) (hargs : (goMBelow (n + 1)).args x s) (hacc : (goMBelow (n + 1)).acc x s)
    (hstk : StackAt 0 s.regs.rsp.toBitVec) (hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat)
    (hcut : ConLecheX86.Model.lbrCut x.st t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat = false)
    (htag : Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 5 ∨ Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 6 ∨
      Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 7 ∨ Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 8 ∨
      Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 11) :
    ExitS (fun a s' => Runs a s' ((mcuts (n + 1) x R ra t).Tgt ((goMBelow (n + 1)).Outcome 0 x R ra t) mm))
      (Kraken.Labels.label! "has_loose_bvar_in_go_m__memo") s
      (Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
            memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ x.li.cells s.regs.r14.toBitVec) ∗ R))) := by
  obtain ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨hlive, hbd⟩, hsipos, hsi32⟩⟩, hn⟩ := id hargs
  obtain ⟨hrB, hrS, hsa, hlacc⟩ := id hacc
  obtain ⟨v, hv⟩ := view_of_decodeE hlive
  have hfacts := live_facts2 hok hv
  have hj : s.regs.rdx.toBitVec.toNat < x.img.us.length := by
    have := hfacts.2.2.2.1
    have := Node.units_pos (Node.e v)
    omega
  have hret : RdOK s.regs.rsp.toBitVec 8 := by simpa using hstk.1
  have hlb : RdOK (s.regs.r14.toBitVec + 1488#64) 8 := hlacc.1
  have hlr : RdOK x.li.base (8 * lbvWords) := hlacc.2.1
  have hslot : 2 * ConLecheX86.Model.hcTop 22
      (s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat < x.li.ws.length := by
    rw [hlen]
    simp only [ConLecheX86.Model.hcTop, lbvWords, lbvSlots, Nat.shiftRight_eq_div_pow]
    have hlt := Nat.mod_lt
      ((s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat
        * ConLecheX86.Model.hcBin) (show 0 < 2 ^ 64 by decide)
    omega
  have hslot1 : 2 * ConLecheX86.Model.hcTop 22
      (s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 1 < x.li.ws.length := by
    rw [hlen]
    simp only [ConLecheX86.Model.hcTop, lbvWords, lbvSlots, Nat.shiftRight_eq_div_pow]
    have hlt := Nat.mod_lt
      ((s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat
        * ConLecheX86.Model.hcBin) (show 0 < 2 ^ 64 by decide)
    omega
  simp only [LbvImg.cells, sLbvBase]
  refine X86WP.Loop.exit_goto_at (at_m5 hk) (X86WP.Loop.label_head (at_m5 hk) rfl) rfl ?_
  xstep 13
  ·
    exact m_esc (N := n + 1) hgo (fun _ h => Or.inl h) hsp hsaved hkept hal hdf hdi hsi hdx hok hlim hlen
      hliok hlive hbd hrB hrS hsa hstk
  rw [lbv_off_of_key]
  generalize hJ : ConLecheX86.Model.hcTop 22
    (s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = J at hslot hslot1 ⊢
  have hJ22 : J < 2 ^ 22 := by
    rw [hlen] at hslot1; simp only [lbvWords, lbvSlots] at hslot1; omega
  have hrA : RdOK (x.li.base + BitVec.ofNat 64 (8 * (2 * J))) 16 := by
    apply hlr.within
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    simp only [lbvWords, lbvSlots]
    omega
  rw [words_slot x.li.base x.li.ws (2 * J) hslot1]
  generalize hA : x.li.base + BitVec.ofNat 64 (8 * (2 * J)) = A at hrA ⊢
  clear hlr
  xrun hk
  all_goals subst hA
  all_goals subst hJ
  all_goals rw [← words_slot x.li.base x.li.ws _ hslot1]
  rotate_left 2
  ·
    xend
    exact m_hit2 (s := s) hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 rfl hdf hsaved hkept hdi hsi hdx hlen hliok
      (by assumption) hfacts.2.2.2.2 hsipos hsi32 rfl hslot1 (by assumption) (by assumption) rfl hm
  all_goals
    xcut .miss
    · simp only [MMiss]
      refine ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hdx,
        ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨hlive, hbd⟩, hsipos, hsi32⟩⟩, hn⟩,
        ⟨hrB, hrS, hsa, hlacc⟩, hstk, by rw [← hdi]; assumption, ?_, ?_, hg, hcut, htag⟩
      · simp only [lbvKeyOf]; rw [hdi, hdx]
      · simp only [lbvSlotAddr, lbvKeyOf]; rw [hdi, hdx]
    · simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, MachineData.noMem]
      rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
      exact hm
    · exact hmm

set_option maxHeartbeats 4000000 in
/-- **The entry of the memo walk**: the stack guard, the range test and the tag. Three ways return `false`, a loose variable
returns its own answer, and every other node goes to the probe (`m_memo`). -/
theorem m_entry {k : Nat} (hk : XInfixAt codeM k) (n : Nat)
    (hrec : (goMBelow n).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m"))
    (hgo : goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go"))
    (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (mcuts (n + 1) x R ra t).Region ((goMBelow (n + 1)).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hdx,
    ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨hlive, hbd⟩, hsipos, hsi32⟩⟩, hn⟩,
    ⟨hrB, hrS, hsa, hlacc⟩, hstk⟩ := hpre
  simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, MachineData.noMem]
  rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
  obtain ⟨v, hv⟩ := view_of_decodeE hlive
  have hfacts := live_facts2 hok hv
  have hj : s.regs.rdx.toBitVec.toNat < x.img.us.length := by
    have := hfacts.2.2.2.1
    have := Node.units_pos (Node.e v)
    omega
  have hret : RdOK s.regs.rsp.toBitVec 8 := by simpa using hstk.1
  have hsplit : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32)) = 1#32 ∧
      s.regs.rdx.toBitVec.toNat + 4 ≤ x.img.us.length) ∨ BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32)) ≠ 1#32 := by
    have htl : tagOf (.e v) < 256 := by cases v <;> simp only [tagOf] <;> omega
    by_cases hb : ∃ j, v = .bvar j
    · obtain ⟨j, rfl⟩ := hb
      left
      refine ⟨tagXu hfacts.1, ?_⟩
      have := hfacts.2.2.2.1
      simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at this
      omega
    · right
      rw [tagXu hfacts.1 htl]
      intro he
      apply hb
      apply tagE_bvar
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
  have hul : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  xnorm
  have a0 := acc_unit0 (i := s.regs.rdx.toBitVec) 1 hrB (by omega) (by omega)
  have a2 : RdOK (s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 4#64 + 2#64) 2 := acc_unit 2 2 hrB (by omega) (by omega)
  refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := s.regs.rdx.toBitVec) (us := x.img.us) (by xent) hj) (fun g0 => ?_)
  refine wpS_rd (rd_high16 (B := s.regs.r15.toBitVec) (i := s.regs.rdx.toBitVec) (us := x.img.us) (by xent) hj) (fun g2 => ?_)
  rcases hsplit with ⟨hX, hU4⟩ | hX1 <;> (xstep 1; xrun hk stops ["has_loose_bvar_in_go_m__memo"])
  all_goals try exact hret
  all_goals try
    (xend
     exact m_out_exh (n := n + 1) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any_of (by xent) hm))
  all_goals
    first
    | (refine m_memo hk n hgo x R ra t _ (by decide) hsp hsaved hdf hkept hal hdi hsi hdx
         ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨hlive, hbd⟩, hsipos, hsi32⟩⟩, hn⟩ ⟨hrB, hrS, hsa, hlacc⟩ hstk ?_ ?_ ?_
       · rw [← hsp]
         have hgl := ‹s.regs.rsp.toBitVec.ult x.lim = false›
         simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hgl
         exact hgl
       · rw [← hdx, ← hdi]
         first
         | exact mmiss_lbrCut hok hv _ (by assumption)
         | exact mmiss_lbrCut' hok hv (c := s.regs.rdi.toBitVec) (by assumption) (by assumption)
       · rw [← hdx]
         first
         | exact Or.inl (mmiss_tag (by decide) (by assumption))
         | exact Or.inr (Or.inl (mmiss_tag (by decide) (by assumption)))
         | exact Or.inr (Or.inr (Or.inl (mmiss_tag (by decide) (by assumption))))
         | exact Or.inr (Or.inr (Or.inr (Or.inl (mmiss_tag (by decide) (by assumption)))))
         | exact Or.inr (Or.inr (Or.inr (Or.inr (mmiss_tag (by decide) (by assumption))))))
    | skip
  all_goals
    first
    | (fail_if_success (have : s.regs.rdi.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 16 (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32 >>> 16)))) = false := by assumption))
    | (have hl := lbr_fld hok hv
       have h := ne_65535 ‹(BitVec.setWidth 32 (BitVec.setWidth 16
         (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32 >>> 16)) == 65535#32) = false›
       rw [rng32u, hl] at h
       have h' := ‹s.regs.rdi.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
         (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32 >>> 16)))) = false›
       simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, rng64u] at h'
       rw [hl] at h'
       have hb : x.st.lbr s.regs.rdx.toBitVec.toNat < 2 ^ 16 := by
         rw [← hl]; unfold Store.fld; exact Nat.mod_lt _ (by decide)
       have hc : ConLecheX86.Model.lbrCut x.st s.regs.rdx.toBitVec.toNat s.regs.rdi.toBitVec.toNat = true := by
         unfold ConLecheX86.Model.lbrCut ConLecheX86.Model.satLbr
         simp only [Bool.and_eq_true, decide_eq_true_eq]
         omega
       xend
       refine m_ret false (by rw [hsp]) hdf hsaved hkept ?_ rfl hlen hliok ?_
       · simp only [goModel]
         rw [← hsi, ← hdx, ← hdi]
         exact lbi_cut hc
       · rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
         simp only [LbvImg.cells, sLbvBase]
         first | exact hm | xsep hm)
  all_goals
    first
    | (fail_if_success (have : BitVec.setWidth 32 (BitVec.setWidth 8
        (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32)) = 1#32 := by assumption))
    | (have htag0 : Store.fld (hdrAt x.img.us s.regs.rdx.toBitVec.toNat) 0 8 = tagOf (.e v) := hfacts.1
       obtain ⟨j, rfl⟩ := tagE_bvar (tagE_of_eq htag0 (by assumption))
       have hcut : ConLecheX86.Model.lbrCut x.st s.regs.rdx.toBitVec.toNat s.regs.rdi.toBitVec.toNat = false := by
         first
         | exact mmiss_lbrCut hok hv _ (by assumption)
         | exact mmiss_lbrCut' hok hv (c := s.regs.rdi.toBitVec) (by assumption) (by assumption)
       have hj16 := bvar_fits hok hv
       have hw1' : u64At x.img.us (s.regs.rdx.toBitVec.toNat + 2) = BitVec.ofNat 64 j := by
         first
         | exact hfacts.2.1
         | exact hfacts.2.1.1
         | assumption
       xend
       first
       | (refine m_ret false (by rw [hsp]) hdf hsaved hkept ?_ rfl hlen hliok ?_
          · have hlt := bvar_below hw1' hj16 (by assumption)
            have e : decide (s.regs.rdi.toBitVec.toNat ≤ j) = false := by
              simp only [decide_eq_false_iff_not]; omega
            simp only [goModel]
            rw [← hsi, ← hdx, ← hdi, lbi_bvar hcut hv, e, Bool.false_and]
          ·
            rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
            simp only [LbvImg.cells, sLbvBase]
            first | exact hm | xsep hm)
       | (refine m_ret _ (by rw [hsp]) hdf hsaved hkept ?_ (setb_val _) hlen hliok ?_
          · simp only [goModel]
            rw [← hsi, ← hdx, ← hdi, lbi_bvar hcut hv, bvar_ans hw1' hj16 (by assumption)]
          ·
            rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
            simp only [LbvImg.cells, sLbvBase]
            first | exact hm | xsep hm))
  all_goals
    first
    | (fail_if_success (first
        | (have : (BitVec.setWidth 32 (BitVec.setWidth 8
            (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32)) == 1#32) = false := by assumption)
        | (have : BitVec.setWidth 32 (BitVec.setWidth 8
            (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32)) ≠ 1#32 := by assumption)))
    | (have htag0 : Store.fld (hdrAt x.img.us s.regs.rdx.toBitVec.toNat) 0 8 = tagOf (.e v) := hfacts.1
       have n1 : tagOf (.e v) ≠ 1 := by
         first
         | exact tagE_ne_of_ne (k := 1) htag0 (by assumption)
         | exact tagE_ne_of_ne' (k := 1) htag0 (by assumption)
       have n5 : tagOf (.e v) ≠ 5 := tagE_ne_of_ne (k := 5) htag0 (by assumption)
       have n6 : tagOf (.e v) ≠ 6 := tagE_ne_of_ne (k := 6) htag0 (by assumption)
       have n7 : tagOf (.e v) ≠ 7 := tagE_ne_of_ne (k := 7) htag0 (by assumption)
       have n8 : tagOf (.e v) ≠ 8 := tagE_ne_of_ne (k := 8) htag0 (by assumption)
       have n11 : tagOf (.e v) ≠ 11 := tagE_ne_of_ne (k := 11) htag0 (by assumption)
       have hc : ConLecheX86.Model.lbrCut x.st s.regs.rdx.toBitVec.toNat s.regs.rdi.toBitVec.toNat = false := by
         first
         | exact mmiss_lbrCut hok hv _ (by assumption)
         | exact mmiss_lbrCut' hok hv (c := s.regs.rdi.toBitVec) (by assumption) (by assumption)
       xend
       refine m_ret false (by rw [hsp]) hdf hsaved hkept ?_ rfl hlen hliok ?_
       · simp only [goModel]
         rw [← hsi, ← hdx, ← hdi]
         exact lbi_leaf hc hv (tagE_nowalk n1 n5 n6 n7 n8 n11)
       · rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
         simp only [LbvImg.cells, sLbvBase]
         first | exact hm | xsep hm)

end ConLecheX86.F2.Prove.F5.HLB
