import ConLecheX86.Hand.Prove.F7.DomMatch.GoArms
import ConLecheX86.Hand.Prove.F7.DomMatch.GoBvar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

variable [XHost]

omit [XHost] in
/-- `cmpb $1, 0(%r15,%rcx,4)`, taken: the type is a bound variable. -/
theorem bin_bvar_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (ht : BitVec.setWidth 8 (img.us.getD h 0#32) = 1#8) : ∃ i, v = .bvar i := by
  obtain ⟨htg, -, -, -, -⟩ := live_facts2 hok hv
  have h8 := (tag8_toNat img.us h).trans htg
  rw [ht] at h8
  have h8' : tagOf (.e v) = 1 := h8.symm
  cases v <;> simp only [tagOf] at h8' <;> first | exact ⟨_, rfl⟩ | omega

omit [XHost] in
/-- `cmpl %r8d, %r9d` on a range entry and the unit of `ty'`: the handles compared. -/
theorem bin_cmp_beq {c u : BitVec 32} {ty' : Nat} (hu : u = BitVec.ofNat 32 ty') (h32 : ty' < 2 ^ 32) :
    (c == u) = (c.toNat == ty') := by
  subst hu
  by_cases h : c.toNat = ty'
  · have : c = BitVec.ofNat 32 ty' := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]; exact h)
    rw [this, beq_self_eq_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32, beq_self_eq_true]
  · have : c ≠ BitVec.ofNat 32 ty' := by
      intro he; apply h; rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
    rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]

omit [XHost] in
theorem bin_b_of_z {r : BitVec 64} {b : Bool} (h : r.toNat = b.toNat) (hz : BitVec.setWidth 32 r = 0#32) :
    b = false := by
  cases b
  · rfl
  · exfalso
    have := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_setWidth, h, Bool.toNat_true, BitVec.toNat_ofNat] at this
    omega

omit [XHost] in
theorem bin_b_of_nz {r : BitVec 64} {b : Bool} (h : r.toNat = b.toNat)
    (hz : (BitVec.setWidth 32 r == 0#32) = false) : b = true := by
  cases b
  · exfalso
    have : BitVec.setWidth 32 r = 0#32 := BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_setWidth, h, Bool.toNat_false, BitVec.toNat_ofNat])
    rw [this] at hz; exact absurd hz (by decide)
  · rfl

omit [XHost] in
/-- The 8-byte cell below `r` and the area below it. -/
theorem bin_split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]

omit [XHost] in
/-- The four 8-byte cells below `T` (three pushes and the return address of a call) and the area below them. -/
theorem bin_split32 {lo T : BitVec 64} (h : lo.toNat + 32 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion lo ((T - 32#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e8 : (T - 8#64).toNat = T.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e16 : (T - 16#64).toNat = T.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e24 : (T - 24#64).toNat = T.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e1 : T - 8#64 - 8#64 = T - 16#64 := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have e2 : T - 16#64 - 8#64 = T - 24#64 := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have e3 : T - 24#64 - 8#64 = T - 32#64 := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  rw [bin_split8 (by omega), bin_split8 (r := T - 8#64) (by omega), e1, bin_split8 (r := T - 16#64) (by omega), e2,
    bin_split8 (r := T - 24#64) (by omega), e3]

set_option maxHeartbeats 8000000 in
theorem r_bin {k : Nat} (hk : XInfixAt codeG k) (n : Nat)
    (hrec : (goBelow n).Meets 0 (Kraken.Labels.label! "dom_match_go")) (x : GoA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts (n + 1) x R ra t).Region ((goBelow (n + 1)).Outcome 0 x R ra t) .bin := by
  xenter hk
  obtain ⟨hAt, ⟨hg, hc⟩, ty, b, ty', b', hor⟩ := hpre
  have hAt0 := hAt
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB, hrS, hrA, hsa,
    hstk, hmod, hp10, hp11⟩ := hAt
  obtain ⟨hty, hb, hdty, hdb, hdty', hdb', hw1, hw2, hw1t, hw2t, hu, hut⟩ := bin_kids hok hde hdt hor
  have hty32 := (kid_facts2 hok hdty).2.2
  have hty32' := (kid_facts2 hok hdty').2.2
  have htyv := unit_val hw1 hty32
  have hw1' : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 ty := hw1
  have hw1t' : x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 ty' := hw1t
  have htyv' := unit_val hw1t hty32'
  obtain ⟨vty, hvty⟩ := view_of_decodeE hdty
  have hct := cut_test hok hvty s.regs.rdx.toBitVec hd
  have hmodel : goModel x s = (domMatchGo x.st x.args x.cs.length x.cs.length ty s.regs.rdx.toBitVec.toNat ty' &&
      (decide (s.regs.rdx.toBitVec.toNat + 1 < satLbr) &&
        domMatchGo x.st x.args x.cs.length x.cs.length b (s.regs.rdx.toBitVec.toNat + 1) b')) := by
    simp only [goModel]
    rcases hor with ⟨hv, hvt⟩ | ⟨hv, hvt⟩
    · rw [dm_lam hc hv hvt hty hb, Bool.and_assoc]
    · rw [dm_pi hc hv hvt hty hb, Bool.and_assoc]
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hL := args_size x
  have hb32 := (kid_facts2 hok hdb).2.2
  have hb32' := (kid_facts2 hok hdb').2.2
  have hbv := unit_val hw2 hb32
  have hbv' := unit_val hw2t hb32'
  have hdx : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
    have : s.regs.rdx.toBitVec.toNat < 65535 := by simpa [satLbr] using hd
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hret : ∀ {st : MachineData}, st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false →
      Kraken.X64.SysV.SavedRegs t st → st.regs.r10 = t.regs.r10 → st.regs.r11 = t.regs.r11 →
      st.regs.rax.toBitVec.toNat = (goModel x s).toNat →
      st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R) →
      (goBelow (n + 1)).Outcome 0 x R ra t ⟨st, ra⟩ := fun a b c p q d e =>
    go_ret a b c Kept.intro p q (by rw [hmod]; exact d) e
  xstep 4
  rw [htyv]
  xstep 2
  ·
    rename_i hopen
    have hcty : lbrCut x.st ty s.regs.rdx.toBitVec.toNat = false := by
      rw [hct] at hopen; simpa using hopen
    xrun hk stops ["dom_match_go__bin_call", "dom_match_go__bin_w"]
    ·
      have hlo : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
      have hsN := s.regs.rsp.toBitVec.isLt
      have hsa32 : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
        rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by bv_omega]
        exact StackArea.below hsa (by omega)
      have hst0 : StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8#64) := StackArea.guard hsa32 (by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
      obtain ⟨hr24, hw24⟩ := StackArea.guard (slack := 24) hsa (by omega)
      have e32 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
      rw [← hsp, bin_split32 (T := s.regs.rsp.toBitVec) (by omega)]
      xrun hk
      xcallHe hrec with x (frame := F)
      case hd => decide
      case hmem =>
        simp only [goBelow, goC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        try rw [memRegion_zero]
        rw [e32]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      case hdf => exact hdf
      case hargs =>
        simp only [goBelow, goC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨hok, hlim, hbx, hbp, htop, by rw [htyv]; exact hdty, by rw [htyv']; exact hdty', hd, hcs⟩,
          by rw [htyv]; omega⟩
      case hacc =>
        simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hrB, hrS, hrA, hsa32⟩
      case hstk => exact hst0
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          any_of (by xent) hm'⟩))
      case hret =>
        intro s' hres
        obtain ⟨hres, hr10, hr11⟩ := hres
        simp only [goBelow, goC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          at hres
        rw [htyv, htyv'] at hres
        simp only [goBelow, goC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc]
        xrun hk
        ·
          have hbt := bin_b_of_nz hres ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
          xcut .bin_b
          · refine ⟨At.tail hAt0 hr10 hr11 rfl rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf.symm) hde hdt hd hn ?_,
              ⟨hg, hc⟩, ty, b, ty', b', hor, ?_⟩
            · simp only [goModel]
            · simp only [goModel]
              rw [← goModel, hmodel, hbt, Bool.true_and]
          · simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
            try rw [memRegion_zero]
            rw [← hsp, ← h14, ← h15, bin_split32 (T := s.regs.rsp.toBitVec) (by omega)]
            try simp only [e32] at hm
            xsep hm
          · show 3 * s.regs.rdi.toBitVec.toNat < 3 * s.regs.rdi.toBitVec.toNat + 1
            omega
        ·
          have hbf := bin_b_of_z hres ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
          xend
          refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨h_bx, h_bp, h12, h13, h14, h15⟩
            Kept.intro (hr10.trans hp10) (hr11.trans hp11) ?_ ?_
          · rw [hres, hbf, hmod, hmodel, hbf]; rfl
          · simp only [GoCells]
            rw [← hsp, ← h14, ← h15, bin_split32 (T := s.regs.rsp.toBitVec) (by omega)]
            try simp only [e32] at hm
            xsep hm
    ·
      have htag1 : BitVec.setWidth 8 (x.img.us.getD
          (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 1#8 := by
        assumption
      have hjk : BitVec.ult (u64At x.img.us ((BitVec.setWidth 64 (x.img.us.getD
          (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat + 2) - s.regs.rdx.toBitVec) s.regs.r11.toBitVec = true := by
        assumption
      rw [htyv] at htag1 hjk
      rw [htyv]
      obtain ⟨i, rfl⟩ := bin_bvar_of_tag hok hvty htag1
      obtain ⟨-, hfl, -, h2v, -⟩ := live_facts2 hok hvty
      have hid : s.regs.rdx.toBitVec.toNat ≤ i := ConLecheX86.Link.not_cut_bvar hok.wf hvty hcty hd
      have hi16 : i < 2 ^ 16 := bvar_fits hok hvty
      have hW : u64At x.img.us (ty + 2) = BitVec.ofNat 64 i := hfl
      have hWn : (u64At x.img.us (ty + 2)).toNat = i := by
        rw [hW, BitVec.toNat_ofNat]; omega
      have hjN : (u64At x.img.us (ty + 2) - s.regs.rdx.toBitVec).toNat = i - s.regs.rdx.toBitVec.toNat := by
        rw [BitVec.toNat_sub, hWn]; omega
      have hlen : x.cs.length < 2 ^ 62 := by have := x.top.isLt; omega
      obtain ⟨J, hJdef⟩ : ∃ J, i - s.regs.rdx.toBitVec.toNat = J := ⟨_, rfl⟩
      rw [hJdef] at hjN
      have hJk : J < x.cs.length := by
        simp only [BitVec.ult, decide_eq_true_eq, hjN, hbp] at hjk; exact hjk
      obtain ⟨P, hPdef⟩ : ∃ P, x.cs.length - 1 - J = P := ⟨_, rfl⟩
      have hPn : P < x.cs.length := by omega
      have hmemP : x.cs.getD P 0#32 ∈ x.cs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPn, Option.getD_some]; exact List.getElem_mem hPn
      obtain ⟨vw, hvw⟩ := view_of_decodeE (hcs _ hmemP)
      obtain ⟨-, -, -, h2w, -⟩ := live_facts2 hok hvw
      have hwlen : (x.cs.getD P 0#32).toNat < x.img.us.length := by
        have := Node.units_pos (Node.e vw); omega
      have hrdiN : (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat = (x.cs.getD P 0#32).toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.cs.getD P 0#32).isLt; omega)]
      have hN : (-(u64At x.img.us (ty + 2) - s.regs.rdx.toBitVec)).toNat = (2 ^ 64 - J) % 2 ^ 64 := by
        rw [BitVec.toNat_neg, hjN]
      have hJB : u64At x.img.us (ty + 2) - s.regs.rdx.toBitVec = BitVec.ofNat 64 J := by
        apply BitVec.eq_of_toNat_eq; rw [hjN, BitVec.toNat_ofNat]; omega
      have hvw' : x.st.viewE? (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat = some vw := by rw [hrdiN]; exact hvw
      have hctw := cut_test hok hvw' s.regs.rdx.toBitVec hd
      have hA : ∀ h', x.args[x.cs.length - 1 - (i - s.regs.rdx.toBitVec.toNat)]'h' =
          (x.cs.getD P 0#32).toNat := by
        intro h'; rw [← args_getElem hPn (by omega)]; simp only [hJdef, hPdef]
      have hj3 : i - s.regs.rdx.toBitVec.toNat < x.cs.length ∧ i - s.regs.rdx.toBitVec.toNat < x.cs.length ∧
          x.cs.length ≤ x.args.size := by omega
      have hcnd : domMatchGo x.st x.args x.cs.length x.cs.length ty s.regs.rdx.toBitVec.toNat ty' =
          if i - s.regs.rdx.toBitVec.toNat = 0 || lbrCut x.st (x.cs.getD P 0#32).toNat s.regs.rdx.toBitVec.toNat then
            (x.cs.getD P 0#32).toNat == ty'
          else false := by
        rw [dm_bvar hcty hvty, dif_pos hj3]
        simp only [hA]
      have hcmp := bin_cmp_beq (c := x.cs.getD P 0#32) hw1t' hty32'
      have htopN : (x.top - BitVec.ofNat 64 (4 * x.cs.length)).toNat + 4 * x.cs.length = x.top.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hbxN : s.regs.r10.toBitVec.toNat = x.top.toNat := by rw [hbx]
      have hwlen' : (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat < x.img.us.length := by rw [hrdiN]; exact hwlen
      xstep 1
      rw [hbx, off_neg x.top _ hjN hJk htop, hPdef]
      clear hN
      xstep 1
      ·
        have h0 : u64At x.img.us (ty + 2) - s.regs.rdx.toBitVec = 0#64 := by
          first | assumption | (rename_i h; exact BitVec.neg_eq_zero_iff.mp h) | (rename_i h; simpa using h)
        have hJ0 : J = 0 := by rw [h0] at hjN; simp at hjN; omega
        have hc0 : (decide (i - s.regs.rdx.toBitVec.toNat = 0) ||
            lbrCut x.st (x.cs.getD P 0#32).toNat s.regs.rdx.toBitVec.toNat) = true := by
          simp only [hJdef, hJ0, decide_true, Bool.true_or]
        rw [if_pos hc0] at hcnd
        xrun hk
        ·
          have heq : x.cs.getD P 0#32 = x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32 := by assumption
          have hT : ((x.cs.getD P 0#32).toNat == ty') = true := by rw [← hcmp, heq, beq_self_eq_true]
          have hlt : s.regs.rdx.toBitVec.toNat + 1 < satLbr := by
            have h := ‹(s.regs.rdx.toBitVec + 1#64).ult 65535#64 = true›
            simp only [BitVec.ult, decide_eq_true_eq, hdx] at h
            simpa [satLbr] using h
          xcut .top
          · refine ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_, hg⟩
            · show (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat).isSome
              rw [hbv]; exact hdb
            · show (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat).isSome
              rw [hbv']; exact hdb'
            · show (s.regs.rdx.toBitVec + 1#64).toNat < satLbr
              rw [hdx]; exact hlt
            · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < n + 1
              rw [hbv]; omega
            · rw [hmodel, hcnd, hT, Bool.true_and]; simp only [goModel]
              rw [hbv, hbv', hdx, decide_eq_true hlt, Bool.true_and]
          · exact arm_mem hsp h14 h15 hm
          · show 3 * (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2 <
              3 * s.regs.rdi.toBitVec.toNat + 1
            rw [hbv]; omega
        ·
          have hne : (x.cs.getD P 0#32 == x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32) = false := by
            assumption
          rw [hcmp] at hne
          xend
          refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
          rw [hmod, hmodel, hcnd, hne, Bool.false_and]; rfl
        ·
          have heq : x.cs.getD P 0#32 = x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32 := by assumption
          have hT : ((x.cs.getD P 0#32).toNat == ty') = true := by rw [← hcmp, heq, beq_self_eq_true]
          have hge : ¬ (s.regs.rdx.toBitVec.toNat + 1 < satLbr) := by
            have h := ‹(s.regs.rdx.toBitVec + 1#64).ult 65535#64 = false›
            simp only [BitVec.ult, decide_eq_false_iff_not, hdx] at h
            simpa [satLbr] using h
          xend
          refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
          rw [hmod, hmodel, hcnd, hT, Bool.true_and, decide_eq_false hge, Bool.false_and]; rfl
      ·
        have h0 : (u64At x.img.us (ty + 2) - s.regs.rdx.toBitVec == 0#64) = false := by
          first | assumption | (rename_i h; simpa using h)
        have hJ0 : J ≠ 0 := by
          intro e; rw [e] at hJB; rw [hJB] at h0; simp at h0
        xrun hk
        ·
          have hnc : lbrCut x.st (x.cs.getD P 0#32).toNat s.regs.rdx.toBitVec.toNat = false := by
            have h := ‹s.regs.rdx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
              (x.img.us.getD (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat 0#32 >>> 16)))) = true›
            rw [hctw, hrdiN] at h; simpa using h
          have hc1 : (decide (i - s.regs.rdx.toBitVec.toNat = 0) ||
              lbrCut x.st (x.cs.getD P 0#32).toNat s.regs.rdx.toBitVec.toNat) = false := by
            simp only [hJdef, hnc, Bool.or_false, decide_eq_false_iff_not]; exact hJ0
          rw [if_neg (by rw [hc1]; decide)] at hcnd
          xend
          refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
          rw [hmod, hmodel, hcnd, Bool.false_and]; rfl
        ·
          have hcw : lbrCut x.st (x.cs.getD P 0#32).toNat s.regs.rdx.toBitVec.toNat = true := by
            have h := ‹s.regs.rdx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
              (x.img.us.getD (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat 0#32 >>> 16)))) = false›
            rw [hctw, hrdiN] at h; simpa using h
          rw [if_pos (by simp only [hcw, Bool.or_true])] at hcnd
          have heq : x.cs.getD P 0#32 = x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32 := by assumption
          have hT : ((x.cs.getD P 0#32).toNat == ty') = true := by rw [← hcmp, heq, beq_self_eq_true]
          have hlt : s.regs.rdx.toBitVec.toNat + 1 < satLbr := by
            have h := ‹(s.regs.rdx.toBitVec + 1#64).ult 65535#64 = true›
            simp only [BitVec.ult, decide_eq_true_eq, hdx] at h
            simpa [satLbr] using h
          xcut .top
          · refine ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_, hg⟩
            · show (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat).isSome
              rw [hbv]; exact hdb
            · show (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat).isSome
              rw [hbv']; exact hdb'
            · show (s.regs.rdx.toBitVec + 1#64).toNat < satLbr
              rw [hdx]; exact hlt
            · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < n + 1
              rw [hbv]; omega
            · rw [hmodel, hcnd, hT, Bool.true_and]; simp only [goModel]
              rw [hbv, hbv', hdx, decide_eq_true hlt, Bool.true_and]
          · exact arm_mem hsp h14 h15 hm
          · show 3 * (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2 <
              3 * s.regs.rdi.toBitVec.toNat + 1
            rw [hbv]; omega
        ·
          have hcw : lbrCut x.st (x.cs.getD P 0#32).toNat s.regs.rdx.toBitVec.toNat = true := by
            have h := ‹s.regs.rdx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
              (x.img.us.getD (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat 0#32 >>> 16)))) = false›
            rw [hctw, hrdiN] at h; simpa using h
          rw [if_pos (by simp only [hcw, Bool.or_true])] at hcnd
          have hne : (x.cs.getD P 0#32 == x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32) = false := by
            assumption
          rw [hcmp] at hne
          xend
          refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
          rw [hmod, hmodel, hcnd, hne, Bool.false_and]; rfl
        ·
          have hcw : lbrCut x.st (x.cs.getD P 0#32).toNat s.regs.rdx.toBitVec.toNat = true := by
            have h := ‹s.regs.rdx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
              (x.img.us.getD (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat 0#32 >>> 16)))) = false›
            rw [hctw, hrdiN] at h; simpa using h
          rw [if_pos (by simp only [hcw, Bool.or_true])] at hcnd
          have heq : x.cs.getD P 0#32 = x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32 := by assumption
          have hT : ((x.cs.getD P 0#32).toNat == ty') = true := by rw [← hcmp, heq, beq_self_eq_true]
          have hge : ¬ (s.regs.rdx.toBitVec.toNat + 1 < satLbr) := by
            have h := ‹(s.regs.rdx.toBitVec + 1#64).ult 65535#64 = false›
            simp only [BitVec.ult, decide_eq_false_iff_not, hdx] at h
            simpa [satLbr] using h
          xend
          refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
          rw [hmod, hmodel, hcnd, hT, Bool.true_and, decide_eq_false hge, Bool.false_and]; rfl
    ·
      have htag1 : BitVec.setWidth 8 (x.img.us.getD
          (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 1#8 := by
        assumption
      have hjk : BitVec.ult (u64At x.img.us ((BitVec.setWidth 64 (x.img.us.getD
          (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat + 2) - s.regs.rdx.toBitVec) s.regs.r11.toBitVec = false := by
        assumption
      rw [htyv] at htag1 hjk
      obtain ⟨i, rfl⟩ := bin_bvar_of_tag hok hvty htag1
      obtain ⟨-, hfl, -, -, -⟩ := live_facts2 hok hvty
      have hid : s.regs.rdx.toBitVec.toNat ≤ i := ConLecheX86.Link.not_cut_bvar hok.wf hvty hcty hd
      have hi16 : i < 2 ^ 16 := bvar_fits hok hvty
      have hW : u64At x.img.us (ty + 2) = BitVec.ofNat 64 i := hfl
      have hWn : (u64At x.img.us (ty + 2)).toNat = i := by
        rw [hW, BitVec.toNat_ofNat]; omega
      have hjN : (u64At x.img.us (ty + 2) - s.regs.rdx.toBitVec).toNat = i - s.regs.rdx.toBitVec.toNat := by
        rw [BitVec.toNat_sub, hWn]; omega
      have hJk : ¬ (i - s.regs.rdx.toBitVec.toNat < x.cs.length) := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hjN, hbp] at hjk; exact hjk
      xend
      refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
      rw [hmod, hmodel, dm_bvar hcty hvty, dif_neg (by omega), Bool.false_and]; rfl
  ·
    rename_i hcl
    have hcty : lbrCut x.st ty s.regs.rdx.toBitVec.toNat = true := by
      rw [hct] at hcl; simpa using hcl
    have hA : domMatchGo x.st x.args x.cs.length x.cs.length ty s.regs.rdx.toBitVec.toNat ty' = (ty == ty') :=
      dm_cut hcty
    xstep 2
    ·
      rename_i hne
      have hF : (ty == ty') = false := by
        rw [hw1', hw1t'] at hne
        rw [beq_eq_false_iff_ne]; rintro rfl; simp at hne
      xrun hk
      xend
      refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
      rw [hmod, hmodel, hA, hF, Bool.false_and]; rfl
    ·
      rename_i heq
      have hT : (ty == ty') = true := by
        rw [hw1', hw1t'] at heq
        have e1 : (BitVec.ofNat 32 ty).toNat = ty := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hty32
        have e2 : (BitVec.ofNat 32 ty').toNat = ty' := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hty32'
        have := congrArg BitVec.toNat heq
        rw [e1, e2] at this
        exact beq_iff_eq.mpr this
      xrun hk
      xcut .bin_b
      · refine ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hn rfl, ⟨hg, hc⟩, ty, b, ty', b', hor, ?_⟩
        show goModel x s = _
        rw [hmodel, hA, hT, Bool.true_and]
      · exact arm_mem hsp h14 h15 hm
      · show 3 * s.regs.rdi.toBitVec.toNat < 3 * s.regs.rdi.toBitVec.toNat + 1
        omega

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
