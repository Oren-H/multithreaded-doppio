import ConLecheX86.Hand.Prove.F7.DomMatch.Go0

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code0
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

variable [XHost]

set_option maxHeartbeats 20000000 in
/-- **The region of `dom_match_go0__app`.** -/
theorem r0_app {k : Nat} (hk : XInfixAt code0 k) (n : Nat)
    (hrec : (go0Below n).Meets 0 (Kraken.Labels.label! "dom_match_go0")) (x : GoA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts0 (n + 1) x R ra t).Region ((goBelow (n + 1)).Outcome 0 x R ra t) .app := by
  xenter hk
  obtain ⟨hAt, hd0, hft, hc, f, a, g, b, hv, hvt⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB, hrS, hrA, hsa,
    hstk, hmod, hp10, hp11⟩ := hAt
  have hc0 : lbrCut x.st s.regs.rdi.toBitVec.toNat 0 = false := by rw [hd0] at hc; exact hc
  obtain ⟨-, hfl, -, hu, h32⟩ := live_facts2 hok hv
  obtain ⟨-, hflt, -, hut, h32t⟩ := live_facts2 hok hvt
  simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at hu hut
  obtain ⟨hf0, ha0, hdf', hda⟩ := kids_of_decodeE hde hv
  obtain ⟨-, -, hdg, hdb⟩ := kids_of_decodeE hdt hvt
  have hf : @LT.lt Nat instLTNat f s.regs.rdi.toBitVec.toNat := hf0
  have ha : @LT.lt Nat instLTNat a s.regs.rdi.toBitVec.toNat := ha0
  clear hf0 ha0
  have hfta := (fits_app hok.wf hde hv hft).2
  obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
      x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := hfl
  obtain ⟨hw1t, hw2t⟩ : x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 g ∧
      x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := hflt
  have hw2' : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := hw2
  have hw2t' : x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 b := hw2t
  have ha32 := (kid_facts2 hok hda).2.2
  have hb32 := (kid_facts2 hok hdb).2.2
  have hav := unit_val hw2 ha32
  have hbv := unit_val hw2t hb32
  have hdm := dm_app (args := x.args) (n := x.cs.length) (k := x.cs.length) hc0 hv hvt hf ha
  obtain ⟨va, hva⟩ := view_of_decodeE hda
  have hva' : x.st.viewE? (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat =
      some va := by rw [hav]; exact hva
  have hcta := cut0_beq hok hva'
  obtain ⟨htaga, hfla, h1a, h2a, h32a⟩ := live_facts2 hok hva
  have hla : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat <
      x.img.us.length := by rw [hav]; lia
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  have hAt0 : At (n + 1) x t s := ⟨hsp, hsv, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn,
    hrB, hrS, hrA, hsa, hstk, hmod, hp10, hp11⟩
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have e32 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [← h14, ← h15, ← hsp, memRegion_zero]
  have hsz := args_size x
  xstep 3
  xstep 1
  xstep 1
  ·
    have hda' : (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat).isSome := by
      rw [hav]; exact hda
    have hdb' : (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat).isSome := by
      rw [hbv]; exact hdb
    xrun hk
    ·
      have hja : BitVec.setWidth 16 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2)
          0#32)).toNat 0#32 >>> 16) = 0#16 := by assumption
      have hca : lbrCut x.st a 0 = true := by
        have := hcta; rw [hja, hav] at this; simpa using this.symm
      clear hja
      rename_i heq
      have hab : a = b := by rw [← hav, ← hbv, heq]
      clear heq
      xcut .app_f
      · refine ⟨At.tailL hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hn rfl, hd0, hft, hc, f, a, g, b, hv,
          hvt, ?_⟩
        simp only [goModel]; rw [hd0, hdm, dm_cut hca, hab]; simp
      · simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
        rw [memRegion_zero, ← hsp, ← h14, ← h15]
        xsep hm
      · lia
    ·
      have hja : BitVec.setWidth 16 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2)
          0#32)).toNat 0#32 >>> 16) = 0#16 := by assumption
      have hca : lbrCut x.st a 0 = true := by
        have := hcta; rw [hja, hav] at this; simpa using this.symm
      clear hja
      have hne : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 ==
          x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32) = false := by assumption
      have hab : (a == b) = false := by
        rw [beq_eq_false_iff_ne]; intro e
        have : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 := by
          rw [hw2', hw2t', e]
        rw [this] at hne; simp at hne
      clear hne
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | rfl | exact hdf)
        ⟨h_bx, h_bp, h12, h13, h14, h15⟩ Kept.intro hp10 hp11 ?_ ?_
      · rw [hmod]; simp only [goModel]; rw [hd0, hdm, dm_cut hca, hab]; rfl
      · simp only [GoCells]
        rw [← hsp, ← h14, ← h15]
        xsep hm
    ·
      xend
      exact out_exh (n := n + 1) h14 h15 hdf hkept (any_of (by xent) hm)
    ·
      have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
        have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        exact h
      have hlo : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by lia
      have hsN := s.regs.rsp.toBitVec.isLt
      have hsa32 : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
        rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact StackArea.below hsa (by lia)
      have hst0 : StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8#64) := StackArea.guard hsa32 (by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      obtain ⟨hr24, hw24⟩ := StackArea.guard (slack := 24) hsa (by lia)
      rw [split32' (T := s.regs.rsp.toBitVec) (by lia)]
      xrun hk
      xcallHe hrec with x (frame := F)
      case hd => decide
      case hmem =>
        simp only [go0Below, goBelow, goC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, e32]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      case hdf => exact hdf
      case hargs =>
        simp only [go0Below, goBelow, goC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨⟨⟨hok, hlim, hbx, hbp, htop, hda', hdb', hd, hcs⟩, by rw [hav]; lia⟩, hd0, by rw [hav]; exact hfta⟩
      case hacc =>
        simp only [go0Below, goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hrB, hrS, hrA, hsa32⟩
      case hstk => exact hst0
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          any_of (by xent) hm'⟩))
      case hret =>
        intro s' hres
        obtain ⟨hres, hr10, hr11⟩ := hres
        simp only [go0Below, goBelow, goC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64] at hres
        rw [hav, hbv, hd0] at hres
        simp only [go0Below, goBelow, goC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          sepConj_assoc]
        xrun hk
        ·
          have hbt := b_of_nz' hres ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
          xcut .app_f
          · refine ⟨At.tailL hAt0 hr10 hr11 rfl rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf.symm) hde hdt hd hn
              rfl, hd0, hft, hc, f, a, g, b, hv, hvt, ?_⟩
            simp only [goModel]; rw [hd0, hdm, hbt]; simp
          · simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
            rw [memRegion_zero, ← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by lia)]
            try simp only [e32] at hm
            xsep hm
          · show 3 * s.regs.rdi.toBitVec.toNat < 3 * s.regs.rdi.toBitVec.toNat + 1
            lia
        ·
          have hbf := b_of_z' hres ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
          xend
          refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | rfl | exact hdf)
            ⟨h_bx, h_bp, h12, h13, h14, h15⟩ Kept.intro (hr10.trans hp10) (hr11.trans hp11) ?_ ?_
          · rw [hres, hbf, hmod]; simp only [goModel]; rw [hd0, hdm, hbf]; rfl
          · simp only [GoCells]
            rw [← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by lia)]
            try simp only [e32] at hm
            xsep hm
  ·
    rename_i htg1
    rw [hav] at htg1
    have h1v : tagOf (.e va) = 1 := app_tag1 ((tag32u x.img.us a).trans htaga) htg1
    clear htg1
    obtain ⟨i, rfl⟩ : ∃ i, va = .bvar i := by cases va <;> simp [tagOf] at h1v ⊢
    have hnca : lbrCut x.st a 0 = false := bvar_not_cut0 hok hva
    have hi16 : i < 2 ^ 16 := bvar_fits hok hva
    have hW : u64At x.img.us (a + 2) = BitVec.ofNat 64 i := hfla
    have hWn : (u64At x.img.us (a + 2)).toNat = i := by rw [hW, BitVec.toNat_ofNat]; lia
    have hjN : (u64At x.img.us ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat +
        2)).toNat = i := by
      rw [hav, hWn]
    have hJk : i < x.cs.length := by have := fits_bvar hok.wf hva hfta (Nat.zero_le i); lia
    have hlen : x.cs.length < 2 ^ 62 := by have := x.top.isLt; lia
    have htopN : (x.top - BitVec.ofNat 64 (4 * x.cs.length)).toNat + 4 * x.cs.length = x.top.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hbxN : s.regs.r10.toBitVec.toNat = x.top.toNat := by rw [hbx]
    obtain ⟨P, hPdef⟩ : ∃ P, x.cs.length - 1 - i = P := ⟨_, rfl⟩
    have hPn : P < x.cs.length := by lia
    have hmemP : x.cs.getD P 0#32 ∈ x.cs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPn, Option.getD_some]; exact List.getElem_mem hPn
    have hrdiN : (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat = (x.cs.getD P 0#32).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.cs.getD P 0#32).isLt; lia)]
    have hA : ∀ h', x.args[x.cs.length - 1 - (i - 0)]'h' = (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat := by
      intro h'; rw [hrdiN, ← args_getElem hPn (by lia)]; simp only [Nat.sub_zero, hPdef]
    have hj3 : i - 0 < x.cs.length ∧ i - 0 < x.cs.length ∧ x.cs.length ≤ x.args.size := by lia
    have hcw : lbrCut x.st (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat 0 = true := by rw [hrdiN]; exact hft.1 _ hmemP
    have hwb : ((BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat == b) =
        (x.cs.getD P 0#32 == x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32) := by
      rw [← hbv, app_beq32]
    have hcnd : domMatchGo x.st x.args x.cs.length x.cs.length a 0 b = (x.cs.getD P 0#32 == x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32) := by
      rw [dm_bvar hnca hva, dif_pos hj3]
      simp only [hA]
      rw [if_pos (by simp only [hcw, Bool.or_true]), hwb]
    have hJn : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; lia
    have hJB : u64At x.img.us ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2) =
        BitVec.ofNat 64 i := BitVec.eq_of_toNat_eq (by rw [hjN, hJn])
    have hN : (-(BitVec.ofNat 64 i)).toNat = (2 ^ 64 - i) % 2 ^ 64 := by rw [BitVec.toNat_neg, hJn]
    xstep 1
    rw [hJB]
    xstep 1
    xstep 1
    rw [hbx, off_neg x.top _ hJn hJk htop, hPdef]
    clear hN
    xrun hk
    ·
      rename_i heq
      have heq' : (x.cs.getD P 0#32 == x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32) = true := by
        first | (rw [heq]; simp) | (rw [← heq]; simp)
      clear heq
      xcut .app_f
      · refine ⟨At.tailL hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hn rfl, hd0, hft, hc, f, a, g, b,
          hv, hvt, ?_⟩
        simp only [goModel]
        rw [hd0, hdm, hcnd, heq']; simp
      · simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
        rw [memRegion_zero, ← hsp, ← h14, ← h15]
        xsep hm
      · lia
    ·
      rename_i hne _
      have hne' : (x.cs.getD P 0#32 == x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32) = false := by
        rw [beq_eq_false_iff_ne]; intro e; rw [e] at hne; simp at hne
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | rfl | exact hdf)
        ⟨h_bx, h_bp, h12, h13, h14, h15⟩ Kept.intro hp10 hp11 ?_ ?_
      · rw [hmod]; simp only [goModel]
        rw [hd0, hdm, hcnd, hne']; rfl
      · simp only [GoCells]
        rw [← hsp, ← h14, ← h15]
        xsep hm

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
