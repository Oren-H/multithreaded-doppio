import ConLecheX86.Hand.Prove.F7.DomMatch.GoBvar
import ConLecheX86.Hand.Prove.F7.DomMatch.GoLet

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
/-- Two 32-bit units compared as handles. -/
theorem app_beq32 (X Y : BitVec 32) :
    ((BitVec.setWidth 64 X).toNat == (BitVec.setWidth 64 Y).toNat) = (X == Y) := by
  have hX := X.isLt; have hY := Y.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun e => BitVec.eq_of_toNat_eq e, fun e => e ▸ rfl⟩

omit [XHost] in
/-- A tag byte equal to `1` is the tag `1`. -/
theorem app_tag1 {Y : BitVec 32} {c : Nat} (hX : (BitVec.setWidth 32 (BitVec.setWidth 8 Y)).toNat = c)
    (h : BitVec.setWidth 8 Y = 1#8) : c = 1 := by
  rw [h] at hX; rw [← hX]; rfl

set_option maxHeartbeats 20000000 in
theorem r_app {k : Nat} (hk : XInfixAt codeG k) (n : Nat)
    (hrec : (goBelow n).Meets 0 (Kraken.Labels.label! "dom_match_go")) (x : GoA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts (n + 1) x R ra t).Region ((goBelow (n + 1)).Outcome 0 x R ra t) .app := by
  xenter hk
  obtain ⟨hAt, ⟨hg, hc⟩, f, a, g, b, hv, hvt⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB, hrS, hrA, hsa,
    hstk, hmod, hp10, hp11⟩ := hAt
  obtain ⟨-, hfl, -, hu, h32⟩ := live_facts2 hok hv
  obtain ⟨-, hflt, -, hut, h32t⟩ := live_facts2 hok hvt
  simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at hu hut
  obtain ⟨hf0, ha0, hdf', hda⟩ := kids_of_decodeE hde hv
  obtain ⟨-, -, hdg, hdb⟩ := kids_of_decodeE hdt hvt
  have hf : @LT.lt Nat instLTNat f s.regs.rdi.toBitVec.toNat := hf0
  have ha : @LT.lt Nat instLTNat a s.regs.rdi.toBitVec.toNat := ha0
  clear hf0 ha0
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
  have hdm := dm_app (args := x.args) (n := x.cs.length) (k := x.cs.length) hc hv hvt hf ha
  obtain ⟨va, hva⟩ := view_of_decodeE hda
  have hva' : x.st.viewE? (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat =
      some va := by rw [hav]; exact hva
  have hcta := cut_test hok hva' s.regs.rdx.toBitVec hd
  obtain ⟨htaga, hfla, h1a, h2a, h32a⟩ := live_facts2 hok hva
  have hla : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat <
      x.img.us.length := by rw [hav]; omega
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  have hAt0 : At (n + 1) x t s := ⟨hsp, hsv, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn,
    hrB, hrS, hrA, hsa, hstk, hmod, hp10, hp11⟩
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hlo : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hsN := s.regs.rsp.toBitVec.isLt
  have hsa32 : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by bv_omega]
    exact StackArea.below hsa (by omega)
  have hst0 : StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8#64) := StackArea.guard hsa32 (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  obtain ⟨hr24, hw24⟩ := StackArea.guard (slack := 24) hsa (by omega)
  have e32 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
  rw [← h14, ← h15, ← hsp, memRegion_zero, split32' (T := s.regs.rsp.toBitVec) (by omega)]
  have hsz := args_size x
  xstep 4
  xstep 1
  xstep 1
  ·
    rename_i hja
    rw [hcta, hav] at hja
    have hca : lbrCut x.st a s.regs.rdx.toBitVec.toNat = true := by simpa using hja
    clear hja
    xrun hk
    ·
      rename_i heq
      have hab : a = b := by rw [← hav, ← hbv, heq]
      clear heq
      xcut .app_f
      · refine ⟨At.tailL hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hn rfl, ⟨hg, hc⟩, f, a, g, b, hv, hvt, ?_⟩
        simp only [goModel]; rw [hdm, dm_cut hca, hab]; simp
      · simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
        rw [memRegion_zero, ← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by omega)]
        try simp only [e32] at hm
        xsep hm
      · omega
    ·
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
      · rw [hmod]; simp only [goModel]; rw [hdm, dm_cut hca, hab]; rfl
      · simp only [GoCells]
        rw [← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by omega)]
        try simp only [e32] at hm
        xsep hm
  ·
    rename_i hja
    rw [hcta, hav] at hja
    have hnca : lbrCut x.st a s.regs.rdx.toBitVec.toNat = false := by simpa using hja
    clear hja
    have hda' : (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat).isSome := by
      rw [hav]; exact hda
    have hdb' : (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat).isSome := by
      rw [hbv]; exact hdb
    xrun hk
    ·
      rename_i htg1 hjk
      rw [hav] at htg1
      have h1v : tagOf (.e va) = 1 := app_tag1 ((tag32u x.img.us a).trans htaga) htg1
      clear htg1
      obtain ⟨i, rfl⟩ : ∃ i, va = .bvar i := by cases va <;> simp [tagOf] at h1v ⊢
      have hid : s.regs.rdx.toBitVec.toNat ≤ i := ConLecheX86.Link.not_cut_bvar hok.wf hva hnca hd
      have hi16 : i < 2 ^ 16 := bvar_fits hok hva
      have hW : u64At x.img.us (a + 2) = BitVec.ofNat 64 i := hfla
      have hWn : (u64At x.img.us (a + 2)).toNat = i := by rw [hW, BitVec.toNat_ofNat]; omega
      have hjN : (u64At x.img.us ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2) -
          s.regs.rdx.toBitVec).toNat = i - s.regs.rdx.toBitVec.toNat := by
        rw [hav, BitVec.toNat_sub, hWn]; omega
      have hlen : x.cs.length < 2 ^ 62 := by have := x.top.isLt; omega
      have htopN : (x.top - BitVec.ofNat 64 (4 * x.cs.length)).toNat + 4 * x.cs.length = x.top.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hbxN : s.regs.r10.toBitVec.toNat = x.top.toNat := by rw [hbx]
      obtain ⟨J, hJdef⟩ : ∃ J, i - s.regs.rdx.toBitVec.toNat = J := ⟨_, rfl⟩
      rw [hJdef] at hjN
      have hJk : J < x.cs.length := by
        simp only [BitVec.ult, decide_eq_true_eq, hjN, hbp] at hjk; exact hjk
      obtain ⟨P, hPdef⟩ : ∃ P, x.cs.length - 1 - J = P := ⟨_, rfl⟩
      have hPn : P < x.cs.length := by omega
      have hmemP : x.cs.getD P 0#32 ∈ x.cs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPn, Option.getD_some]; exact List.getElem_mem hPn
      obtain ⟨vw, hvw⟩ := view_of_decodeE (hcs _ hmemP)
      obtain ⟨htagw, hflw, h1w, h2w, h32w⟩ := live_facts2 hok hvw
      have hwlen : (x.cs.getD P 0#32).toNat < x.img.us.length := by
        have := Node.units_pos (Node.e vw); omega
      have hrdiN : (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat = (x.cs.getD P 0#32).toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.cs.getD P 0#32).isLt; omega)]
      have hwlen' : (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat < x.img.us.length := by rw [hrdiN]; exact hwlen
      have hvw' : x.st.viewE? (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat = some vw := by rw [hrdiN]; exact hvw
      have hctw := cut_test hok hvw' s.regs.rdx.toBitVec hd
      have hA : ∀ h', x.args[x.cs.length - 1 - (i - s.regs.rdx.toBitVec.toNat)]'h' =
          (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat := by
        intro h'; rw [hrdiN, ← args_getElem hPn (by omega)]; simp only [hJdef, hPdef]
      have hj3 : i - s.regs.rdx.toBitVec.toNat < x.cs.length ∧ i - s.regs.rdx.toBitVec.toNat < x.cs.length ∧
          x.cs.length ≤ x.args.size := by omega
      have hcnd : domMatchGo x.st x.args x.cs.length x.cs.length a s.regs.rdx.toBitVec.toNat b =
          if i - s.regs.rdx.toBitVec.toNat = 0 ||
              lbrCut x.st (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat s.regs.rdx.toBitVec.toNat then
            (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat == b
          else false := by
        rw [dm_bvar hnca hva, dif_pos hj3]
        simp only [hA]
      have hwb : ((BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat == b) =
          (x.cs.getD P 0#32 == x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32) := by
        rw [← hbv, app_beq32]
      have hJn : (BitVec.ofNat 64 J).toNat = J := by rw [BitVec.toNat_ofNat]; omega
      have hJB : u64At x.img.us ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2) -
          s.regs.rdx.toBitVec = BitVec.ofNat 64 J := BitVec.eq_of_toNat_eq (by rw [hjN, hJn])
      rw [hJB]
      have hN : (-(BitVec.ofNat 64 J)).toNat = (2 ^ 64 - J) % 2 ^ 64 := by rw [BitVec.toNat_neg, hJn]
      xstep 1
      rw [hbx, off_neg x.top _ hJn hJk htop, hPdef]
      clear hN
      xstep 1
      ·
        rename_i h0
        have hJ0 : J = 0 := by
          have h0' : BitVec.ofNat 64 J = 0#64 := by
            first | exact h0 | exact BitVec.neg_eq_zero_iff.mp h0 | simpa using h0
          have h := congrArg BitVec.toNat h0'; rw [hJn] at h; simpa using h
        clear h0
        xrun hk
        ·
          rename_i heq
          have heq' : (x.cs.getD P 0#32 == x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32) = true := by
            first | (rw [heq]; simp) | (rw [← heq]; simp)
          clear heq
          xcut .app_f
          · refine ⟨At.tailL hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hn rfl, ⟨hg, hc⟩, f, a, g, b, hv, hvt, ?_⟩
            simp only [goModel]
            rw [hdm, hcnd, if_pos (by simp only [hJdef, hJ0, decide_true, Bool.true_or]), hwb, heq']; simp
          · simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
            rw [memRegion_zero, ← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by omega)]
            try simp only [e32] at hm
            xsep hm
          · omega
        ·
          rename_i hne _
          have hne' : (x.cs.getD P 0#32 == x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32) = false := by
            rw [beq_eq_false_iff_ne]; intro e; rw [e] at hne; simp at hne
          xend
          refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | rfl | exact hdf)
            ⟨h_bx, h_bp, h12, h13, h14, h15⟩ Kept.intro hp10 hp11 ?_ ?_
          · rw [hmod]; simp only [goModel]
            rw [hdm, hcnd, if_pos (by simp only [hJdef, hJ0, decide_true, Bool.true_or]), hwb, hne']; rfl
          · simp only [GoCells]
            rw [← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by omega)]
            try simp only [e32] at hm
            xsep hm
      ·
        rename_i h0
        have hJ0 : J ≠ 0 := by
          intro e; rw [e] at h0; simp at h0
        clear h0
        xrun hk
        ·
          have hnc : lbrCut x.st (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat s.regs.rdx.toBitVec.toNat = false := by
            have h := ‹s.regs.rdx.toBitVec.ult _ = true›; rw [hctw] at h; simpa using h
          xend
          refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | rfl | exact hdf)
            ⟨h_bx, h_bp, h12, h13, h14, h15⟩ Kept.intro hp10 hp11 ?_ ?_
          · rw [hmod]; simp only [goModel]
            rw [hdm, hcnd, if_neg (by simp only [hJdef, hnc, Bool.or_false, decide_eq_true_eq]; exact hJ0)]; rfl
          · simp only [GoCells]
            rw [← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by omega)]
            try simp only [e32] at hm
            xsep hm
        ·
          have hcw : lbrCut x.st (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat s.regs.rdx.toBitVec.toNat = true := by
            have h := ‹s.regs.rdx.toBitVec.ult _ = false›; rw [hctw] at h; simpa using h
          rename_i heq
          have heq' : (x.cs.getD P 0#32 == x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32) = true := by
            first | (rw [heq]; simp) | (rw [← heq]; simp)
          clear heq
          xcut .app_f
          · refine ⟨At.tailL hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hde hdt hd hn rfl, ⟨hg, hc⟩, f, a, g, b, hv, hvt, ?_⟩
            simp only [goModel]
            rw [hdm, hcnd, if_pos (by simp only [hcw, Bool.or_true]), hwb, heq']; simp
          · simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
            rw [memRegion_zero, ← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by omega)]
            try simp only [e32] at hm
            xsep hm
          · omega
        ·
          have hcw : lbrCut x.st (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat s.regs.rdx.toBitVec.toNat = true := by
            have h := ‹s.regs.rdx.toBitVec.ult _ = false›; rw [hctw] at h; simpa using h
          rename_i hne _
          have hne' : (x.cs.getD P 0#32 == x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32) = false := by
            rw [beq_eq_false_iff_ne]; intro e; rw [e] at hne; simp at hne
          xend
          refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | rfl | exact hdf)
            ⟨h_bx, h_bp, h12, h13, h14, h15⟩ Kept.intro hp10 hp11 ?_ ?_
          · rw [hmod]; simp only [goModel]
            rw [hdm, hcnd, if_pos (by simp only [hcw, Bool.or_true]), hwb, hne']; rfl
          · simp only [GoCells]
            rw [← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by omega)]
            try simp only [e32] at hm
            xsep hm
    ·
      xcallHe hrec with x (frame := F)
      case hd => decide
      case hmem =>
        simp only [goBelow, goC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, e32]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      case hdf => exact hdf
      case hargs =>
        simp only [goBelow, goC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨hok, hlim, hbx, hbp, htop, hda', hdb', hd, hcs⟩, by rw [hav]; omega⟩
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
        simp only [goBelow, goC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres
        rw [hav, hbv] at hres
        simp only [goBelow, goC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc]
        xrun hk
        ·
          have hbt := b_of_nz' hres ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
          xcut .app_f
          · refine ⟨At.tailL hAt0 hr10 hr11 rfl rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf.symm) hde hdt hd hn rfl,
              ⟨hg, hc⟩, f, a, g, b, hv, hvt, ?_⟩
            simp only [goModel]; rw [hdm, hbt]; simp
          · simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
            rw [memRegion_zero, ← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by omega)]
            try simp only [e32] at hm
            xsep hm
          · show 3 * s.regs.rdi.toBitVec.toNat < 3 * s.regs.rdi.toBitVec.toNat + 1
            omega
        ·
          have hbf := b_of_z' hres ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
          xend
          refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | rfl | exact hdf)
            ⟨h_bx, h_bp, h12, h13, h14, h15⟩ Kept.intro (hr10.trans hp10) (hr11.trans hp11) ?_ ?_
          · rw [hres, hbf, hmod]; simp only [goModel]; rw [hdm, hbf]; rfl
          · simp only [GoCells]
            rw [← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by omega)]
            try simp only [e32] at hm
            xsep hm
    ·
      rename_i htg1 hjk _
      rw [hav] at htg1
      have h1v : tagOf (.e va) = 1 := app_tag1 ((tag32u x.img.us a).trans htaga) htg1
      clear htg1
      obtain ⟨i, rfl⟩ : ∃ i, va = .bvar i := by cases va <;> simp [tagOf] at h1v ⊢
      have hid : s.regs.rdx.toBitVec.toNat ≤ i := ConLecheX86.Link.not_cut_bvar hok.wf hva hnca hd
      have hi16 : i < 2 ^ 16 := bvar_fits hok hva
      have hW : u64At x.img.us (a + 2) = BitVec.ofNat 64 i := hfla
      have hWn : (u64At x.img.us (a + 2)).toNat = i := by rw [hW, BitVec.toNat_ofNat]; omega
      have hjN : (u64At x.img.us ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2) -
          s.regs.rdx.toBitVec).toNat = i - s.regs.rdx.toBitVec.toNat := by
        rw [hav, BitVec.toNat_sub, hWn]; omega
      have hlen : x.cs.length < 2 ^ 62 := by have := x.top.isLt; omega
      have htopN : (x.top - BitVec.ofNat 64 (4 * x.cs.length)).toNat + 4 * x.cs.length = x.top.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hbxN : s.regs.r10.toBitVec.toNat = x.top.toNat := by rw [hbx]
      have hJk : ¬ (i - s.regs.rdx.toBitVec.toNat < x.cs.length) := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hjN, hbp] at hjk; exact hjk
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | rfl | exact hdf)
        ⟨h_bx, h_bp, h12, h13, h14, h15⟩ Kept.intro hp10 hp11 ?_ ?_
      · rw [hmod]; simp only [goModel]; rw [hdm, dm_bvar hnca hva, dif_neg (by omega)]; rfl
      · simp only [GoCells]
        rw [← hsp, ← h14, ← h15, split32' (T := s.regs.rsp.toBitVec) (by omega)]
        try simp only [e32] at hm
        xsep hm

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
