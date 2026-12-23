import ConLecheX86.Hand.Prove.F7.DomMatch.GoEntry
import ConLecheX86.M3a.InstRevLink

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
/-- The cursor's address `top - 4 (j + 1)` (`movl -4(%r10,%rcx,4)` with `rcx = -j`) is entry `n - 1 - j` of the
range at `top - 4 n`. -/
theorem off_neg (top J : BitVec 64) {n j : Nat} (hJ : J.toNat = j) (hj : j < n) (ht : 4 * n ≤ top.toNat) :
    (top + -J * 4#64 - 4#64 - (top - BitVec.ofNat 64 (4 * n))).toNat / 4 = n - 1 - j := by
  have hn := top.isLt
  have hA : (J * 4#64).toNat = 4 * j := by
    rw [BitVec.toNat_mul, hJ, BitVec.toNat_ofNat]; omega
  have e : top + -J * 4#64 - 4#64 - (top - BitVec.ofNat 64 (4 * n)) = BitVec.ofNat 64 (4 * (n - 1 - j)) := by
    rw [BitVec.neg_mul]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg, hA, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHost] in
/-- A bound variable fits the 16-bit range field. -/
theorem bvar_fits {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h j : Nat}
    (hv : st.viewE? h = some (.bvar j)) : j < 2 ^ 16 := by
  have hn := ConLecheX86.Prove.F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have := hok.wf.fits h ent hent
  rw [hev] at this
  simpa [Node.fits] using this

omit [XHost] in
/-- The range entry `P` as the model's argument. -/
theorem args_getElem {x : GoA} {P : Nat} (hP : P < x.cs.length) (hP' : P < x.args.size) :
    x.args[P]'hP' = (x.cs.getD P 0#32).toNat := by
  simp only [GoA.args, List.getElem_toArray, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hP, Option.getD_some]

omit [XHost] in
theorem args_size (x : GoA) : x.args.size = x.cs.length := by
  simp only [GoA.args, List.size_toArray, List.length_map]

omit [XHost] in
/-- `cmpl %esi, %eax; movl $0, %eax; sete %al` with a 32-bit entry in `eax`. -/
theorem sete_eq32 {a : BitVec 32} {b : BitVec 64} (hb : b.toNat < 2 ^ 32) :
    ((0#64).replaceLow (BitVec.ofNat 8 (a == BitVec.setWidth 32 b).toNat)).toNat = (a.toNat == b.toNat).toNat := by
  have ha : (BitVec.setWidth 64 a).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_setWidth]; have := a.isLt; omega
  have e := sete_eq ha hb
  rw [show BitVec.setWidth 32 (BitVec.setWidth 64 a) = a from
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; have := a.isLt; omega)] at e
  rw [e, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := a.isLt; omega)]

set_option maxHeartbeats 4000000 in
theorem r_bvar {k : Nat} (hk : XInfixAt codeG k) (n : Nat) (x : GoA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .bvar := by
  xenter hk
  obtain ⟨hAt, ⟨hg, hc⟩, i, hv⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB, hrS, hrA, hsa,
    hstk, hmod, hp10, hp11⟩ := hAt
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; simpa using this
  obtain ⟨vt, hvt⟩ := view_of_decodeE hdt
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  obtain ⟨htagt, hflt, h1t, h2t, h32t⟩ := live_facts2 hok hvt
  have hid : s.regs.rdx.toBitVec.toNat ≤ i := ConLecheX86.Link.not_cut_bvar hok.wf hv hc hd
  have hi16 : i < 2 ^ 16 := bvar_fits hok hv
  have hW : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := hfl
  have hWn : (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat = i := by
    rw [hW, BitVec.toNat_ofNat]; omega
  have hw1 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.img.us.length := by
    have hu : (Node.e (NodeE.bvar i)).units = 6 := rfl
    rw [hu] at h2; omega
  have hjN : (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rdx.toBitVec).toNat =
      i - s.regs.rdx.toBitVec.toNat := by
    rw [BitVec.toNat_sub, hWn]; omega
  have hlen : x.cs.length < 2 ^ 62 := by have := x.top.isLt; omega
  have htopN : (x.top - BitVec.ofNat 64 (4 * x.cs.length)).toNat + 4 * x.cs.length = x.top.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hbxN : s.regs.r10.toBitVec.toNat = x.top.toNat := by rw [hbx]
  have hret : ∀ {st : MachineData}, st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false →
      Kraken.X64.SysV.SavedRegs t st → st.regs.r10 = t.regs.r10 → st.regs.r11 = t.regs.r11 →
      st.regs.rax.toBitVec.toNat = (goModel x s).toNat →
      st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R) →
      (goBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := fun a b c p q d e =>
    go_ret a b c Kept.intro p q (by rw [hmod]; exact d) e
  have hmem_ret : ∀ {m : DataMem}, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R →
      m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R) := by
    intro m hm
    simp only [GoCells]
    rw [hsp, h14, h15] at hm
    xsep hm
  have hsv : Kraken.X64.SysV.SavedRegs t s := ⟨h_bx, h_bp, h12, h13, h14, h15⟩
  have hsz := args_size x
  xstep 5
  ·
    rename_i hjk
    have hJk : ¬ (i - s.regs.rdx.toBitVec.toNat < x.cs.length) := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hjN, hbp] at hjk; exact hjk
    xrun hk
    xend
    refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
    simp only [goModel]; rw [dm_bvar hc hv, dif_neg (by omega)]; rfl
  · rename_i hjk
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
    have hN : (-(u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rdx.toBitVec)).toNat =
        (2 ^ 64 - J) % 2 ^ 64 := by
      rw [BitVec.toNat_neg, hjN]
    have hJB : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rdx.toBitVec = BitVec.ofNat 64 J := by
      apply BitVec.eq_of_toNat_eq; rw [hjN, BitVec.toNat_ofNat]; omega
    have hvw' : x.st.viewE? (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat = some vw := by rw [hrdiN]; exact hvw
    have hctw := cut_test hok hvw' s.regs.rdx.toBitVec hd
    have hA : ∀ h', x.args[x.cs.length - 1 - (i - s.regs.rdx.toBitVec.toNat)]'h' =
        (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat := by
      intro h'; rw [hrdiN, ← args_getElem hPn (by omega)]; simp only [hJdef, hPdef]
    have hw32 : (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat < 2 ^ 32 := by
      rw [hrdiN]; exact (x.cs.getD P 0#32).isLt
    have hj3 : i - s.regs.rdx.toBitVec.toNat < x.cs.length ∧ i - s.regs.rdx.toBitVec.toNat < x.cs.length ∧
        x.cs.length ≤ x.args.size := by omega
    have hcnd : domMatchGo x.st x.args x.cs.length x.cs.length s.regs.rdi.toBitVec.toNat
        s.regs.rdx.toBitVec.toNat s.regs.rsi.toBitVec.toNat =
        if i - s.regs.rdx.toBitVec.toNat = 0 ||
            lbrCut x.st (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat s.regs.rdx.toBitVec.toNat then
          (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat == s.regs.rsi.toBitVec.toNat
        else false := by
      rw [dm_bvar hc hv, dif_pos hj3]
      simp only [hA]
    xstep 2
    rw [hbx, off_neg x.top _ hjN hJk htop, hPdef]
    clear hN
    xstep 1
    ·
      rename_i h0
      have hJ0 : J = 0 := by
        have h0' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rdx.toBitVec = 0#64 := by
          first | exact h0 | exact BitVec.neg_eq_zero_iff.mp h0 | simpa using h0
        rw [h0'] at hjN; simp at hjN; omega
      xrun hk
      xend
      refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
      rw [sete_eq32 h32t]
      simp only [goModel]; rw [hcnd, if_pos (by simp only [hJdef, hJ0, decide_true, Bool.true_or]), hrdiN]
    · rename_i h0
      have hJ0 : J ≠ 0 := by
        intro e; rw [e] at hJB; rw [hJB] at h0; simp at h0
      xrun hk
      ·
        have hnc : lbrCut x.st (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat s.regs.rdx.toBitVec.toNat = false := by
          have h := ‹s.regs.rdx.toBitVec.ult _ = true›; rw [hctw] at h; simpa using h
        xend
        refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
        simp only [goModel]
        rw [hcnd, if_neg (by simp only [hJdef, hnc, Bool.or_false, decide_eq_true_eq]; exact hJ0)]
        rfl
      ·
        have hcw : lbrCut x.st (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat s.regs.rdx.toBitVec.toNat = true := by
          have h := ‹s.regs.rdx.toBitVec.ult _ = false›; rw [hctw] at h; simpa using h
        xend
        refine hret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (hmem_ret hm)
        rw [sete_eq32 h32t]
        simp only [goModel]; rw [hcnd, if_pos (by simp only [hcw, Bool.or_true]), hrdiN]

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
