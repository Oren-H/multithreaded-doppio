import ConLecheX86.F2.Prove.Nat.NatEntries
import ConLecheX86.F2.Prove.Nat.Make
import ConLecheX86.F2.Prove.Nat.BigLend
import ConLecheX86.F2.Prove.Nat.FromDecCode
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.Prove.Nat.FromDec
import X86WP.Loop.Tactic
import X86WP.Rules.Gap.Stack

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.FromDec

open ConLecheX86 ConLecheX86.F2.Prove.Nat.Node
open ConLecheX86.Prove.Nat.Node (LimbCells Digits maxNat)
open ConLecheX86.Prove.Nat.FromDec (dv sl Bs bs_length bs_get byte_at Cut frameTop FrameOK any_base any_step peel
  frame_of_entry with_rd ult_false ult_true toNat_ofNat_lt ofNat_sub_ofNat add_ofNat_succ canon_nil acc_step dv_bound
  mul_fit chunk_val take_split dv_step dv_sl_lt dv_of_zeros sl_full sl_succ sl_length take_sl sl_self sl_digits
  zeros_succ dv_zeros dv_lt dv_append dv_snoc dv_nil dv_cons lt_2_64_of_19)

variable [XHost]

/-- The facts of the ghosts that hold at every cut. -/
def Facts (x : DecArgs) : Prop :=
  GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ Digits x.ds ∧ x.ds.length < 2 ^ 64 ∧ x.lsp.length < 2 ^ 53

/-- The caller's memory at a cut: the store's cells, the limb space holding `l`, the digits. -/
abbrev body (x : DecArgs) (t : MachineData) (l : List (BitVec 64)) : SepProp :=
  (((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
      LitCell t.regs.r14.toBitVec x.lr) ∗
    (((t.regs.r14.toBitVec + 712#64) ↦₆₄ x.L) ∗
      ((t.regs.r14.toBitVec + 720#64) ↦₆₄ BitVec.ofNat 64 x.lsp.length) ∗ (x.L ↦₆₄* l))) ∗
  (t.regs.rdi.toBitVec ↦ᵣ Bs x.ds)

/-- The register facts every cut after the pushes holds. -/
def Base (dg : Nat) (x : DecArgs) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  Facts x ∧ fromDecC.acc x t ∧ FrameOK dg s.regs.rsp.toBitVec

def cuts (dg : Nat) (x : DecArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "nat_from_dec" | .zeros .. => "nat_from_dec__zeros" | .digit .. => "nat_from_dec__digit"
    | .sdigit .. => "nat_from_dec__sdigit" | .mk => "nat_from_dec__mk"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ fromDecC.args x s ∧ fromDecC.acc x s ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) (dg + 32 + 8) ∧ s.regs.rdi = t.regs.rdi
    | .zeros i => fun s => Base dg x t s ∧ i ≤ x.ds.length ∧
        s.regs.rbx.toBitVec = t.regs.rdi.toBitVec + BitVec.ofNat 64 i ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.ds.length - i) ∧ (∀ d ∈ x.ds.take i, d.toNat = 48)
    | .digit j cs e l => fun s => Base dg x t s ∧ cs ≤ j ∧ j < e ∧ e ≤ x.ds.length ∧ e - cs ≤ 19 ∧
        (x.ds.length - e) % 19 = 0 ∧
        s.regs.rbx.toBitVec = t.regs.rdi.toBitVec + BitVec.ofNat 64 j ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 (e - j) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.ds.length - e) ∧
        s.regs.rax.toBitVec.toNat = dv (sl x.ds cs j) ∧
        s.regs.r12.toBitVec.toNat ≤ x.lsp.length ∧ l.length = x.lsp.length ∧
        natOfWords (l.take s.regs.r12.toBitVec.toNat) = dv (x.ds.take cs) ∧
        Canonical (l.take s.regs.r12.toBitVec.toNat) ∧ (e - cs = 19 ∨ dv (x.ds.take cs) = 0)
    | .sdigit j cs => fun s => Base dg x t s ∧ cs ≤ j ∧ j < x.ds.length ∧ x.ds.length - cs ≤ 19 ∧
        s.regs.rbx.toBitVec = t.regs.rdi.toBitVec + BitVec.ofNat 64 j ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.ds.length - j) ∧
        s.regs.rax.toBitVec.toNat = dv (sl x.ds cs j) ∧ (∀ d ∈ x.ds.take cs, d.toNat = 48)
    | .mk => fun s => Base dg x t s ∧ s.regs.rax.toBitVec.toNat = dv x.ds
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) (dg + 32) ∗ (fromDecC.pre x t.noMem ∗ R))
    | .digit _ _ _ l => fun s => SepProp.Satisfies (frameTop ra t s.regs.rsp.toBitVec ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        (body x t l ∗ R))
    | .zeros _ | .sdigit .. | .mk => fun s => SepProp.Satisfies (frameTop ra t s.regs.rsp.toBitVec ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        (body x t x.lsp ∗ R))
  meas
    | .entry => fun _ => x.ds.length + 2
    | .zeros i => fun _ => x.ds.length - i + 1
    | .digit j .. => fun _ => x.ds.length - j
    | .sdigit j _ => fun _ => x.ds.length - j
    | .mk => fun _ => 0

/-! ## The regions -/

theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Prove.Nat.FromDec.code k) (dg : Nat) (hdg : dg + 32 < 2 ^ 64) (x : DecArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (fromDecC.Outcome (dg + 32) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hlr, hdig, hsi, hl53⟩, hacc, hW, hdi⟩ := hpre
  have hacc' : fromDecC.acc x t := by
    simp only [fromDecC] at hacc ⊢
    rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2, ← hdi]; exact hacc
  have hn : x.ds.length < 2 ^ 64 := by rw [← hsi]; exact s.regs.rsi.toBitVec.isLt
  xrun hk
  xcut (.zeros 0)
  · refine ⟨⟨?_, ?_, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, ⟨hok, hlr, hdig, hn, hl53⟩,
      hacc', frame_of_entry hdg hW⟩, Nat.zero_le _, ?_, ?_, by simp⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 24#64
      rw [hsp]; bv_omega
    · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      bv_omega
    · rw [hdi]
    · show s.regs.rsi.toBitVec = BitVec.ofNat 64 (x.ds.length - 0)
      rw [Nat.sub_zero, ← hsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [peel _ dg (by omega)] at hm
    rw [hsaved.1, hsaved.2.1, hsaved.2.2.1, hsp] at hm
    simp only [fromDecC, EntryCells, LimbCells, MachineData.noMem] at hm
    xnorm_at hm
    simp only [frameTop, body]
    rw [hsp]
    xnormt
    xsep hm
  · show x.ds.length - 0 + 1 < x.ds.length + 2
    omega

/-- The caller's part of the post: the maker's post, the limb space with any words of the same length, the
digits. -/
theorem made_post_intro (x : DecArgs) (t s : MachineData) (l : List (BitVec 64)) (hl : l.length = x.lsp.length)
    {p : Nat} (hp : litPad x.img (dv x.ds) s = p) :
    ((GenMadePost2 (x.st.mkNatLitC2 (dv x.ds)) x.img x.g [2] p t s ∗ LitCell t.regs.r14.toBitVec x.lr) ∗
      (((t.regs.r14.toBitVec + 712#64) ↦₆₄ x.L) ∗
        ((t.regs.r14.toBitVec + 720#64) ↦₆₄ BitVec.ofNat 64 x.lsp.length) ∗ (x.L ↦₆₄* l))) ∗
      (t.regs.rdi.toBitVec ↦ᵣ Bs x.ds) ⊢ fromDecC.post x t s := by
  subst hp
  simp only [fromDecC, MadePost, LimbCells]
  refine SepProp.sepConj_mono_left (SepProp.sepConj_mono_right ?_)
  refine X86WP.Heap.Entails.sepExists_right l ?_
  rw [hl]
  exact SepProp.pure_intro rfl

/-- The end at a give-up: the contract's end, the caller's frame unchanged. -/
theorem fd_giveup {dg : Nat} {x : DecArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {P : SepProp}
    {a : Int64} (ha : ConLecheX86.Prove.Exit.GiveUp a)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    fromDecC.Outcome (dg + 32) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

theorem r_zeros {k : Nat} (hk : XInfixAt ConLecheX86.Prove.Nat.FromDec.code k) (dg : Nat) (_hdg : dg + 32 < 2 ^ 64) (x : DecArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts dg x R ra t).Region (fromDecC.Outcome (dg + 32) x R ra t) (.zeros i) := by
  xenter hk
  obtain ⟨hB, hin, hbx, hbp, hz⟩ := hpre
  have ⟨hsp, hal, h13, h14, h15, hdf, hkept, ⟨hok, hlr, hdig, hn, hl53⟩, hacc, hW, hG⟩ := hB
  have hrbp : s.regs.rbp.toBitVec.toNat = x.ds.length - i := by rw [hbp]; exact toNat_ofNat_lt (by omega)
  simp only [frameTop, body]
  xrun hk
  ·
    rename_i _ hne
    have hi : i < x.ds.length := by
      refine Nat.lt_of_le_of_ne hin fun h0 => ?_
      rw [h0, Nat.sub_self] at hbp
      simp [hbp] at hne
    have hrd : X86WP.RdOK s.regs.rbx.toBitVec 1 := by
      rw [hbx]; exact X86WP.RdOK.within hacc.2.2.2 (by rw [ConLecheX86.Prove.F1.off_toNat (by omega)]; omega)
    have hb := byte_at hi
    refine with_rd (L := Bs x.ds) i .W8 (by xent) (by simp only [Width.bytes, bs_length]; omega) hbx fun r0 => ?_
    xrun hk
    ·
      rename_i h48
      have hd : x.ds[i].toNat = 48 := by rw [← hb, h48]; rfl
      xcut (.zeros (i + 1))
      · refine ⟨hB, by omega, ?_, ?_, zeros_succ hi hz hd⟩
        · show s.regs.rbx.toBitVec + 1#64 = _
          rw [hbx, add_ofNat_succ]
        · show s.regs.rbp.toBitVec - 1#64 = _
          rw [hbp, show (1#64) = BitVec.ofNat 64 1 from rfl, ofNat_sub_ofNat (by omega) (by omega)]
          congr 1
      · simp only [frameTop, body]; xsep hm
      · show x.ds.length - (i + 1) + 1 < x.ds.length - i + 1; omega
    ·
      rename_i _ h19 _ _ _
      have h19' := ult_false h19
      rw [hrbp] at h19'
      xcut (.sdigit i i)
      · refine ⟨hB, Nat.le_refl _, hi, by simp only [BitVec.toNat_ofNat] at h19'; omega, hbx, hbp, ?_, hz⟩
        show (0#64).toNat = _
        rw [sl_self]; rfl
      · simp only [frameTop, body]; xsep hm
      · show x.ds.length - i < x.ds.length - i + 1; omega
    ·
      xend
      exact fd_giveup ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 hdf hkept hm
        (by repeat (first | exact any_base | refine any_step ?_))
    ·
      rename_i _ h19 h65 _ _ _ hm19 _ _
      have h19' := ult_true h19
      have h65' := ult_false h65
      rw [hrbp] at h19' h65' hm19
      simp only [BitVec.toNat_ofNat, Nat.zero_add] at h19' h65' hm19
      have hm0 : (x.ds.length - i) % 19 ≠ 0 := by
        intro h0; rw [h0] at hm19; simp at hm19
      xcut (.digit i i (i + (x.ds.length - i) % 19) x.lsp)
      · refine ⟨hB, Nat.le_refl _, by omega, by omega, by omega, by omega, hbx, ?_, ?_, ?_, ?_, rfl, ?_, canon_nil,
          Or.inr (dv_zeros _ hz)⟩
        · show BitVec.ofNat 64 ((0 + s.regs.rbp.toBitVec.toNat) % 19) = _
          rw [hrbp]; congr 1; omega
        · show s.regs.rbp.toBitVec - BitVec.ofNat 64 ((0 + s.regs.rbp.toBitVec.toNat) % 19) = _
          rw [hrbp, hbp, ofNat_sub_ofNat (by omega) (by omega)]; congr 1; omega
        · show (0#64).toNat = _
          rw [sl_self]; rfl
        · show (0#64).toNat ≤ _; simp
        · show natOfWords (x.lsp.take (0#64).toNat) = _
          rw [dv_zeros _ hz]; simp
      · simp only [frameTop, body]; xsep hm
      · show x.ds.length - i < x.ds.length - i + 1; omega
    ·
      rename_i _ h19 h65 _ _ _ hm19 _ _
      have h19' := ult_true h19
      have h65' := ult_false h65
      rw [hrbp] at h19' h65'
      simp only [BitVec.toNat_ofNat] at h19' h65'
      have hm0 : (x.ds.length - i) % 19 = 0 := by
        have := congrArg BitVec.toNat hm19
        rw [hrbp] at this
        simp only [BitVec.toNat_ofNat, Nat.zero_add] at this
        omega
      xcut (.digit i i (i + 19) x.lsp)
      · refine ⟨hB, Nat.le_refl _, by omega, by omega, by omega, by omega, hbx, ?_, ?_, ?_, ?_, rfl, ?_, canon_nil,
          Or.inr (dv_zeros _ hz)⟩
        · show (19#64) = _
          congr 1; omega
        · show s.regs.rbp.toBitVec - 19#64 = _
          rw [hbp, show (19#64) = BitVec.ofNat 64 19 from rfl, ofNat_sub_ofNat (by omega) (by omega)]; congr 1
        · show (0#64).toNat = _
          rw [sl_self]; rfl
        · show (0#64).toNat ≤ _; simp
        · show natOfWords (x.lsp.take (0#64).toNat) = _
          rw [dv_zeros _ hz]; simp
      · simp only [frameTop, body]; xsep hm
      · show x.ds.length - i < x.ds.length - i + 1; omega
  ·
    rename_i _ h0 _ _ _
    have hi : i = x.ds.length := by
      have := congrArg BitVec.toNat h0
      rw [hrbp] at this; simp at this; omega
    xcut .mk
    · refine ⟨hB, ?_⟩
      show (0#64).toNat = _
      rw [dv_zeros _ (by rw [hi, List.take_length] at hz; exact hz)]; rfl
    · simp only [frameTop, body]; xsep hm
    · show 0 < x.ds.length - i + 1; omega

theorem r_digit {k : Nat} (hk : XInfixAt ConLecheX86.Prove.Nat.FromDec.code k) (dg : Nat) (hdg : dg + 32 < 2 ^ 64)
    (hmul : ConLecheX86.Prove.Nat.Mul1Add.mulIPC.Meets dg (Kraken.Labels.label! "nat_mul1add"))
    (hmk : ConLecheX86.F2.Prove.Nat.Big.makeOwnC.Meets dg (Kraken.Labels.label! "nat_make")) (x : DecArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (j cs e : Nat) (l : List (BitVec 64)) :
    (cuts dg x R ra t).Region (fromDecC.Outcome (dg + 32) x R ra t) (.digit j cs e l) := by
  xenter hk
  obtain ⟨hB, hcj, hje, hen, he19, hmod, hbx, hcx, hbp, hax, h12, hll, hval, hcan, hchunk⟩ := hpre
  have ⟨hsp, hal, h13, h14, h15, hdf, hkept, ⟨hok, hlr, hdig, hn, hl53⟩, hacc, hW, hG⟩ := hB
  have hrbp : s.regs.rbp.toBitVec.toNat = x.ds.length - e := by rw [hbp]; exact toNat_ofNat_lt (by omega)
  have hrcx : s.regs.rcx.toBitVec.toNat = e - j := by rw [hcx]; exact toNat_ofNat_lt (by omega)
  have hrd : X86WP.RdOK s.regs.rbx.toBitVec 1 := by
    rw [hbx]; exact X86WP.RdOK.within hacc.2.2.2 (by rw [ConLecheX86.Prove.F1.off_toNat (by omega)]; omega)
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hj : j < x.ds.length := by omega
  have hb := byte_at hj
  have hdj := hdig.2 _ (List.getElem_mem hj)
  have hstep : (BitVec.setWidth 64
      (BitVec.setWidth 32 (wordOfBytes Width.W8 (List.take 1 (List.drop j (Bs x.ds)))) - 48#32) +
        (s.regs.rax.toBitVec + s.regs.rax.toBitVec * 4#64) * 2#64).toNat = dv (sl x.ds cs (j + 1)) := by
    rw [acc_step hb hdj.1 hdj.2 (by rw [hax]; exact dv_bound hdig.2 hcj (by omega) (by omega)), hax,
      dv_step hcj hj]
  simp only [frameTop, body]
  rw [← h14, ← h15]
  refine with_rd (L := Bs x.ds) j .W8 (by xent) (by simp only [Width.bytes, bs_length]; omega) hbx fun r0 => ?_
  xrun hk
  ·
    rename_i hne
    have hj1 : j + 1 < e := by
      refine Nat.lt_of_le_of_ne hje fun h0 => ?_
      have : s.regs.rcx.toBitVec - 1#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, hrcx, BitVec.toNat_ofNat]
        omega
      simp [this] at hne
    xcut (.digit (j + 1) cs e l)
    · refine ⟨hB, by omega, hj1, hen, he19, hmod, ?_, ?_, hbp, hstep, h12, hll, hval, hcan, hchunk⟩
      · show s.regs.rbx.toBitVec + 1#64 = _
        rw [hbx, add_ofNat_succ]
      · show s.regs.rcx.toBitVec - 1#64 = _
        rw [hcx, show (1#64) = BitVec.ofNat 64 1 from rfl, ofNat_sub_ofNat (by omega) (by omega)]
        congr 1
    · rw [h14, h15] at hm
      simp only [frameTop, body]; xsep hm
    · show x.ds.length - (j + 1) < x.ds.length - j; omega
  ·
    rename_i h0
    have hje1 : j + 1 = e := by
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_sub, hrcx, BitVec.toNat_ofNat] at this
      omega
    have hcv : dv (sl x.ds cs e) < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (dv_sl_lt hdig.2 (by omega : cs ≤ e) hen) (Nat.pow_le_pow_right (by decide) he19)
    have hc : BitVec.setWidth 64
        (BitVec.setWidth 32 (wordOfBytes Width.W8 (List.take 1 (List.drop j (Bs x.ds)))) - 48#32) +
          (s.regs.rax.toBitVec + s.regs.rax.toBitVec * 4#64) * 2#64 = BitVec.ofNat 64 (dv (sl x.ds cs e)) := by
      apply BitVec.eq_of_toNat_eq
      rw [hstep, hje1, toNat_ofNat_lt (Nat.lt_trans hcv lt_2_64_of_19)]
    have hta : (l.take s.regs.r12.toBitVec.toNat).length = s.regs.r12.toBitVec.toNat := by
      rw [List.length_take]; omega
    rw [hc]
    xcallH hmul with (⟨x.L, x.L, l.take s.regs.r12.toBitVec.toNat, l, 10000000000000000000#64,
      BitVec.ofNat 64 (dv (sl x.ds cs e))⟩ : ConLecheX86.Prove.Nat.Mul1Add.Args)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.Prove.Nat.Mul1Add.mulIPC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨⟨rfl, ?_, rfl, rfl, rfl, ?_, by rw [hta]; omega, by show l.length < 2 ^ 53; omega⟩, rfl, ?_,
        by show (l.take s.regs.r12.toBitVec.toNat).length ≤ l.length; rw [hta]; omega⟩
      · show s.regs.r12.toBitVec = _
        rw [hta, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show BitVec.ofNat 64 x.lsp.length = _
        rw [hll]
      · rw [hta]
    case hacc =>
      have hwl : X86WP.WrOK x.L (8 * l.length) := by rw [hll]; exact hacc.2.2.1
      refine ⟨X86WP.RdOK.within_wr hwl ?_, hwl⟩
      simp only [BitVec.sub_self, BitVec.toNat_zero, hta]; omega
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s1 _
      refine ConLecheX86.Prove.Nat.wpS_open0 fun o' hmr => ?_
      have hmr' : ConLecheX86.Prove.Nat.Mul1Add.MulResult ⟨x.L, x.L, l.take s.regs.r12.toBitVec.toNat, l, 10000000000000000000#64,
        BitVec.ofNat 64 (dv (sl x.ds cs e))⟩ s1.regs.rax.toBitVec o' := hmr
      xrun hk
      ·
        rename_i hne _ hb0
        have hr : s1.regs.rax.toBitVec ≠ ConLecheX86.Prove.Nat.Mul1Add.NOFIT := by
          intro h; rw [h] at hne; exact absurd hne (by decide)
        obtain ⟨hlo, hlt, hrle, hv, hcn⟩ := mul_fit hmr' hr
        have hlo1 : o'.length = l.length := hlo
        have hlt1 : (l.take s.regs.r12.toBitVec.toNat).length < l.length := hlt
        have hrle1 : s1.regs.rax.toBitVec.toNat ≤ (l.take s.regs.r12.toBitVec.toNat).length + 1 := hrle
        have hv1 : natOfWords (o'.take s1.regs.rax.toBitVec.toNat) =
            natOfWords (l.take s.regs.r12.toBitVec.toNat) * (10000000000000000000#64).toNat +
              (BitVec.ofNat 64 (dv (sl x.ds cs e))).toNat := hv
        rw [hta] at hlt1 hrle1
        have hen' : e = x.ds.length := by
          have := congrArg BitVec.toNat hb0
          rw [hrbp] at this; simp at this; omega
        have hv' : natOfWords (o'.take s1.regs.rax.toBitVec.toNat) = dv x.ds := by
          rw [hv1, hval, show (10000000000000000000#64).toNat = 10 ^ 19 from rfl,
            toNat_ofNat_lt (Nat.lt_trans hcv lt_2_64_of_19), chunk_val (by omega) hen hchunk, hen',
            List.take_length]
        have hrl : s1.regs.rax.toBitVec.toNat ≤ o'.length := by
          rw [hlo1]; omega
        have hlo' : o'.length = x.lsp.length := by rw [hlo1]; exact hll
        have htr : (o'.take s1.regs.rax.toBitVec.toNat).length = s1.regs.rax.toBitVec.toNat := by
          rw [List.length_take]; omega
        rw [take_split x.L o' _ hrl]
        xcallH hmk with (⟨x.st, x.img, x.g, o'.take s1.regs.rax.toBitVec.toNat, x.lr⟩ : ConLecheX86.F2.Prove.Nat.Make.Args)
        case hd => omega
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Nat.Big.makeOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xnormt
          xent
        case hal => exact hal
        case hdf => rfl
        case hargs => exact ⟨hok, hlr, htr.symm⟩
        case hacc =>
          refine ⟨by rw [h14, h15]; exact hacc.1, hacc.2.1, ?_⟩
          show X86WP.RdOK x.L (8 * (o'.take s1.regs.rax.toBitVec.toNat).length)
          refine X86WP.RdOK.within_wr hacc.2.2.1 ?_
          simp only [BitVec.sub_self, BitVec.toNat_zero, htr]; omega
        case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            SepProp.Satisfies.mono (by repeat (first | exact any_base | refine any_step ?_)) hm'⟩))
        case hret =>
          intro s2 _
          xrun hk
          xend
          refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
          · show s.regs.rsp.toBitVec + 32#64 = _
            rw [hsp]; bv_omega
          · apply sysv_ret_mem (by omega)
            refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
              (SepProp.sepConj_mono_left (made_post_intro x t.noMem _ o' hlo' rfl)))) ?_
            simp only [ConLecheX86.F2.Prove.Nat.Big.makeOwnC, lendC, GenMadePost2, litPad, callEntry,
              MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm ⊢
            rw [h14, h15, hv'] at hm
            rw [take_split x.L o' _ hrl]
            rw [show dg + 32 = dg + 24 + 8 by omega, peel _ (dg + 24) (by omega),
              show dg + 24 = dg + 16 + 8 by omega, peel _ (dg + 16) (by omega),
              show dg + 16 = dg + 8 + 8 by omega, peel _ (dg + 8) (by omega), peel _ dg (by omega), hsp]
            xnormt
            xsep hm
      ·
        xend
        exact fd_giveup ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
          (by repeat (first | exact any_base | refine any_step ?_))
      ·
        rename_i hne _ hb0 _
        have hr : s1.regs.rax.toBitVec ≠ ConLecheX86.Prove.Nat.Mul1Add.NOFIT := by
          intro h; rw [h] at hne; exact absurd hne (by decide)
        obtain ⟨hlo, hlt, hrle, hv, hcn⟩ := mul_fit hmr' hr
        have hlo1 : o'.length = l.length := hlo
        have hlt1 : (l.take s.regs.r12.toBitVec.toNat).length < l.length := hlt
        have hrle1 : s1.regs.rax.toBitVec.toNat ≤ (l.take s.regs.r12.toBitVec.toNat).length + 1 := hrle
        have hv1 : natOfWords (o'.take s1.regs.rax.toBitVec.toNat) =
            natOfWords (l.take s.regs.r12.toBitVec.toNat) * (10000000000000000000#64).toNat +
              (BitVec.ofNat 64 (dv (sl x.ds cs e))).toNat := hv
        rw [hta] at hlt1 hrle1
        have hne' : x.ds.length - e ≠ 0 := by
          intro h0
          have : s.regs.rbp.toBitVec = 0#64 := by rw [hbp, h0]
          simp [this] at hb0
        have hv' : natOfWords (o'.take s1.regs.rax.toBitVec.toNat) = dv (x.ds.take e) := by
          rw [hv1, hval, show (10000000000000000000#64).toNat = 10 ^ 19 from rfl,
            toNat_ofNat_lt (Nat.lt_trans hcv lt_2_64_of_19), chunk_val (by omega) hen hchunk]
        have hlo' : o'.length = x.lsp.length := by rw [hlo1]; exact hll
        xcut (.digit e e (e + 19) o')
        · refine ⟨⟨hsp, hal, h13, h14, h15, rfl, hkept, ⟨hok, hlr, hdig, hn, hl53⟩, hacc, hW, hG⟩,
            Nat.le_refl _, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, hlo', hv', hcn, Or.inl (by omega)⟩
          · show s.regs.rbx.toBitVec + 1#64 = _
            rw [hbx, add_ofNat_succ, hje1]
          · show (19#64) = _
            congr 1; omega
          · show s.regs.rbp.toBitVec - 19#64 = _
            rw [hbp, show (19#64) = BitVec.ofNat 64 19 from rfl, ofNat_sub_ofNat (by omega) (by omega)]
            congr 1
          · show (0#64).toNat = _
            rw [sl_self]; rfl
          · show s1.regs.rax.toBitVec.toNat ≤ _
            omega
        · rw [h14, h15] at hm
          simp only [frameTop, body]; xsep hm
        · show x.ds.length - e < x.ds.length - j; omega

theorem r_sdigit {k : Nat} (hk : XInfixAt ConLecheX86.Prove.Nat.FromDec.code k) (dg : Nat) (_hdg : dg + 32 < 2 ^ 64) (x : DecArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (j cs : Nat) :
    (cuts dg x R ra t).Region (fromDecC.Outcome (dg + 32) x R ra t) (.sdigit j cs) := by
  xenter hk
  obtain ⟨hB, hcj, hj, h19, hbx, hbp, hax, hz⟩ := hpre
  have ⟨hsp, hal, h13, h14, h15, hdf, hkept, ⟨hok, hlr, hdig, hn, hl53⟩, hacc, hW, hG⟩ := hB
  have hrbp : s.regs.rbp.toBitVec.toNat = x.ds.length - j := by rw [hbp]; exact toNat_ofNat_lt (by omega)
  have hrd : X86WP.RdOK s.regs.rbx.toBitVec 1 := by
    rw [hbx]; exact X86WP.RdOK.within hacc.2.2.2 (by rw [ConLecheX86.Prove.F1.off_toNat (by omega)]; omega)
  have hb := byte_at hj
  have hdj := hdig.2 _ (List.getElem_mem hj)
  have hlt := dv_sl_lt hdig.2 hcj (by omega : j ≤ x.ds.length)
  simp only [frameTop, body]
  have hstep : (BitVec.setWidth 64
      (BitVec.setWidth 32 (wordOfBytes Width.W8 (List.take 1 (List.drop j (Bs x.ds)))) - 48#32) +
        (s.regs.rax.toBitVec + s.regs.rax.toBitVec * 4#64) * 2#64).toNat = dv (sl x.ds cs (j + 1)) := by
    rw [acc_step hb hdj.1 hdj.2 (by rw [hax]; exact dv_bound hdig.2 hcj (by omega) (by omega)), hax,
      dv_step hcj hj]
  refine with_rd (L := Bs x.ds) j .W8 (by xent) (by simp only [Width.bytes, bs_length]; omega) hbx fun r0 => ?_
  xrun hk
  ·
    rename_i hne
    have hj1 : j + 1 < x.ds.length := by
      have h := ult_true (a := 0#64) (b := s.regs.rbp.toBitVec - 1#64) (by
        simp only [BitVec.ult, BitVec.toNat_zero, decide_eq_true_eq]
        refine Nat.pos_of_ne_zero fun h0 => ?_
        have : s.regs.rbp.toBitVec - 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
        simp [this] at hne)
      simp only [BitVec.toNat_sub, hrbp, BitVec.toNat_zero] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
    xcut (.sdigit (j + 1) cs)
    · refine ⟨hB, by omega, hj1, h19, ?_, ?_, hstep, hz⟩
      · show s.regs.rbx.toBitVec + 1#64 = _
        rw [hbx, add_ofNat_succ]
      · show s.regs.rbp.toBitVec - 1#64 = _
        rw [hbp, show (1#64) = BitVec.ofNat 64 1 from rfl, ofNat_sub_ofNat (by omega) (by omega)]
        congr 1
    · simp only [frameTop, body]; xsep hm
    · show x.ds.length - (j + 1) < x.ds.length - j; omega
  ·
    rename_i h0
    have hj1 : j + 1 = x.ds.length := by
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_sub, hrbp, BitVec.toNat_ofNat] at this
      omega
    xcut .mk
    · refine ⟨hB, ?_⟩
      show (BitVec.setWidth 64
        (BitVec.setWidth 32 (wordOfBytes Width.W8 (List.take 1 (List.drop j (Bs x.ds)))) - 48#32) +
          (s.regs.rax.toBitVec + s.regs.rax.toBitVec * 4#64) * 2#64).toNat = _
      rw [hstep, hj1, sl_full, ← dv_of_zeros hz]
    · simp only [frameTop, body]; xsep hm
    · show 0 < x.ds.length - j; omega

theorem r_mk {k : Nat} (hk : XInfixAt ConLecheX86.Prove.Nat.FromDec.code k) (dg : Nat) (hdg : dg + 32 < 2 ^ 64)
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) (x : DecArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (fromDecC.Outcome (dg + 32) x R ra t) .mk := by
  xenter hk
  obtain ⟨hB, hax⟩ := hpre
  have ⟨hsp, hal, h13, h14, h15, hdf, hkept, ⟨hok, hlr, hdig, hn, hl53⟩, hacc, hW, hG⟩ := hB
  simp only [frameTop, body]
  xrun hk
  xcallH hnl with (⟨x.st, x.img, x.g, dv x.ds, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hok, hlr, hax⟩
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ GenAcc x.g
    rw [h14, h15]; exact ⟨hacc.1, hacc.2.1⟩
  case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
      SepProp.Satisfies.mono (by repeat (first | exact any_base | refine any_step ?_)) hm'⟩))
  case hret =>
    intro s1 _
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · show s.regs.rsp.toBitVec + 32#64 = _
      rw [hsp]; bv_omega
    · apply sysv_ret_mem (by omega)
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (made_post_intro x t.noMem _ x.lsp rfl rfl)))) ?_
      have hlt : ConLeche.Json.digitsValue x.ds < 2 ^ 64 := by
        show dv x.ds < 2 ^ 64; rw [← hax]; exact s.regs.rax.toBitVec.isLt
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, GenMadePost2, litPad, hlt, ↓reduceIte, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm ⊢
      rw [h14, h15] at hm
      rw [show dg + 32 = dg + 24 + 8 by omega, peel _ (dg + 24) (by omega),
        show dg + 24 = dg + 16 + 8 by omega, peel _ (dg + 16) (by omega),
        show dg + 16 = dg + 8 + 8 by omega, peel _ (dg + 8) (by omega), peel _ dg (by omega), hsp]
      xnormt
      xsep hm

theorem from_dec_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.Nat.FromDec.code k) (dg : Nat) (hdg : dg + 32 < 2 ^ 64)
    (hmul : ConLecheX86.Prove.Nat.Mul1Add.mulIPC.Meets dg (Kraken.Labels.label! "nat_mul1add"))
    (hmk : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets dg (Kraken.Labels.label! "nat_make"))
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) :
    fromDecC.Meets (dg + 32) (Kraken.Labels.label! "nat_from_dec") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts dg x R ra t).runs_label
    (fun | .entry => r_entry hk dg hdg x R ra t | .zeros i => r_zeros hk dg hdg x R ra t i
         | .digit j cs e l => r_digit hk dg hdg hmul (ConLecheX86.F2.Prove.Nat.Big.makeOwn_meets hmk) x R ra t j cs e l
         | .sdigit j cs => r_sdigit hk dg hdg x R ra t j cs | .mk => r_mk hk dg hdg hnl x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk.2, rfl⟩ hmem

theorem nat_from_dec_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_from_dec k) (dg : Nat)
    (hdg : dg + 32 < 2 ^ 64) (hmul : ConLecheX86.Prove.Nat.Mul1Add.mulIPC.Meets dg (Kraken.Labels.label! "nat_mul1add"))
    (hmk : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets dg (Kraken.Labels.label! "nat_make"))
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) :
    fromDecC.Meets (dg + 32) (Kraken.Labels.label! "nat_from_dec") :=
  from_dec_meets_code (code_eq_text_f2 ▸ hk) dg hdg hmul hmk hnl

end ConLecheX86.F2.Prove.Nat.FromDec
