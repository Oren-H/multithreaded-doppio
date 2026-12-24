import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCuts2
import ConLecheX86.F2.Prove.F11.Blk.RbRO2
import ConLecheX86.F2.Prove.F11.Blk.RbHeap2
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Store.WordsAt2
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs)

namespace ConLecheX86.F2.Prove.F11.Blk.RbCut
open_if_ns ConLecheX86.Prove.F11.Blk.RbCut ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-- The stack area at the text's frame of 72 bytes below the entry's `rsp` `r`: nine 8-byte cells and the area below. -/
theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
      (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 72#64) 8 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  have step : ∀ (k : Nat), 8 ≤ k → k + lo.toNat ≤ r.toNat →
      memRegion lo ((r - BitVec.ofNat 64 (k - 8)).toNat - lo.toNat) =
        memRegion (r - BitVec.ofNat 64 k) 8 ∗ memRegion lo ((r - BitVec.ofNat 64 k).toNat - lo.toNat) := by
    intro k hk hkr
    have hk64 : k < 2 ^ 64 := by omega
    have e0 : (r - BitVec.ofNat 64 (k - 8)).toNat = r.toNat - (k - 8) := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k - 8 < 2 ^ 64)]; omega
    rw [e0]
    have := memRegion_split_below (lo := lo) (r := r - BitVec.ofNat 64 (k - 8)) (n := 8) (by rw [e0]; omega)
    rw [e0] at this
    rw [this]
    have e1 : r - BitVec.ofNat 64 (k - 8) - BitVec.ofNat 64 8 = r - BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k - 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega
    have e2 : r.toNat - (k - 8) - 8 = (r - BitVec.ofNat 64 k).toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega
    rw [e1, e2]
  have h0 : memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - BitVec.ofNat 64 (8 - 8)).toNat - lo.toNat) := by
    simp
  rw [h0, step 8 (by omega) (by omega), step 16 (by omega) (by omega), step 24 (by omega) (by omega),
    step 32 (by omega) (by omega), step 40 (by omega) (by omega), step 48 (by omega) (by omega),
    step 56 (by omega) (by omega), step 64 (by omega) (by omega), step 72 (by omega) (by omega)]

/-- The low 16 bits of a word, through the header's first word (`movzwl` then `movl` then `movl` back). -/
theorem lo16_word (w0 hw : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (putW (putW w0 0 .W32 (BitVec.setWidth 32 (BitVec.setWidth 16 hw)))
      4 .W32 0#32))).toNat = hw.toNat % 2 ^ 16 := by
  rw [BitVec.toNat_setWidth, RbHeap.lo32_putW2, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

theorem lo32_word (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v))).toNat = u.toNat := by
  rw [BitVec.toNat_setWidth, RbHeap.lo32_putW2]; have := u.isLt; omega

theorem toNat_mul_lo {v : BitVec 64} {y c : Nat} (hv : y = v.toNat) (hy : y < 2 ^ 16) (hc : c < 2 ^ 16) :
    (v * BitVec.ofNat 64 c).toNat = c * y := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, ← hv, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]
  have h2 : y * c < 2 ^ 64 := by
    have := Nat.mul_le_mul (Nat.le_of_lt hy) (Nat.le_of_lt hc); omega
  rw [Nat.mod_eq_of_lt h2, Nat.mul_comm]

theorem m16_32 (x : Nat) : x % 2 ^ 16 % 2 ^ 32 = x % 2 ^ 16 := by omega

theorem m16_32_64 (x : Nat) : x % 2 ^ 16 % 2 ^ 32 % 2 ^ 64 = x % 2 ^ 16 := by omega

theorem lt64_of_mod16 (x : Nat) : x % 2 ^ 16 < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)

theorem ce_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem ce_rdiN (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]

/-- A word list in the memory named by a variable equal to it (the SHAPE header after its stores, for the cut). -/
theorem wpS_genW [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {a : BitVec 64} {L : List (BitVec 64)}
    (he : P ⊢ (a ↦₆₄* L) ∗ F)
    (h : ∀ hdr : List (BitVec 64), hdr = L → wpS p Q E s (Satisfies ((a ↦₆₄* hdr) ∗ F))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  exact h L rfl m (Satisfies.mono he hm)

/-- The names array's room: `4 k` bytes for the u32 cells, then the pad. -/
theorem region_r8 (nm : BitVec 64) (k : Nat) (hk : round8 (4 * k) ≤ 2 ^ 64) :
    memRegion nm (round8 (4 * k)) =
      memRegion nm (4 * k) ∗ memRegion (nm + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k) := by
  have h4 : 4 * k ≤ round8 (4 * k) := by unfold round8; omega
  rw [← memRegion_split nm (4 * k) (round8 (4 * k) - 4 * k) (by omega), Nat.add_sub_cancel' h4]

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- `rax` after a call is the callee's (`afterCall` keeps only `rbx`, `rsp`, `rbp`, `r12`..`r15` of the caller);
stated on variables, so that the kernel never compares a stepped caller state with the callee's. -/
theorem rb_afterCall_rax (s s' : MachineData) : (afterCall s s').regs.rax = s'.regs.rax := rfl

/-- `Kept` of a call's entry state from `Kept` of the state at the call (`callEntry` writes the return slot and
`rsp` only). -/
theorem ce_kept {t z : MachineData} {ra : Int64} (h : Kept t z) : Kept t (callEntry z ra).noMem := by
  simpa [callEntry, MachineData.noMem] using h

/-! ## The places of the straight blocks behind the entry -/

/-- Block 1 in the code. -/
theorem at_rb1 [XHost] {k : Nat} (hk : XInfixAt RbCode.code k) : XInfixAt RbCode.rb1 (k + List.length RbCode.rb0) := by
  unfold RbCode.code at hk
  iterate 31 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | rfl | simp only [List.length_append, Nat.add_assoc])

/-- Block 2 in the code. -/
theorem at_rb2 [XHost] {k : Nat} (hk : XInfixAt RbCode.code k) : XInfixAt RbCode.rb2 (k + List.length RbCode.rb0 + List.length RbCode.rb1) := by
  unfold RbCode.code at hk
  iterate 30 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | rfl | simp only [List.length_append, Nat.add_assoc])

/-- Block 3 in the code. -/
theorem at_rb3 [XHost] {k : Nat} (hk : XInfixAt RbCode.code k) : XInfixAt RbCode.rb3 (k + List.length RbCode.rb0 + List.length RbCode.rb1 + List.length RbCode.rb2) := by
  unfold RbCode.code at hk
  iterate 29 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | rfl | simp only [List.length_append, Nat.add_assoc])

/-- Block 4 in the code. -/
theorem at_rb4 [XHost] {k : Nat} (hk : XInfixAt RbCode.code k) : XInfixAt RbCode.rb4 (k + List.length RbCode.rb0 + List.length RbCode.rb1 + List.length RbCode.rb2 + List.length RbCode.rb3) := by
  unfold RbCode.code at hk
  iterate 28 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | rfl | simp only [List.length_append, Nat.add_assoc])

/-- Block 5 in the code. -/
theorem at_rb5 [XHost] {k : Nat} (hk : XInfixAt RbCode.code k) : XInfixAt RbCode.rb5 (k + List.length RbCode.rb0 + List.length RbCode.rb1 + List.length RbCode.rb2 + List.length RbCode.rb3 + List.length RbCode.rb4) := by
  unfold RbCode.code at hk
  iterate 27 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | rfl | simp only [List.length_append, Nat.add_assoc])

/-- The part `A` of the memory that a run looks at, and the rest as one named frame. -/
theorem wpS_frame [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P A G : SepProp} (he : P ⊢ A ∗ G) (h : ∀ F, F = G → wpS p Q E s (Satisfies (A ∗ F))) :
    wpS p Q E s (Satisfies P) :=
  fun m hm => h G rfl m (Satisfies.mono he hm)

variable [XHost] (T : TierI) (nd : Nat)

theorem pre_eq (a : IArgs T RbA) (t : MachineData) : (readBlockIC T nd).pre a t.noMem =
    (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt RbCode.code k)
    (hAl : (G2.allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc")) (a : IArgs T RbA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hargsT, haccT⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨h14', hdi, hsi, hnP, hblk, htop, hbbw, hlive⟩, -⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hbacc, hrS⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (80 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hr72, hw72⟩ := harea.guard (slack := 72) (by omega)
  obtain ⟨nT0, nC0, nR0, hnT0, hnC0, hnR0, hlen0, hhw0, hkind0, htop0, hmem0⟩ := id hblk
  have ho : a.a.o < a.a.b.bw.length := by omega
  have hnT : a.a.nT = nT0 := by show (a.a.b.bw.getD a.a.o 0#64).toNat % 2 ^ 16 = nT0; omega
  have hnC : a.a.nC = nC0 := by show (a.a.b.bw.getD a.a.o 0#64).toNat / 2 ^ 16 % 2 ^ 16 = nC0; omega
  have hnR : a.a.nR = nR0 := by show (a.a.b.bw.getD a.a.o 0#64).toNat / 2 ^ 32 % 2 ^ 16 = nR0; omega
  have hbacc' : RdOK a.a.b.bb (8 * a.a.b.bw.length) := hbacc
  rw [pre_eq, ← hsp, frame9 h72, ← h14']
  rw [← h14'] at hrS
  xrun hk
  ·
    xend
    exact ibC.out_end T GiveUp.reject hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (end_any hm (by xent))
  ·
    xend
    exact ibC.out_end T GiveUp.reject hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (end_any hm (by xent))
  have hT0 : a.a.nT ≠ 0 := by
    have h := ‹(BitVec.setWidth 16 (a.a.b.bw.getD s.regs.rdi.toBitVec.toNat 0#64) == 0#16) = false›
    rw [hdi] at h
    intro h0
    have h1 : BitVec.setWidth 16 (a.a.b.bw.getD a.a.o 0#64) = 0#16 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [h1] at h
    exact absurd h (by decide)
  have hR0 : a.a.nR ≠ 0 := by
    have h := ‹(BitVec.setWidth 16 (a.a.b.bw.getD s.regs.rdi.toBitVec.toNat 0#64 >>> 32) == 0#16) = false›
    rw [hdi] at h
    intro h0
    have h1 : BitVec.setWidth 16 (a.a.b.bw.getD a.a.o 0#64 >>> 32) = 0#16 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      omega
    rw [h1] at h
    exact absurd h (by decide)
  have hsp72 : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    have := s.regs.rsp.toBitVec.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea80 : StackArea a.lo (s.regs.rsp.toBitVec - 72#64 - 8#64) := by
    have := harea.below (n := 80) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8#64 by bv_omega] at this
  have hal0 : (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0 := by omega
  refine ConLecheX86.F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hAl (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl, ⟨72⟩⟩ : IArgs T G2.AlA)

    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
    ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem => delta IAt; dsimp only; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => rfl
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea80
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · simp only [← sepConj_assoc] at hm'; exact RbHeap.any_frame hm'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hkeep
    obtain rfl := RbHeap.pure_ok' hM1
    delta IAt
    dsimp only
    refine RbHeap.wpS_pure_in4 (fun ⟨hax, hrt1'⟩ => ?_)
    have hax' : s1.regs.rax.toBitVec = a.rt := hax
    have hr72 : round8 72 = 72 := rfl
    rw [hr72] at hrt1'
    have hrt1 : rt1 = a.rt + 72#64 := by
      apply BitVec.eq_of_toNat_eq
      have := rt1.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hle1 : a.rt.toNat + 72 ≤ a.rl.toNat := by rw [← hrt1']; exact hroom1.le2
    subst hrt1
    rw [hr72]
    have hwr1 : WrOK s1.regs.rax.toBitVec (a.rl.toNat - a.rt.toNat) := hax' ▸ hra.2.2.2
    refine RbHeap.wpS_words9 (a := a.rt) (by xent) (fun w0 w1 w2 w3 w4 w5 w6 w7 w8 => ?_)
    have hws : [w0, w1, w2, w3, w4, w5, w6, w7, w8].length = 9 := rfl
    rw [← hax']
    rw [← hax'] at hroom1
    have hraxN : s1.regs.rax.toBitVec.toNat = a.rt.toNat := by rw [hax']
    have hr1N : (s1.regs.rax.toBitVec + 72#64).toNat = a.rt.toNat + 72 := by rw [hax']; exact hrt1'
    have hrlt := a.rl.isLt
    refine wpS_frame (A := (s1.regs.rax.toBitVec ↦₆₄* _) ∗ ((s.regs.rsp.toBitVec - 64#64) ↦₆₄ s.regs.rsi.toBitVec)) (by xent) (fun F hF => ?_)
    refine X86WP.Loop.nil_goto_at (at_rb1 hk) rfl ?_
    xstep 13
    subst hF
    simp only [List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ] at hv
    have hv0 := congrArg BitVec.toNat hv
    rw [lo16_word, hdi] at hv0
    refine ConLecheX86.F2.Prove.F11.wpS_callIE _ (F := ?F2) (by xtgt) hAl (⟨a.S, a.B, a.fe, x1, a.σ, φ1, a.lo, a.lim, a.rb, s1.regs.rax.toBitVec + 72#64, a.rl,
      ⟨40 * a.a.nT⟩⟩ : IArgs T G2.AlA)
      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
      ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem => delta IAt; dsimp only; xent
    case h14 => xn h14
    case h15 => xn h15
    case hregs => dsimp only; simp only [ce_rdi, ce_rdiN]; exact toNat_mul_lo hv0 (Nat.mod_lt _ (by decide)) (by decide)
    case hxargs => trivial
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; omega
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hra.mono (rt' := s1.regs.rax.toBitVec + 72#64) (by omega) (by omega)
    case hxacc => trivial
    case harea => exact harea80
    case hal => exact hal0
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ibC.out_end_of T hg' ?_ ?_ (ce_kept ?_) ?_))
      · rw [F7.callEntry_r14]; xn hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; xn hsaved.2.2.2.2.2
      · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      · simp only [← sepConj_assoc] at hm'; exact RbHeap.any_frame hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hkeep
      obtain rfl := RbHeap.pure_ok' hM2
      delta IAt
      dsimp only
      refine RbHeap.wpS_pure_in4 (fun ⟨hax2, hrt2'⟩ => ?_)
      have hax2' : s2.regs.rax.toBitVec = s1.regs.rax.toBitVec + 72#64 := by
        rw [rb_afterCall_rax] at hax2; exact hax2
      have hr40 : round8 (40 * a.a.nT) = 40 * a.a.nT := by unfold round8; omega
      rw [hr40] at hrt2'
      have hle2 := hroom2.le2
      have hrt2e : rt2 = s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      subst hrt2e
      have hr2N : (s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT)).toNat =
          a.rt.toNat + (72 + 40 * a.a.nT) := by omega
      rw [show round8 (40 * a.a.nT) = 8 * (5 * a.a.nT) by unfold round8; omega]
      refine wpS_frame (A := (s1.regs.rax.toBitVec ↦₆₄* _)) (by xent) (fun F hF => ?_)
      refine X86WP.Loop.nil_goto_at (at_rb2 hk) rfl ?_
      xstep 5
      subst hF
      refine ConLecheX86.F2.Prove.F11.wpS_callIE _ (F := ?F3) (by xtgt) hAl (⟨a.S, a.B, a.fe, x2, a.σ, φ2, a.lo, a.lim, a.rb,
        s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT), a.rl, ⟨24 * a.a.nC⟩⟩ : IArgs T G2.AlA)

        ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
        ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case hmem => delta IAt; dsimp only; xent
      case h14 => xn h14
      case h15 => xn h15
      case hregs =>
        dsimp only
        simp only [ce_rdi, ce_rdiN]
        refine toNat_mul_lo (y := a.a.nC) ?_ (Nat.mod_lt _ (by decide)) (by decide)
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hdi, m16_32_64,
          m16_32]
        try rw [Nat.mod_eq_of_lt (lt64_of_mod16 _)]
        try rfl
      case hxargs => trivial
      case hrep => exact hrep2
      case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; omega
      case hroom => exact hroom2
      case hacc => exact hka2
      case hracc =>
        exact hra.mono (rt' := s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT)) (by omega) (by omega)
      case hxacc => trivial
      case harea => exact harea80
      case hal => exact hal0
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ibC.out_end_of T hg' ?_ ?_ (ce_kept ?_) ?_))
        · rw [F7.callEntry_r14]; xn hsaved.2.2.2.2.1
        · rw [F7.callEntry_r15]; xn hsaved.2.2.2.2.2
        · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
        · simp only [← sepConj_assoc] at hm'; exact RbHeap.any_frame hm'
      case hret =>
        intro s3 v3 σ3 x3 φ3 rt3 hM3 _ hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 hkeep
        obtain rfl := RbHeap.pure_ok' hM3
        delta IAt
        dsimp only
        refine RbHeap.wpS_pure_in4 (fun ⟨hax3, hrt3'⟩ => ?_)
        have hax3' : s3.regs.rax.toBitVec = s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT) := by
          rw [rb_afterCall_rax] at hax3; exact hax3
        have hr24 : round8 (24 * a.a.nC) = 24 * a.a.nC := by unfold round8; omega
        rw [hr24] at hrt3'
        have hle3 := hroom3.le2
        have hrt3e : rt3 = s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        subst hrt3e
        have hr3N : (s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC)).toNat =
            a.rt.toNat + (72 + 40 * a.a.nT + 24 * a.a.nC) := by omega
        rw [hr24]
        refine wpS_frame (A := (s1.regs.rax.toBitVec ↦₆₄* _)) (by xent) (fun F hF => ?_)
        refine X86WP.Loop.nil_goto_at (at_rb3 hk) rfl ?_
        xstep 3
        subst hF
        simp only [List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ] at hv
        have hv3 := congrArg BitVec.toNat hv
        rw [lo32_word] at hv3
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hdi] at hv3
        refine ConLecheX86.F2.Prove.F11.wpS_callIE _ (F := ?F4) (by xtgt) hAl (⟨a.S, a.B, a.fe, x3, a.σ, φ3, a.lo, a.lim, a.rb,
          s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC), a.rl, ⟨48 * a.a.nR⟩⟩ :
            IArgs T G2.AlA)
          ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
          ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
        case hmem => delta IAt; dsimp only; xent
        case h14 => xn h14
        case h15 => xn h15
        case hregs =>
          dsimp only; simp only [ce_rdi, ce_rdiN]
          exact toNat_mul_lo (y := a.a.nR) (by rw [← hv3, m16_32]) (Nat.mod_lt _ (by decide)) (by decide)
        case hxargs => trivial
        case hrep => exact hrep3
        case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; omega
        case hroom => exact hroom3
        case hacc => exact hka3
        case hracc =>
          exact hra.mono (rt' := s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC))
            (by omega) (by omega)
        case hxacc => trivial
        case harea => exact harea80
        case hal => exact hal0
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ibC.out_end_of T hg' ?_ ?_ (ce_kept ?_) ?_))
          · rw [F7.callEntry_r14]; xn hsaved.2.2.2.2.1
          · rw [F7.callEntry_r15]; xn hsaved.2.2.2.2.2
          · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
          · simp only [← sepConj_assoc] at hm'; exact RbHeap.any_frame hm'
        case hret =>
          intro s4 v4 σ4 x4 φ4 rt4 hM4 _ hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4 hkeep
          obtain rfl := RbHeap.pure_ok' hM4
          delta IAt
          dsimp only
          refine RbHeap.wpS_pure_in4 (fun ⟨hax4, hrt4'⟩ => ?_)
          have hax4' : s4.regs.rax.toBitVec =
              s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC) := by
            rw [rb_afterCall_rax] at hax4; exact hax4
          have hr48 : round8 (48 * a.a.nR) = 48 * a.a.nR := by unfold round8; omega
          rw [hr48] at hrt4'
          have hle4 := hroom4.le2
          have hrt4e : rt4 =
              s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          subst hrt4e
          have hr4N : (s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR)).toNat =
              a.rt.toNat + (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR) := by omega
          rw [hr48]
          refine wpS_frame (A := (s1.regs.rax.toBitVec ↦₆₄* _)) (by xent) (fun F hF => ?_)
          refine X86WP.Loop.nil_goto_at (at_rb4 hk) rfl ?_
          xstep 3
          subst hF
          simp only [List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ] at hv
          have hv4 := congrArg BitVec.toNat hv
          rw [lo16_word, hdi] at hv4
          refine ConLecheX86.F2.Prove.F11.wpS_callIE _ (F := ?F5) (by xtgt) hAl (⟨a.S, a.B, a.fe, x4, a.σ, φ4, a.lo, a.lim, a.rb,
            s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR), a.rl,
            ⟨4 * a.a.nT⟩⟩ : IArgs T G2.AlA)
            ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
            ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
          case hmem => delta IAt; dsimp only; xent
          case h14 => xn h14
          case h15 => xn h15
          case hregs =>
            dsimp only
            simp only [ce_rdi, ce_rdiN]
            exact toNat_mul_lo hv4 (Nat.mod_lt _ (by decide)) (by decide)
          case hxargs => trivial
          case hrep => exact hrep4
          case htop => exact Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)))
          case hlo => exact hlim
          case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; omega
          case hroom => exact hroom4
          case hacc => exact hka4
          case hracc =>
            exact hra.mono
              (rt' := s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR))
              (by omega) (by omega)
          case hxacc => trivial
          case harea => exact harea80
          case hal => exact hal0
          case hdf => rfl
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ibC.out_end_of T hg' ?_ ?_ (ce_kept ?_) ?_))
            · rw [F7.callEntry_r14]; xn hsaved.2.2.2.2.1
            · rw [F7.callEntry_r15]; xn hsaved.2.2.2.2.2
            · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
            · simp only [← sepConj_assoc] at hm'; exact RbHeap.any_frame hm'
          case hret =>
            intro s5 v5 σ5 x5 φ5 rt5' hM5 _ hrep5 hgeo5 hka5 hext5 hφ5 hext5_pk hrt5 hroom5 hkeep
            obtain rfl := RbHeap.pure_ok' hM5
            delta IAt
            dsimp only
            refine RbHeap.wpS_pure_in4 (fun ⟨hax5, hrt5'⟩ => ?_)
            have hax5' : s5.regs.rax.toBitVec =
                s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR) := by
              rw [rb_afterCall_rax] at hax5; exact hax5
            have hle5 := hroom5.le2
            have hrt5e : rt5' = s1.regs.rax.toBitVec +
                BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR + round8 (4 * a.a.nT)) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            subst hrt5e
            have hr5N : (s1.regs.rax.toBitVec +
                BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR + round8 (4 * a.a.nT))).toNat =
                a.rt.toNat + (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR + round8 (4 * a.a.nT)) := by omega
            have hround : 4 * a.a.nT ≤ round8 (4 * a.a.nT) := by unfold round8; omega
            rw [region_r8 _ a.a.nT (by omega)]
            refine RbHeap.wpS_words (a := s1.regs.rax.toBitVec + 72#64) (n := 5 * a.a.nT) (by xent) (by omega)
              (fun mw hmw => ?_)
            refine RbHeap.wpS_words32
              (a := s1.regs.rax.toBitVec + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR))
              (k := a.a.nT) (by xent) (by omega) (fun nw hnw => ?_)
            refine wpS_genW (a := s1.regs.rax.toBitVec) (by xent) (fun hdr hhdr => ?_)
            have hhl : hdr.length = 9 := by rw [hhdr]; simp
            have hsiB : s.regs.rsi.toBitVec = BitVec.ofNat 64 a.a.nPd := by
              apply BitVec.eq_of_toNat_eq; rw [hsi, BitVec.toNat_ofNat]; omega
            have hr12 : a.a.b.bb + s.regs.rdi.toBitVec * 8#64 = a.a.a := by
              apply BitVec.eq_of_toNat_eq
              simp only [RbA.a, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hdi]
              omega
            have hd6 : hdr.getD 6 0#64 = a.rt + 72#64 := by
              rw [hhdr]
              simp only [List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ]
              rw [hax2', hax']
            have h9 : BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64)) = BitVec.ofNat 64 a.a.nT := by
              apply BitVec.eq_of_toNat_eq
              rw [hhdr]
              simp only [List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ]
              rw [lo16_word, hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt64_of_mod16 _)]
            have hdrA : HdrA a hdr := by
              subst hhdr
              refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                simp only [lo32, hi32, List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero,
                  List.getD_cons_succ]
              · rw [RbHeap.lo32_putW2]; simp only [BitVec.toNat_setWidth, hdi, m16_32]; try rfl
              · rw [RbHeap.hi32_putW2]; rfl
              · rw [RbHeap.lo32_putW2]
                simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hdi, m16_32]
                try rfl
              · rw [RbHeap.hi32_putW2, BitVec.toNat_setWidth, hsi]; exact Nat.mod_eq_of_lt hnP
              · exact hr12
              · rw [hax2', hax']
              · rw [hax3', hax']
              · rw [hax4', hax']
            refine wpS_frame (A := (s1.regs.rax.toBitVec ↦₆₄* hdr) ∗ memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗
                ((s.regs.rsp.toBitVec - 72#64) ↦₆₄ (a.a.b.bb + s.regs.rdi.toBitVec * 8#64)) ∗ ((s.regs.r14.toBitVec + 1112#64) ↦₆₄ᵣ a.a.b.bb)) (by xent) (fun F hF => ?_)
            refine X86WP.Loop.nil_goto_at (at_rb5 hk) rfl ?_
            xstep 9
            subst hF
            xrun hk
            xcut (Cut.ms 0 ⟨hdr, mw, [], nw, x5, φ5⟩ : Cut T)
            · refine
                { toFx :=
                    { sp := ?_, r14 := hsaved.2.2.2.2.1, r15 := hsaved.2.2.2.2.2, df := rfl, kept := hkept,
                      ent := ⟨hargsT, haccT⟩, al := hsp ▸ hal, nT0 := hT0, nR0 := hR0, fit := ?_, room := ?_,
                      rep := hrep5, geo := ?_, kacc := hka5, φle := ?_,
                      φle_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext5
                        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext4
                          (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext3
                            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
                            hext3_pk) hext4_pk) hext5_pk },
                  le := Nat.zero_le _, rcx := rfl, rsi := ?_, rdi := ?_, r8 := ?_, r9 := ?_, r10 := ?_,
                  r11 := rfl, rbx := hax', rbp := hsaved.2.1, r12 := hr12, r13 := ?_, hdr := hdrA,
                  ms := ⟨hmw, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩,
                  nm := ⟨hnw, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ }
              · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 + 72#64
                rw [hsp, BitVec.sub_add_cancel]
              · show (a.rt + BitVec.ofNat 64
                  (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR + round8 (4 * a.a.nT))).toNat = _
                rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                omega
              · show IbRoomOK a.rb (a.rt + BitVec.ofNat 64
                  (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR + round8 (4 * a.a.nT))) a.rl
                rw [← hax']; exact hroom5
              · exact igeom_trans T (igeom_trans T (igeom_trans T (igeom_trans T hgeo1 hgeo2) hgeo3) hgeo4) hgeo5
              · exact Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)))
              · show a.a.b.bb + s.regs.rdi.toBitVec * 8#64 + 8#64 = a.a.a + BitVec.ofNat 64 (8 + 32 * 0)
                rw [hr12]
              · dsimp only; rw [hd6]; simp [msA]
              · dsimp only; rw [hax5', hax']
              · dsimp only; exact h9
              · show 256#64 = BitVec.ofNat 64 (if presUpTo a.a.block 0 then 256 else 0)
                simp [presUpTo]
              · dsimp only; rw [hdi]
            · rw [hax5', hax', hr12, hsiB, hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, h14'] at hm
              simp only [MemL, Frm, Core, RecsM, rbSig, Blk.cells, IbList, hA, msA, csA, rsA, nmA, rt5]
              refine Satisfies.mono ?_ hm
              xentU
            · show 14 * ph + (a.a.nT - 0) < 15 * ph
              simp only [ph]; omega

end ConLecheX86.F2.Prove.F11.Blk.RbCut
