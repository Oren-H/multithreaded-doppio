import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.F2.Prove.F9.ArmsCode2
import ConLecheX86.Prove.F9.DeclIface
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsBase2R
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of kindC KArgs Cells StackCells cells_split exit_tail ends_tail)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt DeclAt CVAt LpsAt declTag quotCode)

namespace ConLecheX86.F2.Prove.F9.Arms.QuotArm
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

/-! ## The model side -/

theorem quotM_of {C : CoreI} {K : ColdI C} {q : QuotKind} {cv : CValH} {σ σ' : DS C} {c : CInfoH} {st1 : Store}
    (h1 : K.quotPinHitH (C.store σ.core) q cv = some true)
    (h2 : K.quotPredsOkH (C.store σ.core) σ.wk (EnvV.ofT σ.env σ.wk) q = some true)
    (h3 : K.quotFormOkH (C.store σ.core) σ.wk (EnvV.ofT σ.env σ.wk) q cv = some true)
    (h4 : K.quotAtH (C.store σ.core) q cv = some (c, st1))
    (h5 : installBasisH C c { σ with core := C.withStore σ.core st1 } = .ok ((), σ')) :
    quotM C K q cv σ = .ok ((), σ') := by
  delta quotM
  simp only []
  rw [h1]; simp only []; rw [h2]; simp only []; rw [h3]; simp only []; rw [h4]; exact h5

theorem noMem_regs (t : MachineData) : t.noMem.regs = t.regs := rfl

theorem split8 (a b : BitVec 64) (n : Nat) (hb : a + 8#64 = b) (hn : 8 + n ≤ 2 ^ 64) :
    memRegion a (8 + n) = memRegion a 8 ∗ memRegion b n := by
  rw [memRegion_split a 8 n hn, ← hb]

/-- The 48 bytes below `r` (an arm's frame: four pushes, the pad, the call's return slot) as six cells. -/
theorem region48 (r : BitVec 64) :
    memRegion (r - 48#64) 48 = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  calc memRegion (r - 48#64) 48 = memRegion (r - 48#64) (8 + 40) := rfl
    _ = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) (8 + 32) := split8 _ _ _ (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)
    _ = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) (8 + 24) := by
        rw [split8 _ (r - 32#64) _ (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]
    _ = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
          memRegion (r - 24#64) (8 + 16) := by
        rw [split8 _ (r - 24#64) _ (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]
    _ = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
          memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) (8 + 8) := by
        rw [split8 _ (r - 16#64) _ (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]
    _ = _ := by rw [split8 _ (r - 8#64) _ (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]

variable [XHost] (A : ArmsIR)

/-- The arms' cells with DECL words `j` and `j + 1` taken out, at the addresses `ea`, `ea2` (the forms a load
computes). -/
theorem acells_split2 (S B : BitVec 64) (d : DeclImg) (σ : DS A.C) (g : A.G) (j : Nat) (hj : j + 1 < d.dw.length)
    (ea ea2 : BitVec 64) (hea : d.db + BitVec.ofNat 64 (8 * j) = ea) (hea2 : ea + 8#64 = ea2) :
    ACellsR A S B d σ g =
      (((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
        ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
        ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
        ((ea ↦₆₄ d.dw.getD j 0#64) ∗ ((d.db ↦₆₄* d.dw.take j) ∗
          ((ea2 ↦₆₄ d.dw.getD (j + 1) 0#64) ∗ ((ea2 + 8#64) ↦₆₄* d.dw.drop (j + 2))))) ∗
        (d.bb ↦₆₄* d.bw)) ∗ A.V S B σ g := by
  simp only [ACellsR, DeclCells]
  rw [WordList.words_cell d.db d.dw j (by lia), hea, hea2,
    List.drop_eq_getElem_cons (show j + 1 < d.dw.length from hj), pointsToWords64_cons]
  have e : d.dw[j + 1] = d.dw.getD (j + 1) 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [e]

theorem quot_cv {d : DeclImg} {σ : DS A.C} {k : Nat} {r : DeclH} {q : QuotKind} {cv : CValH}
    (hat : RecAt d.dw d.bw d.top k r) (hlive : RecLiveR A σ r)
    (hr : r = .quotDecl q cv ∨ (q = .sound ∧ r = .axiomDecl cv)) :
    CVAt d.bw d.top (d.dw.getD (4 * k + 1) 0#64) (d.dw.getD (4 * k + 2) 0#64).toNat cv ∧ CVLiveR A σ cv := by
  rcases hr with rfl | ⟨-, rfl⟩
  · exact ⟨hat.2.1, hlive⟩
  · exact ⟨hat.2.1, hlive⟩

theorem quotCode_lt (q : QuotKind) : quotCode q < 2 ^ 32 := by cases q <;> decide

omit [XHost] in
/-- The low u32 of a word, as the load at offset 0 of its cell leaves it. -/
theorem ld_lo {w a b c : BitVec 64} (hc : a + b + c - (b + a + c) = 0#64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> (8 * (a + b + c - (b + a + c)).toNat)))).toNat =
      w.toNat % 2 ^ 32 := by
  rw [hc, BitVec.toNat_zero, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := w.isLt; lia

omit [XHost] in
/-- The high u32 of a word, as the load at offset 4 of its cell leaves it. -/
theorem ld_hi {w a b : BitVec 64} :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> (8 * (a + b + 12#64 - (b + a + 8#64)).toNat)))).toNat =
      w.toNat / 2 ^ 32 := by
  have hc : a + b + 12#64 - (b + a + 8#64) = 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hc]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  have h1 : w.toNat / 2 ^ (8 * (4#64 : BitVec 64).toNat) = w.toNat / 2 ^ 32 := rfl
  rw [h1, Nat.mod_eq_of_lt (by lia : w.toNat / 2 ^ 32 < 2 ^ 32), Nat.mod_eq_of_lt (by lia)]

omit [XHost] in
/-- A BLOCK address as the code computes it: `S_BLOCK_BASE + (l << 3)`. -/
theorem blk_addr {bb v : BitVec 64} {l : Nat} (hv : v.toNat = l) (hl : l < 2 ^ 32) :
    bb + v <<< 3 = bb + BitVec.ofNat 64 (8 * l) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hv]
  lia

/-! ## The machine side: `quot_arm` -/

omit [XHost] in
/-- Two zero-extensions from 32 bits are one. -/
theorem zz (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 w))) =
      BitVec.setWidth 64 (BitVec.setWidth 32 w) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  lia

omit [XHost] in
theorem byte1 {w a b : BitVec 64} {c : Nat} (hw : w.toNat = 5 + 256 * c) (hc : c < 256) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
      (w >>> (8 * (a + b + 1#64 - (b + a)).toNat))))).toNat = c := by
  have e : a + b + 1#64 - (b + a) = 1#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, show 8 * (1#64 : BitVec 64).toNat = 8 from rfl]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  lia

omit [XHost] in
/-- The branch fact of `testl %eax, %eax` taken as nonzero. -/
theorem nz_of {w : BitVec 64} (h : (BitVec.setWidth 32 w == 0#32) = false) : BitVec.setWidth 32 w ≠ 0#32 := by
  simpa using h

def code : Program := ConLecheX86.F2.Prove.F9.Arms.Code.b_quot_arm ++ ConLecheX86.F2.Prove.F9.Arms.Code.b_quot_arm__preds

inductive Cut | entry

def cuts (x : AArgsR A QRec) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "quot_arm"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (qaCR A).args x s ∧ (qaCR A).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((qaCR A).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A)
    (hP : (quotPinCR A).Meets 0 (Kraken.Labels.label! "quot_pin_hit"))
    (hQ : (quotPredsCR A).Meets 0 (Kraken.Labels.label! "quot_preds_ok"))
    (hF : (quotFormCR A).Meets 0 (Kraken.Labels.label! "quot_form_ok"))
    (hI : (installQuotCR A).Meets 0 (Kraken.Labels.label! "env_install_quot"))
    (x : AArgsR A QRec) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts A x R ra t).Region ((qaCR A).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hk32, hrec, hr, hdn⟩, hlo, hneed⟩,
    ⟨⟨hacc, hdacc⟩, hsa⟩⟩ := hpre
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  simp only [qaCR, amCR, noMem_regs] at hneed ⊢
  simp only [qaNeed, calleeNeed] at hneed
  have hrec0 := hrec
  obtain ⟨hkn, hshape, hat, hlive⟩ := hrec
  dsimp only at hkn hat hlive
  obtain ⟨hwS, hwD, hwB⟩ := hdacc
  have ⟨hncap, hdwlen, hcap⟩ := hshape
  have hw : 4 * x.a.k + 4 ≤ x.d.dw.length := by lia
  have hea0 : x.d.db + BitVec.ofNat 64 (8 * (4 * x.a.k)) =
      BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) <<< 5 + x.d.db := by
    rw [hsi, BitVec.add_comm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    lia
  have hea1 : x.d.db + BitVec.ofNat 64 (8 * (4 * x.a.k + 1)) =
      BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) <<< 5 + x.d.db + 8#64 := by
    rw [← hea0, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  have hea2 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) <<< 5 + x.d.db + 8#64 + 8#64 =
      BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) <<< 5 + x.d.db + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have hr1080 : X86WP.RdOK (s.regs.r14.toBitVec + 1080#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 1080 8 (by lia))
  have hr1112 : X86WP.RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 1112 8 (by lia))
  have hrrec : X86WP.RdOK (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) <<< 5 + x.d.db) 32 := by
    rw [← hea0]; exact hwD.sub _ 32 (by lia)
  rw [← hsp, stack_split x.lo s.regs.rsp.toBitVec 48 (by lia), region48,
    acells_split2 A x.S x.B x.d x.σ x.g (4 * x.a.k + 1) (by lia) _ _ hea1 hea2, ← h14]
  have hst : StackAt 48 s.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd48, hwr48⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨hcv, hlv⟩ := quot_cv A hat hlive hr
  obtain ⟨hname, hlps, hty⟩ := hcv
  have hn32 := A.live_lt hlv.1.1
  have ht32 := A.live_lt hlv.2.1
  have hq32 := quotCode_lt x.a.q
  have hl32 : (x.d.dw.getD (4 * x.a.k + 1) 0#64).toNat / 2 ^ 32 < 2 ^ 32 := by
    have := (x.d.dw.getD (4 * x.a.k + 1) 0#64).isLt; lia
  have hLps := A.lps_at x.S x.B x.d _ _ hshape hlps
  have hz : ∀ a b c : BitVec 64, a + b + c - (b + a + c) = 0#64 := by intro a b c; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h48 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa48 : StackArea x.lo (s.regs.rsp.toBitVec - 48#64) := hsa.below (n := 48) (by lia)
  have hn48 : x.lo.toNat + 2048 ≤ (s.regs.rsp.toBitVec - 48#64).toNat := by
    have := s.regs.rsp.toBitVec.isLt; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  have hstk48 : StackAt 0 (s.regs.rsp.toBitVec - 48#64) := hsa48.guard (by lia)
  have E0 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, h14, h15, hdi, hsi, hk32, hdn⟩, ⟨hneed, h14', h15', hkn, hncap,
      hdwlen, hcap, hw, hea0⟩, ⟨hea1, hea2, hname, hty, hn32, ht32, hq32, hl32, h48, hn48⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _))
  clear hsp hdf hal h14 h15 hdi hsi hk32 hdn hneed h14' h15' hkn hncap hdwlen hcap hw hea0 hea1 hea2 hname hty hn32
    ht32 hq32 hl32 h48 hn48
  xrun hk
  all_goals obtain ⟨⟨hsp, hdf, hal, h14, h15, hdi, hsi, hk32, hdn⟩, ⟨hneed, h14', h15', hkn, hncap, hdwlen, hcap, hw,
              hea0⟩, ⟨hea1, hea2, hname, hty, hn32, ht32, hq32, hl32, h48, hn48⟩⟩ := E0 ()
  xcallHe hP with (⟨x.S, x.B, x.d, x.σ, x.g, x.lo,
      (x.a.q, ⟨x.a.cv, x.d.bb + BitVec.ofNat 64 (8 * ((x.d.dw.getD (4 * x.a.k + 1) 0#64).toNat / 2 ^ 32))⟩)⟩ :
      AArgsR A (QuotKind × CvL)) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [quotPinCR, amCR, callEntry, noMem_regs, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero, acells_split2 A x.S x.B x.d x.σ x.g (4 * x.a.k + 1) (by lia) _ _ hea1 hea2, ← h14]
    xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [quotPinCR, amCR, regsQNLTR, callEntry, noMem_regs, Reg64s.get64, Reg64s.set64, h48]
    refine ⟨h14, h15, ⟨?_, ?_, ?_, ?_, hLps, hlv, hdn⟩, hlo, hn48⟩
    · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; lia
    · rw [ld_lo (hz _ _ _)]; exact hname
    · exact blk_addr ld_hi hl32
    · rw [ld_lo (hz _ _ _)]
      show (x.d.dw.getD (4 * x.a.k + 2) 0#64).toNat % 2 ^ 32 = x.a.cv.type
      rw [hty]; exact Nat.mod_eq_of_lt ht32
  case hacc =>
    simp only [quotPinCR, amCR, callEntry, noMem_regs, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 _
  simp only [quotPinCR, amCR]
  refine wpS_open2 (fun b1 p1 hp => ?_)
  obtain ⟨hm1, hr1, hg1⟩ := hp
  obtain ⟨hpin, hp1⟩ := pureChk_ok hm1
  have hlo1 := A.lo_grows _ _ _ _ _ hg1 hlo
  have E1 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, h14, h15, hdi, hsi, hk32, hdn⟩, ⟨hneed, h14', h15', hkn, hncap,
      hdwlen, hcap, hw, hea0⟩, ⟨hea1, hea2, hname, hty, hn32, ht32, hq32, hl32, h48⟩, ⟨hn48, hm1, hpin, hp1⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _))
  clear hsp hdf hal h14 h15 hdi hsi hk32 hdn hneed h14' h15' hkn hncap hdwlen hcap hw hea0 hea1 hea2 hname hty hn32
    ht32 hq32 hl32 h48 hn48 hm1 hpin hp1
  xrun hk
  all_goals obtain ⟨⟨hsp, hdf, hal, h14, h15, hdi, hsi, hk32, hdn⟩, ⟨hneed, h14', h15', hkn, hncap, hdwlen, hcap, hw,
              hea0⟩, ⟨hea1, hea2, hname, hty, hn32, ht32, hq32, hl32, h48⟩, ⟨hn48, hm1, hpin, hp1⟩⟩ := E1 ()
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' rfl hkept, by xdrop hm⟩
  simp only [resZ, afterCall, MachineData.noMem] at hr1
  have hb1 : b1 = true := hr1.1 (nz_of (by assumption))
  subst hb1
  xcallHe hQ with (⟨x.S, x.B, x.d, p1.1, p1.2, x.lo, x.a.q⟩ : AArgsR A QuotKind) (frame := F2)
  case hd => decide
  case hmem =>
    simp only [quotPredsCR, amCR, callEntry, noMem_regs, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [quotPredsCR, amCR, callEntry, noMem_regs, Reg64s.get64, Reg64s.set64, h48]
    refine ⟨h14, h15, ?_, hlo1, hn48⟩
    simp only [zz, BitVec.toNat_setWidth, hdi]; lia
  case hacc =>
    simp only [quotPredsCR, amCR, callEntry, noMem_regs, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 _
  simp only [quotPredsCR, amCR]
  refine wpS_open2 (fun b2 p2 hp => ?_)
  obtain ⟨hm2, hr2, hg2⟩ := hp
  obtain ⟨hpreds, hp2⟩ := pureChk_ok hm2
  simp only [fvxR] at hpreds
  rw [hfv] at hpreds
  have hlo2 := A.lo_grows _ _ _ _ _ hg2 hlo1
  rw [acells_split2 A x.S x.B x.d p2.1 p2.2 (4 * x.a.k + 1) (by lia) _ _ hea1 hea2]
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' rfl hkept, by xdrop hm⟩
  simp only [resZ, afterCall, MachineData.noMem] at hr2
  have hb2 : b2 = true := hr2.1 (nz_of (by assumption))
  subst hb2
  xcallHe hF with (⟨x.S, x.B, x.d, p2.1, p2.2, x.lo,
      (x.a.q, ⟨x.a.cv, x.d.bb + BitVec.ofNat 64 (8 * ((x.d.dw.getD (4 * x.a.k + 1) 0#64).toNat / 2 ^ 32))⟩)⟩ :
      AArgsR A (QuotKind × CvL)) (frame := F3)
  case hd => decide
  case hmem =>
    simp only [quotFormCR, amCR, callEntry, noMem_regs, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero, acells_split2 A x.S x.B x.d p2.1 p2.2 (4 * x.a.k + 1) (by lia) _ _ hea1 hea2]
    xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [quotFormCR, amCR, regsQNLTR, callEntry, noMem_regs, Reg64s.get64, Reg64s.set64, h48, zz]
    refine ⟨h14, h15, ⟨?_, ?_, ?_, ?_, hLps, ?_, ?_⟩, hlo2, hn48⟩
    · simp only [BitVec.toNat_setWidth, hdi]; lia
    · rw [ld_lo (hz _ _ _)]; exact hname
    · exact blk_addr ld_hi hl32
    · rw [ld_lo (hz _ _ _)]
      show (x.d.dw.getD (4 * x.a.k + 2) 0#64).toNat % 2 ^ 32 = x.a.cv.type
      rw [hty]; exact Nat.mod_eq_of_lt ht32
    · rw [hp2, hp1]; exact hlv
    · rw [hp2, hp1]; exact hdn
  case hacc =>
    simp only [quotFormCR, amCR, callEntry, noMem_regs, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s3 _
  simp only [quotFormCR, amCR]
  refine wpS_open2 (fun b3 p3 hp => ?_)
  obtain ⟨hm3, hr3, hg3⟩ := hp
  obtain ⟨hform, hp3⟩ := pureChk_ok hm3
  simp only [fvxR] at hform
  rw [hfv] at hform
  have hlo3 := A.lo_grows _ _ _ _ _ hg3 hlo2
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' rfl hkept, by xdrop hm⟩
  simp only [resZ, afterCall, MachineData.noMem] at hr3
  have hb3 : b3 = true := hr3.1 (nz_of (by assumption))
  subst hb3
  xcallHe hI with (⟨x.S, x.B, x.d, p3.1, p3.2, x.lo, x.a⟩ : AArgsR A QRec) (frame := F4)
  case hd => decide
  case hmem =>
    simp only [installQuotCR, amCR, callEntry, noMem_regs, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [installQuotCR, amCR, callEntry, noMem_regs, Reg64s.get64, Reg64s.set64, h48, zz]
    refine ⟨h14, h15, ⟨?_, hk32, ?_, ?_, hr, ?_, ?_, ?_⟩, hlo3, hn48⟩
    · rw [show 32 * x.a.k = 8 * (4 * x.a.k) by lia, hea0]; exact BitVec.add_comm _ _
    · rw [hp3, hp2, hp1]; exact hrec0
    · simp only [BitVec.toNat_setWidth, hdi]; lia
    · rw [hp3, hp2, hp1]; exact hpin
    · show A.K.quotPredsOkH (stOR A p3.1) (A.fv p3.1 p3.2).wk (A.fv p3.1 p3.2) x.a.q = some true
      rw [hfv, hp3, hp2]; exact hpreds
    · show A.K.quotFormOkH (stOR A p3.1) (A.fv p3.1 p3.2).wk (A.fv p3.1 p3.2) x.a.q x.a.cv = some true
      rw [hfv, hp3]; exact hform
  case hacc =>
    simp only [installQuotCR, amCR, callEntry, noMem_regs, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s4 _
  simp only [installQuotCR, amCR]
  refine wpS_open2 (fun u p4 hp => ?_)
  obtain ⟨hm4, -, hg4⟩ := hp
  rw [hp3, hp2, hp1] at hm4
  rw [hp1] at hpreds
  rw [hp2, hp1] at hform
  split at hm4
  · exact absurd hm4 (by simp)
  next c st1 hq =>
  have hquot : quotM A.C A.K x.a.q x.a.cv x.σ = .ok ((), p4.1) := quotM_of hpin hpreds hform hq hm4
  xrun hk
  xend
  refine amC_retR A (x := x)
    (sig := { regs := fun x t => t.regs.rdi.toBitVec.toNat = quotCode x.a.q ∧
                t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.k ∧ x.a.k < 2 ^ 32 ∧ RecOKR A x.d x.σ ⟨x.a.k, x.a.r⟩ ∧
                (x.a.r = .quotDecl x.a.q x.a.cv ∨ (x.a.q = .sound ∧ x.a.r = .axiomDecl x.a.cv))
              res := resU, need := qaNeed })
    (m := fun x => quotM A.C A.K x.a.q x.a.cv x.σ) (v := ()) (σ' := p4.1) (g' := p4.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
  · rfl
  · exact hsaved
  · exact hkept
  · exact hquot
  · trivial
  · exact A.grows_trans hg1 (A.grows_trans hg2 (A.grows_trans hg3 hg4))
  rw [← hsp, stack_split x.lo s.regs.rsp.toBitVec 48 (by lia), region48]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
  xsep hm'

/-- **`quot_arm` meets `qaC A`** (M4a's `quotM q cv`) on every host that holds its code, at every placement, at the
declaration level (`AtDecl A`): RELATIVE to the contracts of `quot_pin_hit`, `quot_preds_ok`, `quot_form_ok`,
`env_install_quot`. -/
theorem quotArm_meets_code {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A)
    (hP : (quotPinCR A).Meets 0 (Kraken.Labels.label! "quot_pin_hit"))
    (hQ : (quotPredsCR A).Meets 0 (Kraken.Labels.label! "quot_preds_ok"))
    (hF : (quotFormCR A).Meets 0 (Kraken.Labels.label! "quot_form_ok"))
    (hI : (installQuotCR A).Meets 0 (Kraken.Labels.label! "env_install_quot")) :
    (qaCR A).Meets 0 (Kraken.Labels.label! "quot_arm") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts A x R ra t).runs_label (fun | .entry => r_entry A hk hfv hP hQ hF hI x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem quot_arm_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A)
    (hP : (quotPinCR A).Meets 0 (Kraken.Labels.label! "quot_pin_hit"))
    (hQ : (quotPredsCR A).Meets 0 (Kraken.Labels.label! "quot_preds_ok"))
    (hF : (quotFormCR A).Meets 0 (Kraken.Labels.label! "quot_form_ok"))
    (hI : (installQuotCR A).Meets 0 (Kraken.Labels.label! "env_install_quot")) :
    (qaCR A).Meets 0 (Kraken.Labels.label! "quot_arm") :=
  let ⟨_, hk'⟩ := ConLecheX86.F2.Prove.F9.Arms.Code.fnQuotArm_infix hk
  quotArm_meets_code A hk' hfv hP hQ hF hI

/-- The code of `check_quot` (one block). -/
def qcode : Program := ConLecheX86.F2.Prove.F9.Arms.Code.b_check_quot

omit [XHost] in
theorem quot_of_tag {r : DeclH} (h : declTag r = 5) : ∃ q cv, r = .quotDecl q cv := by
  cases r with
  | quotDecl q cv => exact ⟨q, cv, rfl⟩
  | _ => simp [declTag] at h

theorem kind_quot (q : QuotKind) (cv : CValH) (σ : DS A.C) :
    A.toIface.P.kind (.quotDecl q cv) σ = quotM A.C A.K q cv σ := rfl

omit [XHost] in
/-- `outcome_tail` with the callee's post ENTAILING the caller's (not equal to it). -/
theorem outcome_tail' {α β : Type} {c : Contract α} {c' : Contract β} {d : Nat} {x : α} {y : β} {R : SepProp}
    {ra : Int64} {t s : MachineData} {st : MachineState} (h : c.Outcome d x R ra s st)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hpost : ∀ v, c.post x s.noMem v ⊢ c'.post y t.noMem v)
    (hres : ∀ v, c.res x s.noMem v → c'.res y t.noMem v)
    (hends : ∀ a v, c.ends x s.noMem a v → c'.ends y t.noMem a v) : c'.Outcome d y R ra t st := by
  rcases h with ⟨hpc, ⟨hr1, hr2, hr3, hr4⟩, hk, hres'⟩ | ⟨he, hm⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr3
    refine Or.inl ⟨hpc, ⟨by rw [hr1, hsp], hr2, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4,
      b5.trans a5, b6.trans a6⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, hres _ hres'⟩
    rw [← hsp]
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h2 => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h3 => Satisfies.mono (sepConj_mono_left (hpost _)) h3) h2) hr4
  · exact Or.inr ⟨hends _ _ he, hm⟩

inductive QCut | entry

def qcuts (x : KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts QCut where
  lab | .entry => "check_quot"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (armCR A 5).args x s ∧ (armCR A 5).acc x s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((armCR A 5).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem q_entry {k : Nat} (hk : XInfixAt qcode k) (hQ : (qaCR A).Meets 0 (Kraken.Labels.label! "quot_arm"))
    (x : KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData) :
    (qcuts A x R ra t).Region ((armCR A 5).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨⟨h14, h15, hdi, hkn, hk32, hshape, ⟨hat, -⟩, hRL, hlo, hroom, hcurOK⟩, htag⟩,
    ⟨⟨hacc, hdacc⟩, hsa⟩, hal⟩ := hpre
  have hlive := rl_liveR A hRL
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  obtain ⟨q, cv, hr⟩ := quot_of_tag (htag 5 rfl)
  have hdn : ((A.C.store x.σ.core).decNs cv.lps).isSome :=
    decD_lps (A.rl_dec hRL) (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hr⟩))))
  have hroom' : x.lo.toNat + 4096 ≤ s.regs.rsp.toBitVec.toNat := hroom
  have hw : 4 * x.k < x.d.dw.length := by
    obtain ⟨h1, h2, h3⟩ := hshape; lia
  have hea : x.d.db + BitVec.ofNat 64 (8 * (4 * x.k)) =
      BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 + x.d.db := by
    rw [hdi, BitVec.add_comm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    lia
  have hr1080 : X86WP.RdOK (s.regs.r14.toBitVec + 1080#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hdacc.1.sub 1080 8 (by lia))
  have hrb : X86WP.RdOK (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 + x.d.db) 8 := by
    rw [← hea]; exact (hdacc.2.1.sub _ 8 (by lia))
  have hsi : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 x.k := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hat0 := hat
  have hw0 : (x.d.dw.getD (4 * x.k) 0#64).toNat = 5 + 256 * quotCode q := by
    rw [hr] at hat; exact hat.1
  have hq256 : quotCode q < 256 := by cases q <;> decide
  have hsplit := cells_split A.toIface x.S x.B x.d x.σ x.g (4 * x.k) hw _ hea
  have epre : (armCR A 5).pre x t.noMem = Cells A.toIface x.S x.B x.d x.σ x.g ∗ StackCells x.lo t.noMem := rfl
  rw [epre, hsplit, ← h14]
  have E5 := fun (_ : Unit) => (⟨⟨hsp, hdf, h14, h15, hdi, h14', h15', hr, hdn⟩, ⟨hea, hsi, hw0, hsplit, epre⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
  clear hsp hdf h14 h15 hdi h14' h15' hr hdn hea hsi hw0 hsplit epre
  xrun hk
  all_goals obtain ⟨⟨hsp, hdf, h14, h15, hdi, h14', h15', hr, hdn⟩, ⟨hea, hsi, hw0, hsplit, epre⟩⟩ := E5 ()
  refine exit_tail (c := qaCR A) (x := (⟨x.S, x.B, x.d, x.σ, x.g, x.lo, ⟨x.k, x.r, q, cv⟩⟩ : AArgsR A QRec))
    (R := R) (ra := ra) hQ (by decide) (fun m hm => ?_) hal hdf ?_ ?_ ?_
    (fun m st _ h => Or.inl (outcome_tail' h hsp hsaved hkept ?_ (fun _ _ => trivial)
      (ends_tail h14' h15' hkept)))
  · have e : StackCells x.lo t.noMem = memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) := by
      rw [hsp]; rfl
    rw [h14, ← hsplit, e] at hm
    simp only [qaCR, amCR, ACellsR, MachineData.noMem]
    rw [memRegion_zero, emp_sepConj]
    exact hm
  · simp only [qaCR, amCR, MachineData.noMem]
    refine ⟨h14, h15, ⟨?_, ?_, hk32, ⟨hkn, hshape, hat0, hlive⟩, Or.inl hr, hdn⟩, hlo, ?_⟩
    · exact byte1 hw0 hq256
    · first
        | (rw [zz]; exact hsi)
        | exact hsi
    · simp only [qaNeed, calleeNeed]; lia
  · simp only [qaCR, amCR, MachineData.noMem]
    exact ⟨⟨hacc, hdacc⟩, hsa⟩
  · exact hsa.guard (by lia)
  · intro v
    simp only [qaCR, amCR, MachineData.noMem]
    refine sepExists_elim (fun _ => sepExists_elim (fun p => pure_elim (fun ⟨hm, _, hg⟩ => ?_)))
    show _ ⊢ ∃∗ p : DS A.C × A.G, ⌜A.toIface.P.kind x.r x.σ = .ok ((), p.1) ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
      (ACellsR A x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
    refine entails_trans ?_ (sepExists_intro p)
    rw [← hsp]
    refine pure_intro ⟨?_, hg⟩
    rw [hr]; exact (kind_quot A q cv x.σ).trans hm

theorem checkQuot_meets_code {k : Nat} (hk : XInfixAt qcode k)
    (hQ : (qaCR A).Meets 0 (Kraken.Labels.label! "quot_arm")) :
    (armCR A 5).Meets 0 (Kraken.Labels.label! "check_quot") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (qcuts A x R ra t).runs_label (fun | .entry => q_entry A hk hQ x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

theorem check_quot_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k)
    (hQ : (qaCR A).Meets 0 (Kraken.Labels.label! "quot_arm")) :
    (armCR A 5).Meets 0 (Kraken.Labels.label! "check_quot") :=
  let ⟨_, hk'⟩ := ConLecheX86.F2.Prove.F9.Arms.Code.fnQuot_infix hk
  checkQuot_meets_code A hk' hQ

end ConLecheX86.F2.Prove.F9.Arms.QuotArm
