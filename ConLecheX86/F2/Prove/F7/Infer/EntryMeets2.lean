import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.Prove.Rules.Prefetch
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.Infer.PutInlineDef
import ConLecheX86.F2.Prove.F7.Infer.PutAt
import ConLecheX86.F2.Prove.F7.Infer.FarT1
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open ConLecheX86.F2.Prove.Kept.TypeBit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

variable [XHost] {L : Lim2} (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## Small lemmas -/

omit [XHost] in
theorem t1_ge_of_ult {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simpa [BitVec.ult] using h

/-- A weaker memory assertion at the same point. -/
theorem t1_wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

omit [XHost] in
/-- A weaker memory assertion at an exit to a label. -/
theorem t1_exit_mem {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {M : DataMem → Prop}
    {P' : SepProp} (hM : ∀ m, M m → SepProp.Satisfies P' m) (h : ExitS E a s (SepProp.Satisfies P')) :
    ExitS E a s M :=
  fun m hm => h m (hM m hm)

omit [XHost] in
/-- A return with nothing pushed: `kr_type_get`'s cells of the ghost and the frame are the knot's cells and words
again, the return cell is given back as a region. -/
theorem t1_ret_mem {S B lim lo r : BitVec 64} {φ : Nat} {e : Bool} {x : KImg V}
    {a : ConLecheX86.F2.Prove.Kept.TypeGet.Args} {Fr R : SepProp} {ra : BitVec 64} {m : DataMem}
    (heq : (KCells V S B x ∗ KnotWords S lim φ false ∗ memRegion lo (r.toNat - lo.toNat)) =
      (ConLecheX86.F2.Prove.Kept.TypeGet.Cells S B a ∗ Fr))
    (he : e = false)
    (hm : m ⊨ (r ↦₆₄ ra) ∗ ((ConLecheX86.F2.Prove.Kept.TypeGet.Cells S B a ∗ Fr) ∗ R)) :
    m ⊨ memRegion r 8 ∗ ((KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  subst he
  rw [← heq] at hm
  refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (sepConj_mono_left (pointsTo64_memRegion r ra))) hm
  rw [emp_sepConj]
  exact SepProp.entails_refl _

omit [XHost] in
/-- The entry's one test of `S_EAGER | io` found zero: the tower's byte and `io` are both zero. -/
theorem t1_or_zero {a b : BitVec 32} (h : a ||| b = 0#32) : a = 0#32 ∧ b = 0#32 :=
  BitVec.or_eq_zero_iff.1 h

omit [XHost] in
/-- The tower's byte, zero-extended, is zero: the plain tower. -/
theorem t1_e_false {e : Bool} (h : BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat)) = 0#32) :
    e = false := by
  cases e
  · rfl
  · exact absurd h (by decide)

omit [XHost] in
/-- **The memory at `infer__miss`'s return**: the return cell and the one saved word given back to the stack area,
the post's parts `A B C`, the caller's frame. -/
theorem ret_mem1 {m : DataMem} {r lo ra v1 : BitVec 64} {A B C R : SepProp}
    (h8 : lo.toNat + 8 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra) ∗ ((r - 8#64) ↦₆₄ v1) ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion r 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 8) h8]
  have e1 : r - BitVec.ofNat 64 8 = r - 8#64 := rfl
  have e2 : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _))) ?_
  xent

/-! ## The regions -/

set_option maxHeartbeats 8000000 in
/-- The entry: the fuel step (a give-up), one test of `S_EAGER | io`: `io = 1` or the eager tower through the
stack guard at `infer__gslow` (a give-up) to `infer__slow`, else the plain read of T1: unit `h + 4` for a node that
is not 12 bytes (nonzero: the answer; zero: through the stack guard at `infer__gmiss` (a give-up) to
`infer__miss`), the probe of T1M for a 12-byte node (`infer__probe`). -/
theorem r_entry {k : Nat} (hk : XInfixAt InferE.code k)
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (hT1 : T1Inline V probeT)
    (n : Nat) (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K probeT n y R ra t).Region ((inferC V K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hn, htop, hlo, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; lia
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hrs : RdOK s.regs.rsp.toBitVec 8 := by
    have := (harea.guard (slack := 0) (by have := harea.1; lia)).1
    simpa using this
  rw [← h14]
  xrun hk
  all_goals try
    xend
    exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  all_goals have hf : (1#64).ult (BitVec.ofNat 64 y.φ) = true := by assumption
  all_goals have hφ1 := fuel_two hf htop'
  all_goals try rw [fuel_sub1 (Nat.le_of_succ_le hφ1) htop']
  all_goals try
    have hge := t1_ge_of_ult (a := s.regs.rsp.toBitVec) (b := y.lim) (by assumption)
    xcut .slow
    · exact ⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hge, hacc,
        harea⟩
    · simp only [FuelMem, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hrt, ← h14]
      xsep hm
  have hz2 : BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 y.e.toNat)) = 0#32 ∧
      BitVec.setWidth 32 s.regs.rsi.toBitVec = 0#32 := by
    first
      | exact t1_or_zero (by assumption)
      | exact (t1_or_zero (by assumption)).symm
      | exact t1_or_zero (beq_iff_eq.1 (by assumption))
      | exact (t1_or_zero (beq_iff_eq.1 (by assumption))).symm
      | exact ⟨by assumption, by assumption⟩
      | exact (by assumption)
  have he : y.e = false := t1_e_false hz2.1
  have hio : y.a.f = false := resB_false hsi hz2.2
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
  obtain ⟨a, F0, heq0, hah, hae, hlen, hbig, hcap, hsok, hnb, hBr, hTr, hhit, hnone⟩ :=
    hT1 y.S y.B y.lim (y.φ - 1) y.fe y.x y.σ y.a.i emp hrep hlive hacc
  have heq := ConLecheX86.F2.Prove.Kept.with_area (M := memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) heq0
  obtain ⟨Fr, hFr⟩ : ∃ Fr : SepProp, Fr = (F0 ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) := ⟨_, rfl⟩
  rw [← hFr] at heq
  have hT : T1Facts V probeT y t a Fr :=
    ⟨heq, hah, hae, hio, he, hlen, hbig, hcap, hsok, hnb, hBr, hTr, hhit, hnone⟩
  refine t1_wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((ConLecheX86.F2.Prove.Kept.TypeGet.Cells s.regs.r14.toBitVec s.regs.r15.toBitVec a ∗ Fr) ∗ R)) ?_ ?_
  · rw [h14, h15, ← hrt, he, ← heq]
    simp only [KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
  have hB : RdOK s.regs.r15.toBitVec (4 * a.us.length) := by rw [h15]; exact hBr
  have hj0 : s.regs.rdi.toBitVec.toNat < a.us.length := by lia
  have hpow : (ConLecheX86.F2.Prove.Kept.SX a.t1).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  rcases Bool.eq_false_or_eq_true (ConLecheX86.F2.Prove.Kept.smallU a.us y.a.i) with hs0 | hs0
  · have htag : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (a.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
        5#32) = false := by rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi, hs0]; rfl
    obtain ⟨-, hbb, hBt⟩ := hTr
    rw [← h15] at hbb
    rw [hbb] at hBt
    have hh : y.a.i < 2 ^ 32 := (live_facts hrep.1 hlive).2.2.2.2
    obtain ⟨H, hH, -⟩ := bit_cell (B := s.regs.r15.toBitVec) hdi hh hsok.bitLen
    have hbr := bit_rd hdi hh hBt
    rw [hbb, hH]
    xnormt
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := a.us) (by xent) hB (fun hUa => ?_)
    obtain ⟨rt0, at0⟩ := hUa.tag s.regs.rdi.toBitVec hj0
    xstep 4
    rotate_left
    ·
      rename_i h; rw [htag] at h; exact absurd h (by decide)
    xrun hk
    ·
      have hr0 := ConLecheX86.F2.Prove.Kept.side_rax0 a.t1 (D := 5120#64) hsok.ord rfl (by decide) hdi hh hsok.lg_pos hsok.lg_le
      obtain ⟨w, hw⟩ : ∃ w, s.regs.rdi.toBitVec * 4#64 + 5120#64 &&& BitVec.ofNat 64 ((a.t1.n - 1) * 8) = w := ⟨_, rfl⟩
      rw [hw] at hr0 ⊢
      xcut (.probe a Fr ((ConLecheX86.F2.Prove.Kept.SX a.t1).place y.a.i 0))
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo,
          hacc, harea⟩, hT, hs0, rfl, hr0, ConLecheX86.Prove.Kept.XImg.at_home _ _, F0, hFr⟩
      · simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
        rw [hrt, ← h14, ← h15, hbb, hH]
        xsep hm
      · show 4 + ConLecheX86.Prove.Kept.XImg.left _ _ _ < 2 ^ 64
        have := ConLecheX86.Prove.Kept.XImg.left_le (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i ((ConLecheX86.F2.Prove.Kept.SX a.t1).place y.a.i 0)
        lia
    ·
      have hclr := bit_clear hdi hh (by assumption)
      have hnone' : (ConLecheX86.F2.Prove.Kept.SX a.t1).find y.a.i = none := hsok.miss hclr
      have hs' : ConLecheX86.F2.Prove.Kept.smallU a.us a.h = true := by rw [hah]; exact hs0
      obtain ⟨w, hw⟩ : ∃ w, s.regs.rdi.toBitVec * 4#64 + 5120#64 &&& BitVec.ofNat 64 ((a.t1.n - 1) * 8) = w := ⟨_, rfl⟩
      rw [hw]
      clear hw
      refine t1_wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗
          KnotWords y.S y.lim (y.φ - 1) false ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
      · rw [← hrt, heq]
        simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
        rw [hrt, ← h14, ← h15, hbb, hH]
        xent
      simp only [KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14]
      xrun hk
      all_goals try
        xend
        exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
          (end_any hm (by xent))
      have hge := t1_ge_of_ult (a := s.regs.rsp.toBitVec) (b := y.lim) (by assumption)
      xcut (.miss a Fr)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hge, hacc,
          harea⟩, hT, ?_⟩
        rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah,
          ConLecheX86.F2.Prove.Kept.SideGet.get_none hnone']
      · rw [← heq]
        simp only [KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hrt, ← h14]
        xsep hm
  have hs' : ConLecheX86.F2.Prove.Kept.smallU a.us a.h = false := by rw [hah]; exact hs0
  have hj4 : s.regs.rdi.toBitVec.toNat + 4 < a.us.length := by have := hbig hs0; lia
  xnormt
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := a.us) (by xent) hB (fun hUa => ?_)
  obtain ⟨rt0, at0⟩ := hUa.tag s.regs.rdi.toBitVec hj0
  obtain ⟨rt4, at4⟩ := hUa.unit s.regs.rdi.toBitVec 16 4 rfl hj4
  xstep 4
  ·
    have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (a.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
      5#32) = false := by assumption
    rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi, hs0] at hu
    exact absurd hu (by decide)
  xrun hk stops ["infer__gmiss"]
  ·
    have hz : a.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
    rw [hdi] at hz
    refine t1_exit_mem (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗
        KnotWords y.S y.lim (y.φ - 1) false ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
      (fun m0 hm0 => ?_) ?_
    · rw [← hrt, heq]
      simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [hrt, ← h14, ← h15]
      xsep hm0
    simp only [KnotWords, LimitCell, FuelCell, TowerCell]
    rw [← h14]
    xrun hk
    all_goals try
      xend
      exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
        (end_any hm (by xent))
    have hge := t1_ge_of_ult (a := s.regs.rsp.toBitVec) (b := y.lim) (by assumption)
    xcut (.miss a Fr)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hge, hacc,
        harea⟩, hT, ?_⟩
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_big hs', hah, hz]; rfl
    · rw [← heq]
      simp only [KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hrt, ← h14]
      xsep hm
  ·
    have hnz : (a.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 == 0#32) = false := by assumption
    rw [hdi] at hnz
    have hne : ConLecheX86.F2.Prove.Kept.TypeGet.plain a ≠ 0 := by
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_big hs', hah]; intro h0
      have : a.us.getD (y.a.i + 4) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [this] at hnz; exact absurd hnz (by decide)
    have hm1 : probeT y.fe y.e y.a.i y.σ = .ok (some (ConLecheX86.F2.Prove.Kept.TypeGet.plain a), y.σ) := by
      rw [he]; exact (hhit hne).1
    xend
    refine rmC.out_ret V (ConLecheX86.F2.Prove.Kept.TypeGet.plain a) y.σ y.x (y.φ - 1)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨by show inferM K (f + 1) y.a y.fe y.e y.σ = _; rw [inferM_false K hio, hK]; exact slotI_hit hm1, ⟨?_, (hhit hne).2⟩, hrep,
        ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩,
        ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.sub_le _ _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
    · show (BitVec.setWidth 64 (a.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32)).toNat = _
      rw [hdi, BitVec.toNat_setWidth, ConLecheX86.F2.Prove.Kept.TypeGet.plain_big hs', hah]
      have := (a.us.getD (y.a.i + 4) 0#32).isLt
      lia
    · refine t1_ret_mem V (ra := ra.toBitVec) heq he ?_
      simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [hrt, ← h14, ← h15]
      xsep hm

set_option maxHeartbeats 8000000 in
/-- `infer__probe`: one probe of T1M (`kr_type_get`'s `r_probe` with `r8` for the slot word): the next slot, an
empty slot or the slot of `h` with memo `0` (each through the stack guard at `infer__gmiss` (a give-up) to
`infer__miss`), or the slot of `h` with its answer (the return). -/
theorem r_probe {k : Nat} (hk : XInfixAt InferE.code k)
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (n : Nat) (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (p : Nat) :
    (cuts V K probeT n y R ra t).Region ((inferC V K n).Outcome 0 y R ra t) (.probe a Fr p) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hacc,
    harea⟩, hT, hs, hrcx, hrax, hat, F0, hFr⟩ := hpre
  obtain ⟨heq, hah, hae, hio, he, hlen, hbig, hcap, hsok, hnb, hBr, hTr, hhit, hnone⟩ := id hT
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
  have hh : y.a.i < 2 ^ 32 := (live_facts hrep.1 hlive).2.2.2.2
  have hrs : RdOK s.regs.rsp.toBitVec 8 := by
    have := (harea.guard (slack := 0) (by have := harea.1; lia)).1
    simpa using this
  have hs' : ConLecheX86.F2.Prove.Kept.smallU a.us a.h = true := by rw [hah]; exact hs
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  rw [← h14, ← hrcx, hrt]
  have hTb : RdOK a.t1.base (8 * a.t1.slots.length) := hTr.1
  replace hTr := hTr.1
  rw [← hrcx] at hTr
  have hfree : ConLecheX86.Prove.Kept.XImg.Free (ConLecheX86.F2.Prove.Kept.SX a.t1) := ConLecheX86.F2.Prove.Kept.SP.free hsok.toSideOK
  have hwl' : p < (ConLecheX86.F2.Prove.Kept.SX a.t1).n := hat.lt
  have hwl : p < a.t1.slots.length := by rw [hsok.len]; exact hwl'
  have hi : s.regs.rax.toBitVec.toNat / 8 = p := by lia
  have hsl : a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = (ConLecheX86.F2.Prove.Kept.SX a.t1).slot p := by
    rw [hi]; rfl
  have hpow : (ConLecheX86.F2.Prove.Kept.SX a.t1).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  xrun hk stops ["infer__gmiss"]
  ·
    have hz : (ConLecheX86.F2.Prove.Kept.SX a.t1).slot p = 0#64 := by rw [← hsl]; assumption
    have hnone' : (ConLecheX86.F2.Prove.Kept.SX a.t1).find y.a.i = none := ConLecheX86.Prove.Kept.XImg.find_empty hfree hat hz
    refine t1_exit_mem (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗
        KnotWords y.S y.lim (y.φ - 1) false ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
      (fun m0 hm0 => ?_) ?_
    · rw [← hrt, heq]
      simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [hrt, ← h14, ← hrcx]
      xsep hm0
    simp only [KnotWords, LimitCell, FuelCell, TowerCell]
    rw [← h14]
    xrun hk
    all_goals try
      xend
      exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
        (end_any hm (by xent))
    have hge := t1_ge_of_ult (a := s.regs.rsp.toBitVec) (b := y.lim) (by assumption)
    xcut (.miss a Fr)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hge, hacc,
        harea⟩, hT, ?_⟩
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah,
        ConLecheX86.F2.Prove.Kept.SideGet.get_none hnone']
    · rw [← heq]
      simp only [KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hrt, ← h14]
      xsep hm
    · show 3 < 4 + ConLecheX86.Prove.Kept.XImg.left (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i p
      lia
  ·
    have hnz := ConLecheX86.Prove.Kept.XGet.XB.ne_of_beq0 (v := a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := ConLecheX86.Prove.Kept.XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have ho : ConLecheX86.Prove.Kept.XImg.Other (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i p := ⟨hnz, hne⟩
    have hra := ConLecheX86.Prove.Kept.XImg.next_bytes hrax (Nat.lt_of_lt_of_le hwl' hpow)
    have hg := ConLecheX86.F2.Prove.Kept.grp_ne hra (by assumption)
    xcut (.probe a Fr (p + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hacc,
        harea⟩, hT, hs, hrcx, hra, ConLecheX86.Prove.Kept.XImg.at_next hfree hsok.ord hsok.lg_pos hat ho hg, F0, hFr⟩
    · simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [hrt, ← h14, ← hrcx]
      xsep hm
    · exact Nat.add_lt_add_left (ConLecheX86.Prove.Kept.XImg.left_next hfree ho hg) 4
  ·
    have hnz := ConLecheX86.Prove.Kept.XGet.XB.ne_of_beq0 (v := a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := ConLecheX86.Prove.Kept.XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have ho : ConLecheX86.Prove.Kept.XImg.Other (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i p := ⟨hnz, hne⟩
    have hg := ConLecheX86.F2.Prove.Kept.grp_eq (ConLecheX86.Prove.Kept.XImg.next_bytes hrax (Nat.lt_of_lt_of_le hwl' hpow)) (by assumption)
    refine t1_wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗
        KnotWords y.S y.lim (y.φ - 1) false ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
    · rw [← hrt, heq]
      simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [hrt, ← h14, ← hrcx]
      xent
    simp only [KnotWords, LimitCell, FuelCell, TowerCell]
    rw [← h14]
    xstep 2
    · xend
      exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
        (end_any hm (by xent))
    have hge := t1_ge_of_ult (a := s.regs.rsp.toBitVec) (b := y.lim) (by assumption)
    have hroom : y.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
    have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have heq2 := heq
    rw [hFr, hrt, ConLecheX86.F2.Prove.F7.Infer.far_room hroom] at heq2
    xstep 1
    refine ConLecheX86.F2.Prove.Kept.wpS_far hfar (X := ConLecheX86.F2.Prove.Kept.SX a.t1) (h := y.a.i)
      (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ConLecheX86.F2.Prove.F7.Infer.T1Side y.S y.B a ∗ F0 ∗
        memRegion y.lo (s.regs.rsp.toBitVec.toNat - 72 - y.lo.toNat)) ∗ R) ?_ hdi hh hsok.far
      (ConLecheX86.Prove.Kept.XImg.at_end hfree hsok.ord hsok.lg_pos hat ho hg) hdf (by show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; lia)
      ((StackArea.guard (slack := 56) (lo := y.lo) (r := s.regs.rsp.toBitVec - 8#64 - 8#64) (ConLecheX86.F2.Prove.F7.Infer.area_below harea (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))) hSr hTb ?_
    · refine entails_trans (Q := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗
        KnotWords y.S y.lim (y.φ - 1) false ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
      · simp only [KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h14]
        xent
      · rw [heq2, h14]
        xent
    intro s1 hax1
    simp only [ConLecheX86.F2.Prove.Kept.farAfter]
    xrun hk
    xcut (.probe a Fr ((ConLecheX86.F2.Prove.Kept.SX a.t1).stop y.a.i))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hacc,
        harea⟩, hT, hs, hrcx, hax1, ConLecheX86.Prove.Kept.XImg.at_far _ _, F0, hFr⟩
    · rw [hFr, hrt, ConLecheX86.F2.Prove.F7.Infer.far_room hroom, ← h14, show s.regs.rsp.toBitVec - 8#64 - 64#64 = s.regs.rsp.toBitVec - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      rw [← h14] at hm
      xsep hm
    · exact Nat.add_lt_add_left (ConLecheX86.Prove.Kept.XImg.left_far hfree ho) 4
  ·
    have hnz := ConLecheX86.Prove.Kept.XGet.XB.ne_of_beq0
      (v := a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := ConLecheX86.Prove.Kept.XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hv := ConLecheX86.F2.Prove.Kept.SideGet.get_some (ConLecheX86.Prove.Kept.XImg.find_here hfree hat hnz hl)
    have hz0 : a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32 = 0#64 := by assumption
    refine t1_exit_mem (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗
        KnotWords y.S y.lim (y.φ - 1) false ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
      (fun m0 hm0 => ?_) ?_
    · rw [← hrt, heq]
      simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [hrt, ← h14, ← hrcx]
      xsep hm0
    simp only [KnotWords, LimitCell, FuelCell, TowerCell]
    rw [← h14]
    xrun hk
    all_goals try
      xend
      exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
        (end_any hm (by xent))
    have hge := t1_ge_of_ult (a := s.regs.rsp.toBitVec) (b := y.lim) (by assumption)
    xcut (.miss a Fr)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hge, hacc,
        harea⟩, hT, ?_⟩
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah, hv, ← ConLecheX86.F2.Prove.Kept.SideGet.hi32_val,
        ← hsl]
      have := congrArg BitVec.toNat hz0
      rw [BitVec.toNat_ushiftRight] at this
      simpa [Nat.shiftRight_eq_div_pow] using this
    · rw [← heq]
      simp only [KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hrt, ← h14]
      xsep hm
    · show 3 < 4 + ConLecheX86.Prove.Kept.XImg.left (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i p
      lia
  ·
    have hnz := ConLecheX86.Prove.Kept.XGet.XB.ne_of_beq0
      (v := a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := ConLecheX86.Prove.Kept.XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hv := ConLecheX86.F2.Prove.Kept.SideGet.get_some (ConLecheX86.Prove.Kept.XImg.find_here hfree hat hnz hl)
    have hnz0 := ConLecheX86.Prove.Kept.XGet.XB.ne_of_beq0
      (v := a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32) (by assumption)
    have hval : (a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat =
        ConLecheX86.F2.Prove.Kept.TypeGet.plain a := by
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah, hv, ← ConLecheX86.F2.Prove.Kept.SideGet.hi32_val,
        ← hsl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hne : ConLecheX86.F2.Prove.Kept.TypeGet.plain a ≠ 0 := by
      rw [← hval]; intro h0; exact hnz0 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hm1 : probeT y.fe y.e y.a.i y.σ = .ok (some (ConLecheX86.F2.Prove.Kept.TypeGet.plain a), y.σ) := by
      rw [he]; exact (hhit hne).1
    xend
    refine rmC.out_ret V (ConLecheX86.F2.Prove.Kept.TypeGet.plain a) y.σ y.x (y.φ - 1)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨by show inferM K (f + 1) y.a y.fe y.e y.σ = _; rw [inferM_false K hio, hK]; exact slotI_hit hm1, ⟨hval, (hhit hne).2⟩, hrep,
        ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩,
        ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.sub_le _ _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
    refine t1_ret_mem V (ra := ra.toBitVec) heq he ?_
    simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
    rw [hrt, ← h14, ← hrcx]
    xsep hm

set_option maxHeartbeats 8000000 in
/-- `infer__miss`: the plain read of T1 is `0`. Inside an overlay (`S_OVL_N ≠ 0`): `infer__slow`. Outside one:
one push, the call of `infer_body` (the probe's answer is `none`), the put, the pop and the return. -/
theorem r_miss {k : Nat} (hk : XInfixAt InferE.code k)
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    {np : Nat} (hnp : np + 512 ≤ cStackSlack)
    (hput : (typePutK V putT np).Meets 0 (Kraken.Labels.label! "kr_type_put")) (hPI : T1PutInline V putT)
    (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (n : Nat) (hbody : ∀ f, 1 ≤ f → f < n → KnotBelow V K (f + 1) → (bodyR V K L f).Meets 0 (Kraken.Labels.label! "infer_body"))
    (hbelow : KnotBelow V K n) (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) :
    (cuts V K probeT n y R ra t).Region ((inferC V K n).Outcome 0 y R ra t) (.miss a Fr) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hge, hacc,
    harea⟩, hT, hp0⟩ := hpre
  obtain ⟨heq, hah, hae, hio, he, hlen, hbig, hcap, hsok, hnb, hBr, hTr, hhit, hnone⟩ := id hT
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hi32 : y.a.i < 2 ^ 32 := (live_facts hrep.1 hlive).2.2.2.2
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
  simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
  rw [← h14]
  xrun hk
  all_goals try
    have hN : (BitVec.ofNat 64 a.n == 0#64) = false := by assumption
    xcut .slow
    · exact ⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hge, hacc,
        harea⟩
    · simp only [FuelMem]
      rw [he, heq]
      simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [← h14]
      xsep hm
  have hN : BitVec.ofNat 64 a.n = 0#64 := by assumption
  have hn0 : a.n = 0 := ConLecheX86.Prove.Kept.TypeGet.n_eq hN hnb
  have hm1 : probeT y.fe y.e y.a.i y.σ = .ok (none, y.σ) := by rw [he]; exact hnone hp0 hn0
  refine t1_wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗
      KnotWords y.S y.lim (y.φ - 1) y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [← hrt, he, heq]
    simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
    rw [← h14]
    xent
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  have h8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  have h16 : y.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := harea.below (n := 16) h16
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) (by lia)
  rw [memRegion_split_below (n := 8) h8]
  xrun hk
  xcallK (hbody f (by lia) (Nat.lt_succ_self f) hbelow) with
    (⟨y.S, y.B, y.fe, y.x, y.σ, y.φ - 1, y.e, y.lo, y.lim, ⟨y.a.i, false, y.a.d⟩⟩ : KArgs V HFD) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hr8]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    exact ⟨hdi, by show s.regs.rsi.toBitVec.toNat = 0; rw [hsi, hio]; rfl, hdx, hlive⟩
  case hrep => exact hrep
  case hn => show y.φ - 1 ≤ f; lia
  case htop => show y.φ - 1 ≤ fuelTop; lia
  case hlo => exact hlo
  case hneed => show y.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; unfold cStackSlack at hlo; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
  case hret =>
    intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2' hext2_pk
    have hΦ2 : φ2 ≤ y.φ - 1 := hφ2'
    have hG2 : KGeom V y.x x2 := hgeo2
    have hX2 : y.σ.store.Ext σ2.store := hext2
    have hX2_pk := hext2_pk
    have hb2 : inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF y.e (K y.fe f y.e) y.fe y.a.d y.a.i y.σ = .ok (v2, σ2) := hm2
    obtain ⟨hv2, hl2⟩ := hres2
    obtain ⟨-, -, -, -, hv32⟩ := live_facts hrep2.1 hl2
    obtain ⟨us, mT, Fp0, hcells0, hh2, hh5, hul, hmok, hBw, hNw, hMw, hpost0⟩ :=
      hPI y.S y.B y.lim φ2 y.fe x2 σ2 y.a.i v2 emp hrep2 (hlive.ext hX2) hl2 (hacc.of_geom hG2)
    obtain ⟨Fp, hFp⟩ : ∃ Fp : SepProp, Fp = (Fp0 ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) := ⟨_, rfl⟩
    have hcells := ConLecheX86.F2.Prove.Kept.with_area (M := memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) hcells0
    rw [← hFp] at hcells
    have hroom : y.lo.toNat + 64 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by unfold cStackSlack at hlo; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = y.a.i := zx32 hdi hi32
    have hBr' : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [h15]; exact hBw
    have hax : s2.regs.rax.toBitVec.toNat % 2 ^ 32 = v2 := by
      rw [show s2.regs.rax.toBitVec.toNat = v2 from hv2]; exact Nat.mod_eq_of_lt hv32
    refine t1_wpS_ent (P' := (PutCells s.regs.r14.toBitVec s.regs.r15.toBitVec us mT ∗ Fp) ∗ ?Xr) ?_ ?_
    case refine_1 =>
      rw [h14, h15, ← hcells]
      simp only [KAt]
      rw [he]
      xent
    simp only [PutCells, TowerCell, T1MCells, SideCells]
    xnormt
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := us) (by xent) hBr' (fun hUp => ?_)
    obtain ⟨rp0, ap0⟩ := hUp.unit0 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) (by rw [hbx]; lia)
    obtain ⟨rp1, ap1⟩ := hUp.tag (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) (by rw [hbx]; lia)
    xstep 6
    rotate_left 1
    ·
      have hg : us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32 &&& 1024#32
          = 0#32 := by assumption
      rw [hbx] at hg
      have hn : ConLecheX86.F2.Prove.Kept.nres us y.a.i = false := by
        have := ConLecheX86.F2.Prove.Kept.guard_eq us y.a.i; rw [hg] at this; simpa using this
      have ht : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8
          (us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32)) - 5#32) = false := by
        assumption
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hbx] at ht
      have hs : ConLecheX86.F2.Prove.Kept.smallU us y.a.i = true := by simpa using ht
      obtain ⟨σ', x', hu3, hrep3, hG3', hX3', hpk3', hpost0'⟩ := hpost0 hn
      have hpost' := (ConLecheX86.F2.Prove.Kept.with_area (M := memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) hpost0'.symm).symm
      rw [← hFp] at hpost'
      rw [putUs_small v2 hs, putM_small mT v2 hs] at hpost'
      have hu3' : putT y.fe y.e y.a.i v2 σ2 = .ok ((), σ') := by rw [he]; exact hu3
      refine exit_runs (fun m hm => ?_)
      refine runs_trans (ConLecheX86.F2.Prove.Kept.InferPut.pt1m_runs (InferE.put_at hk) (h := y.a.i) (v := v2)
        (b := s.regs.rbx.toBitVec) (ra := ra)
        (F := (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec us ∗ (s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 false.toNat) ∗
          (Fp0 ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - 64 - y.lo.toNat)) ∗ R)
        hmok hbx hi32 hv2 hv32 hSw (by show T1Wr s.regs.r15.toBitVec mT; rw [h15]; exact hMw) hsr (by first | rfl | exact hdf) hal'
        (StackArea.guard (slack := 56) (ConLecheX86.F2.Prove.F7.Infer.area_below harea (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) hfar ?_) (fun st hst => ?_)
      · try dsimp only
        rw [show s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        rw [hFp, ConLecheX86.F2.Prove.Kept.area_top 64 hroom] at hm
        simp only [T1MCells, SideCells]
        xsep hm
      · obtain ⟨hpc, hrsp', hbx', hax', hbp', h12', h13', h14', h15', hdf', -, hm'⟩ := hst
        rw [hpc]
        refine Runs.done (Or.inl ?_)
        refine rmC.out_ret V v2 σ' x' φ2 ?_ (by rw [hdf']) ?_ Kept.intro
          ⟨by show inferM K (f + 1) y.a y.fe y.e y.σ = _; rw [inferM_false K hio, hK]; exact slotI_miss hm1 hb2 hu3',
            ⟨by show st.data.regs.rax.toBitVec.toNat = v2; rw [hax']; exact hv2, hl2.ext hX3'⟩, hrep3,
            hG2.trans hG3', hX2.trans hX3', by lia,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hX3' hX2_pk hpk3'⟩ ?_
        · rw [hrsp']
          show s.regs.rsp.toBitVec - 8#64 + 16#64 = _
          rw [hsp]
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · exact ⟨(UInt64.toBitVec_inj.mp hbx').trans hsaved.1, hbp'.trans hsaved.2.1, h12'.trans hsaved.2.2.1,
            h13'.trans hsaved.2.2.2.1, h14'.trans hsaved.2.2.2.2.1, h15'.trans hsaved.2.2.2.2.2⟩
        · rw [hrt]
          refine ret_mem1 (ra := ra.toBitVec) (v1 := s.regs.rbx.toBitVec) (A := KCells V y.S y.B x')
            (B := KnotWords y.S y.lim φ2 y.e)
            (C := { regs := HFD.regs, res := resH : KSig HFD Handle }.xcells y.a) h8 (SepProp.Satisfies.mono ?_ hm')
          refine SepProp.entails_trans (?_ : _ ⊢ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
              ((KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ2 false ∗
                memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ R)) ?_
          · rw [← hpost', hFp, ConLecheX86.F2.Prove.Kept.area_top 64 hroom]
            simp only [PutCells, TowerCell]
            try dsimp only
            rw [show s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14, h15]
            xent
          · rw [he]
            simp only [KnotWords, LimitCell, FuelCell, TowerCell]
            xent
    ·
      have hg : us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32 &&& 1024#32
          = 0#32 := by assumption
      rw [hbx] at hg
      have hn : ConLecheX86.F2.Prove.Kept.nres us y.a.i = false := by
        have := ConLecheX86.F2.Prove.Kept.guard_eq us y.a.i; rw [hg] at this; simpa using this
      have ht : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8
          (us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32)) - 5#32) = true := by
        assumption
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hbx] at ht
      have hs : ConLecheX86.F2.Prove.Kept.smallU us y.a.i = false := by simpa using ht
      have hb5 := hh5 hs
      have hNw' := hNw hs _ hbx
      rw [← h15] at hNw'
      obtain ⟨σ', x', hu3, hrep3, hG3', hX3', hpk3', hpost0'⟩ := hpost0 hn
      have hpost' := (ConLecheX86.F2.Prove.Kept.with_area (M := memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) hpost0'.symm).symm
      rw [← hFp] at hpost'
      rw [putUs_word v2 hs, putM_word mT v2 hs] at hpost'
      have hu3' : putT y.fe y.e y.a.i v2 σ2 = .ok ((), σ') := by rw [he]; exact hu3
      xrun hk
      xend
      refine rmC.out_ret V v2 σ' x' φ2 ?_ (by first | rfl | exact hdf)
        (by first
          | exact hsaved
          | exact ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2⟩) Kept.intro
        ⟨by show inferM K (f + 1) y.a y.fe y.e y.σ = _; rw [inferM_false K hio, hK]; exact slotI_miss hm1 hb2 hu3',
          ⟨hv2, hl2.ext hX3'⟩, hrep3, hG2.trans hG3', hX2.trans hX3', by lia,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hX3' hX2_pk hpk3'⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = _
        rw [hsp]
      · rw [hrt]
        refine ret_mem1 (ra := ra.toBitVec) (v1 := s.regs.rbx.toBitVec) (A := KCells V y.S y.B x')
          (B := KnotWords y.S y.lim φ2 y.e)
          (C := { regs := HFD.regs, res := resH : KSig HFD Handle }.xcells y.a) h8 (SepProp.Satisfies.mono ?_ hm)
        refine SepProp.entails_trans (?_ : _ ⊢ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
            ((KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ2 false ∗
              memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ R)) ?_
        · rw [← hpost']
          simp only [PutCells, TowerCell, T1MCells, SideCells, ConLecheX86.F2.Prove.Kept.putT1]
          rw [h14, h15]
          try rw [hbx]
          try rw [ConLecheX86.Prove.Kept.low32_of hax]
          xent
        · rw [he]
          simp only [KnotWords, LimitCell, FuelCell, TowerCell]
          xent
    ·
      xrun hk
      refine t1_wpS_ent (P' := (KCells V y.S y.B x2 ∗ KnotWords y.S y.lim φ2 y.e ∗
          memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ R)) ?_ ?_
      case refine_1 =>
        rw [he, hcells]
        simp only [PutCells, TowerCell, T1MCells, SideCells]
        rw [h14, h15]
        xent
      xcallK hput with (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim, ⟨y.a.i, v2⟩⟩ : KArgs V HH) (frame := F3)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨zx32 hdi hi32, zx32 hv2 hv32, hlive.ext hX2, hl2⟩
      case hrep => exact hrep2
      case hn => show φ2 ≤ fuelTop; lia
      case htop => show φ2 ≤ fuelTop; lia
      case hlo => exact hlo
      case hneed =>
        show y.lo.toNat + np + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; unfold cStackSlack at hlo hnp; lia
      case hacc => exact hacc.of_geom hG2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
          (end_any hm' (by xent))))
      case hret =>
        intro s3 u σ3 x3 φ3 hm3 _ hrep3 hgeo3 hext3 hφ3' hext3_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        have hΦ3 : φ3 ≤ φ2 := hφ3'
        have hG3 : KGeom V y.x x3 := hG2.trans hgeo3
        have hX3 : y.σ.store.Ext σ3.store := hX2.trans hext3
        have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
        have hu3 : putT y.fe y.e y.a.i v2 σ2 = .ok ((), σ3) := by cases u; exact hm3
        xrun hk
        xend
        refine rmC.out_ret V v2 σ3 x3 φ3 ?_ (by first | rfl | exact hdf)
          (by first
            | exact hsaved
            | exact ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2⟩) hkept
          ⟨by show inferM K (f + 1) y.a y.fe y.e y.σ = _; rw [inferM_false K hio, hK]; exact slotI_miss hm1 hb2 hu3,
            ⟨zx32 hv2 hv32, hl2.ext hext3⟩, hrep3, hG3, hX3, by lia, hX3_pk⟩ ?_
        · show s.regs.rsp.toBitVec + 8#64 = _
          rw [hsp]
        · rw [hrt]
          try rw [← hr8] at hm
          refine ret_mem1 (ra := ra.toBitVec) (v1 := s.regs.rbx.toBitVec) (A := KCells V y.S y.B x3)
            (B := KnotWords y.S y.lim φ3 y.e)
            (C := { regs := HFD.regs, res := resH : KSig HFD Handle }.xcells y.a) h8 (SepProp.Satisfies.mono ?_ hm)
          simp only [KnotWords, LimitCell, FuelCell, TowerCell]
          xent

set_option maxHeartbeats 8000000 in
/-- `infer__slow`: the three pushes; `io = 1` to `infer__io`; else the call of `kr_type_get`, on a hit its answer,
on a miss the body and the put (the earlier entry after the fuel step). -/
theorem r_slow {k : Nat} (hk : XInfixAt InferE.code k)
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    {ng np : Nat} (hng : ng + 512 ≤ cStackSlack) (hnp : np + 512 ≤ cStackSlack)
    (hget : (typeGetK V probeT ng).Meets 0 (Kraken.Labels.label! "kr_type_get"))
    (hput : (typePutK V putT np).Meets 0 (Kraken.Labels.label! "kr_type_put"))
    (n : Nat) (hbody : ∀ f, 1 ≤ f → f < n → KnotBelow V K (f + 1) → (bodyR V K L f).Meets 0 (Kraken.Labels.label! "infer_body"))
    (hbelow : KnotBelow V K n) (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K probeT n y R ra t).Region ((inferC V K n).Outcome 0 y R ra t) .slow := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hge, hacc,
    harea⟩ := hpre
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  refine t1_wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗
      KnotWords y.S y.lim (y.φ - 1) y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · try simp only [FuelMem]
    rw [hrt]
    exact SepProp.entails_refl _
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
  have h24 : y.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  have h32 : y.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have := harea.below (n := 32) h32
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by lia
  have hi32 : y.a.i < 2 ^ 32 := (live_facts hrep.1 hlive).2.2.2.2
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
  rw [memRegion_split_below (n := 24) h24]
  have h14t : t.regs.r14.toBitVec = y.S := by rw [← hsaved.2.2.2.2.1]; exact h14
  have h15t : t.regs.r15.toBitVec = y.B := by rw [← hsaved.2.2.2.2.2]; exact h15
  xrun hk
  ·
    rename_i hb
    have hio : y.a.f = true := resB_true hsi hb
    xcut .io
    · exact ⟨by rw [hrt], hdf, hkept, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdi, zx32 hdi hi32, hdx,
        hio, h14t, h15t, by rw [hrt]; exact hal, by rw [hrt]; exact hge, by rw [hrt]; exact harea, hlo, hφ1, hn,
        htop, hrep, hlive, hacc⟩
    · simp only [FrameCells3, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, hr24]
      xsep hm
  rename_i hb
  have hio : y.a.f = false := resB_false hsi hb
  xcallK hget with (⟨y.S, y.B, y.fe, y.x, y.σ, y.φ - 1, y.e, y.lo, y.lim, y.a.i⟩ : KArgs V Handle) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hr24]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hdi, hlive⟩
  case hrep => exact hrep
  case hn => show y.φ - 1 ≤ fuelTop; lia
  case htop => show y.φ - 1 ≤ fuelTop; lia
  case hlo => exact hlo
  case hneed => show y.lo.toNat + ng + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; unfold cStackSlack at hlo hng; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hΦ1 : φ1 ≤ y.φ - 1 := hφ1'
    have hG1 : KGeom V y.x x1 := hgeo1
    have hX1 : y.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    xrun hk
    ·
      rename_i hz
      cases v1 with
      | none => exact absurd (low32_ne0 hres1 hz) id
      | some r =>
      obtain ⟨hr1, hr2⟩ := hres1
      xcut (.out σ1 x1 φ1 r)
      · exact ⟨by rw [hrt], rfl, hkept, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hr1, by rw [hrt]; exact hge,
          hlo, by rw [hrt]; exact harea, by rw [inferM_false K hio, hK]; exact slotI_hit hm1, hr2, hrep1, hG1, hX1,
          by lia, hX1_pk⟩
      · simp only [FrameCells3, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1]
        xsep hm
    have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
    cases v1 with
    | some r =>
      obtain ⟨hr1, hr2⟩ := hres1
      obtain ⟨hr0, -, -, -, hr32⟩ := live_facts hrep1.1 hr2
      exact absurd (low32_eq0 hr1 hr32 hz) hr0
    | none =>
    xcallK (hbody f (by lia) (Nat.lt_succ_self f) hbelow) with
      (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.i, false, y.a.d⟩⟩ : KArgs V HFD) (frame := F2)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨zx32 hdi hi32, rfl, hdx, hlive.ext hX1⟩
    case hrep => exact hrep1
    case hn => show φ1 ≤ f; lia
    case htop => show φ1 ≤ fuelTop; lia
    case hlo => exact hlo
    case hneed => show y.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; unfold cStackSlack at hlo; lia
    case hacc => exact hacc.of_geom hG1
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2' hext2_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      have hΦ2 : φ2 ≤ φ1 := hφ2'
      have hG2 : KGeom V y.x x2 := hG1.trans hgeo2
      have hX2 : y.σ.store.Ext σ2.store := hX1.trans hext2
      have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
      have hb2 : inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF y.e (K y.fe f y.e) y.fe y.a.d y.a.i σ1 = .ok (v2, σ2) := hm2
      obtain ⟨hv2, hl2⟩ := hres2
      obtain ⟨-, -, -, -, hv32⟩ := live_facts hrep2.1 hl2
      xrun hk
      xcallK hput with (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim, ⟨y.a.i, v2⟩⟩ : KArgs V HH) (frame := F3)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨zx32 hdi hi32, zx32 hv2 hv32, hlive.ext hX2, hl2⟩
      case hrep => exact hrep2
      case hn => show φ2 ≤ fuelTop; lia
      case htop => show φ2 ≤ fuelTop; lia
      case hlo => exact hlo
      case hneed =>
        show y.lo.toNat + np + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; unfold cStackSlack at hlo hnp; lia
      case hacc => exact hacc.of_geom hG2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
          (end_any hm' (by xent))))
      case hret =>
        intro s3 u σ3 x3 φ3 hm3 _ hrep3 hgeo3 hext3 hφ3' hext3_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        have hΦ3 : φ3 ≤ φ2 := hφ3'
        have hG3 : KGeom V y.x x3 := hG2.trans hgeo3
        have hX3 : y.σ.store.Ext σ3.store := hX2.trans hext3
        have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
        have hu3 : putT y.fe y.e y.a.i v2 σ2 = .ok ((), σ3) := by cases u; exact hm3
        xrun hk
        xcut (.out σ3 x3 φ3 v2)
        · exact ⟨by rw [hrt], rfl, hkept, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, zx32 hv2 hv32,
            by rw [hrt]; exact hge, hlo, by rw [hrt]; exact harea, by rw [inferM_false K hio, hK]; exact slotI_miss hm1 hb2 hu3,
            hl2.ext hext3, hrep3, hG3, hX3, by lia, hX3_pk⟩
        · simp only [FrameCells3, KnotWords, LimitCell, FuelCell, TowerCell]
          rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1]
          xsep hm

theorem r_io {k : Nat} (hk : XInfixAt InferE.code k)
    (probeT : EnvV → Bool → Handle → RM (Option Handle))
    (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle))
    (putX : EnvV → Bool → Nat → Handle → Handle → RM Unit)
    (hKio : ∀ fe f e d i, (K fe (f + 1) e).inferIO d i =
      slotI (probeX fe e 1) (putX fe e 1) (fun i => inferBodyIOHF2 (K fe f e) fe d i) i)
    {ng np : Nat} (hng : ng + 512 ≤ cStackSlack) (hnp : np + 512 ≤ cStackSlack)
    (hget : (xGetK V probeX ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hput : (xPutK V putX np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (n : Nat) (hbody : ∀ f, 1 ≤ f → f < n → KnotBelow V K (f + 1) → (bodyR V K L f).Meets 0 (Kraken.Labels.label! "infer_body"))
    (hbelow : KnotBelow V K n) (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K probeT n y R ra t).Region ((inferC V K n).Outcome 0 y R ra t) .io := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hdi, hbx, h12, hio, hS14, hB15, hal, hge, harea, hlo, hφ1, hn, htop,
    hrep, hlive, hacc⟩ := hpre
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
  have ht32 : y.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hi32 : y.a.i < 2 ^ 32 := (live_facts hrep.1 hlive).2.2.2.2
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) ht32
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hsp' : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hsp.symm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  rw [hsp']
  xrun hk
  xcallK hget with (⟨y.S, y.B, y.fe, y.x, y.σ, y.φ - 1, y.e, y.lo, y.lim, ⟨y.a.i, 1⟩⟩ : KArgs V HF) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨⟨hdi, rfl, hlive⟩, by show 1 < 4; decide⟩
  case hrep => exact hrep
  case hn => show y.φ - 1 ≤ fuelTop; lia
  case htop => show y.φ - 1 ≤ fuelTop; lia
  case hlo => exact hlo
  case hneed => show y.lo.toNat + ng + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo hng; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hΦ1 : φ1 ≤ y.φ - 1 := hφ1'
    have hG1 : KGeom V y.x x1 := hgeo1
    have hX1 : y.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    xrun hk
    ·
      rename_i hz
      cases v1 with
      | none => exact absurd (low32_ne0 hres1 hz) id
      | some r =>
      obtain ⟨hr1, hr2⟩ := hres1
      xcut (.out σ1 x1 φ1 r)
      · exact ⟨hsp, rfl, hkept, h13, h14, h15, hr1, hge, hlo, harea,
          by rw [inferM_true K hio, hKio]; exact slotI_hit hm1, hr2, hrep1, hG1, hX1, by lia, hX1_pk⟩
      · simp only [KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hsp']
        xsep hm
    have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
    cases v1 with
    | some r =>
      obtain ⟨hr1, hr2⟩ := hres1
      obtain ⟨hr0, -, -, -, hr32⟩ := live_facts hrep1.1 hr2
      exact absurd (low32_eq0 hr1 hr32 hz) hr0
    | none =>
    xcallK (hbody f (by lia) (Nat.lt_succ_self f) hbelow) with
      (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.i, true, y.a.d⟩⟩ : KArgs V HFD) (frame := F2)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact ⟨zx32 hbx hi32, rfl, h12, hlive.ext hX1⟩
    case hrep => exact hrep1
    case hn => show φ1 ≤ f; lia
    case htop => show φ1 ≤ fuelTop; lia
    case hlo => exact hlo
    case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo; lia
    case hacc => exact hacc.of_geom hG1
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2' hext2_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      have hΦ2 : φ2 ≤ φ1 := hφ2'
      have hG2 : KGeom V y.x x2 := hG1.trans hgeo2
      have hX2 : y.σ.store.Ext σ2.store := hX1.trans hext2
      have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
      have hb2 : inferBodyIOHF2 (K y.fe f y.e) y.fe y.a.d y.a.i σ1 = .ok (v2, σ2) := hm2
      obtain ⟨hv2, hl2⟩ := hres2
      obtain ⟨-, -, -, -, hv32⟩ := live_facts hrep2.1 hl2
      xrun hk
      xcallK hput with (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim, ⟨y.a.i, 1, v2⟩⟩ : KArgs V HFV) (frame := F3)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs => exact ⟨⟨zx32 hbx hi32, rfl, zx32 hv2 hv32, hlive.ext hX2, hl2⟩, by show 1 < 4; decide⟩
      case hrep => exact hrep2
      case hn => show φ2 ≤ fuelTop; lia
      case htop => show φ2 ≤ fuelTop; lia
      case hlo => exact hlo
      case hneed => show y.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo hnp; lia
      case hacc => exact hacc.of_geom hG2
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
      case hret =>
        intro s3 u σ3 x3 φ3 hm3 _ hrep3 hgeo3 hext3 hφ3' hext3_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        have hΦ3 : φ3 ≤ φ2 := hφ3'
        have hG3 : KGeom V y.x x3 := hG2.trans hgeo3
        have hX3 : y.σ.store.Ext σ3.store := hX2.trans hext3
        have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
        have hu3 : putX y.fe y.e 1 y.a.i v2 σ2 = .ok ((), σ3) := by cases u; exact hm3
        xrun hk
        xcut (.out σ3 x3 φ3 v2)
        · exact ⟨hsp, rfl, hkept, h13, h14, h15, zx32 hv2 hv32, hge, hlo, harea,
            by rw [inferM_true K hio, hKio]; exact slotI_miss hm1 hb2 hu3, hl2.ext hext3, hrep3, hG3, hX3, by lia, hX3_pk⟩
        · simp only [KnotWords, LimitCell, FuelCell, TowerCell]
          rw [hsp']
          xsep hm

theorem r_out {k : Nat} (hk : XInfixAt InferE.code k)
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (n : Nat) (y : KArgs V HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σp : RState) (xp : KImg V) (φp v : Nat) :
    (cuts V K probeT n y R ra t).Region ((inferC V K n).Outcome 0 y R ra t) (.out σp xp φp v) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hax, hge, hlo, harea, hmod, hlv, hrep, hgeo, hext, hφ, hext_pk⟩ := hpre
  have hsr : RdOK s.regs.rsp.toBitVec (24 + 8) := by
    have := (harea.guard (slack := 24) (by unfold cStackSlack at hlo; lia)).1
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsp' : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hsp.symm
  have h24 : y.lo.toNat + 24 ≤ (s.regs.rsp.toBitVec + 24#64).toNat := by
    rw [← hb]; unfold cStackSlack at hlo; lia
  rw [frame_rel3 hb, hsp']
  simp only [FrameS3]
  xrun hk
  xend
  refine rmC.out_ret V v σp xp φp ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
    ⟨hmod, ⟨hax, hlv⟩, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  · rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [hb]
    refine ret_mem3 (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
      (v3 := t.regs.r12.toBitVec) (A := KCells V y.S y.B xp) (B := KnotWords y.S y.lim φp y.e)
      (C := { regs := HFD.regs, res := resH : KSig HFD Handle }.xcells y.a) h24 (SepProp.Satisfies.mono ?_ hm)
    xent

/-- **`infer` meets its knot contract at rank `n`** on every host that holds its code, at every placement `k`,
from the family below `n` (`infer_body` at rank `n - 1`, from the family below `n`), the four kept-table callees
in the knot form at `fuelTop`, the knot view's read of T1 (`hT1`), and the knot's two infer slots at every level
`f + 1` in the text's order (`hK`, `hKio`: the probe, the body over level `f`, the put). -/
theorem infer_meets_code_any {k : Nat} (hk : XInfixAt InferE.code k)
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle))
    (putX : EnvV → Bool → Nat → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (hKio : ∀ fe f e d i, (K fe (f + 1) e).inferIO d i =
      slotI (probeX fe e 1) (putX fe e 1) (fun i => inferBodyIOHF2 (K fe f e) fe d i) i)
    {ngt npt ngx npx : Nat} (hngt : ngt + 512 ≤ cStackSlack) (hnpt : npt + 512 ≤ cStackSlack)
    (hngx : ngx + 512 ≤ cStackSlack) (hnpx : npx + 512 ≤ cStackSlack)
    (htg : (typeGetK V probeT ngt).Meets 0 (Kraken.Labels.label! "kr_type_get"))
    (hT1 : T1Inline V probeT) (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (htp : (typePutK V putT npt).Meets 0 (Kraken.Labels.label! "kr_type_put")) (hPI : T1PutInline V putT)
    (hxg : (xGetK V probeX ngx).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hxp : (xPutK V putX npx).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hbody : ∀ f, 1 ≤ f → KnotBelow V K (f + 1) → (bodyR V K L f).Meets 0 (Kraken.Labels.label! "infer_body"))
    (n : Nat) (hbelow : KnotBelow V K n) :
    (inferC V K n).Meets 0 (Kraken.Labels.label! "infer") := by
  intro y R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [inferC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K probeT n y R ra t).runs_label
    (fun
      | .entry => r_entry V K hk probeT putT hK hT1 n y R ra t
      | .io => r_io V K hk probeT probeX putX hKio hngx hnpx hxg hxp n (fun f h1 _ hb => hbody f h1 hb) hbelow y R ra t
      | .out σp xp φp v => r_out V K hk probeT n y R ra t σp xp φp v
      | .slow => r_slow V K hk probeT putT hK hngt hnpt htg htp n (fun f h1 _ hb => hbody f h1 hb) hbelow y R ra t
      | .miss a Fr => r_miss V K hk probeT putT hK hnpt htp hPI hfar n (fun f h1 _ hb => hbody f h1 hb) hbelow y R ra t a Fr
      | .probe a Fr d => r_probe V K hk probeT putT hK n y R ra t hfar a Fr d)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem infer_meets_code {k : Nat} (hk : XInfixAt InferE.code k) (W : KView)
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle))
    (putX : EnvV → Bool → Nat → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (hKio : ∀ fe f e d i, (K fe (f + 1) e).inferIO d i =
      slotI (probeX fe e 1) (putX fe e 1) (fun i => inferBodyIOHF2 (K fe f e) fe d i) i)
    {ngt npt ngx npx : Nat} (hngt : ngt + 512 ≤ cStackSlack) (hnpt : npt + 512 ≤ cStackSlack)
    (hngx : ngx + 512 ≤ cStackSlack) (hnpx : npx + 512 ≤ cStackSlack)
    (htg : (typeGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT ngt).Meets 0 (Kraken.Labels.label! "kr_type_get"))
    (hT1 : T1Inline (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT)
    (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (htp : (typePutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putT npt).Meets 0 (Kraken.Labels.label! "kr_type_put"))
    (hPI : T1PutInline (ConLecheX86.F2.Prove.F7.KView.withEnv W) putT)
    (hxg : (xGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeX ngx).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hxp : (xPutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putX npx).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hbody : ∀ f, 1 ≤ f → KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K (f + 1) →
      (bodyC L W K f).Meets 0 (Kraken.Labels.label! "infer_body"))
    (n : Nat) (hbelow : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) :
    (inferC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer") :=
  infer_meets_code_any (ConLecheX86.F2.Prove.F7.KView.withEnv W) K hk probeT putT probeX putX hK hKio hngt hnpt hngx hnpx
    htg hT1 hfar htp hPI hxg hxp (fun f h1 hb => bodyC_eq K L W f ▸ hbody f h1 hb) n hbelow

theorem infer_meets_today {k : Nat} (hk : XInfixAt InferE.code k) (W : KView) (L : Lim2) (mkB : EnvV → Bodies)
    (hB : ∀ fe, (mkB fe).infer = ConLecheX86.F2.Prove.Head.inferB L fe ∧ (mkB fe).inferIO = inferIOBF2 fe)
    (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle))
    (putX : EnvV → Bool → Nat → Handle → Handle → RM Unit)
    (hpx : ∀ fe e, probeX fe e 1 = probeU fe e .inferIO) (hux : ∀ fe e, putX fe e 1 = ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L fe e .inferIO)
    {ngt npt ngx npx : Nat} (hngt : ngt + 512 ≤ cStackSlack) (hnpt : npt + 512 ≤ cStackSlack)
    (hngx : ngx + 512 ≤ cStackSlack) (hnpx : npx + 512 ≤ cStackSlack)
    (htg : (typeGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) (fun fe e => probeU fe e .infer) ngt).Meets 0
      (Kraken.Labels.label! "kr_type_get"))
    (hT1 : T1Inline (ConLecheX86.F2.Prove.F7.KView.withEnv W) (fun fe e => probeU fe e .infer))
    (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (htp : (typePutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L fe e .infer) npt).Meets 0
      (Kraken.Labels.label! "kr_type_put"))
    (hPI : T1PutInline (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L fe e .infer))
    (hxg : (xGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeX ngx).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hxp : (xPutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putX npx).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hbody : ∀ f, 1 ≤ f → KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) (ConLecheX86.F2.Prove.F7.theKnot L mkB) (f + 1) →
      (bodyC L W (ConLecheX86.F2.Prove.F7.theKnot L mkB) f).Meets 0 (Kraken.Labels.label! "infer_body"))
    (n : Nat) (hbelow : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) (ConLecheX86.F2.Prove.F7.theKnot L mkB) n) :
    (inferC (ConLecheX86.F2.Prove.F7.KView.withEnv W) (ConLecheX86.F2.Prove.F7.theKnot L mkB) n).Meets 0 (Kraken.Labels.label! "infer") :=
  infer_meets_code (ConLecheX86.F2.Prove.F7.theKnot L mkB) hk W (fun fe e => probeU fe e .infer) (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L fe e .infer) probeX putX
    (fun fe f e d i => ConLecheX86.F2.Prove.F7.Infer.Entry.today_slotI L mkB hB fe f e d i)
    (fun fe f e d i => by rw [hpx, hux]; exact ConLecheX86.F2.Prove.F7.Infer.Entry.today_slotIO L mkB hB fe f e d i)
    hngt hnpt hngx hnpx htg hT1 hfar htp hPI hxg hxp hbody n hbelow

end ConLecheX86.F2.Prove.F7.Infer.Entry
