import ConLecheX86.F2.Prove.F7.QuickDefeqMeets2
import ConLecheX86.F2.Prove.F7.V13.Code
import ConLecheX86.F2.Prove.F7.V13.ArmNe

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.V13.QuickDefeqNe
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.QuickDefeq (qd_sort qd_none NoneTags qd_false qd_bind sameBinder_of_tags sort_child tag32 tag_eq_iff tag_eq_tag
  Callees)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The cut table has the entry alone: the code has no loop. -/
inductive Cut | entry

/-- The entry of `quick_defeq_ne`: the contract's state. -/
def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "quick_defeq_ne"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (quickNeC V K n).args x s ∧ (quickNeC V K n).acc x s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          (((StoreCells2 x.B x.S x.x.img ∗ V.T.cells x.S x.x.tv ∗ V.envCells x.S x.B x.x.env ∗
              ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.x.hs ∗ V.keptCells x.S x.B x.x.kept) ∗
            KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- A level handle read as a unit (`movl 8(%r15,%rdi,4), %edi`), zero-extended into the 64-bit register. -/
private theorem lo32u {u : Nat} (hu : u < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 u)).toNat = u := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

/-- The tags of the expression nodes. -/
private theorem tagE (v : NodeE) : tagOf (.e v) = (match v with
    | .bvar _ => 1 | .fvar .. => 2 | .sort _ => 3 | .const .. => 4 | .app .. => 5 | .lam .. => 6
    | .forallE .. => 7 | .letE .. => 8 | .natLit _ => 9 | .strLit _ => 10 | .proj .. => 11) := by
  cases v <;> rfl

/-- The mask of `quick_defeq` (1736: bits 3, 6, 7, 9 and 10, the tags that do not answer `none` at equal tags),
shifted by a tag `t < 32` read as a byte (`shrq %cl`) and tested at bit 0 (`testl $1`): a clear bit leaves out the
five tags. -/
private theorem mask_none {t : Nat} (ht : t < 32)
    (h : BitVec.setWidth 32 (1736#64 >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.ofNat 32 t))).toNat &&& 63)) &&& 1#32 = 0#32) :
    t ≠ 7 ∧ t ≠ 6 ∧ t ≠ 3 ∧ t ≠ 9 ∧ t ≠ 10 := by
  revert h; revert ht; revert t; decide

set_option maxHeartbeats 4000000 in
/-- **The region of `quick_defeq_ne`**: `quick_defeq` without the test of the two handles; they are different by the contract. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) {n : Nat} (hc : Callees V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K n x R ra t).Region ((quickNeC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hal⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨hdi, hsi, hdx, hla, hlb⟩, hne0⟩, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  have hne0 : x.a.a ≠ x.a.b := hne0
  obtain ⟨hka, hxacc, harea⟩ := hacc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hka
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hspa := ConLecheX86.F2.Prove.F7.Arm.span_of_viewE hrep.1 hva
  have hspb := ConLecheX86.F2.Prove.F7.Arm.span_of_viewE hrep.1 hvb
  have hr56 : X86WP.RdOK (s.regs.r14.toBitVec + 56#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 56 8 (by lia))
  have hwB' : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := h15 ▸ hwB
  have hrr : X86WP.RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard (slack := 0) harea (by have := harea.1; lia)).1
    simpa using this
  have htA := tag32 hrep.1.arena hva
  have htB := tag32 hrep.1.arena hvb
  have hmem' : ∀ m', (m' ⊨ s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.x.img.us ∗
              (s.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 x.x.img.top ∗
                (s.regs.r14.toBitVec + 80#64) ↦₆₄ BitVec.ofNat 64 x.x.img.limit ∗ ((s.regs.r14.toBitVec + 88#64) ↦₆₄ BitVec.ofNat 64 (x.x.img.limit - 3)) ∗
                  HotCellsApp2 s.regs.r14.toBitVec x.x.img.tapp ∗
                    HotCellsLam2 s.regs.r14.toBitVec x.x.img.tlam ∗
                      HotCellsPi2 s.regs.r14.toBitVec x.x.img.tpi) ∗
            V.T.cells s.regs.r14.toBitVec x.x.tv ∗
              V.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env ∗
                ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.x.hs ∗
                  V.keptCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.kept) ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗
              ConLecheX86.Prove.F7.FuelCell s.regs.r14.toBitVec x.φ ∗ ConLecheX86.Prove.F7.TowerCell s.regs.r14.toBitVec x.e) ∗
            memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) →
      m' ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x.x ∗ ConLecheX86.Prove.F7.KnotWords x.S x.lim x.φ x.e ∗
        emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
    intro m' h
    simp only [KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, StoreCells2, emp_sepConj]
    rw [← h14, ← h15]; rw [hsp] at h; exact h
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have hrsp' : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64 := by rw [hsp]
  have hwf := hrep.1.wf
  have hsl : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have hsub8' : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := harea.1; have := hlo; rw [hsl] at this
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  have hsub8 : (s.regs.rsp.toBitVec - BitVec.ofNat 64 8).toNat - x.lo.toNat =
      s.regs.rsp.toBitVec.toNat - 8 - x.lo.toNat := by rw [show BitVec.ofNat 64 8 = 8#64 from rfl, hsub8']
  simp only [ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, StoreCells2, memRegion_zero,
    emp_sepConj] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  have htA' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.e va)) := hdi ▸ htA
  have htB' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.e vb)) := hsi ▸ htB
  have hrB : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hwB'
  have hja : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by lia
  have hjb : s.regs.rsi.toBitVec.toNat < x.x.img.us.length := by lia
  have hja2 : s.regs.rdi.toBitVec.toNat + 2 < x.x.img.us.length := by lia
  have hjb2 : s.regs.rsi.toBitVec.toNat + 2 < x.x.img.us.length := by lia
  xrun hk
  all_goals (try simp only [htA', htB', htA, htB, beq_eq_false_iff_ne, ne_eq, tag_eq_iff _ _ (by decide : 5 < 32),
    tag_eq_iff _ _ (by decide : 7 < 32), tag_eq_iff _ _ (by decide : 6 < 32), tag_eq_iff _ _ (by decide : 3 < 32),
    tag_eq_iff _ _ (by decide : 9 < 32), tag_eq_iff _ _ (by decide : 10 < 32), tag_eq_tag, BitVec.ult,
    decide_eq_false_iff_not, Nat.not_lt] at *)
  all_goals first
    | (xend
       rw [← sepConj_assoc] at hm
       exact rmC_end ConLecheX86.Prove.Exit.GiveUp.exhausted h14' h15' hdf hkept hm)
    | skip
  · xend
    exact rmC_ret_same (some false) hrsp' hdf hsaved hkept
      (qd_false (by assumption) hwf hva hvb (by lia) (by lia)) (by simp [ConLecheX86.Prove.F7.resOB, ConLecheX86.Prove.F7.obCode]) hrep (hmem' m hm)
  · xend
    exact rmC_ret_same (some false) hrsp' hdf hsaved hkept
      (qd_false (by assumption) hwf hva hvb (by lia) (by lia)) (by simp [ConLecheX86.Prove.F7.resOB, ConLecheX86.Prove.F7.obCode]) hrep (hmem' m hm)
  · xend
    exact rmC_ret_same none hrsp' hdf hsaved hkept
      (qd_none (by assumption) hva hvb (by unfold NoneTags; lia)) rfl hrep (hmem' m hm)
  · xend
    exact rmC_ret_same none hrsp' hdf hsaved hkept
      (qd_none (by assumption) hva hvb (by unfold NoneTags; lia)) rfl hrep (hmem' m hm)
  · xend
    exact rmC_ret_same (some false) hrsp' hdf hsaved hkept
      (qd_false (by assumption) hwf hva hvb (by lia) (by lia)) (by simp [ConLecheX86.Prove.F7.resOB, ConLecheX86.Prove.F7.obCode]) hrep (hmem' m hm)
  · xend
    exact rmC_ret_same (some false) hrsp' hdf hsaved hkept
      (qd_false (by assumption) hwf hva hvb (by lia) (by lia)) (by simp [ConLecheX86.Prove.F7.resOB, ConLecheX86.Prove.F7.obCode]) hrep (hmem' m hm)
  · xend
    exact rmC_ret_same none hrsp' hdf hsaved hkept
      (qd_none (by assumption) hva hvb (by unfold NoneTags; lia)) rfl hrep (hmem' m hm)
  · xend
    have h5 := mask_none (ConLecheX86.Prove.F7.QuickDefeq.tagOf_lt (.e vb)) (by assumption)
    exact rmC_ret_same none hrsp' hdf hsaved hkept
      (qd_none (by assumption) hva hvb (by unfold NoneTags; lia)) rfl hrep (hmem' m hm)
  ·
    have hsb : ConLecheX86.Prove.F7.Arm.SameBinder x.σ.store x.a.a x.a.b :=
      sameBinder_of_tags hva hvb (by assumption) (by lia)
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by assumption
    refine wpS_callK V (by xtgt) hc.bind x (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R) ?_ h14 h15 ?_ hrep hφn hφt hlo ?_ hka trivial ?_ ?_ hdf ?_ ?_
    ·
      simp only [KAt, KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, StoreCells2]
      rw [← h14, ← h15, ← hsp, memRegion_split_below (n := 8) (by lia), hsub8]
      xent
    · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hdi, hsi, hdx, hla, hlb⟩, hsb⟩
    · rw [hsub8']; show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat - 8; lia
    · rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea.below (by lia)
    · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hsub8']; lia
    · intro s' v σ' x' φ' hq hres hrep' hgeom hext hφ' hext_pk
      simp only [KAt]
      xrun hk
      xend
      refine rmC_ret (w := ra.toBitVec) (some v) σ' x' φ' hrsp' rfl hsaved hkept
        ⟨qd_bind (by assumption) hsb hq, hres, hrep', hgeom, hext, hφ', hext_pk⟩ (Satisfies.mono ?_ hm)
      rw [← hsp, memRegion_split_below (lo := x.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by lia), hsub8']
      xent
    · intro ra' a' s' hgu hm'
      exact Runs.done (Or.inl (rmC.out_end_of V hgu h14' h15' hkept (any_absorb (any_absorb hm'))))
  ·
    have hsb : ConLecheX86.Prove.F7.Arm.SameBinder x.σ.store x.a.a x.a.b :=
      sameBinder_of_tags hva hvb (by assumption) (by lia)
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by assumption
    refine wpS_callK V (by xtgt) hc.bind x (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R) ?_ h14 h15 ?_ hrep hφn hφt hlo ?_ hka trivial ?_ ?_ hdf ?_ ?_
    ·
      simp only [KAt, KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, StoreCells2]
      rw [← h14, ← h15, ← hsp, memRegion_split_below (n := 8) (by lia), hsub8]
      xent
    · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hdi, hsi, hdx, hla, hlb⟩, hsb⟩
    · rw [hsub8']; show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat - 8; lia
    · rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea.below (by lia)
    · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hsub8']; lia
    · intro s' v σ' x' φ' hq hres hrep' hgeom hext hφ' hext_pk
      simp only [KAt]
      xrun hk
      xend
      refine rmC_ret (w := ra.toBitVec) (some v) σ' x' φ' hrsp' rfl hsaved hkept
        ⟨qd_bind (by assumption) hsb hq, hres, hrep', hgeom, hext, hφ', hext_pk⟩ (Satisfies.mono ?_ hm)
      rw [← hsp, memRegion_split_below (lo := x.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by lia), hsub8']
      xent
    · intro ra' a' s' hgu hm'
      exact Runs.done (Or.inl (rmC.out_end_of V hgu h14' h15' hkept (any_absorb (any_absorb hm'))))
  ·
    have h3a : tagOf (.e va) = 3 := by assumption
    have h3b : tagOf (.e vb) = 3 := by lia
    have hne : x.a.a ≠ x.a.b := by assumption
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by assumption
    obtain ⟨u, rfl⟩ : ∃ u, va = .sort u := by cases va <;> simp [tagE] at h3a ⊢
    obtain ⟨w, rfl⟩ : ∃ w, vb = .sort w := by cases vb <;> simp [tagE] at h3b ⊢
    obtain ⟨hua, hu⟩ := sort_child hwf hva
    obtain ⟨hwb, hw⟩ := sort_child hwf hvb
    have hu32 : u < 2 ^ 32 := Nat.lt_trans hua hspa.2.2.2
    have hw32 : w < 2 ^ 32 := Nat.lt_trans hwb hspb.2.2.2
    have hfa : u64At x.x.img.us (x.a.a + 2) = pack u 0 :=
      ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE hrep.1.arena hva
    have hfb : u64At x.x.img.us (x.a.b + 2) = pack w 0 :=
      ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE hrep.1.arena hvb
    have hua2 : x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 u := by
      rw [hdi]; exact (u64At_pack hfa hu32 (by decide)).1
    have hwb2 : x.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 w := by
      rw [hsi]; exact (u64At_pack hfb hw32 (by decide)).1
    rw [hua2, hwb2]
    refine wpS_callK V (by xtgt) hc.lvl ⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.e, x.lo, x.lim, ⟨u, w⟩⟩
      (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R)
      ?_ h14 h15 ?_ hrep hφt hφt hlo ?_ hka trivial ?_ ?_ hdf ?_ ?_
    ·
      simp only [KAt, KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, StoreCells2,
        ConLecheX86.Prove.Lvl.Equiv.sigEqv]
      rw [← h14, ← h15, ← hsp, memRegion_split_below (n := 8) (by lia), hsub8]
      xent
    · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨lo32u hu32, lo32u hw32, ?_, ?_⟩
      · show _ < _ ∧ _; rw [lo32u hu32]; exact ⟨hu32, hu⟩
      · show _ < _ ∧ _; rw [lo32u hw32]; exact ⟨hw32, hw⟩
    · rw [hsub8']; show x.lo.toNat + 48 + 8 ≤ s.regs.rsp.toBitVec.toNat - 8
      have := hlo; rw [hsl] at this; lia
    · rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea.below (by lia)
    · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hsub8']; lia
    · intro s' v σ' x' φ' hq hres hrep' hgeom hext hφ' hext_pk
      simp only [KAt, ConLecheX86.Prove.Lvl.Equiv.sigEqv]
      xrun hk
      ·
        xend
        exact rmC_end ConLecheX86.Prove.Exit.GiveUp.decline h14' h15' rfl hkept
          (any_absorb (any_absorb (any_absorb (any_absorb (any_frame hm)))))
      · rename_i h2
        xend
        obtain ⟨o, rfl⟩ : ∃ o, v = some o := by
          cases v with
          | none =>
            exfalso
            have h2' : s'.regs.rax.toBitVec.toNat = 2 := hres
            rw [beq_eq_false_iff_ne] at h2
            apply h2; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_setWidth, h2', BitVec.toNat_ofNat]
          | some o => exact ⟨o, rfl⟩
        refine rmC_ret (w := ra.toBitVec) (some o) σ' x' φ' hrsp' rfl hsaved hkept
          ⟨qd_sort hne hva hvb hq, (by cases o <;> exact hres), hrep', hgeom, hext, hφ', hext_pk⟩ (Satisfies.mono ?_ hm)
        rw [← hsp, memRegion_split_below (lo := x.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by lia), hsub8']
        xent
    · intro ra' a' s' hgu hm'
      exact Runs.done (Or.inl (rmC.out_end_of V hgu h14' h15' hkept (any_absorb (any_absorb hm'))))
  · xend
    exact rmC_ret_same (some false) hrsp' hdf hsaved hkept
      (qd_false (by assumption) hwf hva hvb (by lia) (by lia)) (by simp [ConLecheX86.Prove.F7.resOB, ConLecheX86.Prove.F7.obCode]) hrep (hmem' m hm)
  · xend
    exact rmC_ret_same (some false) hrsp' hdf hsaved hkept
      (qd_false (by assumption) hwf hva hvb (by lia) (by lia)) (by simp [ConLecheX86.Prove.F7.resOB, ConLecheX86.Prove.F7.obCode]) hrep (hmem' m hm)
  · xend
    exact rmC_ret_same none hrsp' hdf hsaved hkept
      (qd_none (by assumption) hva hvb (by unfold NoneTags; lia)) rfl hrep (hmem' m hm)

/-- **`quick_defeq_ne` meets its contract**, relative to the two callees' contracts (`Callees`: `lvl_equiv`'s at `fuelTop`,
`defeq_binders`'s at rank `n`): on two different handles it answers `quick_defeq`'s model. -/
theorem quick_defeq_ne_meets {k : Nat} (hk : XInfixAt code k) {n : Nat} (hc : Callees V K n) :
    (quickNeC V K n).Meets 0 (Kraken.Labels.label! "quick_defeq_ne") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V K n x R ra t).runs_label (fun | .entry => r_entry V K hk hc x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

end ConLecheX86.F2.Prove.F7.V13.QuickDefeqNe
