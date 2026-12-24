import ConLecheX86.F2.Prove.F9.PinsC.SubstConst0Base
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsC.SC0
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC
open ConLecheX86.Prove.F9.PinsC.SCA (lp_proj_facts lp_wpS_open3 lp_mk_give)
open ConLecheX86.F2.Prove.F9.PinsC.SCA (mkProjVC2 qStep_all)

variable [XHost]

omit [XHost] in
/-- A 32-bit cell stands for 4 bytes of the area. -/
theorem pointsTo32_memRegionU (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := X86WP.Heap.pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← X86WP.Heap.ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
theorem slot32_region (T : BitVec 64) (v5 v6 : BitVec 32) :
    ((T - 40#64) ↦₃₂ v5) ∗ ((T - 36#64) ↦₃₂ v6) ⊢ memRegion (T - 40#64) 8 := by
  have hs := memRegion_split (T - 40#64) 4 4 (by decide)
  have he : T - 40#64 + BitVec.ofNat 64 4 = T - 36#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [he] at hs
  rw [show (8 : Nat) = 4 + 4 from rfl, hs]
  exact sepConj_mono (pointsTo32_memRegionU _ _) (pointsTo32_memRegionU _ _)

omit [XHost] in
/-- The frame given back: four words, the slot's two 32-bit cells and the return cell, the area below. -/
theorem join6U {lo T v1 v2 v3 v4 : BitVec 64} {v5 v6 : BitVec 32} (h : lo.toNat + 48 ≤ T.toNat) :
    ((T - 8#64) ↦₆₄ v1) ∗ ((T - 16#64) ↦₆₄ v2) ∗ ((T - 24#64) ↦₆₄ v3) ∗ ((T - 32#64) ↦₆₄ v4) ∗
      (((T - 40#64) ↦₃₂ v5) ∗ ((T - 36#64) ↦₃₂ v6)) ∗ memRegion (T - 48#64) 8 ∗
        memRegion lo ((T - 48#64).toNat - lo.toNat) ⊢
    memRegion lo (T.toNat - lo.toNat) := by
  rw [frame6 h]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (slot32_region _ _ _) (entails_refl _)))))

omit [XHost] in
theorem zx32 {f : Nat} (hf : f < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 f)).toNat = f := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem sw32_ne {r : BitVec 64} {v : Nat} (hr : r.toNat < 2 ^ 32)
    (h : (BitVec.setWidth 32 r == BitVec.ofNat 32 v) = false) : r.toNat ≠ v := by
  intro he
  rw [sw32_eq_of hr he] at h
  simp at h

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (T : Tables2) (hkeep : TablesKeep2 T)
    (hmk : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) (N : Nat)
    (ih : ∀ M < N, (scB T M).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T N x R ra t).Region ((scB T N).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hn32, hr32, hen, hrn⟩, hq, hlo⟩, hN⟩,
    ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩⟩ := hpre
  have hlo' : x.x.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := hlo
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  rw [pre_eq]
  simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, MachineData.noMem]
  rw [← h14, ← h15]
  rw [← h14, ← h15] at hsa
  have hS4 := hsa.state
  have hBw := hsa.arena
  rw [← hsp]
  obtain ⟨ent, hent⟩ := hen
  have hwf := hq.img.wf
  have hspan := hwf.span _ _ hent
  have hlen := hq.img.arena.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hwp := Node.words_pos ent.node
  have hsp2 : (x.a.e : Nat) + ent.node.words ≤ x.x.st.top := hspan.2
  have hspU := hq.img.wf2.span _ _ hent
  have hup := Node.units_pos ent.node
  have hsp2U : (x.a.e : Nat) + ent.node.units ≤ x.x.st.top := hspU.2
  have hex : s.regs.rdx.toBitVec.toNat < x.x.img.us.length := by omega
  have hst0 : StackAt 0 s.regs.rsp.toBitVec := harea.guard (slack := 0) (by omega)
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by simpa using hst0.1
  have E0 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, hN, h14, h15, hdi, hsi, hdx⟩, ⟨hn32, hr32, hlo, hlo', h14', h15',
      hent, htop, hcap⟩, ⟨hwp, hsp2, hup, hsp2U⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _))
  clear hsp hdf hal hN h14 h15 hdi hsi hdx hn32 hr32 hlo hlo' h14' h15' hent htop hcap hwp hsp2 hup hsp2U
  xrunH hk
  all_goals obtain ⟨⟨hsp, hdf, hal, hN, h14, h15, hdi, hsi, hdx⟩, ⟨hn32, hr32, hlo, hlo', h14', h15', hent, htop,
              hcap⟩, ⟨hwp, hsp2, hup, hsp2U⟩⟩ := E0 ()
  ·
    xend
    exact sc_give GiveUp.exhausted h14' h15' hdf hkept (any2 hm)
  ·
    rename_i hg h4 h5 h11
    have hv := node_of_ent hent
    rw [hdx, tag_rd hq.img.arena hv] at h11
    have ht11 := tag_of_eq h11 (by decide)
    obtain ⟨sn, i, y, hnode⟩ : ∃ (sn i y : Nat), ent.node = .e (.proj sn i y) := by
      revert ht11; rcases ent.node with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf]
    rw [hnode] at hv
    have hge : x.x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    xcut (.proj sn i y)
    · exact ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hn32, hr32, ⟨ent, hent⟩, hrn⟩, hq, hlo⟩, hN⟩,
        ⟨⟨h14 ▸ h15 ▸ hsa, hta, hea, hha, hwa⟩, trivial, harea⟩, hge, viewE_of_node hv⟩
    · rw [pre_eq]
      simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, MachineData.noMem]
      rw [SepProp.emp_sepConj, ← h14, ← h15, ← hsp]
      exact hm
  ·
    rename_i _ h4 h5 h11
    have hv := node_of_ent hent
    have he32 : x.a.e < 2 ^ 32 := by omega
    rw [hdx, tag_rd hq.img.arena hv] at h4 h5 h11
    xend
    refine sc_ret x.x (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (MakeStep.refl _) hq ?_ ?_
    · rw [H_other hv (tag_ne' h4) (tag_ne' h5) (tag_ne' h11)]
      show some (x.a.e, x.x.st) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat, x.x.st)
      rw [zext32_toNat hdx he32]
    · simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
      rw [← hsp, ← h14, ← h15]
      exact hm
  ·
    rename_i _ h4
    have hv := node_of_ent hent
    have he32 : x.a.e < 2 ^ 32 := by omega
    rw [hdx, tag_rd hq.img.arena hv] at h4
    have ht4 := tag_of_eq h4 (by decide)
    obtain ⟨c, us, hnode⟩ : ∃ c us : Nat, ent.node = .e (.const c us) := by
      revert ht4; rcases ent.node with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf]
    rw [hnode] at hv hsp2 hsp2U
    obtain ⟨hc, hus, l, hl⟩ := const_facts hwf hv
    have hf1 : u64At x.x.img.us (x.a.e + 2) = pack c us := by
      obtain ⟨ent', hent', he'⟩ := node?_eq_some hv
      have := (hq.img.arena.node _ ent' hent').2
      rw [he'] at this; exact this
    have hu8 : Node.units (.e (.const c us)) = 8 := rfl
    have hex1 : s.regs.rdx.toBitVec.toNat + 3 < x.x.img.us.length := by omega
    have hc32 : c < 2 ^ 32 := by omega
    have hu32 : us < 2 ^ 32 := by omega
    have hU2 : x.x.img.us.getD (x.a.e + 2) 0#32 = BitVec.ofNat 32 c := by
      rw [← WordsU.u64At_lo, hf1, pack_loU]
    have hU3 : x.x.img.us.getD (x.a.e + 3) 0#32 = BitVec.ofNat 32 us := by
      rw [← WordsU.u64At_hi, hf1, pack_hiU hc32]
    xstep 3
    rotate_right 1
    all_goals try (show X86WP.ExitS _ _ _ _; xrunH hk)
    ·
      obtain ⟨entu, hentu, heu⟩ := node?_eq_some hl
      have hspu := hq.img.wf2.span _ _ hentu
      rw [heu] at hspu
      have hspu2 : us + Node.units (.ls l) ≤ x.x.st.top := hspu.2
      have hwl : 2 ≤ Node.words (.ls l) := by simp [Node.words]
      have hwl' : Node.units (.ls l) = 2 * Node.words (.ls l) := rfl
      have hul : (BitVec.ofNat 64 us).toNat < x.x.img.us.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hul3 : (BitVec.ofNat 64 us).toNat + 2 + 1 < x.x.img.us.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hzx : BitVec.setWidth 64 (BitVec.ofNat 32 us) = BitVec.ofNat 64 us := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      rw [hdx, hU3, hzx]
      rename_i hcn
      rw [hdx, hU2, sw32_of hdi hn32] at hcn
      have hcn' := ofNat32_eq hn32 hc32 hcn
      obtain ⟨hcnt, hl32⟩ := ls_count hwf hq.img.arena hl
      have hu64 := ofNat64_toNat hu32
      xstep 7
      rotate_right 1
      all_goals try (show X86WP.ExitS _ _ _ _; xrunH hk)
      ·
        rename_i _ hz
        rw [hu64, hcnt] at hz
        have hl0 : l.length = 0 := by
          have := congrArg BitVec.toNat hz
          simp only [BitVec.toNat_ofNat] at this; omega
        xend
        refine sc_ret x.x (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (MakeStep.refl _) hq ?_ ?_
        · rw [H_const hv, isNil_of hl, List.length_eq_zero_iff.1 hl0]
          simp only [hcn', beq_self_eq_true, List.isEmpty_nil, Bool.and_self, ite_true]
          show some (x.a.r, x.x.st) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat, x.x.st)
          rw [zext32_toNat hsi hr32]
        · simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
          rw [← hsp, ← h14, ← h15]
          exact hm
      ·
        rename_i h21
        rw [hu64, tag_rd hq.img.arena hl] at h21
        exact absurd h21 (by simp [tagOf])
      ·
        rename_i _ hz
        rw [hu64, hcnt] at hz
        have hl0 : l.length ≠ 0 := by
          intro h0; rw [h0] at hz; simp at hz
        xend
        refine sc_ret x.x (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (MakeStep.refl _) hq ?_ ?_
        · rw [H_const hv, isNil_of hl]
          have : l.isEmpty = false := by
            cases l with
            | nil => exact absurd rfl hl0
            | cons _ _ => rfl
          simp only [this, Bool.and_false]
          show some (x.a.e, x.x.st) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat, x.x.st)
          rw [zext32_toNat hdx he32]
        · simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
          rw [← hsp, ← h14, ← h15]
          exact hm
    ·
      rename_i hne
      rw [hdx, hU2, sw32_of hdi hn32] at hne
      have hcn := ofNat32_ne hne
      xend
      refine sc_ret x.x (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (MakeStep.refl _) hq ?_ ?_
      · rw [H_const hv]
        have : (c == x.a.n) = false := by simpa using Ne.symm hcn
        simp only [this, Bool.false_and]
        show some (x.a.e, x.x.st) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat, x.x.st)
        rw [zext32_toNat hdx he32]
      · simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
        rw [← hsp, ← h14, ← h15]
        exact hm
  ·
    rename_i hg h4 h5
    have hv := node_of_ent hent
    have he32 : x.a.e < 2 ^ 32 := by omega
    rw [hdx, tag_rd hq.img.arena hv] at h4 h5
    have ht5 := tag_of_eq h5 (by decide)
    obtain ⟨f, a, hnode⟩ : ∃ f a : Nat, ent.node = .e (.app f a) := by
      revert ht5; rcases ent.node with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf]
    rw [hnode] at hv hsp2 hsp2U
    obtain ⟨hf, ha, hdf', hda⟩ := app_facts hwf hv
    have hf1 : x.x.img.us.getD (x.a.e + 1) 0#32 = BitVec.ofNat 32 f ∧
        x.x.img.us.getD (x.a.e + 2) 0#32 = BitVec.ofNat 32 a := by
      obtain ⟨ent', hent', he'⟩ := node?_eq_some hv
      have := (hq.img.arena.node _ ent' hent').2
      rw [he'] at this; exact this
    have hu3 : Node.units (.e (.app f a)) = 3 := rfl
    have hex1 : s.regs.rdx.toBitVec.toNat + 2 < x.x.img.us.length := by omega
    have hf32 : f < 2 ^ 32 := by omega
    have ha32 : a < 2 ^ 32 := by omega
    have hsl : x.x.lo.toNat + 331776 ≤ x.x.lim.toNat := hq.slack
    have hge : x.x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    obtain ⟨hfR, hfW⟩ := harea.guard (slack := 48) hge
    have hz12 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = x.a.e := zext32_toNat hdx he32
    have hex' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat < x.x.img.us.length := by omega
    have hex1' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2 < x.x.img.us.length := by
      omega
    rw [frame6 hge]
    have hwf1 : x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 1) 0#32 =
        BitVec.ofNat 32 f := by rw [hz12]; exact hf1.1
    have hwa1 : x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2) 0#32 =
        BitVec.ofNat 32 a := by rw [hz12]; exact hf1.2
    have E3 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, hN, h14, h15, hdi, hsi, hdx⟩, ⟨hn32, hr32, hlo, hlo', h14', h15',
        hent, htop, hcap⟩, ⟨hwp, hup, hg, h4, h5, he32, ht5, hsp2U, hsp2⟩, ⟨hv, hnode, hf, ha, hdf', hda, hu3, hf32,
        ha32⟩, ⟨hsl, hge, hz12, hwf1, hwa1⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hsp hdf hal hN h14 h15 hdi hsi hdx hn32 hr32 hlo hlo' h14' h15' hent htop hcap hwp hup hg h4 h5 he32 ht5
      hsp2U hsp2 hv hnode hf ha hdf' hda hu3 hf32 ha32 hsl hge hz12 hwf1 hwa1
    xstep 18
    all_goals obtain ⟨⟨hsp, hdf, hal, hN, h14, h15, hdi, hsi, hdx⟩, ⟨hn32, hr32, hlo, hlo', h14', h15', hent, htop,
                hcap⟩, ⟨hwp, hup, hg, h4, h5, he32, ht5, hsp2U, hsp2⟩, ⟨hv, hnode, hf, ha, hdf', hda, hu3, hf32,
                ha32⟩, ⟨hsl, hge, hz12, hwf1, hwa1⟩⟩ := E3 ()
    ·
      xend
      exact sc_give GiveUp.exhausted h14' h15' hdf hkept (by
        have h := any_first hm
        iterate 16 (try replace h := any_absorb h)
        exact h)
    ·
      xend
      exact sc_give GiveUp.exhausted h14' h15' hdf hkept (by
        have h := any_first hm
        iterate 16 (try replace h := any_absorb h)
        exact h)
    rw [hwf1, hwa1]
    have hT48 : 48 ≤ s.regs.rsp.toBitVec.toNat := by omega
    have hacc0 : QAcc x.x := ⟨by rw [← h14, ← h15]; exact hsa, hta, hea, hha, hwa⟩
    have hrd : (x.x.st.decodeE x.a.r).isSome := by
      obtain ⟨v, hv'⟩ := hrn
      exact hwf.decodes_of_node hv'
    xcallHe (ih x.a.e hN) with (⟨x.x, ⟨x.a.n, x.a.r, f⟩⟩ : QArgs T SC0Args) (frame := F1)
    case hd => omega
    case hmem =>
      rw [pre_eq]
      dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
      rw [sub_40_8 hT48, memRegion_zero, SepProp.emp_sepConj, ← h14, ← h15]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      rw [toNat_subk (a := 40) (by omega)]; omega
    case hdf => exact hdf
    case hargs =>
      dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨h14, h15, ⟨hdi, hsi, ?_, hn32, hr32, nodes_of_dec hdf', hrn⟩, hq, ?_⟩, hf⟩
      · exact zx32 hf32
      · show x.x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 40#64 - 8).toNat
        rw [sub_40_8 hT48, toNat_subk (a := 48) hT48]; omega
    case hacc =>
      dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hacc0, trivial, ?_⟩
      rw [sub_40_8 hT48]
      exact harea.below (n := 48) (by omega)
    case hstk =>
      dsimp only [Reg64s.get64]
      rw [sub_40_8 hT48]
      exact (harea.below (n := 48) (by omega)).guard (slack := 0) (by rw [toNat_subk (a := 48) hT48]; omega)
    case hend =>
      intro ra' a' s'' hend hm'
      refine X86WP.Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14' h15' hkept, ?_⟩))
      have h := hm'
      iterate 16 (try replace h := any_absorb h)
      exact h
    case hret =>
      intro s1 _
      refine wpS_open1 (fun x1 hφ => ?_)
      obtain ⟨hms1, hq1, hm1⟩ := hφ
      dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm1 ⊢
      rw [sub_40_8 hT48, memRegion_zero, SepProp.emp_sepConj]
      have E4 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, hN, h14, h15, hdi, hsi, hdx⟩, ⟨hn32, hr32, hlo, hlo', h14', h15',
          hent, htop, hcap⟩, ⟨hwp, hup, hg, h4, h5, he32, ht5, hsp2U, hsp2⟩, ⟨hv, hnode, hf, ha, hdf', hda, hu3, hf32,
          ha32⟩, ⟨hsl, hge, hz12, hwf1, hwa1, hT48, hrd, hm1⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
      clear hsp hdf hal hN h14 h15 hdi hsi hdx hn32 hr32 hlo hlo' h14' h15' hent htop hcap hwp hup hg h4 h5 he32 ht5
        hsp2U hsp2 hv hnode hf ha hdf' hda hu3 hf32 ha32 hsl hge hz12 hwf1 hwa1 hT48 hrd hm1
      xstep 5
      all_goals obtain ⟨⟨hsp, hdf, hal, hN, h14, h15, hdi, hsi, hdx⟩, ⟨hn32, hr32, hlo, hlo', h14', h15', hent, htop,
                  hcap⟩, ⟨hwp, hup, hg, h4, h5, he32, ht5, hsp2U, hsp2⟩, ⟨hv, hnode, hf, ha, hdf', hda, hu3, hf32,
                  ha32⟩, ⟨hsl, hge, hz12, hwf1, hwa1, hT48, hrd, hm1⟩⟩ := E4 ()
      have hS1 : x1.S = x.x.S := hms1.S'
      have hB1 : x1.B = x.x.B := hms1.B'
      have hlo1 : x1.lo = x.x.lo := hms1.lo'
      have hx1 : x.x.st.Ext x1.st := hms1.ext'
      have hacc1 : QAcc x1 := QAcc.of_step hms1 hacc0
      have hda1 : (x1.st.decodeE a).isSome := isSome_decodeE_ext hx1 hda
      have hrd1 : (x1.st.decodeE x.a.r).isSome := isSome_decodeE_ext hx1 hrd
      have hrn1 : ∃ v, x1.st.node? x.a.r = some (.e v) := by
        obtain ⟨v, hv'⟩ := hrn
        exact ⟨v, hx1.node? hv'⟩
      obtain ⟨-, -, hf'1⟩ := sc_spec (n := x.a.n) (r := x.a.r) (x.a.e) f hf hwf hrd hdf' hm1
      have hf'32 := (MkApp.kid_facts2 hq1.img hf'1).2.2
      xcallHe (ih x.a.e hN) with (⟨x1, ⟨x.a.n, x.a.r, a⟩⟩ : QArgs T SC0Args) (frame := F2)
      case hd => omega
      case hmem =>
        rw [pre_eq]
        dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [sub_40_8 hT48, memRegion_zero, SepProp.emp_sepConj, hlo1]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
        rw [toNat_subk (a := 40) (by omega)]; omega
      case hdf => rfl
      case hargs =>
        dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨h14.trans hS1.symm, h15.trans hB1.symm, ⟨?_, ?_, ?_, hn32, hr32, nodes_of_dec hda1, hrn1⟩, hq1,
          ?_⟩, ha⟩
        · exact zext32_toNat hdi hn32
        · exact zext32_toNat hsi hr32
        · exact zx32 ha32
        · show x1.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 40#64 - 8).toNat
          rw [hlo1, sub_40_8 hT48, toNat_subk (a := 48) hT48]; omega
      case hacc =>
        dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hacc1, trivial, ?_⟩
        rw [sub_40_8 hT48, hlo1]
        exact harea.below (n := 48) (by omega)
      case hstk =>
        dsimp only [Reg64s.get64]
        rw [sub_40_8 hT48]
        exact (harea.below (n := 48) (by omega)).guard (slack := 0) (by rw [toNat_subk (a := 48) hT48]; omega)
      case hend =>
        intro ra' a' s'' hend hm'
        refine X86WP.Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14' h15' hkept, ?_⟩))
        have h := hm'
        iterate 16 (try replace h := any_absorb h)
        exact h
      case hret =>
        intro s2 _
        refine wpS_open1 (fun x2 hφ => ?_)
        obtain ⟨hms2, hq2, hm2⟩ := hφ
        dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm2 ⊢
        rw [sub_40_8 hT48, memRegion_zero, SepProp.emp_sepConj]
        have hS2 : x2.S = x.x.S := hms2.S'.trans hS1
        have hB2 : x2.B = x.x.B := hms2.B'.trans hB1
        have hx2 : x1.st.Ext x2.st := hms2.ext'
        have hacc2 : QAcc x2 := QAcc.of_step hms2 hacc1
        obtain ⟨-, -, ha'1⟩ := sc_spec (n := x.a.n) (r := x.a.r) (x.a.e) a ha hq1.img.wf hrd1 hda1 hm2
        have ha'32 := (MkApp.kid_facts2 hq2.img ha'1).2.2
        have hf'2 : (x2.st.decodeE s1.regs.rax.toBitVec.toNat).isSome := isSome_decodeE_ext hx2 hf'1
        have hms12 : MakeStep x.x x2 := MakeStep.trans hms1 hms2 hq1
        xstep 6
        all_goals try (show X86WP.ExitS _ _ _ _; xrunH hk)
        rotate_right
        ·
          rename_i hc1 hc2
          have e1 := toNat_of_sw32 hf'32 hf32 hc1
          have e2 := toNat_of_sw32 ha'32 ha32 hc2
          xend
          refine sc_ret x2 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept hms12 hq2 ?_ ?_
          · rw [H_app hv hf ha, hm1]
            simp only
            rw [hm2]
            simp only [e1, e2, beq_self_eq_true, Bool.and_self, ite_true]
            show some (x.a.e, x2.st) =
              some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat, x2.st)
            rw [zext32_toNat hdx he32]
          · rw [hlo1] at hm
            simp only [xc_emp, SepProp.emp_sepConj, SepProp.sepConj_emp] at hm
            rw [← hsp]
            refine Satisfies.mono (sepConj_mono (entails_refl _) (sepConj_mono (sepConj_mono (entails_refl _)
              (join6U (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec) (v3 := s.regs.r12.toBitVec)
                (v4 := s.regs.r13.toBitVec) (v5 := BitVec.ofNat 32 f) (v6 := BitVec.ofNat 32 a) hge))
              (entails_refl _))) ?_
            xsep hm
        all_goals
          have hne : (s1.regs.rax.toBitVec.toNat == f && s2.regs.rax.toBitVec.toNat == a) = false := by
            first
            | (rename_i hc; exact and_false1 (sw32_ne hf'32 hc))
            | (rename_i hc1 hc2; exact and_false2 (sw32_ne ha'32 hc2))
          refine X86WP.wpS_callHe
            (x := (⟨x2.st, x2.img, s1.regs.rax.toBitVec.toNat, s2.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args))
            (F := ?_) (by xtgt) hmk ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
          case hd => omega
          case hmem =>
            simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, QCells]
            rw [sub_40_8 hT48, memRegion_zero, SepProp.emp_sepConj, hB2, hS2, ← h14, ← h15]
            xent
          case hal =>
            show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
            rw [toNat_subk (a := 40) (by omega)]; omega
          case hdf => rfl
          case hargs =>
            dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hq2.img, hf'2, ha'1, ?_, ?_⟩
            · exact zext32_toNat rfl hf'32
            · exact zext32_toNat rfl ha'32
          case hacc =>
            show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x2.img
            have h := hacc2.1
            rw [hB2, hS2, ← h14, ← h15] at h
            exact h
          case hstk =>
            dsimp only [Reg64s.get64]
            rw [sub_40_8 hT48]
            exact (harea.below (n := 48) (by omega)).guard (slack := 0) (by rw [toNat_subk (a := 48) hT48]; omega)
          case hend =>
            intro ra' a' s'' hends hm'
            refine X86WP.Runs.done (Or.inl (Or.inr ⟨⟨?_, hends.2.2.1.trans h14', hends.2.2.2.1.trans h15',
              hends.2.2.2.2.1, ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2⟩, ?_⟩))
            · rw [hends.1]; exact GiveUp.exhausted
            · have h := hm'
              iterate 16 (try replace h := any_absorb h)
              exact h
          case hret =>
            intro s3 _
            refine wpS_open2 (fun st3 img3 hφ => ?_)
            obtain ⟨hmk3, hok3, hg3⟩ := hφ
            dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmk3 ⊢
            rw [sub_40_8 hT48, memRegion_zero, SepProp.emp_sepConj]
            have E6 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, h14, h15, h14', h15', hent, hg⟩, ⟨h4, h5, ht5, hv, hnode,
                hdf', hda, hu3, hwf1⟩, ⟨hwa1, hrd, hm1, hS1, hB1, hlo1, hda1, hrd1, hf'1⟩, ⟨hm2, hS2, hB2, ha'1,
                hf'2⟩⟩ :
                (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
                ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
            clear hsp hdf hal h14 h15 h14' h15' hent hg h4 h5 ht5 hv hnode hdf' hda hu3 hwf1 hwa1 hrd hm1 hS1 hB1 hlo1
              hda1 hrd1 hf'1 hm2 hS2 hB2 ha'1 hf'2
            xrunH hk
            all_goals obtain ⟨⟨hsp, hdf, hal, h14, h15, h14', h15', hent, hg⟩, ⟨h4, h5, ht5, hv, hnode, hdf', hda,
                        hu3, hwf1⟩, ⟨hwa1, hrd, hm1, hS1, hB1, hlo1, hda1, hrd1, hf'1⟩, ⟨hm2, hS2, hB2, ha'1, hf'2⟩⟩
                        := E6 ()
            xend
            refine sc_ret { x2 with st := st3, img := img3 } (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl
              hsaved hkept (MakeStep.trans hms12 (MakeStep.of_mkApp hq2 hmk3 hok3.wf hg3) hq2)
              (QRep.of_mkApp hkeep hq2 hmk3 hok3 hg3) ?_ ?_
            · rw [H_app hv hf ha, hm1]
              simp only
              rw [hm2]
              simp only
              rw [hne, if_neg (show ¬ (false = true) by decide)]
              exact hmk3
            · rw [hlo1] at hm
              simp only [xc_emp, SepProp.emp_sepConj, SepProp.sepConj_emp] at hm
              rw [← hsp]
              simp only [QCells]
              rw [hB2, hS2, ← h14, ← h15]
              refine Satisfies.mono (sepConj_mono (entails_refl _) (sepConj_mono (sepConj_mono (entails_refl _)
                (join6U (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec) (v3 := s.regs.r12.toBitVec)
                  (v4 := s.regs.r13.toBitVec) (v5 := BitVec.ofNat 32 f) (v6 := BitVec.ofNat 32 a) hge))
                (entails_refl _))) ?_
              xsep hm

set_option maxHeartbeats 4000000 in
/-- The region of `subst_const0__proj`: the call on the projection's structure, then `e` itself or a new
projection node. -/
theorem r_proj {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (hdecl : ∀ st img vi, T.ok st img vi → DeclWordOK2 st img.us)
    (hpj : (mkProjVC2 T).Meets 0 (Kraken.Labels.label! "st_mk_proj")) (N : Nat)
    (ih : ∀ M < N, (scB T M).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData) (sn i y : Nat) :
    (cuts T N x R ra t).Region ((scB T N).Outcome 0 x R ra t) (.proj sn i y) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hn32, hr32, hen, hrn⟩, hq, hlo⟩, hN⟩,
    ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩, hlim, hview⟩ := hpre
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  rw [pre_eq]
  simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, MachineData.noMem]
  rw [← h14, ← h15]
  rw [← h14, ← h15] at hsa
  have hBw := hsa.arena
  rw [← hsp]
  have hwf := hq.img.wf
  have hv := node?_of_viewE hview
  obtain ⟨hy, hsnl, hdsn, hdy⟩ := lp_proj_facts hwf hview
  obtain ⟨ent, hent, hentn⟩ := node?_eq_some hv
  have hspU := hq.img.wf2.span _ _ hent
  rw [hentn] at hspU
  have hsp2 : x.a.e + 8 ≤ x.x.st.top := hspU.2
  have hlen := hq.img.arena.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have he32 : x.a.e < 2 ^ 32 := by omega
  have hy32 : y < 2 ^ 32 := by omega
  have hsn32 : sn < 2 ^ 32 := by omega
  have hfld := (hq.img.arena.node _ ent hent).2
  rw [hentn] at hfld
  have hfit := hwf.fits _ ent hent
  rw [hentn] at hfit
  have hi64 : i < 2 ^ 64 := by simpa [Node.fits] using hfit
  have hz : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = x.a.e := zext32_toNat hdx he32
  have hU3 : x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 3) 0#32 =
      BitVec.ofNat 32 y := by
    rw [hz, ← WordsU.u64At_hi x.x.img.us (x.a.e + 2), hfld.1, pack_hiU hsn32]
  have hex : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 3 < x.x.img.us.length := by omega
  have hsl : x.x.lo.toNat + 331776 ≤ x.x.lim.toNat := hq.slack
  have hge : x.x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hfR, hfW⟩ := harea.guard (slack := 32) hge
  rw [frame4 hge]
  have E7 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, h14, h15, hview, h14', h15', hv⟩, ⟨hdsn, hdy, hent, hentn, hfit,
      hU3⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear hsp hdf hal h14 h15 hview h14' h15' hv hdsn hdy hent hentn hfit hU3
  xrunH hk
  all_goals obtain ⟨⟨hsp, hdf, hal, h14, h15, hview, h14', h15', hv⟩, ⟨hdsn, hdy, hent, hentn, hfit, hU3⟩⟩ := E7 ()
  ·
    xend
    exact sc_give GiveUp.exhausted h14' h15' hdf hkept (by
      have h := any_first hm
      iterate 16 (try replace h := any_absorb h)
      exact h)
  rw [hU3]
  have hT32 : 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hacc0 : QAcc x.x := ⟨by rw [← h14, ← h15]; exact hsa, hta, hea, hha, hwa⟩
  have hrd : (x.x.st.decodeE x.a.r).isSome := by
    obtain ⟨v, hv'⟩ := hrn
    exact hwf.decodes_of_node hv'
  xcallHe (ih x.a.e hN) with (⟨x.x, ⟨x.a.n, x.a.r, y⟩⟩ : QArgs T SC0Args) (frame := F1)
  case hd => omega
  case hmem =>
    rw [pre_eq]
    dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
    rw [sub_24_8 hT32, memRegion_zero, SepProp.emp_sepConj, ← h14, ← h15]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
    rw [toNat_subk (a := 24) (by omega)]; omega
  case hdf => exact hdf
  case hargs =>
    dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨h14, h15, ⟨hdi, hsi, ?_, hn32, hr32, nodes_of_dec hdy, hrn⟩, hq, ?_⟩, hy⟩
    · exact zx32 hy32
    · show x.x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat
      rw [sub_24_8 hT32, toNat_subk (a := 32) hT32]; omega
  case hacc =>
    dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hacc0, trivial, ?_⟩
    rw [sub_24_8 hT32]
    exact harea.below (n := 32) (by omega)
  case hstk =>
    dsimp only [Reg64s.get64]
    rw [sub_24_8 hT32]
    exact (harea.below (n := 32) (by omega)).guard (slack := 0) (by rw [toNat_subk (a := 32) hT32]; omega)
  case hend =>
    intro ra' a' s'' hend hm'
    refine X86WP.Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14' h15' hkept, ?_⟩))
    have h := hm'
    iterate 16 (try replace h := any_absorb h)
    exact h
  case hret =>
    intro s1 _
    refine wpS_open1 (fun x1 hφ => ?_)
    obtain ⟨hms1, hq1, hm1⟩ := hφ
    dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm1 ⊢
    rw [sub_24_8 hT32, memRegion_zero, SepProp.emp_sepConj]
    have hS1 : x1.S = x.x.S := hms1.S'
    have hB1 : x1.B = x.x.B := hms1.B'
    have hlo1 : x1.lo = x.x.lo := hms1.lo'
    have hx1 : x.x.st.Ext x1.st := hms1.ext'
    have hacc1 : QAcc x1 := QAcc.of_step hms1 hacc0
    obtain ⟨-, -, hy'1⟩ := sc_spec (n := x.a.n) (r := x.a.r) (x.a.e) y hy hwf hrd hdy hm1
    have hy'32 := (MkApp.kid_facts2 hq1.img hy'1).2.2
    obtain ⟨ent1, hent1, hentn1⟩ := node?_eq_some (hx1.node? hv)
    have hspU1 := hq1.img.wf2.span _ _ hent1
    rw [hentn1] at hspU1
    have hsp21 : x.a.e + 8 ≤ x1.st.top := hspU1.2
    have hlen1 := hq1.img.arena.len
    have htop1 := hq1.img.wf.top_le
    have hfld1 := (hq1.img.arena.node _ ent1 hent1).2
    rw [hentn1] at hfld1
    have hU2 : x1.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2) 0#32 =
        BitVec.ofNat 32 sn := by rw [hz, ← WordsU.u64At_lo, hfld1.1, pack_loU]
    have hU6 : u64At x1.img.us ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 6) =
        BitVec.ofNat 64 i := by rw [hz]; exact hfld1.2
    have hex1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 7 < x1.img.us.length := by
      omega
    have hacc1' := hacc1
    obtain ⟨hsa1, hta1, -, -, -⟩ := hacc1'
    rw [hS1, hB1, ← h14, ← h15] at hsa1
    rw [hS1, ← h14] at hta1
    have hBw1 := hsa1.arena
    simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
    rw [hS1, hB1, ← h14, ← h15]
    have E8 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, h14, h15, hview, h14', h15', hv⟩, ⟨hdsn, hdy, hent, hentn, hfit,
        hU3, hrd, hm1, hS1⟩, ⟨hB1, hlo1, hy'1, hent1, hentn1, hU2, hU6⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hsp hdf hal h14 h15 hview h14' h15' hv hdsn hdy hent hentn hfit hU3 hrd hm1 hS1 hB1 hlo1 hy'1 hent1 hentn1
      hU2 hU6
    xrunH hk
    all_goals obtain ⟨⟨hsp, hdf, hal, h14, h15, hview, h14', h15', hv⟩, ⟨hdsn, hdy, hent, hentn, hfit, hU3, hrd, hm1,
                hS1⟩, ⟨hB1, hlo1, hy'1, hent1, hentn1, hU2, hU6⟩⟩ := E8 ()
    ·
      rename_i hc
      have hne : (s1.regs.rax.toBitVec.toNat == y) = false := by simpa using sw32_ne hy'32 hc
      rw [hU2, hU6]
      have hdsn1 : (x1.st.decodeN sn).isSome := isSome_decodeN_ext hx1 hdsn
      xcallHe hpj with (⟨x1.st, x1.img, x1.tv⟩ : MkArgs2 T) (frame := F2)
      case hd => omega
      case hmem =>
        simp only [mkProjVC2, mkVC2]
        dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [sub_24_8 hT32, memRegion_zero, SepProp.emp_sepConj]
        simp only [StoreCells2]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
        rw [toNat_subk (a := 24) (by omega)]; omega
      case hdf => rfl
      case hargs =>
        refine ⟨hq1.img, hq1.tab, hdecl _ _ _ hq1.tab, ?_, ?_⟩
        · show (x1.st.decodeN (BitVec.setWidth 64 (BitVec.ofNat 32 sn)).toNat).isSome
          rw [zx32 hsn32]; exact hdsn1
        · show (x1.st.decodeE (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat).isSome
          rw [zext32_toNat rfl hy'32]; exact hy'1
      case hacc => exact ⟨hsa1, hta1, trivial⟩
      case hstk =>
        dsimp only [Reg64s.get64]
        rw [sub_24_8 hT32]
        exact (harea.below (n := 32) (by omega)).guard (slack := 0) (by rw [toNat_subk (a := 32) hT32]; omega)
      case hend =>
        intro ra' a' s'' hend hm'
        refine X86WP.Runs.done (Or.inl (Or.inr ⟨lp_mk_give hend h14' h15' hkept, ?_⟩))
        have h := hm'
        iterate 16 (try replace h := any_absorb h)
        exact h
      case hret =>
        intro s2 _
        refine lp_wpS_open3 (fun st' img' vi' hφ => ?_)
        obtain ⟨hmk2, hok2, htok2, htac2, hg2, hfr2, hpad2⟩ := hφ
        dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmk2 htac2 hfr2 ⊢
        rw [zx32 hsn32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, zext32_toNat rfl hy'32] at hmk2
        have htac2' : T.acc x1.S vi' := by rw [hS1, ← h14]; exact htac2
        obtain ⟨hq2, hss2⟩ := qStep_all T x1 (.proj sn i s1.regs.rax.toBitVec.toNat) st' img' vi' _ rfl hq1 hmk2 hok2
          htok2 hg2 (fun w hw => hfr2 w (by simpa [cacheWordsQ2, cacheWordsQ, Node.small] using hw)) hpad2
        have hms2 : MakeStep x1 { x1 with st := st', img := img', tv := vi' } :=
          ⟨rfl, rfl, hss2, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, fun _ => htac2', rfl⟩
        rw [sub_24_8 hT32, memRegion_zero, SepProp.emp_sepConj]
        simp only [StoreCells2]
        have E9 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, h14, h15, hview, h14', h15', hv⟩, ⟨hdsn, hdy, hent, hentn,
            hfit, hU3, hrd, hm1, hS1⟩, ⟨hB1, hlo1, hy'1, hent1, hentn1, hU2, hU6, hc, hdsn1⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _))
        clear hsp hdf hal h14 h15 hview h14' h15' hv hdsn hdy hent hentn hfit hU3 hrd hm1 hS1 hB1 hlo1 hy'1 hent1
          hentn1 hU2 hU6 hc hdsn1
        xrunH hk
        all_goals obtain ⟨⟨hsp, hdf, hal, h14, h15, hview, h14', h15', hv⟩, ⟨hdsn, hdy, hent, hentn, hfit, hU3, hrd,
                    hm1, hS1⟩, ⟨hB1, hlo1, hy'1, hent1, hentn1, hU2, hU6, hc, hdsn1⟩⟩ := E9 ()
        xend
        refine sc_ret { x1 with st := st', img := img', tv := vi' }
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept
          (ConLecheX86.F2.Prove.F9.PinsC.MakeStep.trans hms1 hms2 hq1) hq2 ?_ ?_
        · rw [H_proj hv hy, hm1]
          simp only
          rw [hne, if_neg (show ¬ (false = true) by decide)]
          exact hmk2
        · simp only [xc_emp, SepProp.emp_sepConj, SepProp.sepConj_emp] at hm
          rw [← hsp]
          simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
          rw [hS1, hB1, ← h14, ← h15]
          refine Satisfies.mono (sepConj_mono (entails_refl _) (sepConj_mono (sepConj_mono (entails_refl _)
            (join4 (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.r12.toBitVec) hge)) (entails_refl _))) ?_
          xsep hm
    ·
      rename_i hc
      have e1 : s1.regs.rax.toBitVec.toNat = y := toNat_of_sw32 hy'32 hy32 hc
      xend
      refine sc_ret x1 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept hms1 hq1 ?_ ?_
      · rw [H_proj hv hy, hm1]
        simp only [e1, beq_self_eq_true, ite_true]
        show some (x.a.e, x1.st) =
          some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat, x1.st)
        rw [hz]
      · simp only [xc_emp, SepProp.emp_sepConj, SepProp.sepConj_emp] at hm
        rw [← hsp]
        simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
        rw [hS1, hB1, ← h14, ← h15]
        refine Satisfies.mono (sepConj_mono (entails_refl _) (sepConj_mono (sepConj_mono (entails_refl _)
          (join4 (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.r12.toBitVec) hge)) (entails_refl _))) ?_
        xsep hm

/-! ## The function -/

/-- `subst_const0` meets the contract for handles below `N`, given it at every smaller bound (its two calls on
the children). -/
theorem sc_below {k : Nat} (hk : XInfixAt code k) (T : Tables2) (hkeep : TablesKeep2 T)
    (hdecl : ∀ st img vi, T.ok st img vi → DeclWordOK2 st img.us)
    (hpj : (mkProjVC2 T).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hmk : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) (N : Nat)
    (ih : ∀ M < N, (scB T M).Meets 0 (Kraken.Labels.label! "subst_const0")) :
    (scB T N).Meets 0 (Kraken.Labels.label! "subst_const0") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T N x R ra t).runs_label (fun
    | .entry => r_entry hk T hkeep hmk N ih x R ra t
    | .proj sn i y => r_proj hk T hdecl hpj N ih x R ra t sn i y) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- Every bound, by strong induction. -/
theorem sc_all {k : Nat} (hk : XInfixAt code k) (T : Tables2) (hkeep : TablesKeep2 T)
    (hdecl : ∀ st img vi, T.ok st img vi → DeclWordOK2 st img.us)
    (hpj : (mkProjVC2 T).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hmk : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) (N : Nat) :
    (scB T N).Meets 0 (Kraken.Labels.label! "subst_const0") :=
  Nat.strongRecOn N (fun N ih => sc_below hk T hkeep hdecl hpj hmk N ih)

/-- `subst_const0`'s code meets `substConst0C`. -/
theorem substConst0_meets_code {k : Nat} (hk : XInfixAt code k) (T : Tables2) (hkeep : TablesKeep2 T)
    (hdecl : ∀ st img vi, T.ok st img vi → DeclWordOK2 st img.us)
    (hpj : (mkProjVC2 T).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hmk : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0") := by
  intro x R ra t hcall hargs hacc hstk
  exact sc_all hk T hkeep hdecl hpj hmk (x.a.e + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.F2.Prove.F9.PinsC.SC0
