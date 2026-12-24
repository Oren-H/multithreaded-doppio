import ConLecheX86.F2.Prove.F7.ByteLit.LitProj.Core

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.LitProj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

section Region

variable [XHost] (V : KView)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem r_byte {k : Nat} (hk : XInfixAt code k) {nd nc : Nat} (hnd : nc + 16 ≤ nd)
    (hst : (litStoredK V nc).Meets 0 (Kraken.Labels.label! "lit_stored"))
    (hbyt : (byteTableK V nc).Meets 0 (Kraken.Labels.label! "byte_table_ok"))
    {nb : Nat} (hnb : nb ≤ nd) (hdat : (byteDataK V nb).Meets 0 (Kraken.Labels.label! "byte_lit_data"))
    (hview : LitView V)
    (x : KArgs V LPA) (R : SepProp) (ra : Int64) (t : MachineData) (hi : x.a.i = 0) (hw : ¬ x.a.w < byteMark) :
    (cuts V nd x R ra t).Region ((litProjK V nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hsn, hv⟩, hrep, hφn, hφt, hlim, hneed0⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hok := hrep.1
  have hsn32 : x.a.sn < 2 ^ 32 := nameLt hok.wf2 hsn
  obtain ⟨-, -, hi2, hiu, hi32⟩ := live_facts2 hok hv
  have hu6 : (Node.e (.strLit x.a.w)).units = 6 := rfl
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hzx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = x.a.h := zx32 hdx hi32
  have hi3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 3 < x.x.img.us.length := by
    rw [hzx]; lia
  have hr32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat < 2 ^ 32 := by rw [hzx]; exact hi32
  have hL := hview _ _ _ hrep
  have hlen := hL.len
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.x.hs.length) := by rw [h14]; exact hacc.2.2.2.1
  have hneed1 : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed0
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [memRegion_split_below (n := 8) h8]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) (by lia)
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := harea.below (n := 16) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by lia
  simp only [KCells, StoreCells2]
  rw [← h14, ← h15]
  xstep 5
  all_goals first
    | (
      exfalso
      have h : (s.regs.rsi.toBitVec == 0#64) = false := by assumption
      have h0 : s.regs.rsi.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsi, hi]; rfl)
      rw [h0] at h; exact absurd h (by decide))
    | skip
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
    (MemRd.of_words32_ix (a := s.regs.r15.toBitVec) (idx := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))
      (vs := x.x.img.us) (c := 12) rfl rfl rfl (by decide) (by xent) hi3)
    (unit_acc hB hr32 hi3 (by decide) (by decide))) OpRdM.imm ?_
  xstep 1
  all_goals first
    | (
      exfalso
      have h : x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 3) 0#32 = 0#32 := by assumption
      rw [hzx] at h; exact hw (ByteLit.lt_of_hi hok hv h))
    | skip
  xrun hk
  · have hn := name_t hdi hsn32 hL.byteN (by assumption)
    xcallK2 hst with
      (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.e, x.lo, x.lim, ⟨x.a.h, x.a.w⟩⟩ : KArgs V LTA) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
      rw [← h14, ← h15, hr8]
      xent
    case hregs => exact ⟨hzx, hv⟩
    case h14 => exact h14
    case h15 => exact h15
    case hrep => exact hrep
    case hn => exact hφt
    case htop => exact hφt
    case hlo => exact hlim
    case hneed => show x.lo.toNat + nc + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (any_absorb (any_absorb hm'))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hG1 hX1 hΦ1 hP1
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      simp only [KCells, StoreCells2]
      rw [← h14, ← h15]
      xrun hk
      · have hv0 := resB_true (r := s1.regs.rax.toBitVec) hres1 (by assumption)
        subst hv0
        xcallK2 hbyt with
          (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, ()⟩ : KArgs V Unit) (frame := F2)
        case hmem =>
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
          rw [← h14, ← h15, hr8]
          xent
        case hregs => trivial
        case h14 => exact h14
        case h15 => exact h15
        case hrep => exact hrep1
        case hn => exact Nat.le_trans hΦ1 hφt
        case htop => exact Nat.le_trans hΦ1 hφt
        case hlo => exact hlim
        case hneed => show x.lo.toNat + nc + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia
        case hacc => exact hacc.of_geom hG1
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact hal'
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
            (any_absorb (any_absorb hm'))))
        case hret =>
          intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
          have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
          have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
          have hP2 := KPadsKept.trans hX1 hext2 hP1 hpk2
          have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
          have hv2 : σ2.store.viewE? x.a.h = some (.strLit x.a.w) := hX2.viewE? hv
          have hok2 := hrep2.1
          obtain ⟨-, -, -, hiu2, -⟩ := live_facts2 hok2 hv2
          have hi22 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2 < x2.img.us.length := by
            rw [hzx]; lia
          have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
            rw [h15]; exact (hacc.of_geom hG2).1.2.1
          obtain ⟨hkb, hk32⟩ := ByteLit.kid_bytes hok2 hv2
          have hkid : litKid x.a.w = x.a.w - byteMark := by
            unfold litKid; rw [ite_eq_right hw]
          simp only [KCells, StoreCells2]
          rw [← h14, ← h15]
          xstep 2
          · xrun hk
            have hv0 := resB_false (r := s2.regs.rax.toBitVec) hres2 (by assumption)
            subst hv0
            xend
            refine ret0 V (w1 := s.regs.rbx.toBitVec) σ2 x2 φ2 hsp h8 rfl (by first | rfl | exact hdf) hsaved hkept rfl
              (m_byte_tab hi hw hn hm1 hm2) hrep2 hG2 hX2 hΦ2 hP2 ?_
            simp only [KCells, StoreCells2]
            rw [← h14, ← h15]
            xsep hm
          ·
            refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
              (MemRd.of_words32_ix (a := s.regs.r15.toBitVec) (idx := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))
                (vs := x2.img.us) (c := 8) rfl rfl rfl (by decide) (by xent) hi22)
              (unit_acc hB2 hr32 hi22 (by decide) (by decide)))) WrM.reg32 ?_
            xrun hk
            have hv0 := resB_true (r := s2.regs.rax.toBitVec) hres2 (by assumption)
            subst hv0
            refine jmp1 V (nd := nd) hnb hdat σ2 x2 φ2 (litKid x.a.w) (w1 := s.regs.rbx.toBitVec)
              (fun st h => Or.inl h) hsp h8 hneed1 hal h14 h15 hφt hlim hacc harea rfl rfl rfl (by first | rfl | exact hdf) hsaved
              hkept ?_ hkb ?_ hrep2 hG2 hX2 hΦ2 hP2 (fun m hm => ?_)
            · show (BitVec.setWidth 64 (x2.img.us.getD
                ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2) 0#32)).toNat = _
              rw [zext32, hzx, ByteLit.word_lo hok2 hv2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32]
            · intro v σ3 h3
              rw [hkid] at h3
              exact m_byte_ok hi hw hn hm1 hm2 h3
            · simp only [KCells, StoreCells2]
              rw [← h14, ← h15]
              xsep hm
      · have hv0 := resB_false (r := s1.regs.rax.toBitVec) hres1 (by assumption)
        subst hv0
        xend
        refine ret0 V (w1 := s.regs.rbx.toBitVec) σ1 x1 φ1 hsp h8 rfl (by first | rfl | exact hdf) hsaved hkept rfl
          (m_byte_lit hi hw hn hm1) hrep1 hG1 hX1 hΦ1 hP1 ?_
        simp only [KCells, StoreCells2]
        rw [← h14, ← h15]
        xsep hm
  · have hn := name_f hdi hL.byteN (by assumption)
    xend
    refine ret0 V (w1 := s.regs.rbx.toBitVec) x.σ x.x x.φ hsp h8 rfl (by first | rfl | exact hdf) hsaved hkept rfl
      (m_byte_name hi hw hn) hrep (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) ?_
    simp only [KCells, StoreCells2]
    rw [← h14, ← h15, hr8]
    xsep hm

end Region
end ConLecheX86.F2.Prove.F7.LitProj
