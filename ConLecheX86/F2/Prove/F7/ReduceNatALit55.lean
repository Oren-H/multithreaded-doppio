import ConLecheX86.F2.Prove.F7.ReduceNatSucc
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open Kraken.X64.Parser
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceNat
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.ReduceNat

open ConLecheX86.Prove.F7.RecEtaTele (zext32)

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
/-- **The cut `reduce_nat__a_lit`**: the first literal packed into `rbx`, `whnf b`, the inlined `raw` (`BI_NAT_ZERO`,
`st_mk_natlit(0)`) to the cut `reduce_nat__b_lit`, or `reduce_nat__none`; a callee's give-up is the function's. -/
theorem r_aLit {kk : Nat} (hk : XInfixAt code kk) (hV : RnView V) (nd : Nat) (hnd : nd ≤ 65536)
    (hMk : (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (f : Nat) (hKB : KnotBelow V K (f + 1)) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σc : RState) (xc : KImg V) (φc : Nat) (op : NatBinOp) (b h1 n1 : Nat) :
    (cuts V K f x R ra t).Region ((rnc V K f).Outcome 0 x R ra t) (.aLit σc xc φc op b h1 n1) := by
  xenter hk
  obtain ⟨⟨hsp24, hdf, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep, hG, hX, hΦ, hX_pk,
    hacc⟩, hax, hvh1, hbx, hbp, hbl, hM⟩ := hpre
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := t_rsp hsp24
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hl1 : (σc.store.viewE? h1).isSome = true := by rw [hvh1]; rfl
  have hh1 : h1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 (show LiveE σc.store h1 from hl1)
  have hb32 : b < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 (show LiveE σc.store b from hbl)
  have hop : op.ctorIdx < 2 ^ 32 := by have := ctorIdx_le op; omega
  have h32 : 32 ≤ t.regs.rsp.toBitVec.toNat := by have : cStackSlack = 1048576 := rfl; omega
  have h24t : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by have : cStackSlack = 1048576 := rfl; omega
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp24, sub24_8 _ h32]; exact harea.below (by have : cStackSlack = 1048576 := rfl; omega)
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp24]; exact sub24_al _ (by omega) hal
  have hneedC : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hsp24, sub24_nat _ (by omega)]; have : cStackSlack = 1048576 := rfl; omega
  have hfr : StackAt 24 t.regs.rsp.toBitVec := harea.guard h24t
  obtain ⟨hfrR0, hfrW0⟩ := hfr
  have hfrR : RdOK s.regs.rsp.toBitVec (24 + 8) := by rw [hsp24]; exact hfrR0
  have hfrW : WrOK s.regs.rsp.toBitVec (24 + 8) := by rw [hsp24]; exact hfrW0
  have hbx1 : (s.regs.rbx.toBitVec ||| s.regs.rax.toBitVec <<< 32).toNat = op.ctorIdx + h1 * 2 ^ 32 :=
    or_shl32 hbx hax hop hh1
  simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← hsp24, ht, ← h14', ← h15']
  xrun hk
  rw [h14', h15']
  xcallK2 (hKB f (Nat.lt_succ_self f)).whnf with (re V x xc σc φc (⟨b, x.a.d⟩ : HD)) (frame := F1)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs => exact ⟨zext32 hbp hb32, hr12, hbl⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hΦ hφn
  case htop => exact Nat.le_trans hΦ hφt
  case hlo => exact hlo
  case hneed =>
    show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
    have := hneedC; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact hareaC
  case hal => exact halC
  case hdf => exact hdf
  case hend =>
    intro ra' a' s'' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg ?_ ?_ ?_
      (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
    · simp only [callEntry, X86WP.set64_rsp]; exact h14
    · simp only [callEntry, X86WP.set64_rsp]; exact h15
    · simp only [Kept, callEntry]; exact hkept
  case hret =>
    intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeom2 hext2 hφ2 hext2_pk
    simp only [re] at hm2 hrep2 hgeom2 hext2 hφ2 hext2_pk
    have hax2 : s2.regs.rax.toBitVec.toNat = w := hres2.1
    obtain ⟨vw, hvw⟩ := Option.isSome_iff_exists.mp hres2.2
    have hok2 := hrep2.1
    have hw32 : w < 2 ^ 32 := (live_facts2 hok2 hvw).2.2.2.2
    have hw3 : w + 3 ≤ x2.img.us.length := viewE_span hok2 hvw
    have hG2 : KGeom V x.x x2 := hG.trans hgeom2
    have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hgeom2
    have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
      rw [h15']; exact RdOK.of_wr hacc2.1.2.1
    have hH2 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x2.hs.length) := by
      rw [h14']; exact hacc2.2.2.2.1
    have hax2' : s2.regs.rax.toBitVec.toNat < x2.img.us.length := by
      simp only [Handle] at hw3 hax2 ⊢; omega
    have hF2 := hV x.fe x2 σ2 hrep2
    obtain ⟨us0', hz70', hl0'⟩ := hF2.2.1
    have h70' : 70 < x2.hs.length := slot70 hok2.wf hz70'
    have hR70 : RdOK (s.regs.r14.toBitVec + 8472#64) 4 := RdOK.within hH2 (by rw [hs_off70]; omega)
    have hX2 : x.σ.store.Ext σ2.store := hX.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk)
    have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ
    have hvh1' : σ2.store.viewE? h1 = some (.natLit n1) := hext2.viewE? hvh1
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
    rw [← h14', ← h15']
    xrun hk
    ·
      have h9 : BitVec.setWidth 8 (x2.img.us.getD s2.regs.rax.toBitVec.toNat 0#32) = 9#8 := by assumption
      rw [hax2] at h9
      obtain ⟨n, rfl⟩ := (tag_natLit_iff vw).mp (tag8_eq hok2.arena hvw h9)
      have hMb : rnM V K f x x.σ = bRest x.fe op n1 n σ2 := by rw [hM]; exact a_mid hm2 (raw_lit hvw)
      xcut (.bLit σ2 x2 φ2 op h1 n1 w n)
      · exact ⟨⟨hsp24, rfl, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep2, hG2, hX2,
          hΦ2, hX2_pk, hacc2⟩, hax2, hvw, hbx1, hvh1', hMb⟩
      · simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← hsp24, ht, off24_16, off24_8, ← h14', ← h15']
        xsep hm
    ·
      have h70e : BitVec.setWidth 32 s2.regs.rax.toBitVec = x2.hs.getD 70 0#32 := by assumption
      have hwz : w = (x2.hs.getD 70 0#32).toNat := eq_of_sw32 hax2 hw32 h70e
      rw [h14', h15']
      xcallK2 hMk with (re V x x2 σ2 φ2 (⟨0⟩ : N1)) (frame := F3)
      case hmem =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
        xent
      case h14 => exact h14'
      case h15 => exact h15'
      case hregs => first | rfl | simp [N1.regs]
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hΦ2 hφt
      case htop => exact Nat.le_trans hΦ2 hφt
      case hlo => exact hlo
      case hneed => exact hneedC
      case hacc => exact hacc2
      case hxacc => trivial
      case harea => exact hareaC
      case hal => exact halC
      case hdf => rfl
      case hend =>
        intro ra' a' s'' hg hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg ?_ ?_ ?_
          (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
        · simp only [callEntry, X86WP.set64_rsp]; exact h14
        · simp only [callEntry, X86WP.set64_rsp]; exact h15
        · simp only [Kept, callEntry]; exact hkept
      case hret =>
        intro s3 z σ3 x3 φ3 hm3 hres3 hrep3 hgeom3 hext3 hφ3 hext3_pk
        simp only [re] at hm3 hrep3 hgeom3 hext3 hφ3 hext3_pk
        have hr0 : rawNatLitH?F2 x.fe w σ2 = .ok (some 0, σ3) := raw_zero_of_eq hF2 hwz hm3
        have hMb : rnM V K f x x.σ = bRest x.fe op n1 0 σ3 := by rw [hM]; exact a_mid hm2 hr0
        have hvz : σ3.store.viewE? z = some (.natLit 0) := mkNatLit_view hok2.wf hm3
        have hax3 : s3.regs.rax.toBitVec.toNat = z := hres3.1
        have hG3 : KGeom V x.x x3 := hG2.trans hgeom3
        have hacc3 : KAcc V x.S x.B x3 := hacc.of_geom (hgeom2.trans hgeom3)
        have hvh1'' : σ3.store.viewE? h1 = some (.natLit n1) := hext3.viewE? hvh1'
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
        rw [← h14', ← h15']
        xrun hk
        xcut (.bLit σ3 x3 φ3 op h1 n1 z 0)
        · exact ⟨⟨hsp24, rfl, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep3, hG3,
            hX2.trans hext3, Nat.le_trans hφ3 hΦ2, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk), hacc3⟩, hax3, hvz, hbx1, hvh1'', hMb⟩
        · simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [← hsp24, ht, off24_16, off24_8, ← h14', ← h15']
          xsep hm
    ·
      have h9n : (BitVec.setWidth 8 (x2.img.us.getD s2.regs.rax.toBitVec.toNat 0#32) == 9#8) = false := by
        assumption
      have h70n : (BitVec.setWidth 32 s2.regs.rax.toBitVec == x2.hs.getD 70 0#32) = false := by assumption
      rw [hax2] at h9n
      have hnl : ∀ n, vw ≠ .natLit n := by
        intro n he
        exact absurd ((tag_natLit_iff vw).mpr ⟨n, he⟩) (tag8_ne hok2.arena hvw h9n)
      have hne : w ≠ (x2.hs.getD 70 0#32).toNat := ne_of_sw32 hax2 hw32 h70n
      have hrn : rawNatLitH?F2 x.fe w σ2 = .ok (none, σ2) := raw_none_of_ne hF2 hok2.wf hvw hnl hne
      xend
      refine ret_out V K none σ2 x2 φ2 (s := t) rfl h24t ?_ rfl ?_ hkept
        ⟨by rw [hM]; exact a_none hm2 hrn, rfl, hrep2, hG2, hX2, hΦ2, hX2_pk⟩ hm ?_
      · exact rsp_ret hsp24
      · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
      · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← hsp24, ht, off24_16, off24_8, ← h14', ← h15']
        xent

end
end ConLecheX86.F2.Prove.F7.ReduceNat
