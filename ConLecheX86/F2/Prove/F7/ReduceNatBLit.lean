import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.Prove.F7.ReduceNatBLit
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

open ConLecheX86.Prove.F7.RecEtaTele (any_drop zext32)

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
/-- **The cut `reduce_nat__b_lit`**: `nat_binop(op, h1, h2)`, then the return of its node; its give-up is the
function's. -/
theorem r_bLit {kk : Nat} (hk : XInfixAt code kk) (nd : Nat) (hnd : nd ≤ 65536)
    (hBin : (binopK V nd).Meets 0 (Kraken.Labels.label! "nat_binop"))
    (f : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σc : RState) (xc : KImg V) (φc : Nat) (op : NatBinOp) (h1 n1 h2 n2 : Nat) :
    (cuts V K f x R ra t).Region ((rnc V K f).Outcome 0 x R ra t) (.bLit σc xc φc op h1 n1 h2 n2) := by
  xenter hk
  obtain ⟨⟨hsp24, hdf, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep, hG, hX, hΦ, hX_pk,
    hacc⟩, hax, hvh2, hbx, hvh1, hM⟩ := hpre
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := t_rsp hsp24
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hl2 : (σc.store.viewE? h2).isSome = true := by rw [hvh2]; rfl
  have hh2 : h2 < 2 ^ 32 := (show LiveE σc.store h2 from hl2).lt32 hok.wf
  have hn1 : σc.store.node? h1 = some (.e (.natLit n1)) := ConLecheX86.Prove.F5.Spine.node_of_viewE hvh1
  have hn2 : σc.store.node? h2 = some (.e (.natLit n2)) := ConLecheX86.Prove.F5.Spine.node_of_viewE hvh2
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
  simp only [FrameC, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← hsp24, ht, ← h14', ← h15']
  xrun hk
  rw [h14', h15']
  xcallK2 hBin with (re V x xc σc φc (⟨op, h1, n1, h2, n2⟩ : BinA)) (frame := F0)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, re]
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs => exact ⟨lo32 hbx hop, shr32_hi hbx hop, zext32 hax hh2, hn1, hn2⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hΦ hφt
  case htop => exact Nat.le_trans hΦ hφt
  case hlo => exact hlo
  case hneed => exact hneedC
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact hareaC
  case hal => exact halC
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s'' hg hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg h14 h15 hkept (any_drop hm' (by xent))))
  case hret =>
    intro s2 r σ2 x2 φ2 hm2 hres2 hrep2 hgeom2 hext2 hφ2 hext2_pk
    simp only [re] at hm2 hrep2 hgeom2 hext2 hφ2 hext2_pk
    have hMr : rnM V K f x x.σ = .ok (some r, σ2) := hM.trans (b_rest_ok hm2)
    have hax2 : s2.regs.rax.toBitVec.toNat = r := hres2.1
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, re]
    rw [← h14', ← h15']
    xrun hk
    xend
    refine ret_out V K (some r) σ2 x2 φ2 (s := t) rfl h24t ?_ rfl ?_ hkept
      ⟨hMr, ⟨hax2, hres2.2⟩, hrep2, hG.trans hgeom2, hX.trans hext2, Nat.le_trans hφ2 hΦ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk)⟩ hm ?_
    · exact rsp_ret hsp24
    · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
    · simp only [KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← hsp24, ht, off24_16, off24_8, ← h14', ← h15']
      xent

end
end ConLecheX86.F2.Prove.F7.ReduceNat
