import ConLecheX86.F2.Prove.F7.Mask.WalkMem
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.MipBase
import ConLecheX86.F2.Prove.F7.ProjPair
import ConLecheX86.F2.Prove.F7.PairMeets2
import ConLecheX86.F2.Prove.F7.OffCycle

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

/-- **What the maker of a projection makes**: the projection, closed where its structure is. -/
theorem made_proj {σ σ' : RState} {sn i f u : Nat} (hwf : σ.store.WF2) (hwf' : σ'.store.WF2) (hX : σ.store.Ext σ'.store) (hn : (σ.store.decodeN sn).isSome)
    (hl : LiveE σ.store f) (h0 : σ.store.lbr f = 0) (hm : mkProjHF2 sn i f σ = .ok (u, σ')) :
    σ'.store.viewE? u = some (.proj sn i f) ∧ σ'.store.lbr u = 0 := by
  have hv : σ'.store.viewE? u = some (.proj sn i f) := by
    have hm' : ConLecheX86.Model.mkEF2 (.proj sn i f) σ = .ok (u, σ') := hm
    obtain ⟨st', hi, rfl⟩ := ConLecheX86.Link.liftW_ok.mp hm'
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hl
    have hk : σ.store.KidsOK (.e (.proj sn i f)) := by
      simp only [Store.KidsOK]; exact ⟨hn, ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF he⟩
    obtain ⟨-, -, hn, -⟩ := Store.internC2_spec_WF2 hwf hk hi
    exact ConLecheX86.Link.viewE_of_node hn
  refine ⟨hv, ?_⟩
  have h1 : σ'.store.lbr u = σ'.store.lbr f := by
    simp only [Store.lbr, ConLecheX86.Link.hdrD_of_viewE hwf'.toWF hv, hdrOf]
  rw [h1, (LKeep.of_ext hX f hl).2, h0]

section Regions

variable [XHost] (W : KView) {k : Nat} (hk : XInfixAt code k) (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
/-- The projection of a closed structure is made. -/
theorem r_projn (g : St (KView.withEnv W)) (w : MW) (h : Handle) (L : List MV) (p : MF) (sn i e f : Nat) {nm : Nat} (hnm : nm ≤ np)
    (hmp : (mkProjK (KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "st_mk_proj")) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.projn g w h L p sn i e f) := by
  xenter hk
  obtain ⟨hF, hH, hv, hdx, hlf, h0, hS⟩ := hpre
  have hok := hF.rep.1
  have hB := hF.units
  have hcp : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  obtain ⟨hp2, -, hp6, hp8⟩ := ProjPair.Pair.proj_units hok hv
  obtain ⟨hsn, -, -, hi64, -, hdn⟩ := ProjPair.proj_facts hok hv
  have h32 := hF.lt32 _ hH.live
  have hbx := hH.rbx
  have hz2 : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = sn := by
    rw [hbx, hp2]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (Nat.lt_trans hsn h32)
  have hz6 : (u64At g.xi.img.us (s.regs.rbx.toBitVec.toNat + 6)).toNat = i := by
    rw [hbx, hp6, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi64
  have hi2 : s.regs.rbx.toBitVec.toNat + 2 < g.xi.img.us.length := by rw [hbx]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) h) hp8
  have hi7 : s.regs.rbx.toBitVec.toNat + 7 < g.xi.img.us.length := by rw [hbx]; exact hp8
  have hdf := hF.df
  have hkept := hF.kept
  clear hp2 hp6
  simp only [Cut.mem]
  rw [memF_split, ← hF.r15]
  xrun hk
  xcallK hmp with (KArgs.next (KView.withEnv W) x g.xi g.σ g.φ (⟨sn, i, f⟩ : HNH)) (frame := F1)
  case hmem => simp only [KAt]; rw [ConLecheX86.F2.Prove.F7.Binders.kc_split, ← hF.r15]; xent
  case h14 => exact hF.r14
  case h15 => exact hF.r15
  case hregs => exact ⟨hz2, hz6, hdx, hdn, hlf⟩
  case hrep => exact hF.rep
  case hn => exact hF.fuel
  case htop => exact hF.fuel
  case hlo => exact hF.lim
  case hneed => exact hF.callee hnm
  case hacc => exact hF.kacc
  case hxacc => trivial
  case hdf => exact hF.df
  case harea => exact hF.area
  case hal => exact hF.al
  case hend =>
    intro ra' a' s' hg' hm'
    exact X86WP.Runs.done (Or.inl (out_end hg' hF.e14 hF.e15 hkept (MajorIsProof.end_any hm' (by xent))))
  case hret =>
    intro s1 u σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
    have hF1 := hF.step hrep1 hgeo1 hext1 hφ1 hpk1 (s' := s)
    have hH1 := hH.keep hext1 (xi' := x1) (φ' := φ1) (s' := s)
    obtain ⟨hvu, hu0⟩ := made_proj hok.wf2 hrep1.1.wf2 hext1 hdn hlf h0 hm1
    simp only [KAt]
    xrun hk
    xcut (.ask { g with σ := σ1, xi := x1, φ := φ1 } w u L p)
    · refine ⟨hF1.same (hdf := hdf.symm), hH1.toArgS.regs, hres1.1, ⟨sn, i, f, hvu⟩, hu0, ?_⟩
      unfold StepIs RunIs at hS ⊢
      rw [hS]
      exact bind_run (bind_val hm1)
    · show m ⊨ MemF _ x R ra t _ s.regs.rsp.toBitVec
      simp only [MemF]
      xsep hm
    · show w.steps * 2 ^ 40 + 2 ^ 32 < w.steps * 2 ^ 40 + 2 ^ 37
      omega

end Regions

end ConLecheX86.F2.Prove.F7.Mask
