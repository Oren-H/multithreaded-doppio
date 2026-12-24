import ConLecheX86.Hand.Prove.F7.WcFaNp
import ConLecheX86.F2.Prove.F7.WcProjAux
import ConLecheX86.F2.Prove.F7.WcLoopAux
import ConLecheX86.F2.Prove.F7.WcR1EAux
import ConLecheX86.F2.Prove.F7.WcR4Aux
import ConLecheX86.Prove.F7.WcR1EAux
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Hand.Prove.F7.WcEproj

open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.WhnfCore
open ConLecheX86.Prove.F7 (HFD TowerCell cStackSlack fuelTop)
open ConLecheX86.Prove.F7.WhnfCore (Needs)

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-- The memory at the entry's exits after the fuel step: the fuel word counted down by two, the return cell, the
limit word, the arena, the rest of the knot's cells, the tower cell, the stack area below the return cell, the
caller's frame. -/
def EMem (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  ((t.regs.r14.toBitVec + 64#64) ↦₆₄ (BitVec.ofNat 64 y.φ - 2#64)) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((t.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.x.img.us ∗
    Whnf.KRest (KView.withEnv W) y.S y.B y.x ∗ TowerCell y.S y.e ∗
    memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ R

omit [XHost] in
theorem fuel_sub2' {φ : Nat} (h2 : 2 ≤ φ) (h : φ < 2 ^ 64) :
    BitVec.ofNat 64 (φ - 2) = BitVec.ofNat 64 φ - 2#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The stack area split below the light frame of 24 bytes, top-relative. -/
theorem area_split24 {lo r : BitVec 64} (h : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 24) 24 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 24) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The stack area below the light frame split below the full frame (120 bytes from the top). -/
theorem area_split96 {lo r : BitVec 64} (h : lo.toNat + 120 ≤ r.toNat) :
    memRegion lo ((r - 24#64).toNat - lo.toNat) =
      memRegion (r - 120#64) 96 ∗ memRegion lo ((r - 120#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have h24 : (r - 24#64).toNat = r.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h120 : (r - 120#64).toNat = r.toNat - 120 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 96) (by rw [h24]; lia)]
  have e : r - 24#64 - BitVec.ofNat 64 96 = r - 120#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, h24, h120, show r.toNat - 24 - 96 - lo.toNat = r.toNat - 120 - lo.toNat by lia]

omit [XHost] in
/-- A 32-bit cell and the 4 bytes above it: the 8 bytes' region. -/
theorem fold8 (a : BitVec 64) (v : BitVec 32) :
    ((a ↦₃₂ v) ∗ memRegion (a + 4#64) 4) ⊢ memRegion a 8 := by
  have h := X86WP.Heap.hpick_region_of_pts32
    (SepProp.entails_refl ((a ↦₃₂ v) ∗ memRegion (a + 4#64) 4))
  rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split a 4 4 (by decide)]
  exact h

omit [XHost] in
/-- The light frame's cells (`d`, the cheap word, the saved `rbx`) as the 24 bytes' region. -/
theorem light_fold24 (r a b : BitVec 64) (c : BitVec 32) :
    ((r - 16#64) ↦₃₂ c ∗ memRegion (r - 12#64) 4 ∗ (r - 24#64) ↦₆₄ a ∗ (r - 8#64) ↦₆₄ b) ⊢
      memRegion (r - BitVec.ofNat 64 24) 24 := by
  rw [show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + 16) = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 12#64 = (r - 16#64) + 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4]
  refine SepProp.entails_trans (Q := (r - 24#64) ↦₆₄ a ∗ (((r - 16#64) ↦₃₂ c ∗ memRegion (r - 16#64 + 4#64) 4) ∗
    (r - 8#64) ↦₆₄ b)) (by xent) ?_
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (fold8 _ _) (pointsTo64_memRegion _ _))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **From `whnf_core__eps_try` in cheap mode**: `i` (in `rdi`) a projection, the stack pointer not below the limit
word; the two calls in the light frame, then the return of `i` or the loop's cut with the full frame. -/
theorem eps_try {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) {N : Needs}
    (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N) (hr4 : L.r = 4) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (hd : y.a.d < 2 ^ 64)
    (hS14 : t.regs.r14.toBitVec = y.S) (hB15 : t.regs.r15.toBitVec = y.B)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (harea : StackArea y.lo t.regs.rsp.toBitVec)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (htop : y.φ ≤ fuelTop) (hn : y.φ ≤ f + 1) (hφ2 : 2 ≤ y.φ)
    (hrep : KRep (KView.withEnv W) y.fe y.x y.σ) (hacc : KAcc (KView.withEnv W) y.S y.B y.x)
    (hvi : ∃ sn ix pe, y.σ.store.viewE? y.a.i = some (.proj sn ix pe))
    (s : MachineData)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hdi : s.regs.rdi.toBitVec.toNat = y.a.i) (hsi : s.regs.rsi.toBitVec.toNat = y.a.f.toNat)
    (hdx : s.regs.rdx.toBitVec.toNat = y.a.d)
    (n0 : Nat) (hn0 : (y.φ - 2) * 2 ^ 66 + 2 ^ 65 + 3 < n0) (hf : y.a.f = true)
    (hlim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat) :
    ExitS (fun a s' => Runs a s' ((ConLecheX86.F2.Prove.F7.WhnfCore.cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__eps_try") s (SepProp.Satisfies (EMem W y R ra t)) := by
  rw [← ConLecheX86.F2.Prove.F7.WhnfCore.LoopAux.cutsS_eq W K L]
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  obtain ⟨sn, ix, pe, hvc⟩ := hvi
  have hok := hrep.1
  have hlive : ConLecheX86.Prove.F7.LiveE y.σ.store y.a.i := by
    rw [ConLecheX86.Prove.F7.LiveE, hvc]; rfl
  obtain ⟨hi0, hi3, hlen, hi, hi32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hlive
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; lia
  have hfbt : ConLecheX86.Prove.F7.WhnfCore.fb t = t.regs.rsp.toBitVec - 120#64 := rfl
  have hdv : s.regs.rdx.toBitVec = BitVec.ofNat 64 y.a.d := by
    apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  have h56 : y.S + 56#64 = t.regs.r14.toBitVec + 56#64 := by rw [hS14]
  have h64 : y.S + 64#64 = t.regs.r14.toBitVec + 64#64 := by rw [hS14]
  have hSw : WrOK t.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1.1
  have hBacc : RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) := hB15 ▸ hacc.1.2.1
  obtain ⟨hsnh, hpeh, hpel⟩ := ConLecheX86.Prove.F7.WhnfCore.proj_kids hok.wf hvc
  have hi64 : ix < 2 ^ 64 := ConLecheX86.Prove.F7.WhnfCore.ProjAux.proj_fit hok.wf hvc
  have hpe32 : pe < 2 ^ 32 := (Whnf.live_facts hok hpel).2.2.2.2
  have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsnh hi32
  have hF : u64At y.x.img.us (y.a.i + 2) = pack sn pe ∧ u64At y.x.img.us (y.a.i + 6) = BitVec.ofNat 64 ix :=
    fields_of hok hvc
  have hu3 : y.x.img.us.getD (y.a.i + 3) 0 = BitVec.ofNat 32 pe := (u64At_pack hF.1 hsn32 hpe32).2
  have h4 := node4_span hok hvc rfl
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst
    { s with regs := { s.regs with rsp := t.regs.rsp, r14 := t.regs.r14, r15 := t.regs.r15 } }
    (by rw [← hsp, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]) ?_
  simp only [EMem]
  have hslack : y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  obtain ⟨hsr, hsw⟩ : StackAt 24 t.regs.rsp.toBitVec := harea.guard hslack
  have hr24 : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hr32 : (t.regs.rsp.toBitVec - 24#64 - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
    have := t.regs.rsp.toBitVec.isLt
    unfold cStackSlack at hlo
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea32 : StackArea y.lo (t.regs.rsp.toBitVec - 24#64 - 8#64) :=
    ConLecheX86.Prove.F7.WhnfCore.area_at harea (by rw [hr32]; unfold cStackSlack at hlo; lia) (by rw [hr32]; lia)
  rw [area_split24 (r := t.regs.rsp.toBitVec) hslack]
  xrun hk
  wcallK2 (hbelow f (by lia)).whnfCore with
    (⟨y.S, y.B, y.fe, y.x, y.σ, y.φ - 2, y.e, y.lo, y.lim, ⟨pe, true, y.a.d⟩⟩ : KArgs (KView.withEnv W) HFD)
    (frame := F1)
  case hmem =>
    simp only [KAt, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F7.FuelCell]
    rw [ConLecheX86.F2.Prove.F7.Whnf.KCells_eq_at _ _ hB15, h56, h64, fuel_sub2' hφ2 htop']
    xent
  case h14 => exact hS14
  case h15 => exact hB15
  case hregs =>
    refine ⟨?_, ?_, ?_, hpel⟩
    · show (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = pe
      rw [hdi]; exact unit_val hu3 hpe32
    · first | rfl | decide | simp
    · exact hdx
  case hrep => exact hrep
  case hn => show y.φ - 2 ≤ f; lia
  case htop => show y.φ - 2 ≤ fuelTop; lia
  case hlo => exact hlo
  case hneed => show y.lo.toNat + 0 + 8 ≤ (t.regs.rsp.toBitVec - 24#64).toNat; rw [hr24]; unfold cStackSlack at hlo; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea32
  case hal => show (t.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; rw [hr24]; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' rfl rfl Kept.intro
      (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
  case hret =>
    intro s2 c2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2' hext2_pk
    obtain ⟨hr2, hl2⟩ := hres2
    have hφ2 : φ2 ≤ y.φ - 2 := hφ2'
    have hc232 : c2 < 2 ^ 32 := (ConLecheX86.F2.Prove.F7.Whnf.live_facts hrep2.1 hl2).2.2.2.2
    simp only [KAt]
    have hgeo12 : KGeom (KView.withEnv W) y.x x2 := hgeo2
    have hext12 : y.σ.store.Ext σ2.store := hext2
    have hext12_pk := hext2_pk
    have hacc2 : KAcc (KView.withEnv W) y.S y.B x2 := hacc.of_geom hgeo12
    have hok2 := hrep2.1
    have hv2 : σ2.store.viewE? y.a.i = some (.proj sn ix pe) := hext12.viewE? hvc
    have hF2 : u64At x2.img.us (y.a.i + 2) = pack sn pe ∧
        u64At x2.img.us (y.a.i + 6) = BitVec.ofNat 64 ix := fields_of hok2 hv2
    have hu22 : x2.img.us.getD (y.a.i + 2) 0 = BitVec.ofNat 32 sn := (u64At_pack hF2.1 hsn32 hpe32).1
    have h42 := node4_span hok2 hv2 rfl
    have hBacc2 : RdOK t.regs.r15.toBitVec (4 * x2.img.us.length) := hB15 ▸ hacc2.1.2.1
    have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = y.a.i := by
      simp only [BitVec.toNat_setWidth, hdi]; lia
    rw [ConLecheX86.F2.Prove.F7.Whnf.KCells_eq_at _ _ hB15]
    xrun hk
    wcallK2 (H.rp f hbelow) with
      (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim, ⟨sn, ix, c2, y.a.d⟩⟩ : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.RP)
      (frame := F4)
    case hmem =>
      simp only [KAt, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.F2.Prove.F7.Whnf.KCells_eq_at _ _ hB15]
      xent
    case h14 => exact hS14
    case h15 => exact hB15
    case hregs =>
      refine ⟨?_, ?_, ?_, ?_, ConLecheX86.Prove.F7.WhnfCore.ProjAux.proj_name hok2.wf hv2, hl2⟩
      · show (BitVec.setWidth 64 (x2.img.us.getD
          ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32)).toNat = sn
        rw [hbx]; exact unit_val hu22 hsn32
      · show (u64At x2.img.us ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 6)).toNat = ix
        rw [hbx, hF2.2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi64
      · exact ConLecheX86.Prove.F7.Whnf.zext32 hr2 hc232
      · exact hdx
    case hrep => exact hrep2
    case hn => show φ2 ≤ f; lia
    case htop => show φ2 ≤ fuelTop; unfold fuelTop at htop ⊢; lia
    case hlo => exact hlo
    case hneed =>
      show y.lo.toNat + N.nr + 8 ≤ (t.regs.rsp.toBitVec - 24#64).toNat
      have := H.hnr; rw [hr24]; unfold cStackSlack at hlo this; lia
    case hacc => exact hacc2
    case hxacc => trivial
    case harea => exact harea32
    case hal => show (t.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; rw [hr24]; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' rfl rfl Kept.intro
        (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
    case hret =>
      intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3' hext3_pk
      simp only [KAt]
      have hφ3 : φ3 ≤ φ2 := hφ3'
      have hgeo13 : KGeom (KView.withEnv W) y.x x3 := hgeo12.trans hgeo3
      have hext13 : y.σ.store.Ext σ3.store := hext12.trans hext3
      have hext13_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext12 hext3 hext12_pk hext3_pk
      have hm2' : (K y.fe f y.e).whnfCore true y.a.d pe y.σ = .ok (c2, σ2) := hm2
      have hn0' : (y.φ - 2) * 2 ^ 66 < n0 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ (2 ^ 65)) (Nat.le_add_right _ 3)) hn0
      xrun hk
      ·
        rename_i hz3
        cases v3 with
        | some m' =>
          obtain ⟨hr3, hl3⟩ := hres3
          obtain ⟨h0, -, -, -, -⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hrep3.1 hl3
          exact (ConLecheX86.Prove.F7.Whnf.rax_some hr3 h0 hz3).elim
        | none =>
        xend
        have hm' : m ⊨ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗
            (KCells (KView.withEnv W) y.S y.B x3 ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim φ3 y.e ∗
              memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat) ∗
                t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ R) := by
          refine SepProp.Satisfies.mono ?_ hm
          refine SepProp.entails_trans ?_ (sepConj_mono_left (light_fold24 t.regs.rsp.toBitVec s.regs.rdx.toBitVec s.regs.rbx.toBitVec
            (BitVec.setWidth 32 s.regs.rsi.toBitVec)))
          xent
        refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ y.a.i σ3 x3 φ3 ?_ (by first | rfl | exact hdf)
          ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
          ⟨?_, ⟨ConLecheX86.Prove.F7.Whnf.zext32 hdi hi32, hlive.ext hext13⟩, hrep3, hgeo13, hext13,
            by lia, hext13_pk⟩ ?_
        · rfl
        · show (K y.fe (f + 1) y.e).whnfCore y.a.f y.a.d y.a.i y.σ = _
          rw [H.hKC, start_eq hvc, ConLecheX86.Prove.F7.WhnfCore.fuel_succ, ProjAux.proj_cheap_none hvc hf hm2' hm3, finH_nil]
          rfl
        · refine SepProp.Satisfies.mono (ConLecheX86.Prove.F7.Whnf.ret_cell (v := ra.toBitVec) ?_) hm'
          rw [ConLecheX86.F2.Prove.F7.Whnf.KCells_eq_at _ _ hB15]
          simp only [ConLecheX86.F2.Prove.F7.Whnf.KRest, ConLecheX86.Prove.F7.KnotWords,
            ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell]
          rw [area_split24 (r := t.regs.rsp.toBitVec) hslack]
          xent
      ·
        rename_i hz3
        cases v3 with
        | none => exact (ConLecheX86.Prove.F7.Whnf.rax_none hres3 hz3).elim
        | some m' =>
        obtain ⟨hr3, hl3⟩ := hres3
        obtain ⟨-, -, -, -, hm32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hrep3.1 hl3
        have h120 : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
        obtain ⟨hsr120, hsw120⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard h120
        have hfbN : (ConLecheX86.Prove.F7.WhnfCore.fb t).toNat = t.regs.rsp.toBitVec.toNat - 120 :=
          ConLecheX86.Prove.F7.WhnfCore.R1Aux.fb_toNat (by lia)
        have hcv : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = BitVec.ofNat 64 y.a.f.toNat := by
          apply BitVec.eq_of_toNat_eq
          have : y.a.f.toNat < 2 := by cases y.a.f <;> decide
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hsi]
          lia
        have e12 : t.regs.rsp.toBitVec - 12#64 = (t.regs.rsp.toBitVec - 16#64) + 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [area_split96 h120, e12]
        refine ConLecheX86.Prove.F7.Whnf.wpS_ent (P' := memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
          (KCells (KView.withEnv W) y.S y.B x3 ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim φ3 y.e ∗
            (memRegion (t.regs.rsp.toBitVec - 120#64) 96 ∗
              memRegion y.lo ((t.regs.rsp.toBitVec - 120#64).toNat - y.lo.toNat)) ∗
            (t.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec ∗
            (t.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗ t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ R)) ?_ ?_
        · refine SepProp.entails_trans (Q := ((t.regs.rsp.toBitVec - 16#64) ↦₃₂ BitVec.setWidth 32 s.regs.rsi.toBitVec ∗
            memRegion ((t.regs.rsp.toBitVec - 16#64) + 4#64) 4) ∗
            (KCells (KView.withEnv W) y.S y.B x3 ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim φ3 y.e ∗
              (memRegion (t.regs.rsp.toBitVec - 120#64) 96 ∗
                memRegion y.lo ((t.regs.rsp.toBitVec - 120#64).toNat - y.lo.toNat)) ∗
              (t.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec ∗
              (t.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗ t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ R))
            (by xent) ?_
          exact sepConj_mono_left (fold8 _ _)
        xrun hk
        xcut (.loop σ3 x3 φ3 4611686018427387903 [] m')
        · refine ⟨f, ⟨hS14, hB15, hal, harea, hlo, hlim, htop, ?_, rfl, rfl, rfl, rfl, by first | rfl | exact hdf,
            Kept.intro, ?_, ?_, Nat.le_refl _, by simp only [List.length_nil]; lia, rfl, hn, by lia,
            hext13_pk, ?_, hrep3, hgeo13, hext13, hacc.of_geom hgeo13, by simp,
            fun _ => rfl⟩, ConLecheX86.Prove.F7.Whnf.zext32 hr3 hm32, hl3, by unfold fuelTop at htop; lia⟩
          · show t.regs.rsp.toBitVec - 120#64 = ConLecheX86.Prove.F7.WhnfCore.pk t []
            rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt]
          · rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbN]; lia
          · rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbN]; lia
          · show (K y.fe (f + 1) y.e).whnfCore y.a.f y.a.d y.a.i y.σ = _
            have hpk : pushKey (!y.a.f) y.a.i [] = [] := by rw [hf]; rfl
            rw [H.hKC, start_eq hvc, ConLecheX86.Prove.F7.WhnfCore.fuel_succ, ProjAux.proj_cheap_some hvc hf hm2' hm3, hpk]
            unfold ML
            rw [hf, next_first hr4 rfl]
        · show ∃ _, _
          have e104 : t.regs.rsp.toBitVec - 104#64 = (t.regs.rsp.toBitVec - 120#64) + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have e112 : t.regs.rsp.toBitVec - 112#64 = (t.regs.rsp.toBitVec - 120#64) + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have e40 : t.regs.rsp.toBitVec - 40#64 = (t.regs.rsp.toBitVec - 120#64) + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          rw [e104, e112, e40, ConLecheX86.Hand.Prove.F7.WcFaNp.locs64] at hm
          simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm
          obtain ⟨l, hl⟩ := ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.1 hm
          refine ⟨l, SepProp.Satisfies.mono ?_ hl⟩
          rw [hr4]
          refine Entails.trans ?_ (SepProp.sepConj_mono_left (ConLecheX86.Hand.Prove.F7.WcFaNp.fr_start _ _ _ _ _))
          simp only [ConLecheX86.F2.Prove.F7.WhnfCore.Fr, ConLecheX86.Prove.F7.WhnfCore.Saved,
            ConLecheX86.Prove.F7.WhnfCore.PendAt, ConLecheX86.Prove.F7.WhnfCore.pk_nil, ConLecheX86.Prove.F7.KnotWords,
            ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, SepProp.sepConj_emp]
          rw [ConLecheX86.F2.Prove.F7.Whnf.KCells_eq_at _ _ hB15, hfbt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
            ← hsaved.2.2.2.1, h56, h64, ← hdv, ← hcv]
          xent
        · show φ3 * 2 ^ 66 + 0 < n0
          have h1 : φ3 * 2 ^ 66 ≤ (y.φ - 2) * 2 ^ 66 := Nat.mul_le_mul_right _ (by lia)
          rw [Nat.add_zero]
          exact Nat.lt_of_le_of_lt h1 hn0'

end ConLecheX86.Hand.Prove.F7.WcEproj
