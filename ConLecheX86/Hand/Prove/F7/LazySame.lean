import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.F2.Prove.F7.StepRec
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Hand.Prove.F7.LazyArms441
import ConLecheX86.Hand.Prove.F7.LazyInCode
import ConLecheX86.F2.Prove.F7.NatTest

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Lazy
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop
open ConLecheX86.F2.Prove.F7.Step (ob_one ob_zero ob_two ViewFindStable ValPlace RecAt val_read val_acc)

/-- The tag of a lambda. -/
theorem lam_of_tag {v : NodeE} (h : BitVec.ofNat 8 (tagOf (.e v)) = 6#8) : ∃ ty bd, v = .lam ty bd := by
  cases v
  case lam ty bd => exact ⟨_, _, rfl⟩
  all_goals (exfalso; revert h; simp [tagOf])

theorem lamValue_lam {fe : EnvV} {g nm us val ty bd : Handle} {cv : CValH} {hint : ReducibilityHint} {σ : RState}
    (hv : σ.store.viewE? g = some (.const nm us)) (hf : fe.findV σ.store nm = some (.defnInfo cv val hint)) (hw : σ.store.viewE? val = some (.lam ty bd)) :
    lazyStepH.headLamValueH fe g σ = .ok (some val, σ) := by
  have h1 : viewE g σ = .ok (.const nm us, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩
  have h2 : findC fe nm σ = .ok (some (.defnInfo cv val hint), σ) := ConLecheX86.Link.findC_ok.mpr ⟨hf.symm, rfl⟩
  have h3 : viewE val σ = .ok (.lam ty bd, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hw, rfl⟩
  unfold lazyStepH.headLamValueH; rm_simp [h1, h2, h3] <;> try rfl

theorem lamValue_none {fe : EnvV} {g nm us val : Handle} {cv : CValH} {hint : ReducibilityHint} {v : NodeE} {σ : RState}
    (hv : σ.store.viewE? g = some (.const nm us)) (hf : fe.findV σ.store nm = some (.defnInfo cv val hint)) (hw : σ.store.viewE? val = some v)
    (hn : ∀ ty bd, v ≠ .lam ty bd) : lazyStepH.headLamValueH fe g σ = .ok (none, σ) := by
  have h1 : viewE g σ = .ok (.const nm us, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩
  have h2 : findC fe nm σ = .ok (some (.defnInfo cv val hint), σ) := ConLecheX86.Link.findC_ok.mpr ⟨hf.symm, rfl⟩
  have h3 : viewE val σ = .ok (v, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hw, rfl⟩
  unfold lazyStepH.headLamValueH
  cases v
  case lam ty bd => exact absurd rfl (hn _ _)
  all_goals (rm_simp [h1, h2, h3] <;> try rfl)

variable [XHost] (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

set_option maxHeartbeats 4000000 in
theorem s_same (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat}
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (hfv : ViewFindStable (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64))
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.same sl σc xc φc)) := by
  xenter hk
  obtain ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, ⟨hint, hval⟩,
    hM, ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hua, hub⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨ga, gb, hfa, hlga, hs0, hfb, hlgb, hs1⟩ := id hslh
  have hfa' := ConLecheX86.F2.Prove.F7.Arm.appFnS_extH hext _ hfa
  have hfb' := ConLecheX86.F2.Prove.F7.Arm.appFnS_extH hext _ hfb
  have hok := hrep.1
  have hwf := hok.wf
  have hga32 : ga < 2 ^ 32 := (hlga.ext hext).lt32 hwf
  have hgb32 : gb < 2 ^ 32 := (hlgb.ext hext).lt32 hwf
  have hi0 : (sl.getD 0 0#64).toNat = ga := by
    rw [hs0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (show (ga : Nat) < 2 ^ 32 from hga32) (by decide))
  have hi1 : (sl.getD 1 0#64).toNat = gb := by
    rw [hs1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (show (gb : Nat) < 2 ^ 32 from hgb32) (by decide))
  rw [hi0] at hval
  obtain ⟨nm, us, cv, val, hvn, hfn, hpl⟩ := hval
  have henv : xc.env = y.x.env := hgeo.2.2.1
  rw [← henv] at hpl
  have hpv := ValPlace.get hpl
  have hlv : LiveE σc.store val := ConLecheX86.Prove.F7.FoundDecs.val_live hrep.2.2.1.decs hfn rfl
  obtain ⟨vv, hvv⟩ := Option.isSome_iff_exists.mp hlv
  have hspv := span_of_viewE hok hvv
  have hv32 : val < 2 ^ 32 := hlv.lt32 hwf
  have htv := ConLecheX86.F2.Prove.F7.Step.tag8 hok.arena hvv
  obtain ⟨⟨hSw, hBw, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hBr : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [h15s]; exact hBw
  have hwS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14s]; exact hSw
  have hWE : RdOK xc.env.eb (8 * xc.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  have hWR : RdOK xc.env.rb (8 * xc.env.rws.length) := RdOK.of_wr hacc.2.2.1.2.2.2
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B xc.env = Env.EnvCells y.S xc.env from rfl] at hmem ⊢
  simp only [Env.EnvCells] at hmem ⊢
  rw [← hsp, ← h15s, ← h14s] at hmem ⊢
  xrun hk
  ·
    have h0 : (BitVec.setWidth 32 (sl.getD 0 0#64) == BitVec.setWidth 32 (sl.getD 1 0#64)) = false := by assumption
    have hne : ga ≠ gb := by
      intro he
      rw [beq_eq_false_iff_ne] at h0
      exact h0 (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hi0, hi1, he]))
    xcut (.s y g w u (.sameU sl σc xc φc)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
    · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hM.trans (contS_ne hfa' hfb' hne), ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hua, hub⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B xc.env = Env.EnvCells y.S xc.env from rfl]
      simp only [Env.EnvCells]
      rw [← hsp, ← h15s, ← h14s]; xsep hm
  ·
    have h0 : BitVec.setWidth 32 (sl.getD 0 0#64) = BitVec.setWidth 32 (sl.getD 1 0#64) := by assumption
    have he : gb = ga := by
      have h1 := congrArg BitVec.toNat h0
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hi0, hi1] at h1
      have h2 : ga % 2 ^ 32 = ga := Nat.mod_eq_of_lt hga32
      have h3 : gb % 2 ^ 32 = gb := Nat.mod_eq_of_lt hgb32
      exact h3.symm.trans (h1.symm.trans h2)
    rw [he] at hfb'
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (val_read hpv (by xent)) (val_acc hpv hWE hWR))) WrM.reg32 ?_
    have hrV : (BitVec.setWidth 64 (BitVec.ofNat 32 val)).toNat = val := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have h2 : val % 2 ^ 32 = val := Nat.mod_eq_of_lt hv32
      rw [h2]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (show (val : Nat) < 2 ^ 32 from hv32) (by decide))
    have hiV : (BitVec.setWidth 64 (BitVec.ofNat 32 val)).toNat < xc.img.us.length := by rw [hrV]; lia
    have hmark := hBr
    xrun hk
    ·
      have h6 : (BitVec.setWidth 8 (xc.img.us.getD (BitVec.setWidth 64 (BitVec.ofNat 32 val)).toNat 0#32) == 6#8) = false := by assumption
      rw [hrV, htv] at h6
      have hnl : ∀ ty bd, vv ≠ .lam ty bd := by
        rintro ty bd rfl
        exact absurd h6 (by simp [tagOf])
      xcut (.s y g w u (.sameU sl σc xc φc)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
          hM.trans (contS_nolam hfa' hfb' (lamValue_none hvn hfn hvv hnl)), ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hua, hub⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B xc.env = Env.EnvCells y.S xc.env from rfl]
        simp only [Env.EnvCells]
        rw [← hsp, ← h15s, ← h14s]; xsep hm
    ·
      have h6 : BitVec.setWidth 8 (xc.img.us.getD (BitVec.setWidth 64 (BitVec.ofNat 32 val)).toNat 0#32) = 6#8 := by assumption
      rw [hrV, htv] at h6
      obtain ⟨ty, bd, rfl⟩ := lam_of_tag h6
      have hla' := hla.ext hext
      have hlb' := hlb.ext hext
      scallK hc.stepc.field with (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, ⟨y.a.a, y.a.b, val, y.a.d⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.F2.Prove.F7.ProjField.PA) (frame := F1)
      case hmem =>
        simp only [KAt, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B xc.env = Env.EnvCells y.S xc.env from rfl]
        simp only [Env.EnvCells]
        rw [← h15s, ← h14s]; xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB15
      case hregs =>
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hbx, hbp, h12, hrV, hla', hlb', ty, bd, hvv⟩
      case hrep => exact hrep
      case hn => exact Nat.le_trans hφ hφn
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlo
      case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (lazyLC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW hg' h14 h15 hkept (any_absorb hm')))
      case hret =>
        intro s1 o σ1 x1 φ1 hf hres hrep1 hgeo1 hext1 hφ1 hext1_pk
        simp only [KAt]
        have hM1 := hM.trans (contS_field hfa' hfb' (lamValue_lam hvn hfn hvv) hf)
        have hLat1 : ConLecheX86.F2.Prove.F7.Step.Later (ConLecheX86.F2.Prove.F7.KView.withEnv W) y σ1 x1 φ1 :=
          ⟨hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk,
            hacc.of_geom hgeo1⟩
        have hr : s1.regs.rax.toBitVec.toNat = ConLecheX86.Prove.F7.obCode o := hres
        xrun hk
        ·
          have ho : o = some true := ob_one hr (by assumption)
          subst ho
          xcut (.s y g w u (.out sl σ1 x1 φ1 (.done true 1))) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
          · exact ⟨hctx, h13, ⟨hsp, rfl, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hM1,
              (Nat.succ_le_succ (Nat.le_trans hφ1 hφ)), hLat1⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
        ·
          have hu1 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).ult 1#32 = true := by assumption
          have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by
            rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hu1
            apply BitVec.eq_of_toNat_eq
            have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
            have h2 : (0#32 : BitVec 32).toNat = 0 := rfl
            lia
          have ho : o = some false := ob_zero hr hz
          subst ho
          xcut (.s y g w u (.out sl σ1 x1 φ1 (.done false 1))) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
          · exact ⟨hctx, h13, ⟨hsp, rfl, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hM1,
              (Nat.succ_le_succ (Nat.le_trans hφ1 hφ)), hLat1⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
        ·
          have hu1 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).ult 1#32 = false := by assumption
          have hz : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by
            rw [beq_eq_false_iff_ne]
            intro h; rw [h] at hu1; exact absurd hu1 (by decide)
          have ho : o = none := ob_two hr (by assumption) hz
          subst ho
          xcut (.s y g w u (.sameU sl σ1 x1 φ1)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
          · exact ⟨hctx, h13, hslh, ⟨hsp, rfl, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hM1, hLat1,
              ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext1 (hfv hrep.2.2.1 hrep1.2.2.1) hua,
              ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext1 (hfv hrep.2.2.1 hrep1.2.2.1) hub⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm

end ConLecheX86.F2.Prove.F7.Lazy
