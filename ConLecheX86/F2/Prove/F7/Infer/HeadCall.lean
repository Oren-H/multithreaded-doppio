import ConLecheX86.F2.Prove.F7.Infer.HeadCuts
import ConLecheX86.F2.Prove.F7.Infer.AppWantModel
import ConLecheX86.F2.Prove.F7.Infer.AppPlain
import ConLecheX86.F2.Prove.UwL.RD1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.F2.Prove.Head (rawF)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

set_option maxHeartbeats 4000000 in
/-- **`infer_body__hcall`**: `infer` of the head in the grade of the call. -/
theorem r_hc {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (a : HA) :
    (ecuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.hc a) := by
  xenter hk
  obtain ⟨⟨hG, hA, hdi, hsi, hdx, h13⟩, hold⟩ := hpre
  obtain ⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := id hG
  simp only [RawMem, KCells_eq, freeW] at hmem ⊢
  dsimp only [HA.g] at hbp hsp hnd16 hnd hlargs hrep hgeo hext hφ hext_pk hacc hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  rw [← h15', ← h14']
  xrun hk
  xcallK hKM.infer with (kargs W y y.x y.σ a.φ (⟨a.hd, y.a.f, y.a.d⟩ : HFD)) (frame := F2)
  case hmem =>
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs => exact ⟨hdi, hsi, hdx, hA.live⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => exact hlo0
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s3 tf σ1 x1 φ1 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    obtain ⟨hax3, hlv3⟩ := hres3
    have hm3' : (if y.a.f = true then (K y.fe n y.e).inferIO y.a.d a.hd else (K y.fe n y.e).infer y.a.d a.hd) y.σ
        = .ok (tf, σ1) := hm3
    have hax3' : s3.regs.rax.toBitVec.toNat = tf := hax3
    xrun hk
    xcut (.hg ⟨a.args, a.nd, σ1, x1, φ1⟩ a.hd tf)
    case pre =>
      exact ⟨{ bp := hbp, sp := hsp, df := by first | rfl | exact hdf, kept := hkept, r14 := h14, r15 := h15, r12 := h12,
               ent := ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, nd16 := hnd16, ndk := hnd, lim := hlim,
               live := hlargs.ext hext3, rep := hrep3, geo := hgeo3, ext := hext3, fuel := Nat.le_trans hφ3 hφ, pads := hext3_pk, acc := hacc.of_geom hgeo3 },
        hA, hold, h13, hax3', hlv3, hm3'⟩
    case mem =>
      simp only [RawMem, KCells_eq, freeW]
      rw [← h15', ← h14']
      xsep hm

set_option maxHeartbeats 4000000 in
/-- **`infer_body__hgot`**: the head's type is in `rax`; the loop of the grade begins. -/
theorem r_hg {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W) (hd tf : Handle) :
    (ecuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.hg g hd tf) := by
  xenter hk
  obtain ⟨hG, hA, hold, h13, hax, hltf, hmt⟩ := hpre
  obtain ⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := id hG
  have hwf := hA.wf
  obtain ⟨⟨f0, b0, hv0⟩, hfn, hargs, hlhd⟩ := hA
  simp only [RawMem, KCells_eq, freeW] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have htf32 : tf < 2 ^ 32 := hltf.lt32 hrep.1.wf
  have hrbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = tf := zx32 hax htf32
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have htf4 : s.regs.rax.toBitVec.toNat + 1 < g.x.img.us.length := by have := (live_facts hrep.1 hltf).2.1; omega
  have hle : LiveE y.σ.store y.a.i := by unfold LiveE; rw [hv0]; rfl
  have hle' : g.σ.store.lbr y.a.i = y.σ.store.lbr y.a.i := lbr_live hext hle
  have hl16 : y.σ.store.lbr y.a.i < 2 ^ 16 := by
    rw [← hle', ← rng_lbr hrep.1 (hext.viewE? hv0), BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
  obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.1 hltf
  have h3 := three_zero (e := y.e) hl16 (g.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32)
  simp only [ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell] at hmem ⊢
  rw [← h15', ← h14']
  xrun hk
  case ht =>
    rename_i hr0 _ _ _ hb0
    have hf : y.a.f = false := resB_false h13 hr0
    rw [ite_eq_right (by rw [hf]; decide)] at hmt
    have hno : ¬ ((!y.e) = true ∧ g.σ.store.lbr y.a.i = 0 ∧ g.σ.store.lbr tf = 0) := by
      rintro ⟨h1, h2, h4⟩
      have hz : BitVec.setWidth 32 (BitVec.setWidth 16 (g.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32 >>> 16)) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [hax, rng_lbr hrep.1 hvt, h4]; rfl
      rw [h3.2 ⟨by simpa using h1, hle'.symm.trans h2, hz⟩] at hb0
      exact absurd hb0 (by decide)
    xcut (.el g)
    case pre =>
      refine ⟨HdGeo.loop W ?_ ?_ ?_, hf, ?_⟩
      · exact hG.same W rfl rfl rfl hkept rfl rfl rfl
      · exact Nat.zero_le _
      · show LiveE g.σ.store (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat
        rw [hrbx]; exact hltf
      show (if y.a.f = true then inferBodyIOHF2 (K y.fe n y.e) y.fe y.a.d y.a.i
        else inferBodyRHF2 L rawF y.e (K y.fe n y.e) y.fe y.a.d y.a.i) y.σ = spE W K n y
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat
        (pend W g 0) (g.args.drop 0) g.σ
      rw [ite_eq_right (by rw [hf]; decide), hrbx, bodyR_old hv0 hfn hargs (hold hf), bodyW_app (K y.fe n y.e) y.fe y.a.d L y.e hv0 hfn hargs hmt, List.drop_zero]
      simp only [pend, accOf_self]
      exact spineA_open _ _ _ _ _ _ _ hno
    case mem =>
      show SepProp.Satisfies (LoopMem W y R ra t g free24 _) m
      simp only [LoopMem, KCells_eq, free24, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
      rw [← h15', ← h14']
      xsep hm
  case ht =>
    rename_i hb0 _
    have hf : y.a.f = true := resB_true h13 hb0
    rw [ite_eq_left hf] at hmt
    xcut (.sio g)
    case pre =>
      refine ⟨HdGeo.loop W ?_ ?_ ?_, hf, ?_⟩
      · exact hG.same W rfl rfl rfl hkept rfl rfl rfl
      · exact Nat.zero_le _
      · show LiveE g.σ.store (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat
        rw [hrbx]; exact hltf
      show (if y.a.f = true then inferBodyIOHF2 (K y.fe n y.e) y.fe y.a.d y.a.i
        else inferBodyRHF2 L rawF y.e (K y.fe n y.e) y.fe y.a.d y.a.i) y.σ = inferSpineIOHF2 (K y.fe n y.e) y.a.d
          (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat
          (pend W g 0) (g.args.drop 0) g.σ
      rw [ite_eq_left hf, hrbx, bodyIO_app (K y.fe n y.e) y.fe y.a.d hv0 hfn hargs hmt, List.drop_zero]
      simp only [pend, accOf_self]
      all_goals rfl
    case mem =>
      show SepProp.Satisfies (LoopMem W y R ra t g free24 _) m
      simp only [LoopMem, KCells_eq, free24, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
      rw [← h15', ← h14']
      xsep hm
  rename_i hr0 _ _ _ hb0
  have hf : y.a.f = false := resB_false h13 hr0
  rw [ite_eq_right (by rw [hf]; decide)] at hmt
  obtain ⟨he, h0, hz⟩ := h3.1 hb0
  rw [hax] at hz
  have ht0 : g.σ.store.lbr tf = 0 := lbr_zero hrep.1 hvt hz
  have hcl := ConLecheX86.F2.Prove.UwL.clo_args hwf y.a.i [] _ hargs (ConLecheX86.F2.Prove.UwL.clo_of_lbr hwf hle h0) (fun _ h => nomatch h)
  have hPA : PlainArgs W y g := ⟨hf, he, fun b hb => by
    obtain ⟨⟨T, hT, -⟩, hb0'⟩ := hcl b hb
    exact (lbr_live hext (live_of_dec hT)).trans hb0'⟩
  xcut (.sl g)
  case pre =>
      refine ⟨HdGeo.loop W ?_ ?_ ?_, ?_, ?_⟩
      · exact hG.same W rfl rfl rfl hkept rfl rfl rfl
      · exact Nat.zero_le _
      · show LiveE g.σ.store (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat
        rw [hrbx]; exact hltf
      · show PlainLoop W y g (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat _
        rw [hrbx]; exact PlainLoop.closed hPA hrep.1.wf ht0 _
      show (if y.a.f = true then inferBodyIOHF2 (K y.fe n y.e) y.fe y.a.d y.a.i
        else inferBodyRHF2 L rawF y.e (K y.fe n y.e) y.fe y.a.d y.a.i) y.σ = spW L W K n y
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat
        (pend W g 0) (g.args.drop 0) g.σ
      rw [ite_eq_right (by rw [hf]; decide), hrbx, bodyR_old hv0 hfn hargs (hold hf), bodyW_app (K y.fe n y.e) y.fe y.a.d L y.e hv0 hfn hargs hmt, List.drop_zero]
      simp only [pend, accOf_self]
      exact spineA_plain _ _ _ _ _ _ _ (by rw [he]; rfl) (hle'.trans h0) ht0
  case mem =>
    show SepProp.Satisfies (LoopMem W y R ra t g free24 _) m
    simp only [LoopMem, KCells_eq, free24, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    rw [← h15', ← h14']
    xsep hm

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
