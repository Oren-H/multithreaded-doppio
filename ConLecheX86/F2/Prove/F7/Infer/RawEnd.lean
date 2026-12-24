import ConLecheX86.F2.Prove.F7.Infer.RawCuts
import ConLecheX86.F2.Prove.F7.Infer.AppFree
import ConLecheX86.F2.Prove.F7.Infer.AppBuf
import ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer
open ConLecheX86.F2.Prove.F7.InstLr (LrA lrSig lrH instLrK)

abbrev lrA (args : List Handle) (i : Nat) (hd ty : Handle) (top : BitVec 64) : LrA :=
  ⟨hd, ty, top, (accOf args 0 i).map (BitVec.ofNat 32)⟩

theorem lrA_len {args : List Handle} {i : Nat} {hd ty : Handle} {top : BitVec 64} (hi : i ≤ args.length) :
    (lrA args i hd ty top).cs.length = i := by
  show ((accOf args 0 i).map (BitVec.ofNat 32)).length = _
  rw [List.length_map, accOf_length (Nat.zero_le _) hi, Nat.sub_zero]

theorem lrA_args {args : List Handle} {i : Nat} {hd ty : Handle} {top : BitVec 64} (h32 : ∀ a ∈ args, a < 2 ^ 32) :
    (lrA args i hd ty top).args = (accOf args 0 i).toArray := by
  show (((accOf args 0 i).map (BitVec.ofNat 32)).map BitVec.toNat).toArray = _
  rw [map_toNat_ofNat32 fun a ha => h32 a (accOf_mem ha)]

theorem lbrCut_zero {st : Store} {h : Handle} (h0 : st.lbr h = 0) : lbrCut st h 0 = true := by
  simp only [lbrCut, h0]; decide

/-- The registers of the call. -/
theorem lr_regs [XHost] {σ : RState} {args : List Handle} {i : Nat} {hd ty : Handle} {top : BitVec 64} {q : MachineData}
    (hi : i ≤ args.length) (hA : ArgsOK σ.store args) (h0 : ∀ a ∈ args, lbrCut σ.store a 0 = true)
    (hdi : q.regs.rdi.toBitVec.toNat = ty) (hsi : q.regs.rsi.toBitVec = top) (hdx : q.regs.rdx.toBitVec.toNat = i)
    (hcx : q.regs.rcx.toBitVec.toNat = hd) (h4 : 4 * i ≤ top.toNat) (hl : LiveE σ.store ty) :
    (lrA args i hd ty top).regs σ q := by
  refine ⟨hdi, hsi, ?_, hcx, ?_, hl, ?_⟩
  · rw [lrA_len hi]; exact hdx
  · rw [lrA_len hi]; exact h4
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hA.1 a (accOf_mem ha))]
    exact ⟨hA.acc a ha, h0 a (by unfold accOf at ha; exact List.mem_of_mem_take ha)⟩

/-- What the call asks of the constant and of an open term. -/
theorem lr_fits {fe : EnvV} {σ : RState} {args : List Handle} {i : Nat} {hd ty : Handle} {top : BitVec 64} (hi : i ≤ args.length)
    (hH : HdOK fe σ hd) (hr : σ.store.lbr ty ≤ i) : (lrA args i hd ty top).fits fe σ := by
  obtain ⟨nm, us, usL, c, h1, h2, h3, h4, -, -⟩ := hH
  refine ⟨nm, us, usL, c, h1, h2, h3, h4, fun h => ?_⟩
  rw [lrA_len hi]
  have h' : σ.store.lbr ty ≠ 0 := fun hc => by
    have := lbrCut_zero hc
    rw [show lbrCut σ.store ty 0 = false from h] at this
    exact Bool.noConfusion this
  omega

theorem lr_cells (args : List Handle) (i : Nat) (hd ty : Handle) (top : BitVec 64) :
    LrA.xcells (lrA args i hd ty top) = RR.cells ⟨ty, top, accOf args 0 i⟩ := by
  delta LrA.xcells RR.cells
  dsimp only
  simp only [List.length_map, words32_heap]

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (F : RawFns)

/-- `inst_lr`'s knot form over the walk's view. -/
noncomputable abbrev instLrM : Prop := (instLrK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "inst_lr")

set_option maxHeartbeats 4000000 in
theorem r_fin {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (hlr : instLrM W) (hF : F.lr = lrH)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (hd : Handle) (g : G W)
    {Bd : RM Handle} (hBd : bodyM L K n y.a y.fe y.e y.σ = Bd y.σ)
    (hret : ConLecheX86.F2.Prove.F7.Infer.Body.RetGoal L W K n y R ra t) :
    (rcuts L W K F Bd n y R ra t hd).Region ((bodyC L W K n).Outcome 0 y R ra t) (.fin g) := by
  xenter hk
  obtain ⟨⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, he, hH, hbd, ha0, hrg⟩, hik', hM⟩ := hpre
  simp only [RawMem, KCells_eq, freeW] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, -, -, -, hty32⟩ := live_facts hok hlty
  have hhd32 : hd < 2 ^ 32 := by
    obtain ⟨nm, us, usL, c, h1, -⟩ := hH
    exact (live_facts hok (Option.isSome_iff_exists.2 ⟨_, h1⟩ : LiveE g.σ.store hd)).2.2.2.2
  have hhd64 : (BitVec.ofNat 64 hd).toNat = hd := ofNat64_toNat hhd32
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  rw [← h15', ← h14']
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  rw [arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args s.regs.rbx.toBitVec.toNat (Nat.zero_le _) hik rfl,
    ← lr_cells g.args s.regs.r13.toBitVec.toNat hd s.regs.rbx.toBitVec.toNat (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64)]
  have hlo8 : y.lo.toNat + lrSig.need + 8 ≤ s.regs.rsp.toBitVec.toNat := by simp only [lrSig]; unfold cStackSlack at hslack; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have htop : (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat = s.regs.rbp.toBitVec.toNat + 4 * s.regs.r13.toBitVec.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  xrun hk
  refine ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.wpS_callKF (ConLecheX86.F2.Prove.F7.KView.withEnv W) (sig := lrSig) (xf := fun fe σ x => x.fits fe σ)
    (m := fun x fe _ => lrH fe x.L x.t x.args) (n := fuelTop) (F := ?F1) (by xtgt) hlr
    (kargs W y g.x g.σ g.φ (lrA g.args s.regs.r13.toBitVec.toNat hd s.regs.rbx.toBitVec.toNat (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64)))
    ?hmem h14' h15' ?hregs ?hfits hrep (Nat.le_trans hφ hφt) (Nat.le_trans hφ hφt) hslack hlo8 hacc ?hxacc harea8 hal0 hdf ?hret ?hend
  case hmem =>
    simp only [KAt, KCells_eq, lrSig]
    rw [← h14', ← h15']
    xent
  case hregs =>
    refine lr_regs hik hlargs ha0 (zx32 rfl hty32) rfl ?_ hhd64 ?_ hlty
    · rfl
    · rw [htop]; omega
  case hfits => exact lr_fits hik hH hrg
  case hxacc =>
    show RdOK _ (4 * (lrA g.args _ hd _ _).cs.length)
    refine RdOK.within_wr hw2 ?_
    rw [lrA_len hik]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt, KCells_eq, lrSig]
    rw [← h14', ← h15']
    obtain ⟨hax1, hlv1⟩ := hres1
    have hm1' : F.lr y.fe hd s.regs.rbx.toBitVec.toNat (pend W g s.regs.r13.toBitVec.toNat) g.σ = .ok (v1, σ1) := by
      have h := hm1
      dsimp only at h
      rw [lrA_args h32] at h
      rw [hF]; exact h
    xrun hk stops ["infer_body__ret"]
    intro m hm'
    have htnd : (t.regs.rsp.toBitVec - 88#64).toNat = s.regs.rsp.toBitVec.toNat + g.nd := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega
    refine runs_trans (hret v1 σ1 x1 φ1 _ ?_ m ?_) (fun st hst => Runs.done (Or.inl hst))
    · exact ⟨rfl, rfl, hkept, h14, h15, hax1,
        ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, (hBd.trans hM).trans hm1', hlv1, hrep1, hgeo.trans hgeo1,
        hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩
    have ff := frame_free2 (lo := y.lo) (sp := s.regs.rsp.toBitVec) (bp := s.regs.rbp.toBitVec) (nd := g.nd)
      (g.args.map (BitVec.ofNat 32)) (List.length_map ..) (by omega) hnd (by unfold cStackSlack at hslack; omega)
      (by unfold cStackSlack at hslack; omega)
    rw [arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args s.regs.rbx.toBitVec.toNat (Nat.zero_le _) hik rfl,
      ← lr_cells g.args s.regs.r13.toBitVec.toNat hd s.regs.rbx.toBitVec.toNat (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64)] at ff
    delta RetMem
    simp only [KCells_eq]
    rw [← h15', ← h14', htnd]
    exact SepProp.Satisfies.mono (entails_trans (by xent) (entails_trans (sepConj_mono_left ff) (by xent))) hm'

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
