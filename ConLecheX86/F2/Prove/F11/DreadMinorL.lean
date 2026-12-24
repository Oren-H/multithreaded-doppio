import ConLecheX86.F2.Prove.F11.DreadMinorK
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 ArenaOK2 pack HotCells StoreCells2 FieldsOK2)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.MinorP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor (code)
open ConLecheX86.Prove.F11.ClassOfMotiveVar (comvC optReg Untouched)

variable (T : TierI) [XHost]

/-- The model's ih for a binder whose telescope body is classified and has a last argument with an `fvar` head. -/
theorem ihP_eq {st : Store} {nP : Nat} {mp : List Nat} {d x p2 tc la f : Nat}
    (h : fvarHeadP st (piResP st (fvarTyP st x)) = some p2) (hc : Ind.classOfMotiveVar nP mp p2 = some tc)
    (hl : lastArgP st (piResP st (fvarTyP st x)) = some la) (hf : fvarHeadP st la = some f) :
    ihP st nP mp d x = if d ≤ f then some (f - d, tc) else none := by
  unfold ihP; rw [h]; simp only []; rw [hc]; simp only []; rw [hl]; simp only []; rw [hf]

theorem ihP_none_fh {st : Store} {nP : Nat} {mp : List Nat} {d x p2 tc la : Nat}
    (h : fvarHeadP st (piResP st (fvarTyP st x)) = some p2) (hc : Ind.classOfMotiveVar nP mp p2 = some tc)
    (hl : lastArgP st (piResP st (fvarTyP st x)) = some la) (hf : fvarHeadP st la = none) :
    ihP st nP mp d x = none := by
  unfold ihP; rw [h]; simp only []; rw [hc]; simp only []; rw [hl]; simp only []; rw [hf]

theorem doneL_len {a : IArgs T MinorArgs} {g : G1 T} {kk : Nat} : (doneL T a g kk).length ≤ g.fvs.length - kk := by
  unfold doneL
  exact Nat.le_trans (List.length_filterMap_le _ _) (by rw [List.length_take]; omega)

theorem ihWords_append (L M : List (Nat × Nat)) : ihWords (L ++ M) = ihWords L ++ ihWords M := by
  induction L with
  | nil => rfl
  | cons p L ih => obtain ⟨x, y⟩ := p; simp only [List.cons_append, ihWords, ih]

theorem ihWords_length (L : List (Nat × Nat)) : (ihWords L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons p L ih => obtain ⟨x, y⟩ := p; simp only [ihWords, List.length_cons, ih]; omega

/-- The ih pairs with one more pair at the end: its two cells after the others. -/
theorem pairs_snoc (b : BitVec 64) (L : List (Nat × Nat)) (x y : Nat) :
    (b ↦₃₂* ihWords (L ++ [(x, y)])) =
      (b ↦₃₂* ihWords L) ∗ (((b + BitVec.ofNat 64 (8 * L.length)) ↦₃₂ BitVec.ofNat 32 x) ∗
        ((b + BitVec.ofNat 64 (8 * L.length) + 4#64) ↦₃₂ BitVec.ofNat 32 y)) := by
  rw [ihWords_append, WordList.words32_append, ihWords_length]
  simp only [ihWords, pointsToWords32_cons, pointsToWords32_nil, sepConj_emp]
  rw [show 4 * (2 * L.length) = 8 * L.length by omega]

/-! ## Region `h4`: the head of the ih's last argument, and the pair -/

set_option maxHeartbeats 3200000 in
theorem r_h4 {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd) (a : IArgs T MinorArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G1 T) (c cn kk h : Nat) :
    (cuts T nd a R ra t).Region ((minorC T nd).Outcome 0 a R ra t) (.h4 g c cn kk h) := by
  xenter hk
  obtain ⟨hI, hk0, hcx, h9r, hlh, p2, tc, la, hfs, hcv, htc32, hrax, hla, hfn⟩ := hpre
  obtain ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, hP, -, -, -, hkn, h8n, hbx, -, h12, h8, -, edi, esi, edx, -⟩ :=
    id hI
  obtain ⟨⟨h14, h15, ⟨-, -, -, hcxd, -, -, -, -, hd32, hms⟩, -, -, -, hneed, -⟩, -⟩ := id hA
  obtain ⟨-, hra, -, harea⟩ := id hC
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsN := sN htsp hneed' (by omega)
  have hok := hP.2.1.1
  have hka1 := hP.2.2.2.1
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hlh
  obtain ⟨h0, h3, hwl, hhl, h32⟩ := live_facts hok hlh
  have htag := tag_val hok hv
  have hBs : s.regs.r15.toBitVec = a.B := by rw [e15]; exact h15
  have hBw : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by rw [hBs]; exact hka1.1.2.1
  obtain ⟨hfr, hfw⟩ := frame_acc htsp harea (by omega)
  have hdl := doneL_len T (a := a) (g := g) (kk := kk)
  have hn32 : g.fvs.length < 2 ^ 32 := hP.2.2.2.2.2.2.2.2.2.2.2
  have hdlt : (doneL T a g kk).length < g.fvs.length := by omega
  have hrt1 : g.rt1.toNat = a.rt.toNat + round8 (4 * g.fvs.length) := hP.2.2.2.2.2.2.2.1
  have hroom1 : IbRoomOK a.rb g.rt1 a.rl := hP.2.2.2.2.2.2.2.2.1
  have hea : g.rt1 + BitVec.ofNat 64 (8 * (doneL T a g kk).length) =
      s.regs.r12.toBitVec + s.regs.r8.toBitVec * 8#64 := by
    rw [h12]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h8]; omega
  have hW : WrOK (s.regs.r12.toBitVec + s.regs.r8.toBitVec * 8#64) 8 := by
    rw [← hea]; refine WrOK.within hra.2.2.2 ?_
    have := a.rl.isLt; have := g.rt1.isLt; have := a.rt.isLt; have := hroom1.le2
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  delta MemC Frm
  rw [hea]
  have hcxd' : t.regs.rcx.toBitVec.toNat = a.a.d := hcxd
  xrun hk
  ·
    rename_i h5
    rw [hcx, htag] at h5
    obtain ⟨f, x, rfl⟩ := tag5 h5
    obtain ⟨⟨hf, hf3⟩, ⟨hx, -⟩⟩ := WalkPureAux.kids hok.wf hv
    have hfh := WalkPureAux.lt3 hf3
    have hw := kids_app hok hv
    have hf32 := (live_facts hok hf).2.2.2.2
    have hx32 := (live_facts hok hx).2.2.2.2
    xcut (.h4 g c cn kk f)
    · refine ⟨hI, hk0, ?_, h9r, hf, p2, tc, la, hfs, hcv, htc32, hrax, hla, ?_⟩
      · rw [hcx]; exact ConLecheX86.Prove.Store.unit_val hw.1 hf32
      · rw [← hfn, appFnP_app hv hfh]
    · delta MemC Frm; rw [hea]; xnormt; xsep hm
    · show Rk T (.h4 g c cn kk f) < Rk T (.h4 g c cn kk h)
      simp only [Rk]; omega
  ·
    xend
    exact out_end_of T ⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, e14, e15, hdf, hkept⟩ rfl rfl ⟨rfl, rfl, rfl, rfl⟩
      (end_any hm (by xent))
  ·
    rename_i h5 h2
    rw [hcx, htag] at h5 h2
    have hfl : appFnP g.σ1.store la = h := by rw [← hfn, appFnP_not (not_app hv (tag_ne h5))]
    have hn := ihP_none_fh (d := a.a.d) hfs hcv hla (fvarHeadP_none hfl hv (tag_ne h2))
    xcut (.ih g c cn (kk - 1))
    · refine ihregs_step T hI hk0 ⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩ rfl rfl rfl ?_ rfl rfl rfl rfl
        (IhLow.of_field hla (fun f hf => by rw [fvarHeadP_none hfl hv (tag_ne h2)] at hf; cases hf))
      show s.regs.r8.toBitVec.toNat = _
      rw [doneL_next T hk0 hkn, hn]; simp only [Option.toList, List.append_nil]; exact h8
    · refine Satisfies.mono (memC_next T hk0 hkn hn) ?_
      delta MemC Frm; rw [hea]; xnormt; xsep hm
    · show Rk T (.ih g c cn (kk - 1)) < Rk T (.h4 g c cn kk h)
      simp only [Rk]; omega
  ·
    rename_i h5 h2 hlt hz
    rw [hcx, htag] at h5 h2
    obtain ⟨f, ty, rfl⟩ := tag2 h2
    have hfl : appFnP g.σ1.store la = h := by rw [← hfn, appFnP_not (not_app hv (tag_ne h5))]
    have hff := fvarHeadP_some hfl hv
    have hf32 := fvar_lt hok.wf2 hv
    have hty := WalkPureAux.kids hok.wf hv
    have hty32 := (live_facts hok hty.1).2.2.2.2
    have hw := flds_fvar hok hv hf32 hty32
    have ercx : (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = f := by
      rw [hcx]; exact ConLecheX86.Prove.Store.unit_val hw.1 hf32
    have hlow : f < 2 ^ 29 := by
      have h1 := hlt
      have h2 : g.x1.img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 f := hw.1
      rw [hcx, h2] at h1
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
      omega
    simp only [BitVec.ult, decide_eq_true_eq, ercx, hcxd'] at hz
    have hn : ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d (xOf T g kk) = none := by
      rw [ihP_eq hfs hcv hla hff, if_neg (by omega)]
    xcut (.ih g c cn (kk - 1))
    · refine ihregs_step T hI hk0 ⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩ rfl rfl rfl ?_ rfl rfl rfl rfl
        (IhLow.of_field hla (fun f' hf' => by rw [hff] at hf'; cases hf'; exact hlow))
      show s.regs.r8.toBitVec.toNat = _
      rw [doneL_next T hk0 hkn, hn]; simp only [Option.toList, List.append_nil]; exact h8
    · refine Satisfies.mono (memC_next T hk0 hkn hn) ?_
      delta MemC Frm; rw [hea]; xnormt; xsep hm
    · show Rk T (.ih g c cn (kk - 1)) < Rk T (.h4 g c cn kk h)
      simp only [Rk]; omega
  ·
    rename_i h5 h2 hlt hz
    rw [hcx, htag] at h5 h2
    obtain ⟨f, ty, rfl⟩ := tag2 h2
    have hfl : appFnP g.σ1.store la = h := by rw [← hfn, appFnP_not (not_app hv (tag_ne h5))]
    have hff := fvarHeadP_some hfl hv
    have hf32 := fvar_lt hok.wf2 hv
    have hty := WalkPureAux.kids hok.wf hv
    have hty32 := (live_facts hok hty.1).2.2.2.2
    have hw := flds_fvar hok hv hf32 hty32
    have ercx : (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = f := by
      rw [hcx]; exact ConLecheX86.Prove.Store.unit_val hw.1 hf32
    have hlow : f < 2 ^ 29 := by
      have h1 := hlt
      have h2 : g.x1.img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 f := hw.1
      rw [hcx, h2] at h1
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
      omega
    have hz' := hz
    simp only [BitVec.ult, decide_eq_false_iff_not, ercx, hcxd'] at hz'
    have hn : ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d (xOf T g kk) = some (f - a.a.d, tc) := by
      rw [ihP_eq hfs hcv hla hff, if_pos (by omega)]
    have ev1 : BitVec.setWidth 32 (BitVec.setWidth 64
        (g.x1.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32) - t.regs.rcx.toBitVec) =
        BitVec.ofNat 32 (f - a.a.d) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub, ercx, hcxd', BitVec.toNat_ofNat]
      omega
    have ev2 : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 tc := by
      rw [hrax]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hea1 : g.rt1 + BitVec.ofNat 64 (8 * ((doneL T a g kk).length + 1)) =
        s.regs.r12.toBitVec + s.regs.r8.toBitVec * 8#64 + 8#64 := by
      rw [← hea, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hlen' : 8 * g.fvs.length - 8 * ((doneL T a g kk).length + 1) =
        8 * g.fvs.length - 8 * (doneL T a g kk).length - 0 - 4 - 0 - 4 := by omega
    xcut (.ih g c cn (kk - 1))
    · refine ihregs_step T hI hk0 ⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩ rfl rfl rfl ?_ rfl rfl rfl rfl
        (IhLow.of_field hla (fun f' hf' => by rw [hff] at hf'; cases hf'; exact hlow))
      show (s.regs.r8.toBitVec + 1#64).toNat = _
      rw [doneL_next T hk0 hkn, hn]
      simp only [Option.toList, List.length_append, List.length_singleton, BitVec.toNat_add, BitVec.toNat_ofNat, h8]
      omega
    · delta MemC Frm
      rw [split_eq' a.rt (u32s g.fvs) (j := g.fvs.length - (kk - 1)) (by simp [u32s]), doneL_next T hk0 hkn, hn]
      simp only [Option.toList]
      rw [pairs_snoc, List.length_append, List.length_singleton, hea1, hlen', hea]
      rw [split_eq' a.rt (u32s g.fvs) (j := g.fvs.length - kk) (by simp [u32s]), ev1, ev2] at hm
      xnormt; xsep hm
    · show Rk T (.ih g c cn (kk - 1)) < Rk T (.h4 g c cn kk h)
      simp only [Rk]; omega

end ConLecheX86.F2.Prove.F11.Dread.MinorP
