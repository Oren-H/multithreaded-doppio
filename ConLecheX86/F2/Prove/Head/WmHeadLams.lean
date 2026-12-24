import ConLecheX86.F2.Prove.Head.WmHeadClose
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.F7.DefeqBody

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH HH)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind (FvN bend_any BRest bKCells_eq blive_facts)
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Out (mkE_store)

namespace ConLecheX86.F2.Prove.Head.WmHead

/-! ## The model -/

/-- **The last type is taken first.** -/
theorem headLams_snoc {ty c c' : Handle} {σ σ' : RState} (h : mkLamHF2 ty c σ = .ok (c', σ')) :
    ∀ l : List Handle, headLamsHF2 (l ++ [ty]) c σ = headLamsHF2 l c' σ'
  | [] => by
    show (pure c >>= fun b' => mkLamHF2 ty b') σ = _
    exact h
  | t :: l => by
    show (headLamsHF2 (l ++ [ty]) c σ) >>= _ = (headLamsHF2 l c' σ') >>= _
    rw [headLams_snoc h l]

theorem headForm_snoc {R ty c c' : Handle} {σ σ' : RState} (h : mkLamHF2 ty c σ = .ok (c', σ')) (l : List Handle) :
    headFormOfF2 R (l ++ [ty]) c σ = headFormOfF2 R l c' σ' := by
  show (headLamsHF2 (l ++ [ty]) c σ) >>= _ = (headLamsHF2 l c' σ') >>= _
  rw [headLams_snoc h l]

theorem headForm_nil {R c : Handle} {σ : RState} :
    headFormOfF2 R [] c σ = .ok (if σ.store.lbr c = 0 ∧ σ.store.hasFV c = false then c else R, σ) := by
  show (if σ.store.lbr c = 0 ∧ σ.store.hasFV c = false then (pure c : RM Handle) else pure R) σ = _
  split <;> rfl

/-! ## The test of the header unit -/

/-- The mask holds the unit's upper half and bit 8. -/
theorem mask_bits (w : BitVec 32) : w &&& 4294902016#32 = 0#32 ↔ w.toNat / 65536 = 0 ∧ w.toNat.testBit 8 = false := by
  have e1 : w.toNat.testBit 8 = w.getLsbD 8 := rfl
  have e2 : w.toNat / 65536 = (w >>> 16).toNat := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [e1, e2]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have : w >>> 16 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have h1 := congrArg (fun v : BitVec 32 => v.getLsbD (16 + i)) h
        simp only [BitVec.getLsbD_and] at h1
        rw [BitVec.getLsbD_ushiftRight]
        by_cases h16 : 16 + i < 32
        · have hm : (4294902016#32).getLsbD (16 + i) = true := by
            have : ∀ j : Fin 16, (4294902016#32).getLsbD (16 + j.val) = true := by decide
            exact this ⟨i, by omega⟩
          rw [hm] at h1
          simpa using h1
        · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp
      rw [this]; rfl
    · have h1 := congrArg (fun v : BitVec 32 => v.getLsbD 8) h
      simp only [BitVec.getLsbD_and] at h1
      rw [show (4294902016#32).getLsbD 8 = true by decide] at h1
      simpa using h1
  · rintro ⟨h1, h2⟩
    have h0 : w >>> 16 = 0#32 := BitVec.eq_of_toNat_eq h1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases h16 : 16 ≤ i
    · have h3 := congrArg (fun v : BitVec 32 => v.getLsbD (i - 16)) h0
      simp only [BitVec.getLsbD_ushiftRight] at h3
      rw [show 16 + (i - 16) = i by omega] at h3
      rw [h3]; simp
    · by_cases h8 : i = 8
      · subst h8; rw [h2]; simp
      · have hm : (4294902016#32).getLsbD i = false := by
          have : ∀ j : Fin 16, j.val ≠ 8 → (4294902016#32).getLsbD j.val = false := by decide
          exact this ⟨i, by omega⟩ h8
        rw [hm]; simp

/-- **The one test**: the unit has range 0 and no variable. -/
theorem q_test {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    img.us.getD h 0#32 &&& 4294902016#32 = 0#32 ↔ st.lbr h = 0 ∧ st.hasFV h = false := by
  have hr := ConLecheX86.F2.Prove.Walk.LiftGo.range_half hok hv
  rw [mask_bits, ConLecheX86.F2.Prove.F7.DefeqBody.hasFV_bit2 hok.arena hv, ← hr]
  have hw := (img.us.getD h 0#32).isLt
  have e : fld (hdrAt img.us h) 16 16 = (img.us.getD h 0#32).toNat / 65536 := by
    show (BitVec.setWidth 64 (img.us.getD h 0#32)).toNat / 2 ^ 16 % 2 ^ 16 = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show (img.us.getD h 0#32).toNat < 2 ^ 64 by omega)]
    omega
  rw [e]

/-- A handle's unit, read into a register. -/
theorem zxN {x : Nat} (hx : x < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 x)).toNat = x := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

section

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {num : EnvV → Handle → Nat}

set_option maxHeartbeats 4000000 in
/-- `wm_head__lams`. -/
theorem r_lams {k : Nat} (hk : XInfixAt code k) (n : Nat) {nlm : Nat} (hnlm : nlm + 144 ≤ hNeed)
    (hlm : (mkLamK (KView.withEnv W) nlm).Meets 0 (Kraken.Labels.label! "st_mk_lam")) (hcf : CtxFree (KView.withEnv W))
    (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : HG W) (Q : Handle) (ts vs : List Handle) (i : Nat) (c : Handle) :
    (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.lams g Q ts vs i c) := by
  xenter hk
  obtain ⟨hC, hB, hi1, hit, hlc, hbx, h12, hax, hcore⟩ := hpre
  obtain ⟨hbN, hlo, hal, hw, harea⟩ := hC.room
  obtain ⟨hent, hsp, hbp, hfr, hdf, h14, h15, hrep, hG, hX, hφ, hX_pk, l16, l32, l48⟩ := id hC
  subst hbp
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hent.h14
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hent.h15
  have hN : hNeed = 131072 := rfl
  have hc32 : c < 2 ^ 32 := hlc.lt32 hrep.1.wf
  have htl := hB.tlen
  have hv4 := hB.le4
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : j < ts.length := by omega
  have hlj : LiveE g.σ.store ts[j] := hB.tlive _ (List.getElem_mem hj)
  have hj32 : ts[j] < 2 ^ 32 := hlj.lt32 hrep.1.wf
  have hword : g.L16.getD j 0#32 = BitVec.ofNat 32 ts[j] := by
    have h1 : (g.L16.take vs.length).getD j 0#32 = (ts.map (BitVec.ofNat 32)).getD j 0#32 := by rw [hB.tw]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), ← List.getD_eq_getElem?_getD] at h1
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hea : s.regs.rbp.toBitVec + 16#64 + BitVec.ofNat 64 (4 * j) = s.regs.rbp.toBitVec + s.regs.r12.toBitVec * 4#64 + 12#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h12]
    omega
  have hdec : (s.regs.r12.toBitVec - 1#64).toNat = j := by rw [BitVec.toNat_sub, h12, BitVec.toNat_ofNat]; omega
  have hcell := X86WP.Heap.WordList.words32_cell (s.regs.rbp.toBitVec + 16#64) g.L16 j (by omega)
  rw [hea, hword] at hcell
  have hrc : RdOK (s.regs.rbp.toBitVec + s.regs.r12.toBitVec * 4#64 + 12#64) 4 := RdOK.within_wr hw (by
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h12]
    omega)
  have hz : (BitVec.setWidth 64 (BitVec.ofNat 32 ts[j])).toNat = ts[j] := zxN hj32
  simp only [HMem, Loc]
  rw [hcell]
  xrun hk
  xcallK hlm with ({ y with x := g.x, σ := g.σ, φ := g.φ, a := (⟨ts[j], c⟩ : HH) } : KArgs (KView.withEnv W) HH) (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [hsp]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨hz, zxH hax hc32, hlj, hlc⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hent.top
  case htop => exact Nat.le_trans hφ hent.top
  case hlo => exact hent.slack
  case hneed => show y.lo.toNat + nlm + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; omega
  case hacc => exact hent.acc.of_geom hG
  case hxacc => trivial
  case harea => rw [hsp]; exact harea
  case hal => rw [hsp]; exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' h14 h15 Kept.intro (bend_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
    dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
    obtain ⟨hr1, hl1⟩ := hres1
    replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
    have hstep := mkE_store hm1
    have hG1 := hG.trans hgeo1
    have hQ1 := hB.liveR.ext hext1
    have hC1 : ∀ q : MachineData, q.regs.rsp = s.regs.rsp → q.regs.rbp = s.regs.rbp → q.df = false → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
        Core n y t s.regs.rbp.toBitVec { g with σ := σ1, x := x1, φ := φ1 } q := fun q e1 e2 e3 e4 e5 =>
      ⟨hent, by rw [e1]; exact hsp, by rw [e2], hfr, e3, e4.trans h14, e5.trans h15, hrep1, hG1, hX.snoc hext1, Nat.le_trans hφ1 hφ,
        KPadsKept.transC hX (.of_ext hext1) hX_pk hpk1, l16, l32, l48⟩
    have hcore1 : core K num n y y.σ = under y.σ.store.ctx (headFormOfF2 Q (ts.take j) v1) σ1 := by
      rw [hcore, List.take_succ_eq_append_getElem hj]
      exact under_congr (headForm_snoc hm1 _)
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hl1
    obtain ⟨-, hv3, -, -, -⟩ := blive_facts hrep1.1 hl1
    have hBw : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hBs ▸ (hent.acc.of_geom hG1).1.2.1
    have hvl : s1.regs.rax.toBitVec.toNat < x1.img.us.length := by rw [hr1]; omega
    simp only [KAt, bKCells_eq]
    rw [hsp, ← hBs]
    xrun hk
    ·
      have hne : (s.regs.r12.toBitVec == 1#64) = false := by assumption
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · exfalso
          have e0 : s.regs.r12.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [h12, h]; rfl)
          rw [e0] at hne; exact absurd hne (by decide)
        · exact h
      xcut (.lams { g with σ := σ1, x := x1, φ := φ1 } Q ts vs j v1)
      case pre =>
        exact ⟨hC1 _ rfl rfl rfl rfl rfl, ⟨hQ1, htl, hv4, hB.tw, hB.vw, fun a ha => (hB.tlive a ha).ext hext1, fun a ha => (hB.vlive a ha).ext hext1,
          hB.nest.step (hcf.strict hrep) hstep hext1, fun h => absurd htl (by rw [h]; simp only [List.length_nil]; omega)⟩, hj1, by omega, hl1, hbx, hdec, hr1, hcore1⟩
      case mem =>
        simp only [HMem, Loc, bKCells_eq]
        rw [hcell, ← hBs]
        xnormt
        xsep hm
      case meas => show 10 + j < 10 + (j + 1); omega
    ·
      have hne : s.regs.r12.toBitVec = 1#64 := by assumption
      have hq : x1.img.us.getD s1.regs.rax.toBitVec.toNat 0#32 &&& 4294902016#32 = 0#32 := by assumption
      have hj0 : j = 0 := by have h := congrArg BitVec.toNat hne; rw [h12] at h; simpa using h
      subst hj0
      rw [hr1] at hq
      have hq' := (q_test hrep1.1 he).1 hq
      rw [List.take_zero, under_ok headForm_nil, ite_eq_left hq'] at hcore1
      xcut (.ret { g with σ := putCtx σ1 y.σ.store.ctx, x := x1, φ := φ1 } v1)
      case pre =>
        exact ⟨And.left (Core.back (g := { g with σ := σ1, x := x1, φ := φ1 }) hcf (hC1 _ rfl rfl rfl rfl rfl)), hcore1, (hX.snoc hext1).back, hr1, Or.inr hl1⟩
      case mem =>
        simp only [HMem, Loc, bKCells_eq]
        rw [hcell, ← hBs]
        xnormt
        xsep hm
    ·
      have hne : s.regs.r12.toBitVec = 1#64 := by assumption
      have hq : (x1.img.us.getD s1.regs.rax.toBitVec.toNat 0#32 &&& 4294902016#32 == 0#32) = false := by assumption
      have hj0 : j = 0 := by have h := congrArg BitVec.toNat hne; rw [h12] at h; simpa using h
      subst hj0
      rw [hr1] at hq
      have hq' : ¬ (σ1.store.lbr v1 = 0 ∧ σ1.store.hasFV v1 = false) := fun h => by
        rw [(q_test hrep1.1 he).2 h] at hq; exact absurd hq (by decide)
      rw [List.take_zero, under_ok headForm_nil, ite_eq_right hq'] at hcore1
      xcut (.whole { g with σ := putCtx σ1 y.σ.store.ctx, x := x1, φ := φ1 } Q)
      case pre =>
        exact ⟨And.left (Core.back (g := { g with σ := σ1, x := x1, φ := φ1 }) hcf (hC1 _ rfl rfl rfl rfl rfl)), hcore1, (hX.snoc hext1).back, hbx, hQ1⟩
      case mem =>
        simp only [HMem, Loc, bKCells_eq]
        rw [hcell, ← hBs]
        xnormt
        xsep hm

end

end ConLecheX86.F2.Prove.Head.WmHead
