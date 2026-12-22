import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.UnfoldWhnfIface2
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.Prove.F1.ListBuf
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KCells KRep KGeom KAcc KAt rmC whnfCoreC Geom)
open ConLecheX86.Prove.F7 (HD HFD LiveE KnotWords resH fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

/-! ## Part 1: the model -/

/-- **`mk_app_n`'s model is `mkAppNF2` of the range**. -/
theorem mkAppRangeF2_eq (args : Array Handle) :
    ∀ (m i j : Nat) (f : Handle), j - i = m → j ≤ args.size →
      Red.mkAppRangeF2 f args i j = Red.mkAppNF2 f ((args.toList.drop i).take (j - i)) := by
  intro m
  induction m with
  | zero =>
    intro i j f hm hj
    rw [Red.mkAppRangeF2, dite_eq_right (by omega), hm, List.take_zero]
    rfl
  | succ m ih =>
    intro i j f hm hj
    have hi : i < args.size := by omega
    rw [Red.mkAppRangeF2, dite_eq_left ⟨by omega, hi⟩]
    have e : (args.toList.drop i).take (j - i) = args[i] :: (args.toList.drop (i + 1)).take (j - (i + 1)) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]
      rw [show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons]
      simp
    rw [e]
    show _ = (do Red.mkAppNF2 (← Red.mkAppF2 f args[i]) _)
    congr 1
    funext f'
    exact ih (i + 1) j f' (by omega) hj

/-- Handles below `2^32`, written as u32 cells and read back, are themselves. -/
theorem map_ofNat32_toNat (hs : List Handle) (h : ∀ v ∈ hs, v < 2 ^ 32) :
    (hs.map (BitVec.ofNat 32)).map BitVec.toNat = hs := by
  induction hs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.map_map] at ih ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h a (List.mem_cons_self ..))]
    congr 1
    exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem mkAppRangeF2_zero (v : Handle) (args : List Handle) (h32 : ∀ a ∈ args, a < 2 ^ 32) :
    Red.mkAppRangeF2 v ((args.map (BitVec.ofNat 32)).map BitVec.toNat).toArray 0 args.length =
      Red.mkAppNF2 v args := by
  have hc : (args.map (BitVec.ofNat 32)).map BitVec.toNat = args :=
    map_ofNat32_toNat args h32
  rw [hc, mkAppRangeF2_eq args.toArray args.length 0 args.length v (by omega) (by simp)]
  simp

/-! ## The block inside the text -/

theorem w1_infix [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) :
    ∃ k', XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w1 k' := by
  rw [ConLecheX86.F2.Prove.F7.UnfoldCode.code_eq_text] at hk
  have h1 := hk.append_right
  simp only [ConLecheX86.F2.Prove.F7.UnfoldCode.codeUWC] at h1
  exact ⟨_, h1.append_left.append_left.append_left.append_left.append_left.append_left.append_left.append_right⟩

/-! ## Part 2: the piece -/

section Buf

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

inductive BCut | buf

def cutsB (n nu : Nat) (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 : Nat) (v kk : Nat) : Cuts BCut where
  lab | .buf => "unfold_whnf_c__buf"
  pre | .buf => fun s => BufPre (KView.withEnv W) K n nu x t σ1 x1 φ1 v kk s
  mem | .buf => fun s => SepProp.Satisfies (TailMem (KView.withEnv W) x R ra t x1 φ1 s.regs.rsp.toBitVec)
  meas | .buf => fun _ => 0

set_option maxHeartbeats 8000000 in
theorem r_buf {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w1 k) {n nu nm : Nat}
    (hnm : nm ≤ 65536) (hnu : 40 ≤ nu)
    (hSF : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hMA : (ConLecheX86.F2.Prove.F7.WhnfCore.mkAppNK W nm).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState)
    (x1 : KImg (KView.withEnv W)) (φ1 : Nat) (v kk : Nat) :
    (cutsB W K n nu x R ra t σ1 x1 φ1 v kk).Region
      (fun st => AtTail (KView.withEnv W) K n nu x R ra t st ∨ (uwcC2 (KView.withEnv W) K n nu).Outcome 0 x R ra t st)
      .buf := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hal, ⟨hS, hB, ⟨hdi0, hdx0, hlive0⟩, hrep, hφn, hφt, hlim, hneed⟩,
    ⟨hacc, -, harea⟩, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩, hhead, hbx, hbp, h12, hkk1, hnk, hti, hlv, ⟨w, hw, hnl⟩,
    hcx, hlimb, hroom⟩ := hpre
  have hS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hacc.1.1
  have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := ConLecheX86.Prove.F7.Whnf.t_of_s hsp
  have hrl := s.regs.rsp.toBitVec.isLt
  have hlimN := x.lim.isLt
  have hloN := x.lo.isLt
  have hB4 := bufSz_ge kk
  have hBlt := bufSz_lt kk
  have hBm := bufSz_mod kk
  have hslack : x.lo.toNat + 1048576 ≤ x.lim.toNat := hlim
  have hok := hrep1.1
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp hti
  have ht32 := (live_facts2 hok htv).2.2.2.2
  have hv32 := (live_facts2 hok hw).2.2.2.2
  have hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (bufSz kk) := by
    apply BitVec.eq_of_toNat_eq; rw [hcx, BitVec.toNat_ofNat]; omega
  have hneed' : x.lo.toNat + nu ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hbufN : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk)).toNat = s.regs.rsp.toBitVec.toNat - bufSz kk := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea x.lo t.regs.rsp.toBitVec := harea
  have hareaS : StackArea x.lo s.regs.rsp.toBitVec := by
    have := harea'.below (n := 40) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have hareaB : StackArea x.lo (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk) - 8#64) := by
    have := hareaS.below (n := bufSz kk + 8) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk + 8) =
        s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk) - 8#64 by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega] at this
  have hwr : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk)) (4 * kk) := by
    refine hareaS.2.2.within ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hacc1 : KAcc (KView.withEnv W) x.S x.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc hgeo1
  simp only [TailMem, TailFr] at hmem ⊢
  xrun hk
  rw [hrcx]
  refine callSpineFillR2 (KView.withEnv W)
    (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk) + BitVec.ofNat 64 (4 * kk))
        (bufSz kk - 4 * kk) ∗ TailFr ra t s.regs.rsp.toBitVec ∗ R)
    (fun mm pr => X86WP.tgt_label (M := fun _ => True) mm trivial pr) hSF x x1 σ1 φ1 emp x.a.i
    (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk)) kk ?hmem ?h14 ?h15 ?hrdi rfl h12 hti hnk
    (by omega) hwr hrep1 hacc1 hareaB
    (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk)).toNat; omega)
    (by show (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk)).toNat % 16 = 0; omega) hdf ?hret
  case hmem =>
    simp only [KAt, TailFr]
    rw [ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_alloc_split (lo := x.lo) (r := s.regs.rsp.toBitVec)
      (B := bufSz kk) (k := kk) (by omega) hB4]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hrdi =>
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = x.a.i
    simp only [BitVec.toNat_setWidth]; omega
  case hret =>
    intro s3 args hargs
    obtain ⟨hlen0, hlargs0⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.appArgs_facts hok.wf x.a.i [] args 0 kk hargs hnk
    have hlen : args.length = kk := by simpa using hlen0
    have hlargs : ∀ a ∈ args, LiveE σ1.store a := hlargs0 (by simp)
    have hargs32 : ∀ a ∈ args, a < 2 ^ 32 := by
      intro a ha
      obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp (hlargs a ha)
      exact (live_facts2 hok hva).2.2.2.2
    xrun hk
    refine ConLecheX86.F2.Prove.F7.wpS_callK (KView.withEnv W)
      (fun mm _ pr => X86WP.tgt_label (M := fun _ => True) mm trivial pr) hMA
      (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim,
        ⟨v, s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk), args.map (BitVec.ofNat 32), 0, kk⟩⟩ :
          KArgs (KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.MA)
      (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk) + BitVec.ofNat 64 (4 * kk))
        (bufSz kk - 4 * kk) ∗ TailFr ra t s.regs.rsp.toBitVec ∗ R)
      ?hmem2 ?h142 ?h152 ?hregs2 hrep1 ?hn2 ?htop2 hlim ?hneed2 hacc1 ?hxacc2 ?harea2 ?hal2 rfl ?hret2 ?hend2
    case hmem2 =>
      simp only [KAt, ConLecheX86.Prove.F7.WhnfCore.MA.xcells]
      xent
    case h142 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact hS
    case h152 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hB
    case hregs2 =>
      simp only [callEntry, Reg64s.get64, Reg64s.set64, ConLecheX86.Prove.F7.WhnfCore.MA.regs]
      refine ⟨by simp only [BitVec.toNat_setWidth]; omega, trivial, rfl, h12, Nat.zero_le _,
        by simp [hlen], by simp only [List.length_map, hlen]; omega, hlv, ?_⟩
      intro c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hargs32 a ha)]
      exact hlargs a ha
    case hn2 => show φ1 ≤ fuelTop; omega
    case htop2 => show φ1 ≤ fuelTop; omega
    case hneed2 =>
      show x.lo.toNat + nm + 8 ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk)).toNat
      omega
    case hxacc2 =>
      show RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk)) (4 * (args.map (BitVec.ofNat 32)).length)
      rw [List.length_map, hlen]; exact RdOK.of_wr hwr
    case harea2 => exact hareaB
    case hal2 => show (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk)).toNat % 16 = 0; omega
    case hret2 =>
      intro s5 r σ2 x2 φ2 hmk hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      obtain ⟨hrax, hlr⟩ := hres2
      obtain ⟨hd, nn, us, cv, xv, bh, h1, h2, hf, hl, hv⟩ := hhead
      have hm2 : Red.mkAppNF2 v args σ1 = .ok (r, σ2) := by
        rw [← mkAppRangeF2_zero v args hargs32, hlen]; exact hmk
      have hne : args ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen; omega
      obtain ⟨vr, hvr⟩ := Option.isSome_iff_exists.mp hlr
      have hr32 := (live_facts2 hrep2.1 hvr).2.2.2.2
      have hcan : s.regs.rcx.toBitVec + (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk)) = s.regs.rsp.toBitVec := by
        rw [hrcx, BitVec.add_comm, BitVec.sub_add_cancel]
      xrun hk
      refine exit_end (fun m' hm' => Or.inl ⟨rfl, σ2, x2, φ2, r, ⟨?_, rfl, hkept, h14, h15, ?_, hal,
        ⟨hS, hB, ⟨hdi0, hdx0, hlive0⟩, hrep, hφn, hφt, hlim, hneed⟩, ⟨hacc, trivial, harea⟩, hrep2,
        ConLecheX86.F2.Prove.F7.KGeom.trans hgeo1 hgeo2, hext1.trans hext2, Nat.le_trans hφ2 hφ1, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), hlr, ?_⟩, ?_⟩)
      · show s.regs.rcx.toBitVec + (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk)) = _
        rw [hcan]; exact hsp
      · have : s5.regs.rax.toBitVec.toNat = r := hrax
        first | exact this | (simp only [BitVec.toNat_setWidth]; omega)
      · intro r' σ' hr'
        exact uwc_nonlam (k := K x.fe n x.e) (fe := x.fe) (d := x.a.d) h1 h2 hf hl hv hargs hne hw hnl hm2 hr'
      · show m' ⊨ TailMem (KView.withEnv W) x R ra t x2 φ2
          (s.regs.rcx.toBitVec + (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk)))
        rw [hcan]
        refine SepProp.Satisfies.mono ?_ hm'
        have hw32 := ConLecheX86.Prove.F1.ListBuf.words32_region (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk))
          (args.map (BitVec.ofNat 32)) (by simp only [List.length_map, hlen]; omega)
        rw [List.length_map, hlen] at hw32
        simp only [KAt, ConLecheX86.Prove.F7.WhnfCore.MA.xcells, TailMem]
        rw [ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_alloc_split (lo := x.lo) (r := s.regs.rsp.toBitVec)
          (B := bufSz kk) (k := kk) (by omega) hB4]
        refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hw32))) ?_
        xent
    case hend2 =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (Or.inr ?_))
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of (KView.withEnv W) hg (by exact h14) (by exact h15) (by exact hkept)
        (ConLecheX86.Prove.F7.UnfoldDef.any_drop hm' (by simp only [TailFr]; xent))

/-- **The non-λ buffer path at its block**: every run from `unfold_whnf_c__buf` that `BufPre` and `TailMem`
admit reaches `unfold_whnf_c__tail_v` with `TailPre`/`TailMem` (`AtTail`) or a give-up of a callee, which is an
outcome of `uwcC2` for the call entered at `t`. -/
theorem buf_runs_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w1 k) {n nu nm : Nat}
    (hnm : nm ≤ 65536) (hnu : 40 ≤ nu)
    (hSF : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hMA : (ConLecheX86.F2.Prove.F7.WhnfCore.mkAppNK W nm).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState)
    (x1 : KImg (KView.withEnv W)) (φ1 : Nat) (v kk : Nat) {s : MachineData}
    (hpre : BufPre (KView.withEnv W) K n nu x t σ1 x1 φ1 v kk s)
    (hmem : SepProp.Satisfies (TailMem (KView.withEnv W) x R ra t x1 φ1 s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__buf") s
      (fun st => AtTail (KView.withEnv W) K n nu x R ra t st ∨ (uwcC2 (KView.withEnv W) K n nu).Outcome 0 x R ra t st) :=
  (cutsB W K n nu x R ra t σ1 x1 φ1 v kk).runs_label
    (fun i => match i with | .buf => r_buf W K hk hnm hnu hSF hMA x R ra t σ1 x1 φ1 v kk) .buf rfl hpre hmem

theorem buf_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) {n nu nm : Nat}
    (hnm : nm ≤ 65536) (hnu : 40 ≤ nu)
    (hSF : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hMA : (ConLecheX86.F2.Prove.F7.WhnfCore.mkAppNK W nm).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState)
    (x1 : KImg (KView.withEnv W)) (φ1 : Nat) (v kk : Nat) {s : MachineData}
    (hpre : BufPre (KView.withEnv W) K n nu x t σ1 x1 φ1 v kk s)
    (hmem : SepProp.Satisfies (TailMem (KView.withEnv W) x R ra t x1 φ1 s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__buf") s
      (fun st => AtTail (KView.withEnv W) K n nu x R ra t st ∨ (uwcC2 (KView.withEnv W) K n nu).Outcome 0 x R ra t st) :=
  buf_runs_code W K (w1_infix hk).choose_spec hnm hnu hSF hMA x R ra t σ1 x1 φ1 v kk hpre hmem

end Buf

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
