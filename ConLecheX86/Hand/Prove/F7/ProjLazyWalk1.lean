import ConLecheX86.Hand.Prove.F7.ProjLazyBuf
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.Hand.Prove.F7.ProjLazy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

open ConLecheX86.Hand.Model.ProjLazy

noncomputable section

/-- A weaker memory before a fragment. -/
theorem wk_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- The answer word is 0 exactly when the answer is 0 (an answer of at most 1). -/
theorem wk_ans_eq0 {a : Nat} (ha : a ≤ 1) : (BitVec.ofNat 32 a = 0#32) ↔ a = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rintro rfl; rfl

section Region

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

set_option maxHeartbeats 40000000 in
/-- **The walk**: from every state the cut `walk` admits, every run reaches the cut `ret` with the answer of
`plWalk` (`inst_rev_range_m`'s at the answer 0; `reduce_proj`'s on the instantiated body, after the memo put, at the
answer 1), or a give-up of a callee or of the fuel step. -/
theorem r_walk {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    {nrr : Nat} (hnrr : nrr + 128 ≤ cStackSlack)
    (hIR : (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    {np : Nat} (hnp : np + 128 ≤ cStackSlack)
    (hP : (ConLecheX86.F2.Prove.F7.Whnf.putC (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      (fun fe e h v => putUMF2 L fe e .whnf h v) np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    {nr : Nat} (hnr : nr + 128 ≤ cStackSlack)
    (hRP : (ConLecheX86.F2.Prove.F7.WhnfCore.rpC W K nr f).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (g : G W) (na b f' a : Nat) (args : List Handle) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.walk g na b f' a args) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, hal8, hlimt, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩, hbp, h12, h13, hdi,
    hlf, hlb, hna1, ha1, hnk, happS, hlen, hlargs, hlimsp, hfit, htie⟩ := hpre
  have hargsC := hargs
  have haccC := hacc
  obtain ⟨hS, hB, ⟨hpe0, hsn, hi, hd, hsnd, hpe⟩, hrep0, hφn, hφt, hlim, hneed⟩ := hargs
  obtain ⟨hacc0, -, harea⟩ := hacc
  replace harea := @id (StackArea x.lo t.regs.rsp.toBitVec) harea
  have hwf := hrep.1.wf
  have hpe1 := @id (LiveE g.σ1.store x.a.pe) (ConLecheX86.Prove.F7.LiveE.ext hext hpe)
  have hpe32 := @id (x.a.pe < 4294967296) (ConLecheX86.Prove.F7.LiveE.lt32 hwf hpe1)
  simp only [ConLecheX86.Model.Handle] at hpe32
  have hf32 := @id (f' < 4294967296) (ConLecheX86.Prove.F7.LiveE.lt32 hwf hlf)
  have hb32 := @id (b < 4294967296) (ConLecheX86.Prove.F7.LiveE.lt32 hwf hlb)
  have hacc1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  have hargs32 : ∀ v ∈ args, v < 2 ^ 32 := fun v hv => ConLecheX86.Prove.F7.LiveE.lt32 hwf (hlargs v hv)
  have hcsl : (args.map (BitVec.ofNat 32)).length = na := by rw [List.length_map, hlen]
  have hB4 := bf_bufSz_ge na
  have hBm := bf_bufSz_mod na
  have hBlt := bf_bufSz_lt na
  have hrl := s.regs.rsp.toBitVec.isLt
  have htl := t.regs.rsp.toBitVec.isLt
  have hsl := @id (cStackSlack = 1048576) rfl
  have hFbN : (s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)).toNat =
      s.regs.rsp.toBitVec.toNat + ConLecheX86.Prove.F7.WhnfCore.bufSz na := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hspN : s.regs.rsp.toBitVec.toNat + ConLecheX86.Prove.F7.WhnfCore.bufSz na + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hareaS : StackArea x.lo s.regs.rsp.toBitVec := by
    have := harea.below (n := ConLecheX86.Prove.F7.WhnfCore.bufSz na + 72) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na + 72) =
        s.regs.rsp.toBitVec by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega] at this
  have hareaB : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hareaS.below (n := 8) (by have := hlim; omega)
    simpa using this
  have hwr : WrOK s.regs.rsp.toBitVec (4 * na) := by
    refine harea.2.2.within ?_
    have := hareaS.1
    simp only [BitVec.toNat_sub]
    omega
  have hareaF : StackArea x.lo (s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)) := by
    have := harea.below (n := 72) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 =
        s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) by
      rw [← hsp]; bv_omega] at this
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hS15 : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc0.1.1
  have hxc : ConLecheX86.Prove.F7.RangeA.xcells
      ⟨if a = 0 then f' else b, s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na), args.map (BitVec.ofNat 32), 0⟩ =
      ConLecheX86.Prove.Store.pointsToWords32 s.regs.rsp.toBitVec (args.map (BitVec.ofNat 32)) := by
    simp only [ConLecheX86.Prove.F7.RangeA.xcells, hcsl, BitVec.add_sub_cancel]
  have hlw : LiveE g.σ1.store (if a = 0 then f' else b) := by
    split
    · exact hlf
    · exact hlb
  simp only [MemW, FrA, Slot] at hmem ⊢
  xrun hk
  wcallK2 hIR with (⟨x.S, x.B, x.fe, g.x1, g.σ1, g.φ1, x.e, x.lo, x.lim,
    ⟨if a = 0 then f' else b, s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na), args.map (BitVec.ofNat 32), 0⟩⟩ :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.RangeA) (frame := F1)
  case F1 =>
    exact memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na)) (ConLecheX86.Prove.F7.WhnfCore.bufSz na - 4 * na) ∗
      FrA ra t (s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)) (some (BitVec.ofNat 64 b))
        (BitVec.ofNat 32 a) ∗ R
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, hxc, FrA, Slot, hcsl]
    xent
  case h14 => exact hS14
  case h15 => exact hS15
  case hregs =>
    refine ⟨?_, ?_, ?_, ?_, ?_, bf_decode hwf hlw, ?_⟩
    all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
    · exact hdi
    · rw [bf_mul4 h12]
    · show s.regs.r12.toBitVec.toNat = (args.map (BitVec.ofNat 32)).length
      rw [hcsl]; exact h12
    · rfl
    · show 4 * (args.map (BitVec.ofNat 32)).length ≤ (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na)).toNat
      rw [hcsl, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · intro v hv
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hargs32 a' ha')]
      exact bf_decode hwf (hlargs a' ha')
  case hrep => exact hrep
  case hn => show g.φ1 ≤ fuelTop; omega
  case htop => show g.φ1 ≤ fuelTop; omega
  case hlo => exact hlim
  case hneed =>
    show x.lo.toNat + nrr + 8 ≤ s.regs.rsp.toBitVec.toNat
    omega
  case hacc => exact hacc1
  case hxacc =>
    show RdOK (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na) - BitVec.ofNat 64 (4 * (args.map (BitVec.ofNat 32)).length))
      (4 * (args.map (BitVec.ofNat 32)).length)
    rw [hcsl, BitVec.add_sub_cancel]
    exact RdOK.of_wr hwr
  case harea => exact hareaB
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept
      (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
  case hret =>
    intro s4 r σ' x' φ' hm4 hres4 hrep4 hgeo4 hext4 hφ4 hpk4
    have hSx : x.S + 64#64 = s.regs.r14.toBitVec + 64#64 := by rw [hS14]
    simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, hxc, hSx]
    have hgeo4' := @id (ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x1 x') hgeo4
    have hext4' := @id (g.σ1.store.Ext σ'.store) hext4
    have hφ4' : φ' ≤ g.φ1 := hφ4
    have hpk4' := @id (KPadsKept g.σ1.store σ'.store g.x1.img x'.img) hpk4
    have hφ64 : φ' < 2 ^ 64 := by unfold fuelTop at hφt; omega
    have hm4' : Red.instRevRangeF2 (if a = 0 then f' else b) args.toArray 0 na 0 g.σ1 = .ok (r, σ') := by
      have hc := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_cs_args hargs32
      simp only [ConLecheX86.Prove.F7.RangeA.args, hc, hcsl] at hm4
      exact hm4
    obtain ⟨hr4, hlr⟩ := hres4
    have hr32 := @id (r < 4294967296) (ConLecheX86.Prove.F7.LiveE.lt32 hrep4.1.wf hlr)
    have hFb : s.regs.rbp.toBitVec + s.regs.rsp.toBitVec =
        s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) := by
      rw [BitVec.add_comm]; congr 1
      apply BitVec.eq_of_toNat_eq; rw [hbp, BitVec.toNat_ofNat]; omega
    obtain ⟨hsrF, -⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 =
        s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) by
      rw [← hsp]; bv_omega, ← hFb] at hsrF
    have hfree := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_free (lo := x.lo)
      (r := s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na))
      (B := ConLecheX86.Prove.F7.WhnfCore.bufSz na) (cs := args.map (BitVec.ofNat 32)) (by rw [hFbN]; omega)
      (by rw [hcsl]; omega)
    rw [hcsl, BitVec.add_sub_cancel] at hfree
    refine wk_ent (P' := ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗
        KnotWords x.S x.lim φ' x.e ∗
        memRegion x.lo ((s.regs.rbp.toBitVec + s.regs.rsp.toBitVec).toNat -
          x.lo.toNat) ∗
        (FrA ra t (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec)
          (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) ∗ R)) ?_ ?_
    · rw [hFb]
      try simp only [ConLecheX86.F2.Prove.F7.KAt, hxc]
      refine SepProp.entails_trans
        (Q := (ConLecheX86.Prove.Store.pointsToWords32 s.regs.rsp.toBitVec (args.map (BitVec.ofNat 32)) ∗
            memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na)) (ConLecheX86.Prove.F7.WhnfCore.bufSz na - 4 * na) ∗
            memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗
            KnotWords x.S x.lim φ' x.e ∗
            (FrA ra t (s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na))
              (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) ∗ R)))
        (by simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, hSx]; xent) ?_
      refine SepProp.entails_trans (sepConj_mono_left hfree) ?_
      xent
    simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, FrA, Slot, hSx]
    xrun hk
    ·
      xend
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept
        (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
    ·
      rename_i hf9 hz
      have h9 := bf_fuel_ge9 hf9 hφ64
      have ha0 := @id (a = 0) ((wk_ans_eq0 ha1).mp (by simpa using hz))
      subst ha0
      have ht2 := Tie.bind W K L (Tie.of_eq W K L htie (by rw [plWalk, if_pos rfl])) (by simpa using hm4')
      have hmdl := @id (Mdl W K L f x x.σ = .ok (some r, σ')) (Tie.pure W K L ht2)
      xcut (.ret ⟨x', σ', φ' - 9⟩ (some r))
      · refine ⟨⟨?_, rfl, hkept, h14, h15, hbx, hal8, hlimt, hargsC, haccC, hrep4,
          ConLecheX86.F2.Prove.F7.KGeom.trans hgeo hgeo4', hext.trans hext4', by show φ' - 9 ≤ x.φ; omega,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext4' hpk hpk4'⟩, hmdl, hr4, hlr⟩
        show s.regs.rbp.toBitVec + s.regs.rsp.toBitVec + 72#64 = t.regs.rsp.toBitVec
        rw [hFb]; exact hsp
      · rw [← hSx, bf_fuel_sub9 h9 hφ64] at hm
        simp only [Mem]
        refine SepProp.Satisfies.mono ?_ hm
        refine SepProp.entails_trans ?_ (sepConj_mono_left (fr_weaken ra t _ (BitVec.ofNat 64 b)))
        simp only [Fr, Slot, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (fr_ans_weaken _ 0#32))))))))
        xent
    ·
      rename_i hf9 hnz
      have h9 := bf_fuel_ge9 hf9 hφ64
      have ha0 : a ≠ 0 := by rintro rfl; simp at hnz
      have ht1 := Tie.bind W K L (Tie.of_eq W K L htie (by rw [plWalk, if_neg ha0]))
        (show Red.instRevRangeF2 b args.toArray 0 na 0 g.σ1 = .ok (r, σ') by simpa [ha0] using hm4')
      have hpe4 := @id (LiveE σ'.store x.a.pe) (ConLecheX86.Prove.F7.LiveE.ext hext4' hpe1)
      have hacc4 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc1 hgeo4'
      wcallK2 hP with (⟨x.S, x.B, x.fe, x', σ', φ' - 9, x.e, x.lo, x.lim, ⟨x.a.pe, r⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.Whnf.HV) (frame := F2)
      case F2 =>
        exact FrA ra t (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec)
          (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) ∗ R
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, FrA, Slot]
        rw [← hSx, bf_fuel_sub9 h9 hφ64]
        xent
      case h14 => exact hS14
      case h15 => exact hS15
      case hregs =>
        exact ⟨ConLecheX86.Prove.F7.UnfoldDef.zext32 hbx hpe32, rfl, ConLecheX86.Prove.F7.UnfoldDef.zext32 hr4 hr32,
          hpe4, hlr⟩
      case hrep => exact hrep4
      case hn => show φ' - 9 ≤ fuelTop; omega
      case htop => show φ' - 9 ≤ fuelTop; omega
      case hlo => exact hlim
      case hneed =>
        show x.lo.toNat + np + 8 ≤ (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec).toNat
        rw [hFb, hFbN]; omega
      case hacc => exact hacc4
      case hxacc => trivial
      case harea =>
        show StackArea x.lo (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec - 8#64)
        rw [hFb]
        have := hareaF.below (n := 8) (by rw [hFbN]; omega)
        simpa using this
      case hal =>
        show (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec).toNat % 16 = 0
        rw [hFb, hFbN]; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept
          (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
      case hret =>
        intro s5 u σ5 x5 φ5 hm5 _ hrep5 hgeo5 hext5 hφ5 hpk5
        have hgeo5' := @id (ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x' x5) hgeo5
        have hext5' := @id (σ'.store.Ext σ5.store) hext5
        have hφ5' : φ5 ≤ φ' - 9 := hφ5
        have hpk5' := @id (KPadsKept σ'.store σ5.store x'.img x5.img) hpk5
        have ht2 := Tie.bind W K L ht1 hm5
        have hacc5 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc4 hgeo5'
        simp only [ConLecheX86.F2.Prove.F7.KAt, FrA, Slot]
        xrun hk
        wcallK2 hRP with (⟨x.S, x.B, x.fe, x5, σ5, φ5, x.e, x.lo, x.lim, ⟨x.a.sn, x.a.i, r, x.a.d⟩⟩ :
          KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.RP) (frame := F3)
        case F3 =>
          exact FrA ra t (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec)
            (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) ∗ R
        case hmem =>
          simp only [ConLecheX86.F2.Prove.F7.KAt, FrA, Slot]
          xent
        case h14 => exact hS14
        case h15 => exact hS15
        case hregs =>
          refine ⟨hsn, hi, ?_, hd, ConLecheX86.Link.isSome_decodeN_ext (hext.trans (hext4'.trans hext5')) hsnd,
            ConLecheX86.Prove.F7.LiveE.ext hext5' hlr⟩
          have hr4' := @id (s4.regs.rax.toBitVec.toNat = r) hr4
          first
            | exact hr4'
            | exact ConLecheX86.Prove.F7.UnfoldDef.zext32 hr4' hr32
            | exact ConLecheX86.Prove.F7.UnfoldDef.zext32 (ConLecheX86.Prove.F7.UnfoldDef.zext32 hr4' hr32) hr32
        case hrep => exact hrep5
        case hn => show φ5 ≤ f; omega
        case htop => show φ5 ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
        case hlo => exact hlim
        case hneed =>
          show x.lo.toNat + nr + 8 ≤ (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec).toNat
          rw [hFb, hFbN]; omega
        case hacc => exact hacc5
        case hxacc => trivial
        case harea =>
          show StackArea x.lo (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec - 8#64)
          rw [hFb]
          have := hareaF.below (n := 8) (by rw [hFbN]; omega)
          simpa using this
        case hal =>
          show (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec).toNat % 16 = 0
          rw [hFb, hFbN]; omega
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept
            (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
        case hret =>
          intro s6 w σ6 x6 φ6 hres6 hrax6 hrep6 hgeo6 hext6 hφ6 hpk6
          have hgeo6' := @id (ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x5 x6) hgeo6
          have hext6' := @id (σ5.store.Ext σ6.store) hext6
          have hφ6' : φ6 ≤ φ5 := hφ6
          have hpk6' := @id (KPadsKept σ5.store σ6.store x5.img x6.img) hpk6
          have hmdl := @id (Mdl W K L f x x.σ = .ok (w, σ6)) (ht2 w σ6 hres6)
          simp only [ConLecheX86.F2.Prove.F7.KAt, FrA, Slot]
          xrun hk
          xcut (.ret ⟨x6, σ6, φ6⟩ w)
          · refine ⟨⟨?_, rfl, hkept, h14, h15, hbx, hal8, hlimt, hargsC, haccC, hrep6,
              ConLecheX86.F2.Prove.F7.KGeom.trans hgeo (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo4'
                (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo5' hgeo6')),
              hext.trans (hext4'.trans (hext5'.trans hext6')), by show φ6 ≤ x.φ; omega,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext4'.trans (hext5'.trans hext6')) hpk
                (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4' (hext5'.trans hext6') hpk4'
                  (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext5' hext6' hpk5' hpk6'))⟩, hmdl, hrax6⟩
            show s.regs.rbp.toBitVec + s.regs.rsp.toBitVec + 72#64 = t.regs.rsp.toBitVec
            rw [hFb]; exact hsp
          · simp only [Mem]
            refine SepProp.Satisfies.mono ?_ hm
            refine SepProp.entails_trans ?_ (sepConj_mono_left (fr_weaken ra t _ (BitVec.ofNat 64 b)))
            simp only [Fr, Slot]
            refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (fr_ans_weaken _ (BitVec.ofNat 32 a)))))))))
            xent

end Region

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
