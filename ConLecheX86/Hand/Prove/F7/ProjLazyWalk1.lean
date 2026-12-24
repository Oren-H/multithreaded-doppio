import ConLecheX86.F2.Models.Head.UnfoldLink
import ConLecheX86.M3a.IotaPartsLink
import ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC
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
    lia
  · rintro rfl; rfl

/-- The arguments of a term of stored range 0 have the stored range 0. -/
theorem wk_args_closed {st : Store} (hwf : st.WF) {e : Handle} (hl : LiveE st e) (h0 : st.lbr e = 0) {args : List Handle}
    (ha : Red.appArgsAccS st e [] = some args) : ∀ v ∈ args, st.lbr v = 0 := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (bf_decode hwf hl)
  exact ConLecheX86.Link.Head.args_lbr hwf hT h0 (ConLecheX86.Link.IP.appArgs_decode hT ha)

section Region

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

set_option maxHeartbeats 40000000 in
/-- **The walk**: from every state the cut `walk` admits, every run reaches the cut `walked` with the walk's answer (`inst_rev_range_m`'s, or `inst_lr`'s where the
constant node is kept at `36(%rsp)`), or a give-up of a callee. -/
theorem r_walk {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    {nrr : Nat} (hnrr : nrr + 128 ≤ cStackSlack)
    (hIR : (ConLecheX86.Hand.Prove.F7.AsksC.asksRangeMcK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrr).Meets 0 (Kraken.Labels.label! "asks_range_mc"))
    (hLR : (ConLecheX86.Hand.Prove.F7.AsksC.asksInstLrK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "asks_inst_lr"))
    (g : G W) (na b f' a w : Nat) (args : List Handle) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.walk g na b f' a w args) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, hal8, hlimt, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩, hbp, h12, h13, hdi,
    hlf, hlb, hna1, ha1, hnk, happS, hlen, hlargs, hlimsp, hfit, hkw, htie⟩ := hpre
  have hargsC := hargs
  have haccC := hacc
  obtain ⟨hS, hB, ⟨hpe0, hsn, hi, hd, hsnd, hpe, hpl0⟩, hrep0, hφn, hφt, hlim, hneed⟩ := hargs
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
  have hsl := @id (cStackSlack = 331776) rfl
  have hFbN : (s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)).toNat =
      s.regs.rsp.toBitVec.toNat + ConLecheX86.Prove.F7.WhnfCore.bufSz na := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hspN : s.regs.rsp.toBitVec.toNat + ConLecheX86.Prove.F7.WhnfCore.bufSz na + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hareaS : StackArea x.lo s.regs.rsp.toBitVec := by
    have := harea.below (n := ConLecheX86.Prove.F7.WhnfCore.bufSz na + 72) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na + 72) =
        s.regs.rsp.toBitVec by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia] at this
  have hareaB : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hareaS.below (n := 8) (by have := hlim; lia)
    simpa using this
  have hwr : WrOK s.regs.rsp.toBitVec (4 * na) := by
    refine harea.2.2.within ?_
    have := hareaS.1
    simp only [BitVec.toNat_sub]
    lia
  have hareaF : StackArea x.lo (s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)) := by
    have := harea.below (n := 72) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 =
        s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) by
      rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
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
  obtain ⟨hw32, hone⟩ := hkw
  have hareaT := @id (StackArea x.lo t.regs.rsp.toBitVec) harea
  have hFb : s.regs.rbp.toBitVec + s.regs.rsp.toBitVec =
      s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) := by
    rw [BitVec.add_comm]; congr 1
    apply BitVec.eq_of_toNat_eq; rw [hbp, BitVec.toNat_ofNat]; lia
  have hFb' : s.regs.rsp.toBitVec + s.regs.rbp.toBitVec =
      s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) := by rw [BitVec.add_comm]; exact hFb
  obtain ⟨hsrF, -⟩ : StackAt 72 t.regs.rsp.toBitVec := hareaT.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 =
      s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) by
    rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← hFb'] at hsrF
  simp only [MemW, FrA, Slot] at hmem ⊢
  rw [← hFb'] at hmem ⊢
  xrun hk
  ·
    rename_i hz
    have hw0 : w = 0 := by
      have h1 : BitVec.ofNat 32 w = 0#32 := by simpa using hz
      have := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat] at this; lia
    subst hw0
    wcallK2 hIR with (⟨x.S, x.B, x.fe, g.x1, g.σ1, g.φ1, x.e, x.lo, x.lim,
      ⟨if a = 0 then f' else b, s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na), args.map (BitVec.ofNat 32), 0⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.RangeA) (frame := F1)
    case F1 =>
      exact memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na)) (ConLecheX86.Prove.F7.WhnfCore.bufSz na - 4 * na) ∗
        FrA ra t (s.regs.rsp.toBitVec + s.regs.rbp.toBitVec) (some (BitVec.ofNat 64 b))
          (BitVec.ofNat 32 a) (BitVec.ofNat 32 0) ∗ R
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
        lia
      · intro v hv
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hv
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hargs32 a' ha')]
        exact bf_decode hwf (hlargs a' ha')
    case hrep => exact hrep
    case hn => show g.φ1 ≤ fuelTop; lia
    case htop => show g.φ1 ≤ fuelTop; lia
    case hlo => exact hlim
    case hneed =>
      show x.lo.toNat + nrr + 8 ≤ s.regs.rsp.toBitVec.toNat
      lia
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
      have hgeo4' := @id (ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x1 x') hgeo4
      have hext4' := @id (g.σ1.store.Ext σ'.store) hext4
      have hφ4' : φ' ≤ g.φ1 := hφ4
      have hpk4' := @id (KPadsKept g.σ1.store σ'.store g.x1.img x'.img) hpk4
      have hm4' : askRangeHF2 (if a = 0 then f' else b) args.toArray 0 na g.σ1 = .ok (r, σ') := by
        have hc := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_cs_args hargs32
        simp only [ConLecheX86.Prove.F7.RangeA.args, hc, hcsl] at hm4
        exact hm4
      obtain ⟨hr4, hlr⟩ := hres4
      have ht2 : Tie W K L f x (plAfter L x.fe x.e x.a.sn x.a.i x.a.pe a r) σ' := by
        by_cases ha0 : a = 0
        · subst ha0
          have h := Tie.bind W K L (Tie.of_eq W K L htie (r2 := do let r ← askRangeHF2 f' args.toArray 0 na; pure (some r)) (by rw [plWalkO, ite_eq_left rfl, plWalk, ite_eq_left rfl]))
            (show askRangeHF2 f' args.toArray 0 na g.σ1 = .ok (r, σ') by simpa using hm4')
          exact Tie.of_eq W K L h (by rw [plAfter, ite_eq_left rfl])
        · have h := Tie.bind W K L (Tie.of_eq W K L htie (r2 := do let e' ← askRangeHF2 b args.toArray 0 na; putUMF2 L x.fe x.e .whnf x.a.pe e'; reduceProjCoreHF2 x.fe x.a.sn x.a.i e') (by rw [plWalkO, ite_eq_left rfl, plWalk, ite_eq_right ha0]))
            (show askRangeHF2 b args.toArray 0 na g.σ1 = .ok (r, σ') by simpa [ha0] using hm4')
          exact Tie.of_eq W K L h (by rw [plAfter, ite_eq_right ha0])
      simp only [ConLecheX86.F2.Prove.F7.KAt, hxc, FrA, Slot]
      xrun hk
      xcut (.walked ⟨x', σ', φ'⟩ na b a r (BitVec.ofNat 32 0) args)
      · exact ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal8, hlimt, hargsC, haccC, hrep4,
          ConLecheX86.F2.Prove.F7.KGeom.trans hgeo hgeo4', hext.trans hext4', by show φ' ≤ x.φ; lia,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext4' hpk hpk4'⟩, hbp, hr4, hlr, ha1, hlen, hlimsp, hfit, ht2⟩
      · simp only [MemW, FrA, Slot, hcsl]
        rw [← hFb']
        xsep hm
  ·
    rename_i hnz
    have hw0 : w ≠ 0 := by rintro rfl; simp at hnz
    obtain ⟨rfl, n, us, usL, c, hcv, hls, hfh, hnl⟩ := hone hw0
    have hcx : (BitVec.setWidth 64 (BitVec.ofNat 32 w)).toNat = w := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    have hpl1 : g.σ1.store.lbr x.a.pe = 0 := by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hpe
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hrep0.1.wf hv)
      rw [ConLecheX86.Link.Head.lbr_ext hext hT]; exact hpl0
    have hclo : ∀ v ∈ args, g.σ1.store.lbr v = 0 := wk_args_closed hwf hpe1 hpl1 happS
    refine ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.wpS_callKF (ConLecheX86.F2.Prove.F7.KView.withEnv W) (sig := ConLecheX86.F2.Prove.F7.InstLr.lrSig)
      (xf := fun fe σ x => x.fits fe σ) (m := fun x fe _ => asks (ConLecheX86.F2.Prove.F7.InstLr.lrH fe x.L x.t x.args)) (n := fuelTop) (by xtgt) hLR
      (⟨x.S, x.B, x.fe, g.x1, g.σ1, g.φ1, x.e, x.lo, x.lim, ⟨w, f', s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na), args.map (BitVec.ofNat 32)⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.F2.Prove.F7.InstLr.LrA)
      ?hmem hS14 hS15 ?hregs ?hfits hrep (by show g.φ1 ≤ fuelTop; lia) (by show g.φ1 ≤ fuelTop; lia) hlim
      (by show x.lo.toNat + 232 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) hacc1 ?hxacc hareaB (by show s.regs.rsp.toBitVec.toNat % 16 = 0; exact hal0)
      (by first | rfl | exact hdf) ?hret ?hend
      (F := memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na)) (ConLecheX86.Prove.F7.WhnfCore.bufSz na - 4 * na) ∗
        FrA ra t (s.regs.rsp.toBitVec + s.regs.rbp.toBitVec) (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 0) (BitVec.ofNat 32 w) ∗ R)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.InstLr.lrSig, ConLecheX86.F2.Prove.F7.InstLr.LrA.xcells, FrA, Slot, hcsl, BitVec.add_sub_cancel]
      xent
    case hregs =>
      refine ⟨?_, ?_, ?_, hcx, ?_, hlf, ?_⟩
      all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
      · rw [hdi]; rfl
      · rw [bf_mul4 h12]
      · show s.regs.r12.toBitVec.toNat = (args.map (BitVec.ofNat 32)).length
        rw [hcsl]; exact h12
      · show 4 * (args.map (BitVec.ofNat 32)).length ≤ (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na)).toNat
        rw [hcsl, BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      · intro v hv
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hv
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hargs32 a' ha')]
        refine ⟨hlargs a' ha', ?_⟩
        unfold lbrCut
        rw [hclo a' ha']; rfl
    case hfits =>
      exact ⟨n, us, usL, c, hcv, hls, hfh, hnl, fun _ => by show 0 < (args.map (BitVec.ofNat 32)).length; rw [hcsl]; lia⟩
    case hxacc =>
      show RdOK (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na) - BitVec.ofNat 64 (4 * (args.map (BitVec.ofNat 32)).length))
        (4 * (args.map (BitVec.ofNat 32)).length)
      rw [hcsl, BitVec.add_sub_cancel]
      exact RdOK.of_wr hwr
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept
        (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
    case hret =>
      intro s4 r σ' x' φ' hm4 hres4 hrep4 hgeo4 hext4 hφ4 hpk4
      have hgeo4' := @id (ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x1 x') hgeo4
      have hext4' := @id (g.σ1.store.Ext σ'.store) hext4
      have hφ4' : φ' ≤ g.φ1 := hφ4
      have hpk4' := @id (KPadsKept g.σ1.store σ'.store g.x1.img x'.img) hpk4
      have hm4' : asks (ConLecheX86.F2.Prove.F7.InstLr.lrH x.fe w f' args.toArray) g.σ1 = .ok (r, σ') := by
        have hc := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_cs_args hargs32
        simp only [ConLecheX86.F2.Prove.F7.InstLr.LrA.args, hc] at hm4
        exact hm4
      obtain ⟨hr4, hlr⟩ := hres4
      have ht2 : Tie W K L f x (plAfter L x.fe x.e x.a.sn x.a.i x.a.pe 0 r) σ' :=
        Tie.bind W K L (Tie.of_eq W K L htie (by unfold plWalkO; rw [ite_eq_right hw0]) : Tie W K L f x (plOneW x.fe w f' args.toArray) g.σ1) hm4'
      simp only [ConLecheX86.F2.Prove.F7.KAt, FrA, Slot]
      xrun hk
      xcut (.walked ⟨x', σ', φ'⟩ na b 0 r (BitVec.ofNat 32 w) args)
      · exact ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal8, hlimt, hargsC, haccC, hrep4,
          ConLecheX86.F2.Prove.F7.KGeom.trans hgeo hgeo4', hext.trans hext4', by show φ' ≤ x.φ; lia,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext4' hpk hpk4'⟩, hbp, hr4, hlr, by decide, hlen, hlimsp, hfit, ht2⟩
      · simp only [MemW, FrA, Slot, hcsl]
        rw [← hFb']
        simp only [ConLecheX86.F2.Prove.F7.InstLr.lrSig, ConLecheX86.F2.Prove.F7.InstLr.LrA.xcells, hcsl, BitVec.add_sub_cancel] at hm
        xsep hm

set_option maxHeartbeats 40000000 in
/-- **Behind the walk**: the buffer goes back into the stack area, nine units of fuel (a borrow is a give-up); at the answer 0 the walk's answer is the call's; at the
answer 1 it is put into the memo at `pe` and `reduce_proj` on it gives the answer. -/
theorem r_walked {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    {np : Nat} (hnp : np + 128 ≤ cStackSlack)
    (hP : (ConLecheX86.F2.Prove.F7.Whnf.putC (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      (fun fe e h v => putUMF2 L fe e .whnf h v) np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    {nr : Nat} (hnr : nr + 128 ≤ cStackSlack)
    (hRP : (ConLecheX86.F2.Prove.F7.WhnfCore.rpC W K nr f).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (g : G W) (na b a r : Nat) (u : BitVec 32) (args : List Handle) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.walked g na b a r u args) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, hal8, hlimt, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩, hbp, hr4, hlr,
    ha1, hlen, hlimsp, hfit, htie⟩ := hpre
  have hargsC := hargs
  have haccC := hacc
  obtain ⟨hS, hB, ⟨hpe0, hsn, hi, hd, hsnd, hpe, -⟩, hrep0, hφn, hφt, hlim, hneed⟩ := hargs
  obtain ⟨hacc0, -, harea⟩ := hacc
  replace harea := @id (StackArea x.lo t.regs.rsp.toBitVec) harea
  have hwf := hrep.1.wf
  have hpe1 := @id (LiveE g.σ1.store x.a.pe) (ConLecheX86.Prove.F7.LiveE.ext hext hpe)
  have hpe32 := @id (x.a.pe < 4294967296) (ConLecheX86.Prove.F7.LiveE.lt32 hwf hpe1)
  simp only [ConLecheX86.Model.Handle] at hpe32
  have hacc1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  have hcsl : (args.map (BitVec.ofNat 32)).length = na := by rw [List.length_map, hlen]
  have hB4 := bf_bufSz_ge na
  have hBm := bf_bufSz_mod na
  have hBlt := bf_bufSz_lt na
  have hrl := s.regs.rsp.toBitVec.isLt
  have htl := t.regs.rsp.toBitVec.isLt
  have hsl := @id (cStackSlack = 331776) rfl
  have hFbN : (s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)).toNat =
      s.regs.rsp.toBitVec.toNat + ConLecheX86.Prove.F7.WhnfCore.bufSz na := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hspN : s.regs.rsp.toBitVec.toNat + ConLecheX86.Prove.F7.WhnfCore.bufSz na + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hareaS : StackArea x.lo s.regs.rsp.toBitVec := by
    have := harea.below (n := ConLecheX86.Prove.F7.WhnfCore.bufSz na + 72) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na + 72) =
        s.regs.rsp.toBitVec by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia] at this
  have hareaB : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hareaS.below (n := 8) (by have := hlim; lia)
    simpa using this
  have hwr : WrOK s.regs.rsp.toBitVec (4 * na) := by
    refine harea.2.2.within ?_
    have := hareaS.1
    simp only [BitVec.toNat_sub]
    lia
  have hareaF : StackArea x.lo (s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)) := by
    have := harea.below (n := 72) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 =
        s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) by
      rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hS15 : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc0.1.1
  have hSx : x.S + 64#64 = s.regs.r14.toBitVec + 64#64 := by rw [hS14]
  have hφ64 : g.φ1 < 2 ^ 64 := by unfold fuelTop at hφt; lia
  have hr32 := @id (r < 4294967296) (ConLecheX86.Prove.F7.LiveE.lt32 hrep.1.wf hlr)
  have hFb : s.regs.rbp.toBitVec + s.regs.rsp.toBitVec =
      s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) := by
    rw [BitVec.add_comm]; congr 1
    apply BitVec.eq_of_toNat_eq; rw [hbp, BitVec.toNat_ofNat]; lia
  obtain ⟨hsrF, -⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 =
      s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) by
    rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← hFb] at hsrF
  have hfree := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_free (lo := x.lo)
    (r := s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na))
    (B := ConLecheX86.Prove.F7.WhnfCore.bufSz na) (cs := args.map (BitVec.ofNat 32)) (by rw [hFbN]; lia)
    (by rw [hcsl]; lia)
  rw [hcsl, BitVec.add_sub_cancel] at hfree
  refine wk_ent (P' := ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.x1 ∗
      KnotWords x.S x.lim g.φ1 x.e ∗
      memRegion x.lo ((s.regs.rbp.toBitVec + s.regs.rsp.toBitVec).toNat -
        x.lo.toNat) ∗
      (FrA ra t (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec)
        (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) u ∗ R)) ?_ ?_
  · rw [hFb]
    simp only [MemW, hcsl]
    refine SepProp.entails_trans
      (Q := (ConLecheX86.Prove.Store.pointsToWords32 s.regs.rsp.toBitVec (args.map (BitVec.ofNat 32)) ∗
          memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * na)) (ConLecheX86.Prove.F7.WhnfCore.bufSz na - 4 * na) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.x1 ∗
          KnotWords x.S x.lim g.φ1 x.e ∗
          (FrA ra t (s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na))
            (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) u ∗ R)))
      (by xent) ?_
    refine SepProp.entails_trans (sepConj_mono_left hfree) ?_
    xent
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, FrA, Slot, hSx]
  xrun hk
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
      (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
  ·
    rename_i hf9 hz
    have h9 := bf_fuel_ge9 hf9 hφ64
    have ha0 := @id (a = 0) ((wk_ans_eq0 ha1).mp (by simpa using hz))
    subst ha0
    have hmdl := @id (Mdl W K L f x x.σ = .ok (some r, g.σ1)) (Tie.pure W K L (Tie.of_eq W K L htie (by rw [plAfter, ite_eq_left rfl])))
    xcut (.ret ⟨g.x1, g.σ1, g.φ1 - 9⟩ (some r))
    · refine ⟨⟨?_, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal8, hlimt, hargsC, haccC, hrep,
        hgeo, hext, by show g.φ1 - 9 ≤ x.φ; lia, hpk⟩, hmdl, hr4, hlr⟩
      show s.regs.rbp.toBitVec + s.regs.rsp.toBitVec + 72#64 = t.regs.rsp.toBitVec
      rw [hFb]; exact hsp
    · rw [← hSx, bf_fuel_sub9 h9 hφ64] at hm
      simp only [Mem]
      refine SepProp.Satisfies.mono ?_ hm
      refine SepProp.entails_trans ?_ (sepConj_mono_left (fr_weaken ra t _ (BitVec.ofNat 64 b)))
      simp only [Fr, Slot, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (fr_two_weaken _ 0#32 u))))))))
      xent
  ·
    rename_i hf9 hnz
    have h9 := bf_fuel_ge9 hf9 hφ64
    have ha0 : a ≠ 0 := by rintro rfl; simp at hnz
    have ht1 : Tie W K L f x (do putUMF2 L x.fe x.e .whnf x.a.pe r; reduceProjCoreHF2 x.fe x.a.sn x.a.i r) g.σ1 :=
      Tie.of_eq W K L htie (by rw [plAfter, ite_eq_right ha0])
    have hpe4 := hpe1
    have hacc4 := hacc1
    wcallK2 hP with (⟨x.S, x.B, x.fe, g.x1, g.σ1, g.φ1 - 9, x.e, x.lo, x.lim, ⟨x.a.pe, r⟩⟩ :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.Whnf.HV) (frame := F2)
    case F2 =>
      exact FrA ra t (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec)
        (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) u ∗ R
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, FrA, Slot]
      rw [← hSx, bf_fuel_sub9 h9 hφ64]
      xent
    case h14 => exact hS14
    case h15 => exact hS15
    case hregs =>
      exact ⟨ConLecheX86.Prove.F7.UnfoldDef.zext32 hbx hpe32, rfl, ConLecheX86.Prove.F7.UnfoldDef.zext32 hr4 hr32,
        hpe4, hlr⟩
    case hrep => exact hrep
    case hn => show g.φ1 - 9 ≤ fuelTop; lia
    case htop => show g.φ1 - 9 ≤ fuelTop; lia
    case hlo => exact hlim
    case hneed =>
      show x.lo.toNat + np + 8 ≤ (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec).toNat
      rw [hFb, hFbN]; lia
    case hacc => exact hacc4
    case hxacc => trivial
    case harea =>
      show StackArea x.lo (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec - 8#64)
      rw [hFb]
      have := hareaF.below (n := 8) (by rw [hFbN]; lia)
      simpa using this
    case hal =>
      show (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec).toNat % 16 = 0
      rw [hFb, hFbN]; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept
        (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
    case hret =>
      intro s5 u5 σ5 x5 φ5 hm5 _ hrep5 hgeo5 hext5 hφ5 hpk5
      have hgeo5' := @id (ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x1 x5) hgeo5
      have hext5' := @id (g.σ1.store.Ext σ5.store) hext5
      have hφ5' : φ5 ≤ g.φ1 - 9 := hφ5
      have hpk5' := @id (KPadsKept g.σ1.store σ5.store g.x1.img x5.img) hpk5
      have ht2 := Tie.bind W K L ht1 hm5
      have hacc5 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc4 hgeo5'
      simp only [ConLecheX86.F2.Prove.F7.KAt, FrA, Slot]
      xrun hk
      wcallK2 hRP with (⟨x.S, x.B, x.fe, x5, σ5, φ5, x.e, x.lo, x.lim, ⟨x.a.sn, x.a.i, r, x.a.d⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.RP) (frame := F3)
      case F3 =>
        exact FrA ra t (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec)
          (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) u ∗ R
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt, FrA, Slot]
        xent
      case h14 => exact hS14
      case h15 => exact hS15
      case hregs =>
        refine ⟨hsn, hi, ?_, hd, ConLecheX86.Link.isSome_decodeN_ext (hext.trans hext5') hsnd,
          ConLecheX86.Prove.F7.LiveE.ext hext5' hlr⟩
        have hr4' := @id (s.regs.rax.toBitVec.toNat = r) hr4
        first
          | exact hr4'
          | exact ConLecheX86.Prove.F7.UnfoldDef.zext32 hr4' hr32
          | exact ConLecheX86.Prove.F7.UnfoldDef.zext32 (ConLecheX86.Prove.F7.UnfoldDef.zext32 hr4' hr32) hr32
      case hrep => exact hrep5
      case hn => show φ5 ≤ f; lia
      case htop => show φ5 ≤ fuelTop; unfold fuelTop at hφt ⊢; lia
      case hlo => exact hlim
      case hneed =>
        show x.lo.toNat + nr + 8 ≤ (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec).toNat
        rw [hFb, hFbN]; lia
      case hacc => exact hacc5
      case hxacc => trivial
      case harea =>
        show StackArea x.lo (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec - 8#64)
        rw [hFb]
        have := hareaF.below (n := 8) (by rw [hFbN]; lia)
        simpa using this
      case hal =>
        show (s.regs.rbp.toBitVec + s.regs.rsp.toBitVec).toNat % 16 = 0
        rw [hFb, hFbN]; lia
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
        · refine ⟨⟨?_, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal8, hlimt, hargsC, haccC, hrep6,
            ConLecheX86.F2.Prove.F7.KGeom.trans hgeo (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo5' hgeo6'),
            hext.trans (hext5'.trans hext6'), by show φ6 ≤ x.φ; lia,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext5'.trans hext6') hpk
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext5' hext6' hpk5' hpk6')⟩, hmdl, hrax6⟩
          show s.regs.rbp.toBitVec + s.regs.rsp.toBitVec + 72#64 = t.regs.rsp.toBitVec
          rw [hFb]; exact hsp
        · simp only [Mem]
          refine SepProp.Satisfies.mono ?_ hm
          refine SepProp.entails_trans ?_ (sepConj_mono_left (fr_weaken ra t _ (BitVec.ofNat 64 b)))
          simp only [Fr, Slot]
          refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (fr_two_weaken _ (BitVec.ofNat 32 a) u))))))))
          xent

end Region

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
