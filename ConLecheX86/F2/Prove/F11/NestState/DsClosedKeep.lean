import ConLecheX86.F2.Prove.F11.NestState.DsClosed
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.Leaf.FamKey2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.NestSt.DsClosed
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.NestSt
open ConLecheX86.Prove.F11.Nest (KeyRO NctxFix NsRO)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

variable [XHost] (T : TierI)

/-- **A give-up** of an `ibEC` function. -/
theorem ibEC_out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

set_option maxHeartbeats 4000000 in
theorem r_entryK {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.NestState.Code.code k) (a : IArgs T DCArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T a R ra t).Region ((dsClosedKC T).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hka.1.1
  refine wpS_entD (pre_open T a _ _ R) ?_
  refine wpS_sepEx fun cw => wpS_sepEx fun kw => wpS_sepEx fun vs => wpS_pure fun ⟨hN, hK⟩ => ?_
  simp only [LimitCell]
  rw [← h14, ← hsp, ← hdi, ← hsi]
  xrun hk
  case ht =>
    xend
    exact ibEC_out_end T GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (endAny hm (by xent))
  case h.hf =>
    rename_i hguard
    have hlim' : a.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    rw [memRegion_split_below (n := 40) h40]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
    obtain ⟨hcl, -, -, -, -, -, -, -, -, -, -, -, hcrd⟩ := id hN
    obtain ⟨⟨hkl, -, -, hknd, hkrd⟩, hvs, hvrd⟩ := id hK
    rw [← hdi] at hcrd
    rw [← hsi] at hkrd
    simp only [NB]
    xrun hk
    have hds32 : a.a.k.ds.length < 2 ^ 32 := hknd ▸ (lo32 kw 2).isLt
    have hn0 : (BitVec.setWidth 32 (cw.getD 0 0#64)).toNat = a.a.ctx.names.length := hN.2.1
    have hn1 : (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).toNat = a.a.ctx.nP := hN.2.2.1
    have hknd' : (BitVec.setWidth 32 (kw.getD 2 0#64)).toNat = a.a.k.ds.length := hknd
    xcut (.loop ⟨0, a.σ, a.x, a.φ, cw, kw, vs⟩)
    · refine ⟨by rw [← hsp]; try bv_omega, ?_, rfl, rfl, ?_, Nat.zero_le _, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
        hdf, hkept, by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15,
        by rw [← hsp]; exact hal, by rw [← hsp]; omega, by rw [← hsp]; exact harea, hlim, hφ, hroom, hka, hra,
        hN, hK, hlive, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, hka, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
      · rw [BitVec.ushiftRight_zero, zx_add, hn0, hn1]; simp only [NestCtx.hiAt]; omega
      · exact zx_sh0 hknd'
    · delta FrameM
      dsimp only
      simp only [NB]
      simp only [KnotWords, LimitCell]
      rw [← h14, ← hdi, ← hsi, sub_toNat40 (by omega), ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
      xnormt
      xsep hm
    · omega

set_option maxHeartbeats 8000000 in
theorem r_loopK {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.NestState.Code.code k) (nd : Nat)
    (hnd : nd + 64 ≤ cStackSlack) (hfr : (fvarRangeK T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (a : IArgs T DCArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T a R ra t).Region ((dsClosedKC T).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨htsp, hrbx, hrbp, hr12, hr13, hile, h14, h15, hdf, hkept, hS, hB, hal, hlo1, harea, hlim, hφt, hroom,
    hka0, hra, hN, hK, hlive, hdone, hrep, hgeo, hka, hext, hφ, hext_pk⟩ := hpre
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    unfold cStackSlack at hlo1
    omega
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by unfold cStackSlack at hlo1; omega)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by unfold cStackSlack at hlo1; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  obtain ⟨⟨hkl, -, -, hknd, hkrd⟩, hvs, hvrd⟩ := id hK
  rw [← hrbp] at hvrd
  have hvl : g.vs.length = a.a.k.ds.length := by rw [← hvs, List.length_map]
  have hds32 : a.a.k.ds.length < 2 ^ 32 := hknd ▸ (lo32 g.kw 2).isLt
  delta FrameM
  rw [← hrbp]
  xrun hk
  ·
    rename_i hlt
    have hlt' : s.regs.r12.toBitVec.toNat < g.vs.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega
    have hiR : g.i < a.a.k.ds.length := by omega
    rw [ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.r12.toBitVec g.vs hlt']
    xrun hk
    have hdsi : (g.vs.getD s.regs.r12.toBitVec.toNat 0#32).toNat = a.a.k.ds[g.i] := by
      rw [hr12]; exact getD_toNat hvs hiR
    have hlv : LiveE g.σ.store a.a.k.ds[g.i] := (hlive _ (List.getElem_mem hiR)).ext hext
    xcallK hfr with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, (⟨a.a.k.ds[g.i]⟩ : E1)⟩ : KArgs T.V E1)
      (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xent
    case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
    case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, hlv⟩
      show (BitVec.setWidth 64 (g.vs.getD s.regs.r12.toBitVec.toNat 0#32)).toNat = a.a.k.ds[g.i]
      rw [zx_toNat, hdsi]
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnd; omega
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (endAny hm' (by xent))))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
    case hret =>
      intro s2 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      have hv1 : s2.regs.rax.toBitVec.toNat = v := hres1
      have hM1' : @fvarB RState T.I coreWalkFuel a.a.k.ds[g.i] g.σ = .ok (v, σ1) := hM1
      have hdrop : a.a.k.ds.drop g.i = a.a.k.ds[g.i] :: a.a.k.ds.drop (g.i + 1) := List.drop_eq_getElem_cons hiR
      xrun hk
      ·
        rename_i hnj
        have hvle : @LE.le Nat instLENat v (a.a.ctx.hiAt 0) := by
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hnj; omega
        have hr12' : (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1 := by
          rw [BitVec.toNat_add, hr12]; simp only [BitVec.toNat_ofNat]; omega
        xcut (.loop ⟨g.i + 1, σ1, x1, φ1, g.cw, g.kw, g.vs⟩)
        · refine ⟨htsp, hrbx, hrbp, hr12', hr13, by show g.i + 1 ≤ _; omega, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
            hal, hlo1, harea, hlim, hφt, hroom, hka0, hra, hN, hK, hlive, ?_, hrep1, ConLecheX86.F2.Prove.F7.KGeom.trans hgeo hgeo1,
            ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1, Store.Ext.trans hext hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩
          rw [hdone, hdrop, closedM_cons T hM1', ite_eq_left hvle]
        · delta FrameM; dsimp only
          rw [← hrbp, ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.r12.toBitVec g.vs hlt']
          xsep hm
        · omega
      ·
        rename_i hj _
        have hvgt : @LT.lt Nat instLTNat (a.a.ctx.hiAt 0) v := by
          simp only [BitVec.ult, decide_eq_true_eq] at hj; omega
        xend
        refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T false σ1 x1 φ1 a.rt ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩
          hkept ⟨?_, rfl, hrep1, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo hgeo1), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1,
            Store.Ext.trans hext hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), Nat.le_refl _, hroom⟩ (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo hgeo1).2.2.1 ?_
        · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
          rw [htsp]; bv_omega
        · rw [hdone, hdrop, closedM_cons T hM1', ite_eq_right (by omega)]
        · refine ret_mem T (ra := ra) htsp (by unfold cStackSlack at hlo1; omega) ⟨hN, hK⟩ hrbp ?_
          rw [ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.r12.toBitVec g.vs hlt']
          xsep hm
  ·
    rename_i hge
    have hge' : a.a.k.ds.length ≤ g.i := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge; omega
    xend
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T true g.σ g.x g.φ a.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨?_, rfl, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩ hgeo.2.2.1 ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    · rw [hdone, List.drop_eq_nil_of_le hge']; rfl
    · exact ret_mem T htsp (by unfold cStackSlack at hlo1; omega) ⟨hN, hK⟩ hrbp (by xsep hm)

/-- **`ib_nest_ds_closed` meets `dsClosedKC T`** (`ds_closed_meets_code` with the env image kept). -/
theorem ds_closed_meets_keep_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.NestState.Code.code k) (nd : Nat)
    (hnd : nd + 64 ≤ cStackSlack) (hfr : (fvarRangeK T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range")) :
    (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T x R ra t).runs_label
    (fun
      | .entry => r_entryK T hk x R ra t
      | .loop g => r_loopK T hk nd hnd hfr x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.NestSt.DsClosed

namespace ConLecheX86.F2.Prove.F11.NestSt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt

open X86WP (XHost XInfixAt)

/-- **`ib_nest_ds_closed` meets its keep-env contract (THE RESULT).** The code of `ib_nest_ds_closed` (blocks b6-b10
of `NestState.Code.code`), placed anywhere in any host program, meets `dsClosedKC T` whenever the code at
`ib_fvar_range` meets `fvarRangeK T nd` with `nd + 64 ≤ cStackSlack`: `ib_nest_ds_closed_meets` with the image's
environment at the return the entry's. -/
theorem ib_nest_ds_closed_meets_keep [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k)
    (T : TierI) (nd : Nat) (hnd : nd + 64 ≤ cStackSlack)
    (hfr : (fvarRangeK T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range")) :
    (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed") :=
  DsClosed.ds_closed_meets_keep_code T (ConLecheX86.F2.Prove.F11.NestSt.code_eq_f2 ▸ hk) nd hnd hfr

end ConLecheX86.F2.Prove.F11.NestSt
