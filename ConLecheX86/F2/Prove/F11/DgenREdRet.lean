import ConLecheX86.F2.Prove.F11.DgenREdSeams
import ConLecheX86.F2.Prove.F11.DgenPopLaw
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.DgenREdRet
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.Prove.F11.Dgen
open ConLecheX86.F2.Prove.F11.Dgen.REd
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits RdCellsRO slotArrRO)
open ConLecheX86.Prove.Exit (GiveUp)

variable (T : TierI) [XHost]

/-! ## The memory at the return -/

omit [XHost] in
/-- **The memory at the return**: the frame's 120 bytes (the 11 local slots, the four pushed registers) and the
stack area below them are the stack area up to the return cell, and the return cell is handed back. -/
theorem edF_mem (sp lo : BitVec 64) (fw : List (BitVec 64)) (hfwl : fw.length = 11) (ra : Int64) (t : MachineData)
    (K KW IB XC OM OUT R : SepProp) (hOut : OM ⊢ OUT) (hlo : lo.toNat ≤ sp.toNat) (hsp : sp.toNat + 120 < 2 ^ 64) :
    K ∗ KW ∗ IB ∗ XC ∗ OM ∗ memRegion lo (sp.toNat - lo.toNat) ∗ (sp ↦₆₄* fw) ∗ edSaved sp ra t ∗ R ⊢
      memRegion (sp + 120#64) 8 ∗ ((K ∗ KW ∗ IB ∗ XC ∗ OUT ∗ memRegion lo ((sp + 120#64).toNat - lo.toNat)) ∗ R) := by
  have h120 : (sp + 120#64).toNat = sp.toNat + 120 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 120) (lo := lo) (r := sp + 120#64) (by rw [h120]; lia)]
  have e1 : sp + 120#64 - BitVec.ofNat 64 120 = sp := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : (sp + 120#64).toNat - 120 - lo.toNat = sp.toNat - lo.toNat := by rw [h120]; lia
  rw [e1, e2]
  simp only [edSaved]
  refine entails_trans ?_ (sepConj_mono (pointsTo64_memRegion (sp + 120#64) ra.toBitVec) (sepConj_mono_left
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono hOut
      (sepConj_mono_left (frame_join sp fw hfwl t.regs.r13.toBitVec t.regs.r12.toBitVec t.regs.rbp.toBitVec
        t.regs.rbx.toBitVec)))))))))
  xent

/-! ## Segment F: `ovl_pop_to`, the pops, the return -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- **Segment F `[179-188]` of the region `ed`**: with the facts of the region (`EdInv`) and the contract of
`ovl_pop_to`, the seam after `ib_class_rules_ok` leads to the function's return, and the contract `C T P` holds
there. -/
theorem stage_F {k : Nat} (hk : XInfixAt code k) (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) (nd : Nds)
    (hpop : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN T nd.pop).Meets 0 (Kraken.Labels.label! "ovl_pop_to")) (hPL : PopLookup T)
    (L : LawsEd T P a nd) (sp : BitVec 64) (I : EdInv T P a t g nd L sp) (Q : MachineData → Prop) :
    StageF T P a R ra t g sp Q := by
  intro st fw feV out σ6 x3 φ3 rt3 rO OM hF
  obtain ⟨hfwl, hfw10, hfeVeq, hsp, hax, h14, h15, hdf, hkept, hmodel, hgr, hrep3, hgeo3, hacc3, hext3, hφ3, hext3_pk,
    hrt3, hroom3, hOut⟩ := hF
  simp only [memF, Code.IbGenRecCheck.b15, List.drop_succ_cons, List.drop_zero]
  subst hsp
  have hfr := I.fr
  have hfw := I.fw
  have hN := L.need_pop
  have hneed := I.need
  have htn := I.tn
  have hrlt := t.regs.rsp.toBitVec.isLt
  simp only [edSaved]
  xrun hk
  refine wpS_callIW _ (F := ?F) (by xtgt) hpop
    (⟨a.S, a.B, feV, x3, σ6, φ3, a.lo, a.lim, a.rb, rt3, a.rl, ⟨a.fe.ovl.length⟩⟩ : IArgs T N1)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem => simp only [IAt]; xent
  case h14 => show st.regs.r14.toBitVec = a.S; rw [h14]; exact I.hS
  case h15 => show st.regs.r15.toBitVec = a.B; rw [h15]; exact I.hB
  case hregs =>
    show (fw.getD 10 0#64).toNat = a.fe.ovl.length
    rw [hfw10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt L.ovl_len]
  case hrep => exact hrep3
  case htop => exact Nat.le_trans hφ3 I.φtop
  case hlo => exact I.lolim
  case hneed => show a.lo.toNat + nd.pop + 8 ≤ st.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom3
  case hw =>
    show G2.LookupOK σ6.store (feV.popOvlTo a.fe.ovl.length)
    exact lookupOK_popOvlTo hPL I.rep0 hrep3 hext3 hfeVeq
  case hacc => exact hacc3
  case hracc =>
    show IbRoomAcc a.S rt3 a.rl
    obtain ⟨h1, h2, h3, h4⟩ := I.racc
    refine ⟨h1, h2, h3, h4.within ?_⟩
    have := hroom3.le2
    rw [BitVec.toNat_sub]
    have := a.rt.isLt; have := rt3.isLt; have := hrt3; lia
  case hxacc => trivial
  case harea => exact I.below
  case hal => show st.regs.rsp.toBitVec.toNat % 16 = 0; exact I.al
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · exact h14
    · exact h15
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' v σ' x' φ' rt' hm hres hrep' hgeo' hacc' hext' hφ' hext'_pk hrt' hroom'
    have hσ : σ' = popState T a.fe.ovl.length feV σ6 := by
      show σ' = Nat.repeat (@IndCtx.bumpGen RState T.I) (if a.fe.ovl.length < feV.ovl.length then 1 else 0) σ6
      by_cases hc : a.fe.ovl.length < feV.ovl.length
      · simp only [hc, ↓reduceIte] at hm ⊢
        have h : (Except.ok ((), T.I.bumpGen σ6) : Except Stop (Unit × RState)) = .ok (v, σ') := hm
        cases h; rfl
      · simp only [hc, ↓reduceIte] at hm ⊢
        have h : (Except.ok ((), σ6) : Except Stop (Unit × RState)) = .ok (v, σ') := hm
        cases h; rfl
    subst hσ
    simp only [IAt, emp_sepConj, sepConj_assoc, sepConj_pure_left_comm]
    apply wpS_pure_front'
    intro hrt'e
    subst hrt'e
    xrun hk
    xend
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (a.fe, out) (popState T a.fe.ovl.length feV σ6) x' φ' rt' ?_ ?_
      ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ hkept
      ⟨hmodel, L.res_ret _ _ _ (by rw [repeat_bumpGen_store]; exact hgr), ?_, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo3 hgeo', hacc', ConLecheX86.Model.Store.Ext.trans hext3 hext',
        Nat.le_trans hφ' hφ3, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 hext' hext3_pk hext'_pk), hrt3, hroom'⟩ ?_
    ·
      show st.regs.rsp.toBitVec + 128#64 = t.regs.rsp.toBitVec + 8#64
      rw [I.tsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    ·
      first | rfl | exact hdf
    ·
      first | rfl | exact h14
    · first | rfl | exact h15
    ·
      rw [L.view_ret]
      have hr := hrep'
      dsimp only at hr
      rwa [hfeVeq] at hr
    ·
      rw [I.tsp]
      refine Satisfies.mono (entails_trans ?_ (edF_mem st.regs.rsp.toBitVec a.lo fw hfwl ra t
        (KCells T.V a.S a.B x') (KnotWords a.S a.lim φ' false) (IbRoom a.S a.rb rt' a.rl) (P.sig.xcells a.a)
        OM _ R (hOut _ ?_) ?_ ?_)) hm
      · simp only [edSaved]
        xent
      · dsimp only; exact hax
      · lia
      · lia

end ConLecheX86.F2.Prove.F11.DgenREdRet
