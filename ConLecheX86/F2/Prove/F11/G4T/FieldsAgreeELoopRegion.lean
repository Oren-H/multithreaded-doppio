import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeELoopNF
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeELoopFV
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1SlotVar
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtE
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeLoop
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeNodesE
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeRun
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.PiDomsEC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsAgreeELoopRegion

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
open ConLecheX86.F2.Prove.F11.G4T.ACallees

namespace LoopE

open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree.LoopE
/-- `KCells` without the arena's unit list. -/
def LRest (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi) ∗ V.T.cells S x.tv ∗ V.envCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ V.keptCells S B x.kept

/-- The arena's units of `KCells` at a base `B'` equal to `B`. -/
theorem lr_kcells_at {V : ConLecheX86.F2.Prove.F7.KView} {S B B' : BitVec 64} {x : ConLecheX86.F2.Prove.F7.KImg V}
    (h : B' = B) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = (X86WP.Heap.pointsToWords32 B' x.img.us) ∗ LRest V S B x := by
  subst h; unfold ConLecheX86.F2.Prove.F7.KCells StoreCells2 LRest; simp only [sepConj_assoc]

end LoopE

open LoopE

variable (T : TierI) [XHost]

set_option maxHeartbeats 8000000 in
/-- **Region `loop`** of `ib_class_fields_agree` for `fieldsAgreeEC`. -/
theorem loop_regionE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.faCode k) (nd : Nat) (hnd : 64 ≤ nd) (hNF : StripExitNFE T nd)
    (hFV : StripExitFVE T nd) : LoopRegionE T nd := by
  intro a R ra t vs g
  xenter hk
  obtain ⟨⟨htsp, hrbx, hr12, h14, h15, hdf, hkept⟩, hok, hfix, henv⟩ := hpre
  obtain ⟨hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hil⟩ := hok
  have hcwl : a.a.cw.length = 8 := hfix.ok.len
  have hneed := hfix.need
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 56) (by lia)
  rw [hts] at hsr hsw
  have hr20 : RdOK (s.regs.rbx.toBitVec + 20#64) 4 := by
    rw [hrbx]; exact hfix.rdcx.sub 20 4 (by lia)
  have hr56 : RdOK (s.regs.rbx.toBitVec + 56#64) 8 := by
    rw [hrbx]; exact hfix.rdcx.sub 56 8 (by lia)
  have hr32 : RdOK (s.regs.rbx.toBitVec + 32#64) 8 := by
    rw [hrbx]; exact hfix.rdcx.sub 32 8 (by lia)
  simp only [Frame, Copies]
  rw [← hrbx]
  xrun hk
  ·
    have hne : (s.regs.r12.toBitVec == BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.cw.getD 2 0#64 >>> 32))) =
        false := by assumption
    have hnf := hfix.ok.nf
    have hnf32 := (cxNF a.a.cw).isLt
    have hne' : s.regs.r12.toBitVec ≠ BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.cw.getD 2 0#64 >>> 32)) :=
      beq_eq_false_iff_ne.1 hne
    have hi : g.i < a.a.fvs.length := by
      rcases Nat.lt_or_ge g.i a.a.fvs.length with h | h
      · exact h
      · exfalso; apply hne'; apply BitVec.eq_of_toNat_eq
        rw [hr12]; simp only [cxNF, hi32, BitVec.toNat_setWidth] at hnf ⊢; lia
    have hik : g.i < a.a.kinds.length := by rw [hfix.ok.nkinds]; exact hi
    have e1 : a.a.cw.getD 7 0#64 + s.regs.r12.toBitVec * 8#64 = cxKinds a.a.cw + BitVec.ofNat 64 (8 * g.i) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr12]; lia
    have hikm : g.i < (a.a.kinds.map kindWord).length := by simp only [List.length_map]; lia
    rw [e1, words64RO_drop (cxKinds a.a.cw) _ g.i (Nat.le_of_lt hikm)]
    have hk0 : RdOK (cxKinds a.a.cw + BitVec.ofNat 64 (8 * g.i)) 4 := hfix.rdk.sub (8 * g.i) 4 (by lia)
    have hk4 : RdOK (cxKinds a.a.cw + BitVec.ofNat 64 (8 * g.i) + 4#64) 4 := by
      have := hfix.rdk.sub (8 * g.i + 4) 4 (by lia)
      rwa [show cxKinds a.a.cw + BitVec.ofNat 64 (8 * g.i + 4) = cxKinds a.a.cw + BitVec.ofNat 64 (8 * g.i) + 4#64 by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia] at this
    have hkw : (List.drop g.i (List.map kindWord a.a.kinds)).getD 0 0#64 = kindWord a.a.kinds[g.i] := by
      rw [List.drop_eq_getElem_cons hikm]; simp
    generalize hws : List.drop g.i (List.map kindWord a.a.kinds) = ws at hkw
    have hwsl : ws.length = a.a.kinds.length - g.i := by rw [← hws]; simp
    have hvl : vs.length = a.a.fvs.length := by rw [← hfix.vsv, List.length_map]
    have hj : s.regs.r12.toBitVec.toNat < vs.length := by rw [hr12, hvl]; exact hi
    have e4 : s.regs.r12.toBitVec * 4#64 = BitVec.ofNat 64 (4 * g.i) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr12]; lia
    have hfv : RdOK (a.a.cw.getD 4 0#64 + s.regs.r12.toBitVec * 4#64) 4 := by
      rw [e4]; exact hfix.rdf.sub (4 * g.i) 4 (by lia)
    rw [show cxFvs a.a.cw = a.a.cw.getD 4 0#64 from rfl,
      words32RO_splitB (a.a.cw.getD 4 0#64) s.regs.r12.toBitVec vs hj]
    have hfvi : (vs.getD s.regs.r12.toBitVec.toNat 0#32).toNat = a.a.fvs[g.i] := by
      have e : a.a.fvs[g.i] = (vs.map BitVec.toNat)[g.i]'(by rw [List.length_map]; lia) := by
        simp only [hfix.vsv]
      rw [e, List.getElem_map, hr12, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia),
        Option.getD_some]
    have hlfv : LiveE g.σ.store a.a.fvs[g.i] := LiveE.ext hext (hfix.live.1 _ (List.getElem_mem hi))
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (g.σ.store.viewE? a.a.fvs[g.i]).isSome = true from hlfv)
    obtain ⟨htag, hfl, h1f, h2f, h32f⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv
    have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hfix.B
    have aB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [hB']; exact hka.1.2.1
    have hix : (BitVec.setWidth 64 (vs.getD s.regs.r12.toBitVec.toNat 0#32)).toNat = a.a.fvs[g.i] := by
      rw [BitVec.toNat_setWidth, hfvi]; lia
    have hb0 : (BitVec.setWidth 64 (vs.getD s.regs.r12.toBitVec.toNat 0#32)).toNat < g.x.img.us.length := by
      rw [hix]; lia
    rw [LoopE.lr_kcells_at (B' := s.regs.r15.toBitVec) hB']
    clear hsr hsw
    xrun hk
    ·
      have hz : (BitVec.setWidth 32 (ws.getD 0 0#64 >>> 0) == 0#32) = false := by assumption
      have hb : (BitVec.setWidth 8 (g.x.img.us.getD (BitVec.setWidth 64
          (vs.getD s.regs.r12.toBitVec.toNat 0#32)).toNat 0#32) == 2#8) = false := by assumption
      rw [hkw] at hz
      obtain ⟨ct, cn, hc⟩ := LoopE.kind_rec_of hz
      have hkb := hfix.ok.kinds _ (List.getElem_mem hik)
      rw [hc] at hkb
      obtain ⟨hc1, hc2⟩ := hkb
      rw [hix] at hb
      apply hNF a R ra t vs g _ _ a.a.fvs[g.i] ct cn
      · exact ⟨htsp, hrbx, hr12, h14, h15, hdf, hkept⟩
      · exact ⟨hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hil⟩
      · exact hfix
      · exact henv
      · exact hi
      · rw [List.getElem?_eq_getElem hik, hc]
      · exact List.getElem?_eq_getElem hi
      · dsimp only; rw [hkw, hc]; exact LoopE.kind_cls hc1 hc2
      · dsimp only; rw [hkw, hc]; exact LoopE.kind_hi hc1 hc2
      · exact hix
      · exact hb
      · intro m hm
        simp only [fcutsE, Frame, Copies]
        rw [← hrbx, words64RO_drop (cxKinds a.a.cw) _ g.i (Nat.le_of_lt hikm), hws,
          show cxFvs a.a.cw = a.a.cw.getD 4 0#64 from rfl,
          words32RO_splitB (a.a.cw.getD 4 0#64) s.regs.r12.toBitVec vs hj,
          LoopE.lr_kcells_at (B' := s.regs.r15.toBitVec) hB']
        xsep hm
    ·
      have hz : (BitVec.setWidth 32 (ws.getD 0 0#64 >>> 0) == 0#32) = false := by assumption
      have hb : BitVec.setWidth 8 (g.x.img.us.getD (BitVec.setWidth 64
          (vs.getD s.regs.r12.toBitVec.toNat 0#32)).toNat 0#32) = 2#8 := by assumption
      have hb' := hb
      rw [hix] at hb'
      have h2v : ConLecheX86.Prove.Store.tagOf (.e v) = 2 := by
        rw [← htag, ← ConLecheX86.F2.Prove.F5.Spine.tag_byte, hb']; rfl
      obtain ⟨j0, ty0, hvf⟩ := (tag_fvar_iff v).mp h2v
      have hsp := ConLecheX86.F2.Prove.F11.viewE_span hrep.1.wf2 hrep.1.arena hv
      have hu4 : 4 ≤ (Node.e v).units := by
        subst hvf
        have := ConLecheX86.Prove.F11.words_e_ge (.fvar j0 ty0)
        show 4 ≤ 2 * (Node.e (.fvar j0 ty0)).words
        lia
      have h4f : a.a.fvs[g.i] + 4 ≤ g.x.img.us.length := Nat.le_trans (Nat.add_le_add_left hu4 _) hsp.2
      have hb3 : (BitVec.setWidth 64 (vs.getD s.regs.r12.toBitVec.toNat 0#32)).toNat + 3 < g.x.img.us.length := by
        rw [hix]; exact h4f
      have a12 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (vs.getD s.regs.r12.toBitVec.toNat 0#32) * 4#64 +
          12#64) 4 := by
        apply RdOK.within aB
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have := s.regs.r15.toBitVec.isLt
        lia
      xrun hk
      rw [hkw] at hz
      obtain ⟨ct, cn, hc⟩ := LoopE.kind_rec_of hz
      have hkb := hfix.ok.kinds _ (List.getElem_mem hik)
      rw [hc] at hkb
      obtain ⟨hc1, hc2⟩ := hkb
      rw [hix] at hb
      apply hFV a R ra t vs g _ _ a.a.fvs[g.i] ct cn
      · exact ⟨htsp, hrbx, hr12, h14, h15, hdf, hkept⟩
      · exact ⟨hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hil⟩
      · exact hfix
      · exact henv
      · exact hi
      · rw [List.getElem?_eq_getElem hik, hc]
      · exact List.getElem?_eq_getElem hi
      · dsimp only; rw [hkw, hc]; exact LoopE.kind_cls hc1 hc2
      · dsimp only; rw [hkw, hc]; exact LoopE.kind_hi hc1 hc2
      · dsimp only; rw [hix]
      · exact hb
      · intro m hm
        simp only [fcutsE, Frame, Copies]
        rw [← hrbx, words64RO_drop (cxKinds a.a.cw) _ g.i (Nat.le_of_lt hikm), hws,
          show cxFvs a.a.cw = a.a.cw.getD 4 0#64 from rfl,
          words32RO_splitB (a.a.cw.getD 4 0#64) s.regs.r12.toBitVec vs hj,
          LoopE.lr_kcells_at (B' := s.regs.r15.toBitVec) hB']
        xsep hm
    ·
      have hz : BitVec.setWidth 32 (ws.getD 0 0#64 >>> 0) = 0#32 := by assumption
      rw [hkw] at hz
      have hkord := LoopE.kind_ord_of hfix.ok.kinds (List.getElem_mem hik) hz
      xcut (.loop vs ⟨g.i + 1, g.σ, g.x, g.φ, g.rt⟩)
      · refine ⟨⟨htsp, hrbx, ?_, h14, h15, hdf, hkept⟩,
          ⟨FDone.ord hik hkord hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hi⟩, hfix, henv⟩
        show (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1
        rw [BitVec.toNat_add, hr12, BitVec.toNat_ofNat]
        lia
      · simp only [Frame, Copies]
        rw [← hrbx, words64RO_drop (cxKinds a.a.cw) _ g.i (Nat.le_of_lt hikm), hws,
          show cxFvs a.a.cw = a.a.cw.getD 4 0#64 from rfl,
          words32RO_splitB (a.a.cw.getD 4 0#64) s.regs.r12.toBitVec vs hj,
          LoopE.lr_kcells_at (B' := s.regs.r15.toBitVec) hB']
        xsep hm
      · show (a.a.fvs.length - (g.i + 1)) * 2 ^ 34 < (a.a.fvs.length - g.i) * 2 ^ 34
        lia
  ·
    have heq : s.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.cw.getD 2 0#64 >>> 32)) := by
      assumption
    have hnf := hfix.ok.nf
    have hiN : g.i = a.a.kinds.length := by
      have h1 : s.regs.r12.toBitVec.toNat = (cxNF a.a.cw).toNat := by
        rw [heq]; simp only [cxNF, hi32, BitVec.toNat_setWidth]; lia
      rw [hfix.ok.nkinds]; lia
    xend
    have hd' : FDone T.I a.a.mode a.fe a.a.p a.a.formerTys a.a.ms a.a.fvs a.a.es a.a.kinds a.σ a.a.kinds.length
        g.σ := hiN ▸ hdone
    have hm1 := sat_drop ((s.regs.rbx.toBitVec ↦₆₄ᵣ* a.a.cw) ∗ (cxKinds a.a.cw ↦₆₄ᵣ* a.a.kinds.map kindWord) ∗
      (cxFvs a.a.cw ↦₃₂ᵣ* vs)) hm (by xent)
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T () g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨FDone.last hd', trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ henv ?_
    · rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · have h56 : a.lo.toNat + 56 ≤ (s.regs.rsp.toBitVec + 56#64).toNat := by rw [← htsp]; lia
      rw [htsp, frame7 h56]
      have e0 : s.regs.rsp.toBitVec + 56#64 - 56#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e1 : s.regs.rsp.toBitVec + 56#64 - 48#64 = s.regs.rsp.toBitVec + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec + 56#64 - 40#64 = s.regs.rsp.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e3 : s.regs.rsp.toBitVec + 56#64 - 32#64 = s.regs.rsp.toBitVec + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e4 : s.regs.rsp.toBitVec + 56#64 - 24#64 = s.regs.rsp.toBitVec + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e5 : s.regs.rsp.toBitVec + 56#64 - 16#64 = s.regs.rsp.toBitVec + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e6 : s.regs.rsp.toBitVec + 56#64 - 8#64 = s.regs.rsp.toBitVec + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e0, e1, e2, e3, e4, e5, e6]
      simp only [faSig]
      xsep hm1

/-- **Region `loop`** for `fieldsAgreeEC`, closed: `loop_regionE` with the two strip exits `strip_exit_nfE`,
`strip_exit_fvE`. -/
theorem loop_region_closedE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.faCode k) (nd : Nat) (hnd : 64 ≤ nd) : LoopRegionE T nd :=
  loop_regionE T hk nd hnd (strip_exit_nfE T nd) (strip_exit_fvE T nd)

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
