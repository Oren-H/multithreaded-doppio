import ConLecheX86.F2.Prove.F11.DgenREdSeams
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.REd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits RdCellsRO slotArrRO)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.Exit (GiveUp)

variable (T : TierI) [XHost]

set_option maxHeartbeats 4000000 in
/-- **Segment B** [135-143]: from the return of `ib_class_prefix_binders` to seam C. -/
theorem stage_B {k : Nat} (hk : XInfixAt code k) (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) (z : List (List (BitVec 64))) (nd : Nds) (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (L : LawsEd T P a nd) (sp : BitVec 64) (I : EdInv T P a t g nd L sp) (Q : MachineData → Prop)
    (hC : StageC T P a R ra t g z nd L sp Q)
    (st : MachineData) (fw : List (BitVec 64)) (hfwl : fw.length = 11) (e32 : BitVec 32) (he32 : e32.toNat = g.elim)
    (y0 : G4.P6.PbA) (v : Option (List Handle)) (σ4 : RState) (x1 : KImg T.V) (φ1 : Nat) (rt1 : BitVec 64)
    (hsp : st.regs.rsp.toBitVec = sp) (hbx : st.regs.rbx.toBitVec = a.a.pa) (hbp : st.regs.rbp.toBitVec = a.a.rdA)
    (h12 : st.regs.r12.toBitVec = g.rt) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hres : (G4.P6.pbSig nd.pb).res v σ4 st.noMem)
    (hmo : @ClassGen.prefixBindersF2 RState T.I (g0Of a.a g.ms2 g.ctors g.ftc g.elim) g.σ = .ok (v, σ4))
    (hrep1 : KRep T.V a.fe x1 σ4) (hgeo1 : IGeom T g.x x1) (hacc1 : KAcc T.V a.S a.B x1)
    (hext1 : g.σ.store.Ext σ4.store) (hφ1 : φ1 ≤ g.φ) (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ4.store g.x.img x1.img) (hrt1 : (g.rt + 64#64).toNat ≤ rt1.toNat)
    (hroom1 : IbRoomOK a.rb rt1 a.rl) (hg64 : (g.rt + 64#64).toNat = g.rt.toNat + 64) :
    wpS (Code.IbGenRecCheck.b15.drop 25) Q (edTgt T P a R ra t g) st
      (SepProp.Satisfies (KCells T.V a.S a.B x1 ∗ KnotWords a.S a.lim φ1 false ∗ IbRoom a.S a.rb rt1 a.rl ∗
        edGc T L g g.rt e32 0#32 0#64 ∗ L.MO g z ∗ edXR T L g z ∗
        (G4.P6.pbSig nd.pb).out y0 v st.noMem (g.rt + 64#64) rt1 ∗ L.X ∗
        memRegion a.lo (sp.toNat - a.lo.toNat) ∗ (sp ↦₆₄* fw) ∗ edSaved sp ra t ∗ R)) := by
  simp only [Code.IbGenRecCheck.b15, List.drop_succ_cons, List.drop_zero]
  have hG := I.edg
  have hfr := I.fr
  have hfw := I.fw
  have hrbx72 : RdOK a.a.pa 72 := by have := I.paok; rw [L.hdr_len] at this; exact this
  have hrbp24 : RdOK a.a.rdA 24 := I.rdok
  have hlo8 : a.lo.toNat + 8 ≤ sp.toNat := by have := I.need; have := L.need_pb; have := I.tn; omega
  have hlen2 : 2 ≤ L.hdr.length := by rw [L.hdr_len]; decide
  have hM : True ∧ @ClassGen.prefixBindersF2 RState T.I (g0Of a.a g.ms2 g.ctors g.ftc g.elim) g.σ = .ok (v, σ4) :=
    ⟨trivial, hmo⟩
  clear hmo
  simp only [edXR, edXO, RdRO, RdCellsRO, edGc]
  rw [hdr_open _ _ hlen2]
  rw [← hbx, ← hbp]
  rw [← hbx] at hrbx72
  rw [← hbp] at hrbp24
  simp only [G4.P6.pbSig]
  cases v with
  | none =>
    simp only [G4.P6.pbOut]
    simp only [MachineData.noMem] at hres
    obtain ⟨hax, hdx⟩ := hres
    rw [← hsp]
    rw [← hsp] at hfr hfw
    xrun hk
    · xend
      simp only [← sepConj_assoc] at hm
      exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 hdf hkept (any_frame hm)
    · exfalso
      rename_i _ hne
      have h0 : st.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hax
      rw [h0] at hne
      exact absurd hne (by decide)
  | some pre =>
    simp only [G4.P6.pbOut]
    simp only [MachineData.noMem] at hres
    obtain ⟨hax1, hplive⟩ := hres
    simp only [sepConj_assoc, sepConj_pure_left_comm]
    apply wpS_pure_front'
    intro ⟨hdx, hpre4, hpre32⟩
    rw [memRegion_split_below (n := 8) hlo8]
    rw [← hsp]
    rw [← hsp] at hfr hfw
    xrun hk
    · exfalso
      rename_i _ hz
      rw [hz] at hax1
      exact absurd hax1 (by decide)
    rename_i _ hne
    xcallHe ha with (⟨a.rb, rt1, a.rl⟩ : AllocArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, h14, I.hS]
      xent
    case hal => show st.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact I.al
    case hdf => exact hdf
    case hargs => exact hroom1
    case hacc =>
      simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, I.hS]
      obtain ⟨h1, h2, h3, h4⟩ := I.racc
      refine ⟨h1, h2, h3, h4.within ?_⟩
      have := hroom1.le2; have := I.rtle
      rw [BitVec.toNat_sub]
      have := a.rt.isLt; have := rt1.isLt; omega
    case hstk =>
      show StackAt 0 (st.regs.rsp.toBitVec - 8#64)
      rw [hsp]
      refine ⟨I.sr.within ?_, I.sw.within ?_⟩ <;> simp
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · simp only [callEntry, Reg64s.set64]; exact h14
      · simp only [callEntry, Reg64s.set64]; exact h15
      · simp only [← sepConj_assoc] at hm'
        exact any_frame hm'
    case hret =>
      intro s' hres'
      simp only [ibAllocC, afterCall, MachineData.noMem] at hres'
      obtain ⟨hrax', hrdi'⟩ := hres'
      simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc,
        sepConj_pure_left_comm]
      apply wpS_pure_front'
      intro ⟨hle, _⟩
      have hr64 : round8 (64#64).toNat = 64 := by decide
      rw [hr64]
      have hle' : 64 ≤ a.rl.toNat - rt1.toNat := hle
      obtain ⟨hroomN, hrN⟩ := roomOK_alloc hroom1 (n := 64) hle' (by decide)
      obtain ⟨-, hM⟩ := hM
      have hplen : pre.length = a.a.p.nP + a.a.rd.slots.length := by
        rw [L.pb_len _ g.σ σ4 pre I.ext I.glive hM]
        show a.a.params.length + a.a.rd.slots.length = _
        rw [L.nparams]
      refine wpS_mono_mem ?_ (hC _ (fw.set 9 (BitVec.setWidth 64 (BitVec.ofNat 32 a.a.rd.slots.length) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (L.hdr.getD 1 0#64 >>> 32)))) e32 pre σ4 x1 φ1 rt1 ?_)
      · simp only [memC, edGc, edXR, edXO, RdRO, RdCellsRO, hsp, hbx, hbp, h14, I.hS]
        rw [hdr_open _ _ hlen2, memRegion_split_below (n := 8) hlo8]
        simp only [lo32, hi32]
        try simp only [memRegion_zero]
        xent
      · exact {
          fwl := by rw [List.length_set]; exact hfwl
          fw9 := by
            have h1 : (BitVec.setWidth 32 (L.hdr.getD 1 0#64 >>> 32)).toNat = a.a.p.nP := L.shnp
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (show 9 < fw.length by omega),
              Option.getD_some]
            generalize BitVec.setWidth 32 (L.hdr.getD 1 0#64 >>> 32) = X at h1 ⊢
            have hX := X.isLt
            have := L.npre32
            simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          e32 := he32
          rsp := hsp
          rbx := hbx
          rbp := hbp
          r12 := h12
          r13 := hdx
          rax := hrax'
          r14 := h14
          r15 := h15
          df := rfl
          kept := hkept
          pb := hM
          plen := hplen
          p32 := hpre32
          plive := hplive
          rep := hrep1
          geo := ConLecheX86.F2.Prove.F11.IGeom.trans T I.geo hgeo1
          acc := hacc1
          ext := hext1
          φ := hφ1
          ext_pk := hext1_pk
          g64 := hg64
          pre4 := hpre4
          r64 := hrN
          room := hroomN }

end ConLecheX86.F2.Prove.F11.Dgen.REd
