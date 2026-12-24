import ConLecheX86.F2.Prove.F11.Nest.ContKey
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Nest.CycleWarg
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.ContKey
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest

variable [XHost] (T : TierI)

omit [XHost] in
/-- An F11 call's geometry composes. -/
theorem igeom_trans {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-- The room's access facts at a higher top. -/
theorem roomAcc_mono {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

/-- The four written slots, at the frame's base `b`, folded back into the frame's 40 local bytes in front of
the rest `X` of an assertion. -/
theorem fold_slots {L Q X : SepProp} {b w0 w1 w2 w3 : BitVec 64}
    (h : L ⊢ ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗
      memRegion (b + 32#64) 8) ∗ X)
    (h2 : memRegion b 40 ∗ X ⊢ Q) : L ⊢ Q :=
  SepProp.entails_trans h (SepProp.entails_trans (sepConj_mono_left slots_join) h2)

omit [XHost] in
theorem lsLen_isSome_ext {st st' : ConLecheX86.Model.Store} (hx : st.Ext st') {h : Handle}
    (hs : (st.lsLen? h).isSome) : (st'.lsLen? h).isSome := by
  unfold ConLecheX86.Model.Store.lsLen? at hs ⊢
  cases hv : st.viewLs? h with
  | none => rw [hv] at hs; simp at hs
  | some v => rw [hx.viewLs? hv]; rfl

set_option maxHeartbeats 8000000 in
/-- **`ib_nest_cont_key__new`**: the six register moves out of the frame's slots and the call of
`ib_nest_cont_new`, then the epilogue's cut.  What the callee asks of its caller beyond the cut's own facts -
the instantiation's type and the KEY's parameters live, the room's base and the NFS bound - the cut carries in
`Fix` (`cty`, `dsl`, `warg`). -/
theorem r_new {k : Nat} (hk : XInfixAt keyCode k) {nd ndN : Nat} (hnd : 72 ≤ nd)
    (hndN : ndN + 80 ≤ cStackSlack) (P : IArgs T NKA → Prop)
    (hcn : (restrictC (ncnC T ndN) P).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new"))
    (x : IArgs T NKA) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) (w0 w1 w2 w3 : BitVec 64)
    (hP : P { x with σ := σ', x := x', φ := φ', rt := rt' }) :
    (cuts2 T nd x R ra t).Region ((nckC T nd).Outcome 0 x R ra t) (.new σ' x' φ' rt' w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, hbx, h13, h14, h15, hdf, hkept⟩, ⟨hw0, hw1, hw2, hw3⟩,
    ⟨hrun, hrep, hgeo, hkacc, hext, hφle, hext_pk, hrtle, hroom, hnenv⟩, hfix⟩ := hpre
  have htl := t.regs.rsp.toBitVec.isLt
  have hslack : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hfix.slack
  have hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := hfix.guard
  have h72 : x.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hslack; lia
  have hb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 72#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr, -⟩ : StackAt 72 t.regs.rsp.toBitVec := hfix.area.guard h72
  rw [hb, show s.regs.rbp.toBitVec + 72#64 - BitVec.ofNat 64 72 = s.regs.rbp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr
  have hr0 : RdOK s.regs.rbp.toBitVec 8 := fun j hj => hsr j (by lia)
  have hr8 : RdOK (s.regs.rbp.toBitVec + 8#64) 8 := hsr.sub 8 8 (by lia)
  have hr16 : RdOK (s.regs.rbp.toBitVec + 16#64) 8 := hsr.sub 16 8 (by lia)
  have hr24 : RdOK (s.regs.rbp.toBitVec + 24#64) 8 := hsr.sub 24 8 (by lia)
  have e72 : t.regs.rsp.toBitVec - 72#64 = s.regs.rbp.toBitVec := hbp.symm
  have e64 : t.regs.rsp.toBitVec - 64#64 = s.regs.rbp.toBitVec + 8#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rbp.toBitVec + 16#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rbp.toBitVec + 24#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rbp.toBitVec + 32#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have eM : memRegion x.lo ((t.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat) =
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) := by rw [hsp]
  refine ContKey.wpS_ent (P' := (s.regs.rbp.toBitVec ↦₆₄ w0) ∗ ((s.regs.rbp.toBitVec + 8#64) ↦₆₄ w1) ∗
      ((s.regs.rbp.toBitVec + 16#64) ↦₆₄ w2) ∗ ((s.regs.rbp.toBitVec + 24#64) ↦₆₄ w3) ∗
      KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗
      ((NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ KeyPRO x.a.K x.a.key x.a.nPc) ∗
        NsCells x.a.C x.a.ns) ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion (s.regs.rbp.toBitVec + 32#64) 8 ∗ Spare T x rt' ∗ R)) ?_ ?_
  · simp only [NewMem, NewFrame, nkSig]
    rw [eM, e72, e64, e56, e48, e40]
    xent
  xrun hk
  refine wpS_callKWC T (F := (s.regs.rbp.toBitVec ↦₆₄ w0) ∗ ((s.regs.rbp.toBitVec + 8#64) ↦₆₄ w1) ∗
      ((s.regs.rbp.toBitVec + 16#64) ↦₆₄ w2) ∗ ((s.regs.rbp.toBitVec + 24#64) ↦₆₄ w3) ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      memRegion (s.regs.rbp.toBitVec + 32#64) 8 ∗ Spare T x rt' ∗ R)
    (by xtgt) (ibKWC_warg T hcn) ({ x with σ := σ', x := x', φ := φ', rt := rt' } : IArgs T NKA)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt nkSig
    dsimp only
    xent
  case h14 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact hfix.S
  case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hfix.B
  case hregs =>
    exact ⟨hbx, hw0, hw1, hw2, h13, hw3, LiveE.ext hext hfix.cty,
      fun h hh => LiveE.ext hext (hfix.dsl h hh), IsNameN.ext hext hfix.kst.1, hfix.kst.2.1,
      lsLen_isSome_ext hext hfix.kst.2.2.1, hfix.kst.2.2.2.1, hfix.kst.2.2.2.2.1,
      Replace.FvMapOK.mono hext hfix.kst.2.2.2.2.2.1, Leaf.LiveL.ext hext hfix.kst.2.2.2.2.2.2⟩
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφle hfix.top
  case hlo => exact hslack
  case hneed =>
    show x.lo.toNat + ndN + 8 ≤ s.regs.rsp.toBitVec.toNat
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    unfold cStackSlack at hslack hndN; lia
  case hroom => exact hroom
  case hw => exact ⟨⟨hfix.warg.1, hfix.warg.2.mono hrtle⟩, hP⟩
  case hacc => exact hkacc
  case hracc => exact roomAcc_mono hfix.racc hrtle hroom.le2
  case hxacc => exact hfix.nsacc
  case harea =>
    have hA : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 80) :=
      hfix.area.below (n := 80) (by unfold cStackSlack at hslack; lia)
    show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
    rwa [hsp, show t.regs.rsp.toBitVec - 72#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 80 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hal =>
    have hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hfix.al
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of (T := T) (sig := nkSig nd)
      (m := fun y fe => @nestContKeyF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.kb y.key.cname y.key.lvls
        y.key.ds y.nPc y.cty y.ns)
      (a := x) hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s3 v σ3 x3 φ3 rt3 hm3 hres3 hrep3 hgeo3 hacc3 hext3 hφ3 hext3_pk hrt3 hroom3 henv3
    xrun hk
    xcut (.ret v σ3 x3 φ3 rt3)
    · exact ⟨⟨hsp, hbp, hres3, h14, h15, rfl, hkept⟩,
        ⟨hrun.trans hm3, hrep3, igeom_trans T hgeo hgeo3, hacc3, hext.trans hext3, Nat.le_trans hφ3 hφle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext3 hext_pk hext3_pk),
          Nat.le_trans hrtle hrt3, hroom3, henv3.trans hnenv⟩, hfix⟩
    ·
      refine SepProp.Satisfies.drop_left (P := KeyRO x.a.K x.a.key) (SepProp.Satisfies.mono ?_ hm)
      refine SepProp.entails_trans ?_
        (retMem_absorb T nd x t ra R v x3 φ3 rt3 (KeyRO x.a.K x.a.key) hrtle hrt3)
      delta IAt nkSig
      dsimp only
      simp only [FrameCells, Spare]
      rw [hsp, ← hbp]
      exact fold_slots (b := s.regs.rbp.toBitVec) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3)
        (by xent) (by xent)

end ConLecheX86.F2.Prove.F11.Nest.ContKey
