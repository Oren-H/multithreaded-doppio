import ConLecheX86.F2.Prove.F11.G4.Part144.RecTysOkRange
import ConLecheX86.Prove.F11.G4.LsDecNs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.Code.P5GenRecTy
import ConLecheX86.F2.Prove.F11.G4.Code.P5RecTysOk
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P5Bridge
import ConLecheX86.F2.Prove.F11.G4.P5Grt
import ConLecheX86.F2.Prove.F11.G4.P5GrtEntry
import ConLecheX86.F2.Prove.F11.G4.P5GrtModel
import ConLecheX86.F2.Prove.F11.G4.P5GrtRuns
import ConLecheX86.F2.Prove.F11.G4.P5GrtTailWIP
import ConLecheX86.F2.Prove.F11.G4.P5Lend
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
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
import ConLecheX86.F2.Prove.F11.G2.AbsSorts
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Model.Ind ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Loop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

open ConLecheX86.F2.Prove.F11.G4.P5 ConLecheX86.F2.Prove.F11.G4.Part144.Rto
open ConLecheX86.Prove.F11.G4.P5 (RtoA rtoSig CvgRep RsMiRp GrtA grtSig)
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.P5.CodeRto (code)
open ConLecheX86.Prove.F11.G4T.MajorNfs (wpS_sat_ex wpS_sat_pure wpS_sat_conv end_any' callEntry_r14' ent_conv)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdCellsRO RdFits slotArrRO)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

variable [XHost] (T : TierI)

omit [XHost] in
/-- `>>> 0` is the identity. -/
theorem shr0 (x : BitVec 64) : x >>> 0 = x := by simp

omit [XHost] in
/-- **The rule-prefix and major-index tests** (`cmpq` on the 64-bit sums of 32-bit fields). -/
theorem rp_ok {rw1 gw0 tm1 : BitVec 64} {ns nP rP mI nIdx : Nat} (hns : ns < 2 ^ 32)
    (h1 : BitVec.setWidth 64 (BitVec.setWidth 32 (rw1 >>> 32)) =
      BitVec.setWidth 64 (BitVec.ofNat 32 ns) + BitVec.setWidth 64 (BitVec.setWidth 32 (gw0 >>> 0)))
    (h2 : BitVec.setWidth 64 (BitVec.setWidth 32 (rw1 >>> 0)) =
      BitVec.setWidth 64 (BitVec.setWidth 32 (rw1 >>> 32)) + BitVec.setWidth 64 (BitVec.setWidth 32 (tm1 >>> 32)))
    (hnp : (BitVec.setWidth 32 gw0).toNat = nP) (hrp : (BitVec.setWidth 32 (rw1 >>> 32)).toNat = rP)
    (hmi : (BitVec.setWidth 32 rw1).toNat = mI) (hni : (BitVec.setWidth 32 (tm1 >>> 32)).toNat = nIdx) :
    (rP == nP + ns && mI == rP + nIdx) = true := by
  simp only [shr0] at h1 h2
  generalize BitVec.setWidth 32 (rw1 >>> 32) = X at h1 h2 hrp
  generalize BitVec.setWidth 32 gw0 = Y at h1 hnp
  generalize BitVec.setWidth 32 rw1 = Z at h2 hmi
  generalize BitVec.setWidth 32 (tm1 >>> 32) = W at h2 hni
  have bX := X.isLt
  have bY := Y.isLt
  have bZ := Z.isLt
  have bW := W.isLt
  have h1' := congrArg BitVec.toNat h1
  have h2' := congrArg BitVec.toNat h2
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1' h2'
  simp only [Bool.and_eq_true, beq_iff_eq]
  lia

omit [XHost] in
theorem sw_sw (x : BitVec 32) : (BitVec.setWidth 32 (BitVec.setWidth 64 x)).toNat = x.toNat := by
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  lia

omit [XHost] in
theorem r9_some {M : TargetMajor} {tm : List (BitVec 64)} {k : Nat} (hM : TmMember M tm)
    (hne : (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0) == 4294967295#32) = false) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0)))).toNat =
      M.member.getD k := by
  rw [sw_sw]
  simp only [shr0] at hne ⊢
  unfold TmMember lo32 at hM
  rcases hm : M.member with _ | j
  · rw [hm] at hM
    simp only at hM
    rw [hM] at hne
    simp at hne
  · rw [hm] at hM
    simp only at hM
    simp only [Option.getD_some]
    exact hM.2

omit [XHost] in
theorem r9_none {M : TargetMajor} {tm : List (BitVec 64)} {h0 : BitVec 64} {k : Nat} (hM : TmMember M tm)
    (hq : BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0) = 4294967295#32) (hk : (BitVec.setWidth 32 h0).toNat = k) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (h0 >>> 0)))).toNat = M.member.getD k := by
  rw [sw_sw, shr0, hk]
  simp only [shr0] at hq
  unfold TmMember lo32 at hM
  rcases hm : M.member with _ | j
  · rfl
  · rw [hm] at hM
    simp only at hM
    exact absurd hq hM.1

omit [XHost] in
theorem tgt_ok {w9 w : BitVec 64} {tg m : Nat} (h9 : (BitVec.setWidth 32 w9).toNat = m)
    (heq : BitVec.setWidth 32 w9 = BitVec.setWidth 32 (w >>> 0)) (ht : (BitVec.setWidth 32 w).toNat = tg) :
    (tg == m) = true := by
  rw [shr0] at heq
  rw [← ht, ← heq, h9]
  simp

omit [XHost] in
theorem exitS_conv {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {P P' : SepProp}
    (he : P ⊢ P') (h : ExitS E a s (SepProp.Satisfies P')) : ExitS E a s (SepProp.Satisfies P) :=
  fun m hm => h m (SepProp.Satisfies.mono he hm)

omit [XHost] in
theorem exitS_pure {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {φ : Prop} {P P' : SepProp}
    (he : P ⊢ ⌜φ⌝ ∗ P') (h : φ → ExitS E a s (SepProp.Satisfies P')) : ExitS E a s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
theorem exitS_ex {α : Sort _} {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {P : SepProp}
    {X : α → SepProp} (he : P ⊢ ∃∗ x, X x) (h : ∀ x, ExitS E a s (SepProp.Satisfies (X x))) :
    ExitS E a s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

/-- **G closed again around the TMAJ of class `c`**, from the pieces the loop's reads opened (the TMAJ at the
address `A` the text forms, the RD's four cells written out). -/
theorem gro_fold {G : BitVec 64} {g : ClassGen} {q : GGhost} {c : Nat} (hc : c < g.cls.length)
    {tm : List (BitVec 64)} {A : BitVec 64} (hA : gMS q.gw + BitVec.ofNat 64 (64 * c) = A)
    (hTm : TmOK g.cls[c] tm) (hTrd : RdOK A 64)
    (hp : GOK g q.gw ∧ RdOK G 64 ∧ q.rd.slots = g.slots ∧ RdFits q.rd q.Ps ∧ RdOK (gRD q.gw) 24 ∧
      RdOK q.SA (24 * q.rd.slots.length)) :
    ((A ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) g.cls[c].ds ∗ HsRO (tmPfvs tm) g.cls[c].pfvs ∗
      CsRO (tmCtors tm) g.cls[c].ctors ∗ NfsTblRO (tmNfs tm) g.cls[c].nfs ∗ (G ↦₆₄ᵣ* q.gw) ∗
      HsRO (gParams q.gw) g.params ∗ msRO (gMS q.gw) (g.cls.take c) ∗
      msRO (gMS q.gw + BitVec.ofNat 64 (64 * (c + 1))) (g.cls.drop (c + 1)) ∗ HsRO (gFormers q.gw) g.formerTys ∗
      (((gRD q.gw ↦₃₂ᵣ BitVec.ofNat 32 q.rd.slots.length) ∗
        ((gRD q.gw + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 g.cls.length) ∗ ((gRD q.gw + 8#64) ↦₆₄ᵣ q.SA) ∗
        ((gRD q.gw + 16#64) ↦₆₄ᵣ q.RC)) ∗ slotArrRO q.SA q.rd.slots q.Ps) ∗
      CtorsRO (gCtors q.gw) g.ctors ∗ HsRO (gPre q.gw) g.pre) ⊢ GRO G g q := by
  subst hA
  rw [gro_tmaj_split hc]
  unfold groTmajHole TmajRO TmajROw
  simp only [RdRO, RdCellsRO, sepExists_sepConj_left]
  refine Entails.sepExists_right tm ?_
  rw [pure_sepConj_of_true (And.intro hTm hTrd), pure_sepConj_of_true hp]
  xent

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_loop_of {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd nc : Nat) (hnc : nc + 80 ≤ nd)
    (hgrt : (grtC T nc).Meets 0 (Kraken.Labels.label! "ib_class_gen_rec_ty"))
    (hef : (envFindK T nc).Meets 0 (Kraken.Labels.label! "env_find"))
    (hls : (litShapeK T nc).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hnn : (nameNodupIC T nc).Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hlb : (hasLooseBVarInK T nc).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (a : IArgs T RtoA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : Gh T) :
    (cuts T mode nd a R ra t).Region ((rtoC T mode nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hi, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
    ⟨hcwl, hcvg, hvlive, hrep, hgeo, hka, hext, hφ, hext_pk, hrt16, hroom⟩, hdone⟩ := hpre
  obtain ⟨-, -, hregs, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, -, hhl, hK, hNR, hrsc, htgt, hmirp, hlen3, hc1, hglive, hlive, htopB, hpreB⟩ := id hregs
  obtain ⟨-, hra, ⟨hrh, hrr, hrb⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 144) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by lia)
  rw [hts] at hsr hsw
  simp only [LoopMem, FrameCells, ArgCells, CvgCells, rtoSig]
  xrunH hk
  case h.hf =>
    rename_i hnz
    have hne : (s.regs.rbp.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.rbp.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hlt : g.i < a.a.p.recs.length := by lia
    have hcl : g.i < a.a.q.rd.recCls.length := by lia
    have hcc : a.a.q.rd.recCls[g.i] < a.a.g.cls.length := hc1 _ (List.getElem_mem hcl)
    rw [gro_tmaj_split hcc]
    refine wpS_sat_pure (by
      conv => lhs; simp only [groTmajHole, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hp1 => ?_)
    rw [P1.hsRO_eq a.a.q.RC a.a.q.rd.recCls]
    refine wpS_sat_pure (by
      conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hp2 => ?_)
    simp only [TmajRO, sepExists_sepConj_left, sepExists_sepConj_right]
    refine wpS_sat_ex (entails_refl _) (fun tm => ?_)
    simp only [TmajROw, sepConj_assoc, sepConj_pure_left_comm]
    refine wpS_sat_pure (entails_refl _) (fun hp3 => ?_)
    obtain ⟨hGOK, hGrd, hslots, hfits, hrdOK, hSArd⟩ := hp1
    obtain ⟨hcl32, hRCrd⟩ := hp2
    obtain ⟨hTm, hTrd⟩ := hp3
    have hu : (P1.u32l a.a.q.rd.recCls).length = a.a.q.rd.recCls.length := by simp [P1.u32l]
    have hci : g.i < (P1.u32l a.a.q.rd.recCls).length := by rw [hu]; exact hcl
    rw [F9.words32RO_split a.a.q.RC _ g.i hci, F9.ofNat_mul4, ← h13]
    have hr13 : RdOK s.regs.r13.toBitVec 4 := by
      rw [h13]; exact hRCrd.sub _ _ (by lia)
    have hgw4 : 4 < a.a.q.gw.length := by rw [hGOK.len]; decide
    have html : tm.length = 8 := hTm.len
    have hhl8 : 8 < a.a.hdr.length := by rw [hhl]; decide
    have hc32 : a.a.q.rd.recCls[g.i] < 2 ^ 32 := hcl32 _ (List.getElem_mem hcl)
    have hv : (P1.u32l a.a.q.rd.recCls).getD g.i 0#32 = BitVec.ofNat 32 a.a.q.rd.recCls[g.i] := by
      simp [P1.u32l, List.getD_eq_getElem?_getD, hcl]
    have haddr : gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.q.rd.recCls[g.i]) =
        a.a.q.gw.getD 2 0#64 + BitVec.setWidth 64 ((P1.u32l a.a.q.rd.recCls).getD g.i 0#32) * 64#64 := by
      rw [hv]
      show a.a.q.gw.getD 2 0#64 + _ = _
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      lia
    rw [haddr] at hTrd
    rw [haddr]
    have hrsl : a.a.rs.length = 6 * a.a.p.recs.length := hrsc.1
    have h6i : 6 * g.i ≤ a.a.rs.length := by lia
    rw [← rs_join (shRecs a.a.hdr) a.a.rs g.i h6i, ← hrbx]
    have hrd : RdOK s.regs.rbx.toBitVec (8 * (a.a.rs.drop (6 * g.i)).length) := by
      rw [hrbx, List.length_drop]; exact hrr.sub _ _ (by lia)
    have hl6 : 6 ≤ (a.a.rs.drop (6 * g.i)).length := by rw [List.length_drop]; lia
    simp only [RdRO, RdCellsRO]
    have hrdOK' : RdOK (a.a.q.gw.getD 4 0#64) 24 := hrdOK
    have hRCf : ((a.a.q.RC ↦₃₂ᵣ* (P1.u32l a.a.q.rd.recCls).take g.i) ∗
        (s.regs.r13.toBitVec ↦₃₂ᵣ (P1.u32l a.a.q.rd.recCls).getD g.i 0#32) ∗
        ((s.regs.r13.toBitVec + 4#64) ↦₃₂ᵣ* (P1.u32l a.a.q.rd.recCls).drop (g.i + 1))) ⊢
        HsRO a.a.q.RC a.a.q.rd.recCls := by
      rw [P1.hsRO_eq, pure_sepConj_of_true (And.intro hcl32 hRCrd), F9.words32RO_split a.a.q.RC _ g.i hci,
        F9.ofNat_mul4, ← h13]
      exact entails_refl _
    have hRSf : ((shRecs a.a.hdr ↦₆₄ᵣ* a.a.rs.take (6 * g.i)) ∗ (s.regs.rbx.toBitVec ↦₆₄ᵣ* a.a.rs.drop (6 * g.i))) ⊢
        (shRecs a.a.hdr ↦₆₄ᵣ* a.a.rs) := by
      rw [hrbx, rs_join _ _ _ h6i]
      exact entails_refl _
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 80) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    have htg : (BitVec.setWidth 32 ((a.a.rs.drop (6 * g.i)).getD 2 0#64)).toNat = (a.a.p.recs[g.i]).tgt := by
      rw [getD_drop']; exact htgt.2 g.i hlt
    have htail : ∀ (w9 : BitVec 64) (fl : StatusFlags),
        (BitVec.setWidth 32 w9).toNat = (a.a.g.cls[a.a.q.rd.recCls[g.i]]).member.getD a.a.p.k →
        ExitS (fun a_1 s' => Runs a_1 s' ((cuts T mode nd a R ra t).Tgt ((rtoC T mode nd).Outcome 0 a R ra t)
            (2 * (a.a.p.recs.length - g.i))))
          (Kraken.Labels.label! "ib_class_rec_tys_ok__tgt")
          { s with
            regs := { s.regs with
              rax := { toBitVec := BitVec.setWidth 64 ((P1.u32l a.a.q.rd.recCls).getD g.i 0#32) },
              rcx := { toBitVec := a.a.G }, rdx := { toBitVec := a.a.q.gw.getD 2 0#64 },
              r8 := { toBitVec := a.a.q.gw.getD 2 0#64 +
                BitVec.setWidth 64 ((P1.u32l a.a.q.rd.recCls).getD g.i 0#32) * 64#64 },
              r9 := { toBitVec := w9 } },
            status := fl }
          (SepProp.Satisfies (LoopMem T a R ra t s g)) := by
      intro w9 fl hr9
      simp only [LoopMem, FrameCells, ArgCells, CvgCells, rtoSig]
      rw [gro_tmaj_split hcc]
      refine exitS_pure (by
        conv => lhs; simp only [groTmajHole, sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun _ => ?_)
      simp only [TmajRO, sepExists_sepConj_left, sepExists_sepConj_right]
      refine exitS_ex (entails_refl _) (fun tm' => ?_)
      simp only [TmajROw, sepConj_assoc, sepConj_pure_left_comm]
      refine exitS_pure (entails_refl _) (fun hp3' => ?_)
      obtain ⟨hTm', hTrd'⟩ := hp3'
      have html' : tm'.length = 8 := hTm'.len
      rw [haddr] at hTrd'
      rw [haddr, ← rs_join (shRecs a.a.hdr) a.a.rs g.i h6i, ← hrbx]
      simp only [RdRO, RdCellsRO]
      have E1 := fun (_ : Unit) => (⟨⟨hnc, htsp, hrbx, hi, h12, h13, h14, h15, hdf⟩, ⟨hS, hB, hal, hs0, hcwl, hφ,
          hrt16, hφt, hlim⟩, ⟨hneed, hhl, hlen3, htopB, hneed', hs72, hts, hnz, hne⟩, ⟨hpos, hslots, hrsl⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _) ∧ (_ ∧ _ ∧ _))
      clear hnc htsp hrbx hi h12 h13 h14 h15 hdf hS hB hal hs0 hcwl hφ hrt16 hφt hlim hneed hhl hlen3 htopB hneed'
        hs72 hts hnz hne hpos hslots hrsl
      xrunH hk
      all_goals obtain ⟨⟨hnc, htsp, hrbx, hi, h12, h13, h14, h15, hdf⟩, ⟨hS, hB, hal, hs0, hcwl, hφ, hrt16, hφt,
                  hlim⟩, ⟨hneed, hhl, hlen3, htopB, hneed', hs72, hts, hnz, hne⟩, ⟨hpos, hslots, hrsl⟩⟩ := E1 ()
      all_goals first
        | (xend; exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept (end_any' hm (by xent)))
        | skip
      have h1 : ((a.a.p.recs[g.i]).tgt == (a.a.g.cls[a.a.q.rd.recCls[g.i]]).member.getD a.a.p.k) = true := by
        first
          | exact tgt_ok hr9 (by assumption) htg
          | exact tgt_ok' hr9 (by assumption) htg
      have h2 : ((a.a.p.recs[g.i]).rP == a.a.g.nP + a.a.g.slots.length &&
          (a.a.p.recs[g.i]).mI == (a.a.p.recs[g.i]).rP + (a.a.g.cls[a.a.q.rd.recCls[g.i]]).nIdx) = true := by
        rw [← hslots]
        refine rp_ok hfits.2.1 (by assumption) (by assumption) hGOK.np ?_ ?_ hTm'.nidx
        · rw [getD_drop']; exact (hmirp.2 g.i hlt).2
        · rw [getD_drop']; exact (hmirp.2 g.i hlt).1
      refine wpS_sat_conv (ent_conv (by xent)
        (gro_fold hcc haddr hTm' hTrd' ⟨hGOK, hGrd, hslots, hfits, hrdOK, hSArd⟩)) ?_
      xcallI hgrt with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
          ⟨a.a.G, a.a.g, a.a.q, a.a.q.rd.recCls[g.i]⟩⟩ : IArgs T GrtA) (frame := F1)
      case hmem =>
        delta IAt grtSig
        dsimp only
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs =>
        refine ⟨rfl, ?_, hcc, hglive.ext hext, hpreB _ (List.getElem_mem hcl)⟩
        show (BitVec.setWidth 64 ((P1.u32l a.a.q.rd.recCls).getD g.i 0#32)).toNat = a.a.q.rd.recCls[g.i]
        rw [hv, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        lia
      case hrep => exact hrep
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + (nc + 64) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroom
      case hacc => exact hka
      case hracc => exact hra.mono (show a.rt.toNat ≤ g.rt.toNat by lia) hroom.le2
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact end_any' hm' (by xent)
      case hret =>
        intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
        dsimp only at hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
        delta IAt grtSig
        dsimp only
        simp only [grtSig] at hres1 hrep1
        rcases v with _ | gty
        · have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hres1
          xrunH hk
          all_goals first
            | (xend; exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
                (end_any' hm (by xent)))
            | skip
          all_goals (exfalso; have hne : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
                     rw [h0] at hne; simp at hne)
        · obtain ⟨hgt, hgl⟩ := hres1
          have hgt' : s1.regs.rax.toBitVec.toNat = gty := hgt
          have hext1' : a.σ.store.Ext σ1.store := ConLecheX86.Model.Store.Ext.trans hext hext1
          have hext1'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
          have hka1' : KAcc T.V a.S a.B x1 := hka1
          xrunH hk
          all_goals first
            | (xend; exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
                (end_any' hm (by xent)))
            | skip
          xcallK hef with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨(a.a.p.recs[g.i]).cvR.name⟩⟩ :
            KArgs T.V NmA) (frame := F2)
          case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
          case h14 => first | exact hS | (rw [h14]; exact hS)
          case h15 => first | exact hB | (rw [h15]; exact hB)
          case hregs =>
            refine ⟨?_, Leaf.LiveNm.ext hext1' (hlive _ (List.getElem_mem hlt)).2.1⟩
            show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * g.i) a.a.rs).getD 0 0#64 >>> 0))).toNat = _
            rw [shr0, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), getD_drop',
              Nat.add_zero]
            exact (hrsc.2 g.i hlt).1
          case hrep => exact hrep1
          case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
          case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
          case hlo => exact hlim
          case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hacc => exact hka1'
          case hxacc => trivial
          case harea => exact harea'
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14
            · rw [F7.callEntry_r15]; exact h15
            · exact end_any' hm' (by xent)
          case hret =>
            intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
            delta ConLecheX86.F2.Prove.F7.KAt
            dsimp only
            dsimp only at hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
            rcases v2 with _ | ci2
            case some =>
              have hnz : s2.regs.rax.toBitVec ≠ 0#64 := hres2
              have E4 := fun (_ : Unit) => (⟨⟨hnc, htsp, hrbx, hrbp, hi, h12, h13, h14, h15⟩, ⟨hdf, hS, hB, hal, hs0,
                  hcwl, hφ, hrt16, hφt⟩, ⟨hlim, hneed, hhl, hlen3, htopB, hneed', hs72, hts, hne⟩, ⟨hpos, hslots, hci,
                  hc32, hv, haddr, hrsl⟩⟩ :
                  (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
                  _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
              clear hnc htsp hrbx hrbp hi h12 h13 h14 h15 hdf hS hB hal hs0 hcwl hφ hrt16 hφt hlim hneed hhl hlen3
                htopB hneed' hs72 hts hne hpos hslots hci hc32 hv haddr hrsl
              xrunH hk
              all_goals obtain ⟨⟨hnc, htsp, hrbx, hrbp, hi, h12, h13, h14, h15⟩, ⟨hdf, hS, hB, hal, hs0, hcwl, hφ,
                          hrt16, hφt⟩, ⟨hlim, hneed, hhl, hlen3, htopB, hneed', hs72, hts, hne⟩, ⟨hpos, hslots, hci,
                          hc32, hv, haddr, hrsl⟩⟩ := E4 ()
              all_goals first
                | (xend; exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
                    (end_any' hm (by xent)))
                | skip
            case none =>
            have h0 : s2.regs.rax.toBitVec = 0#64 := hres2
            have hext2' : a.σ.store.Ext σ2.store := ConLecheX86.Model.Store.Ext.trans hext1' hext2
            have hext2'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2 hext1'_pk hext2_pk)
            have hka2 : KAcc T.V a.S a.B x2 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1' hgeo2
            have hgt32 : gty < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hgl
            have hLL : a.a.b.LpsL ((a.a.rs.drop (6 * g.i)).getD 3 0#64) (a.a.p.recs[g.i]).cvR.lps := by
              rw [getD_drop']; exact (hrsc.2 g.i hlt).2.2
            obtain ⟨X, hk32, hx32, hRdL, hlend, hback⟩ := blk_lps hLL htopB hrb
            have hlend' : a.a.b.cells ⊢ a.a.b.cells ∗
                (LpsRO ((a.a.rs.drop (6 * g.i)).getD 3 0#64) (a.a.p.recs[g.i]).cvR.lps ∗ X) := by
              refine entails_trans hlend ?_
              rw [← sepConj_assoc (((a.a.rs.drop (6 * g.i)).getD 3 0#64) ↦₃₂ᵣ
                  BitVec.ofNat 32 (a.a.p.recs[g.i]).cvR.lps.length)
                (HsRO ((a.a.rs.drop (6 * g.i)).getD 3 0#64 + 4#64) (a.a.p.recs[g.i]).cvR.lps) X,
                lpsRO_of hk32 hx32 hRdL]
              exact entails_refl _
            refine wpS_sat_conv (ent_conv (by xent) hlend') ?_
            have E5 := fun (_ : Unit) => (⟨⟨hnc, htsp, hrbx, hrbp, hi, h12, h13, h14, h15⟩, ⟨hdf, hS, hB, hal, hs0,
                hcwl, hφ, hrt16, hφt⟩, ⟨hlim, hneed, hhl, hlen3, htopB, hneed', hs72, hts, hnz⟩, ⟨hne, hpos, hslots,
                hci, hc32, hv, haddr, hrsl⟩⟩ :
                (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
                ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
            clear hnc htsp hrbx hrbp hi h12 h13 h14 h15 hdf hS hB hal hs0 hcwl hφ hrt16 hφt hlim hneed hhl hlen3 htopB
              hneed' hs72 hts hnz hne hpos hslots hci hc32 hv haddr hrsl
            xrunH hk
            all_goals obtain ⟨⟨hnc, htsp, hrbx, hrbp, hi, h12, h13, h14, h15⟩, ⟨hdf, hS, hB, hal, hs0, hcwl, hφ,
                        hrt16, hφt⟩, ⟨hlim, hneed, hhl, hlen3, htopB, hneed', hs72, hts, hnz⟩, ⟨hne, hpos, hslots,
                        hci, hc32, hv, haddr, hrsl⟩⟩ := E5 ()
            all_goals first
              | (xend; exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
                  (end_any' hm (by xent)))
              | skip
            xcallK hls with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim,
                ⟨(a.a.p.recs[g.i]).cvR.name, (a.a.rs.drop (6 * g.i)).getD 3 0#64, (a.a.p.recs[g.i]).cvR.lps, gty⟩⟩ :
              KArgs T.V LsA) (frame := F3)
            case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
            case h14 => first | exact hS | (rw [h14]; exact hS)
            case h15 => first | exact hB | (rw [h15]; exact hB)
            case hregs =>
              refine ⟨?_, rfl, ?_, Leaf.LiveNm.ext hext2' (hlive _ (List.getElem_mem hlt)).2.1, hgl.ext hext2,
                LsDecNs.decNs_rec_lps hlive hlt hext2'⟩
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * g.i) a.a.rs).getD 0 0#64 >>> 0))).toNat = _
                rw [shr0, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
                  getD_drop', Nat.add_zero]
                exact (hrsc.2 g.i hlt).1
              · have e1 : s1.regs.rax.toBitVec.toNat % 2 ^ 32 = gty := by
                  rw [hgt']; exact Nat.mod_eq_of_lt hgt32
                have e2 : gty % 2 ^ 64 = gty := Nat.mod_eq_of_lt (Nat.lt_trans hgt32 (by decide))
                first
                  | (show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = gty
                     rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, e1, e2])
                  | (show (BitVec.setWidth 64 (BitVec.setWidth 32 (s1.regs.rax.toBitVec >>> 0))).toNat = gty
                     rw [shr0, BitVec.toNat_setWidth, BitVec.toNat_setWidth, e1, e2])
            case hrep => exact hrep2
            case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
            case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
            case hlo => exact hlim
            case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
            case hacc => exact hka2
            case hxacc => trivial
            case harea => exact harea'
            case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s' hg' hm'
              refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
              · rw [F7.callEntry_r14]; exact h14
              · rw [F7.callEntry_r15]; exact h15
              · exact end_any' hm' (by xent)
            case hret =>
              intro s3 v3 σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
              delta ConLecheX86.F2.Prove.F7.KAt
              dsimp only
              dsimp only at hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
              rw [← lpsRO_of hk32 hx32 hRdL]
              have hka3 : KAcc T.V a.S a.B x3 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka2 hgeo3
              have hext3' : a.σ.store.Ext σ3.store := ConLecheX86.Model.Store.Ext.trans hext2' hext3
              have hext3'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2' hext3 hext2'_pk hext3_pk)
              have E6 := fun (_ : Unit) => (⟨⟨hnc, htsp, hrbx, hrbp, hi, h12, h13, h14, h15⟩, ⟨hdf, hS, hB, hal, hs0,
                  hcwl, hφ, hrt16, hφt⟩, ⟨hlim, hneed, hhl, hlen3, htopB, hneed', hs72, hts, hnz⟩, ⟨hne, hpos, hslots,
                  hci, hc32, hv, haddr, hrsl⟩⟩ :
                  (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
                  _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
              clear hnc htsp hrbx hrbp hi h12 h13 h14 h15 hdf hS hB hal hs0 hcwl hφ hrt16 hφt hlim hneed hhl hlen3
                htopB hneed' hs72 hts hnz hne hpos hslots hci hc32 hv haddr hrsl
              xrunH hk
              all_goals obtain ⟨⟨hnc, htsp, hrbx, hrbp, hi, h12, h13, h14, h15⟩, ⟨hdf, hS, hB, hal, hs0, hcwl, hφ,
                          hrt16, hφt⟩, ⟨hlim, hneed, hhl, hlen3, htopB, hneed', hs72, hts, hnz⟩, ⟨hne, hpos, hslots,
                          hci, hc32, hv, haddr, hrsl⟩⟩ := E6 ()
              all_goals first
                | (xend; exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.decline h14 h15 (by first | rfl | exact hdf) hkept
                    (end_any' hm (by xent)))
                | skip
              rcases hres3 with h0 | ⟨-, hlsok⟩
              ·
                exfalso
                have hb : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
                have h0' : s3.regs.rax.toBitVec.toNat = 0 := h0
                have e : s3.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0')
                rw [e] at hb
                simp at hb
              have hpair := Except.ok.inj hM3
              obtain rfl : v3 = _ := (congrArg Prod.fst hpair).symm
              obtain rfl : σ3 = σ2 := (congrArg Prod.snd hpair).symm
              have e3 : (BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.p.recs[g.i]).cvR.lps.length)).toNat =
                  (a.a.p.recs[g.i]).cvR.lps.length := by
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32]
                exact Nat.mod_eq_of_lt (Nat.lt_trans hk32 (by decide))
              xcallI hnn with (⟨a.S, a.B, a.fe, x3, σ3, φ3, a.lo, a.lim, a.rb, rt1, a.rl,
                  ⟨(a.a.rs.drop (6 * g.i)).getD 3 0#64 + 4#64, (a.a.p.recs[g.i]).cvR.lps⟩⟩ : IArgs T NnA)
                (frame := F4)
              case hmem =>
                delta IAt
                dsimp only
                xent
              case h14 => rw [h14]; exact hS
              case h15 => rw [h15]; exact hB
              case hregs =>
                refine ⟨rfl, ?_, hk32⟩
                first | exact e3 | (show _ = _; exact e3)
              case hrep => exact hrep3
              case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt)))
              case hlo => exact hlim
              case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
              case hroom => exact hroom1
              case hacc => exact hka3
              case hracc => exact hra.mono (show a.rt.toNat ≤ rt1.toNat by lia) hroom1.le2
              case hxacc => trivial
              case harea => exact harea'
              case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
              case hdf => first | rfl | exact hdf
              case hend =>
                intro ra' a' s' hg' hm'
                refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
                · rw [F7.callEntry_r14]; exact h14
                · rw [F7.callEntry_r15]; exact h15
                · exact end_any' hm' (by xent)
              case hret =>
                intro s4 v4 σ4 x4 φ4 rt4 hM4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4
                dsimp only at hM4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4
                delta IAt
                dsimp only
                have hM4' : (nameNodup (a.a.p.recs[g.i]).cvR.lps, σ3) = (v4, σ4) := by
                  first
                    | exact Except.ok.inj hM4
                    | (simp only [Pure.pure, StateT.pure, Except.pure] at hM4; exact Except.ok.inj hM4)
                obtain ⟨hv4, hσ4⟩ := Prod.mk.inj hM4'
                subst v4
                have hE4 : g.σ.store.Ext σ4.store := ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext1 hext2) hext3) hext4
                have hE4_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext1 hext2) hext3) hext4 (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans hext1 hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk) hext4_pk)
                have hlv4 : LiveE σ4.store gty := ((hgl.ext hext2).ext hext3).ext hext4
                obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hlv4
                obtain ⟨hb1, hb2, hb3⟩ := live_bounds hrep4.1 hv0
                have hlenA := hrep4.1.arena.len
                have hcap := hrep4.1.wf.cap_le
                have hj : s1.regs.rax.toBitVec.toNat + 3 ≤ x4.img.us.length := by rw [hgt']; exact hb2
                have e8 : s1.regs.rax.toBitVec.toNat * 4 % 18446744073709551616 / 4 = s1.regs.rax.toBitVec.toNat := by
                  lia
                have hidx : BitVec.toNat (s1.regs.rax.toBitVec * 4#64) / 4 = s1.regs.rax.toBitVec.toNat := by
                  rw [BitVec.toNat_mul]
                  first | exact e8 | (simp only [BitVec.toNat_ofNat]; lia)
                have hB15 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
                have hBr : RdOK s.regs.r15.toBitVec (4 * x4.img.us.length) := by
                  rw [hB15]; exact hka4.1.2.1
                have hSC : StoreCells2 a.B a.S x4.img = StoreCells2 s.regs.r15.toBitVec a.S x4.img := by rw [hB15]
                have hA : (a.rt + BitVec.ofNat 64 (16 * a.a.p.recs.length)).toNat =
                    a.rt.toNat + 16 * a.a.p.recs.length := by
                  have := g.rt.isLt
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
                have hjr : (memRegion (a.rt + BitVec.ofNat 64 (16 * a.a.p.recs.length))
                      (g.rt.toNat - (a.rt.toNat + 16 * a.a.p.recs.length)) ∗
                    memRegion g.rt (rt1.toNat - g.rt.toNat) ∗ memRegion rt1 (rt4.toNat - rt1.toNat)) ⊢
                    memRegion (a.rt + BitVec.ofNat 64 (16 * a.a.p.recs.length))
                      (rt4.toNat - (a.rt.toNat + 16 * a.a.p.recs.length)) := by
                  have hj1 := junk_join (a := a.rt + BitVec.ofNat 64 (16 * a.a.p.recs.length)) (b := g.rt) (c := rt1)
                    (by lia) (by lia)
                  have hj2 := junk_join (a := a.rt + BitVec.ofNat 64 (16 * a.a.p.recs.length)) (b := rt1) (c := rt4)
                    (by lia) (by lia)
                  rw [hA] at hj1 hj2
                  rw [← sepConj_assoc, hj1, hj2]
                  exact entails_refl _
                have hL4 : LoopModel T a ⟨g.i, σ4, x4, φ4, rt4, g.vs, g.cw⟩ :=
                  ⟨hcwl, hcvg, fun cv hcv => ⟨CVLive.ext hE4 (hvlive cv hcv).1, Leaf.LiveNm.ext hE4 (hvlive cv hcv).2.1,
                      fun n hy => Leaf.LiveNm.ext hE4 ((hvlive cv hcv).2.2 n hy)⟩,
                    hrep4, ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1)
                      (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2)) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3)) hgeo4,
                    hka4, ConLecheX86.Model.Store.Ext.trans hext3' hext4,
                    Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3' hext4 hext3'_pk hext4_pk),
                    by show a.rt.toNat + 16 * a.a.p.recs.length ≤ rt4.toNat; lia, hroom4⟩
                have hD4 : nameNodup (a.a.p.recs[g.i]).cvR.lps = true → DoneF T mode a
                    ⟨⟨g.i, σ4, x4, φ4, rt4, g.vs, g.cw⟩, a.a.p.recs[g.i], gty, s1.regs.rax.toBitVec,
                      hdrAt x4.img.us s1.regs.rax.toBitVec.toNat⟩ := by
                  intro hn σj hr
                  exact ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Done.step hlt hcl hdone (recTyOk_run (I := T.I) mode a.fe a.a.g a.a.p.k _ _ _ gty
                    (List.getElem?_eq_getElem hcc) h1 h2 hM1 hM2 hlsok hn (by rw [hσ4]; exact hr))
                refine wpS_sat_conv (ent_conv (by xent) hback) ?_
                refine wpS_sat_conv (ent_conv (by xent) hRSf) ?_
                refine wpS_sat_conv (ent_conv (by xent) hjr) ?_
                simp only [ConLecheX86.F2.Prove.F7.KCells]
                rw [hSC]
                simp only [StoreCells2]
                xrunH hk stops ["ib_class_rec_tys_ok__range"]
                all_goals first
                  | (xend; exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
                      (end_any' hm (by xent)))
                  | skip
                all_goals
                  have hn : nameNodup (a.a.p.recs[g.i]).cvR.lps = true := F7.resB_true hres4 (by assumption)
                ·
                  intro m hm'
                  refine Range.r_range T hk mode nd nc hnc hlb a R ra t
                    ⟨⟨g.i, σ4, x4, φ4, rt4, g.vs, g.cw⟩, a.a.p.recs[g.i], gty, s1.regs.rax.toBitVec,
                      hdrAt x4.img.us s1.regs.rax.toBitVec.toNat⟩ _ ?_ hL4 (hD4 hn) ?_
                    (by show hdrAt x4.img.us gty = hdrAt x4.img.us s1.regs.rax.toBitVec.toNat; rw [hgt'])
                    hgt' hgt32 ⟨hlt, rfl⟩ hlv4 ?_
                  · unfold LoopRegsM
                    refine ⟨?_, ?_, ?_, hi, ?_, ?_, ?_, ?_, ?_, ?_, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩
                    · first | exact htsp | (simp; exact htsp)
                    · first | exact hrbx | (simp; exact hrbx)
                    · first | exact hrbp | (simp; exact hrbp)
                    · first | exact h12 | (simp; exact h12)
                    · first | exact h13 | (simp; exact h13)
                    · first | exact h14 | (simp; exact h14)
                    · first | exact h15 | (simp; exact h15)
                    · first | rfl | exact hdf | simp [hdf]
                    · first | exact hkept | (simp; exact hkept)
                  · first
                      | (show BitVec.setWidth 64 (x4.img.us.getD (BitVec.toNat (s1.regs.rax.toBitVec * 4#64) / 4) 0#32) =
                          hdrAt x4.img.us s1.regs.rax.toBitVec.toNat
                         rw [hidx]; rfl)
                      | (simp only [hdrAt, hidx]; rfl)
                      | (simp only [hdrAt, hidx])
                  · simp only [FvMem, FrameCells, ArgCells, CvgCells, rtoSig, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
                    rw [hB15] at hm'
                    xsep hm'
                ·
                  have hz : BitVec.setWidth 32 (hdrAt x4.img.us gty) &&& 4294901760#32 = 0#32 := by
                    rw [← hgt']
                    have e : BitVec.setWidth 32 (hdrAt x4.img.us s1.regs.rax.toBitVec.toNat) =
                        x4.img.us.getD s1.regs.rax.toBitVec.toNat 0#32 := by
                      apply BitVec.eq_of_toNat_eq
                      simp only [hdrAt, BitVec.toNat_setWidth]
                      show (x4.img.us.getD s1.regs.rax.toBitVec.toNat 0#32).toNat % 2 ^ 64 % 2 ^ 32 =
                        (x4.img.us.getD s1.regs.rax.toBitVec.toNat 0#32).toNat
                      have := (x4.img.us.getD s1.regs.rax.toBitVec.toNat 0#32).isLt
                      lia
                    rw [e]
                    assumption
                  have hlbf4 := lbf_cut0 T hrep4.1.wf hlv4 (lbr_zero_of hrep4.1 hv0 hz)
                  xcut (.fv ⟨⟨g.i, σ4, x4, φ4, rt4, g.vs, g.cw⟩, a.a.p.recs[g.i], gty, s1.regs.rax.toBitVec,
                    hdrAt x4.img.us s1.regs.rax.toBitVec.toNat⟩)
                  · unfold FvRegs LoopRegsM
                    refine ⟨⟨?_, ?_, ?_, hi, ?_, ?_, ?_, ?_, ?_, ?_, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
                      hL4, hD4 hn, ?_,
                      (by first
                        | rfl
                        | (show hdrAt x4.img.us gty = hdrAt x4.img.us s1.regs.rax.toBitVec.toNat; rw [hgt'])),
                      hgt', hgt32, ⟨hlt, rfl⟩, hlv4, hlbf4⟩
                    · first | exact htsp | (simp; exact htsp)
                    · first | exact hrbx | (simp; exact hrbx)
                    · first | exact hrbp | (simp; exact hrbp)
                    · first | exact h12 | (simp; exact h12)
                    · first | exact h13 | (simp; exact h13)
                    · first | exact h14 | (simp; exact h14)
                    · first | exact h15 | (simp; exact h15)
                    · first | rfl | exact hdf | simp [hdf]
                    · first | exact hkept | (simp; exact hkept)
                    · first
                        | (show BitVec.setWidth 64 (x4.img.us.getD (BitVec.toNat (s1.regs.rax.toBitVec * 4#64) / 4) 0#32) =
                            hdrAt x4.img.us s1.regs.rax.toBitVec.toNat
                           rw [hidx]; rfl)
                        | (simp only [hdrAt, hidx]; rfl)
                        | rw [hidx]
                        | (simp only [hidx])
                  · simp only [FvMem, FrameCells, ArgCells, CvgCells, rtoSig, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
                    rw [hB15] at hm
                    xsep hm
                  · show 2 * (a.a.p.recs.length - g.i) - 1 < 2 * (a.a.p.recs.length - g.i)
                    lia
    have E8 := fun (_ : Unit) => (⟨⟨hnc, htsp, hrbx, hrbp, hi, h12, h13, h14, h15⟩, ⟨hdf, hS, hB, hal, hs0, hcwl, hφ,
        hrt16, hφt⟩, ⟨hlim, hneed, hhl, hlen3, htopB, hneed', hs72, hts, hnz⟩, ⟨hne, hpos, hslots, hci, hc32, hv,
        haddr, hrsl⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hnc htsp hrbx hrbp hi h12 h13 h14 h15 hdf hS hB hal hs0 hcwl hφ hrt16 hφt hlim hneed hhl hlen3 htopB hneed'
      hs72 hts hnz hne hpos hslots hci hc32 hv haddr hrsl
    xrunH hk stops ["ib_class_rec_tys_ok__tgt"]
    all_goals obtain ⟨⟨hnc, htsp, hrbx, hrbp, hi, h12, h13, h14, h15⟩, ⟨hdf, hS, hB, hal, hs0, hcwl, hφ, hrt16, hφt⟩,
                ⟨hlim, hneed, hhl, hlen3, htopB, hneed', hs72, hts, hnz⟩, ⟨hne, hpos, hslots, hci, hc32, hv, haddr,
                hrsl⟩⟩ := E8 ()
    all_goals
      first
        | have hr9 := r9_some (k := a.a.p.k) hTm.member (by assumption)
        | have hr9 := r9_none hTm.member (by assumption) hK
      refine exitS_conv (ent_conv (by xent)
        (gro_fold hcc haddr hTm hTrd ⟨hGOK, hGrd, hslots, hfits, hrdOK, hSArd⟩)) ?_
      refine exitS_conv (ent_conv (by xent) hRCf) ?_
      refine exitS_conv (ent_conv (by xent) hRSf) ?_
      refine exitS_conv ?_ (htail _ _ hr9)
      simp only [LoopMem, FrameCells, ArgCells, CvgCells, rtoSig]
      xent
  case ht =>
    rename_i hz
    have hz' : s.regs.rbp.toBitVec = 0#64 := by assumption
    have hiN : g.i = a.a.p.recs.length := by
      have : s.regs.rbp.toBitVec.toNat = 0 := by rw [hz']; rfl
      lia
    xend
    have hd' : Done T.I mode a.fe a.a.g a.a.p.k a.a.p.recs a.a.q.rd.recCls a.σ a.a.p.recs.length g.σ g.vs :=
      hiN ▸ hdone
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T g.vs g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Done.last hd', hvlive, hrep, hgeo, hka, hext, hφ, hext_pk, by lia, hroom⟩ ?_
    · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hc8 : 8 * g.cw.length = 16 * a.a.p.recs.length := by lia
    have h72 : a.lo.toNat + 72 ≤ (s.regs.rsp.toBitVec + 72#64).toNat := by rw [← htsp]; lia
    rw [htsp, frame9 h72]
    have e72 : s.regs.rsp.toBitVec + 72#64 - 72#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e64 : s.regs.rsp.toBitVec + 72#64 - 64#64 = s.regs.rsp.toBitVec + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e56 : s.regs.rsp.toBitVec + 72#64 - 56#64 = s.regs.rsp.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e48 : s.regs.rsp.toBitVec + 72#64 - 48#64 = s.regs.rsp.toBitVec + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e40 : s.regs.rsp.toBitVec + 72#64 - 40#64 = s.regs.rsp.toBitVec + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e32 : s.regs.rsp.toBitVec + 72#64 - 32#64 = s.regs.rsp.toBitVec + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e24 : s.regs.rsp.toBitVec + 72#64 - 24#64 = s.regs.rsp.toBitVec + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e16 : s.regs.rsp.toBitVec + 72#64 - 16#64 = s.regs.rsp.toBitVec + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e8 : s.regs.rsp.toBitVec + 72#64 - 8#64 = s.regs.rsp.toBitVec + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e72, e64, e56, e48, e40, e32, e24, e16, e8]
    simp only [rtoSig, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Satisfies.mono (Entails.sepExists_intro g.cw) ?_
    rw [pure_sepConj_of_true ⟨by first | rfl | simp, hcvg, by lia⟩, hc8]
    rw [hc8, Nat.sub_self, memRegion_zero] at hm
    xsep hm

end ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Loop
