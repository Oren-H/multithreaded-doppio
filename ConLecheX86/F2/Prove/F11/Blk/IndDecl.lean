import ConLecheX86.F2.Prove.F11.Blk.IndInstNewPremises
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Prove.F11.Blk.PartFound
import ConLecheX86.F2.Prove.F11.Blk.EnvGrowIGeom
import ConLecheX86.F2.Prove.F11.Drv.IndGlueFresh202
import ConLecheX86.F2.Copies.DKXF11
import ConLecheX86.F2.Prove.F11.Blk.IndDeclForms
import ConLecheX86.Prove.F11.Blk.WpSInv
import ConLecheX86.F2.Prove.F11.Blk.IndDeclModel
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.Blk.IndDeclCode
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F11.Blk.IndDeclRet3
import ConLecheX86.F2.Prove.F11.Blk.IndDeclRet224B
import ConLecheX86.F2.Prove.F11.Blk.IndDeclOvl112
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT456
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockStandsExt2
import ConLecheX86.Prove.Heap.RegainCbIC
import ConLecheX86.F2.Prove.F11.RoomFrame
import ConLecheX86.Prove.F11.RoomArm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.F2.Prove.Env.InstallQuotLem
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.IndDeclRet224
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT4
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT5
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT6
import ConLecheX86.F2.Prove.F11.Blk.IndDeclTail
import ConLecheX86.F2.Prove.F11.Blk.Install
import ConLecheX86.F2.Prove.F11.Blk.InstallFlagsX
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.InstallLemmas
import ConLecheX86.F2.Prove.F11.Blk.InstallLendF
import ConLecheX86.F2.Prove.F11.Blk.InstallView
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockBase2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCode2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCuts2
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockModel
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.EnvKeepRead
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.RoomLend
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLendW
import ConLecheX86.F2.Prove.F11.TierLendXW
import ConLecheX86.F2.Prove.F11.TierLendXWP
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Prove.F11.Blk.ElimLive110Rest
import ConLecheX86.F2.Prove.F11.Blk.RecsCv202
import ConLecheX86.F2.Prove.F11.Blk.RecsRules110
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Drv.TailFA
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode
import ConLecheX86.F2.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.F2.Prove.F11.Blk.IndDeclH56
import ConLecheX86.Prove.F11.Blk.FireNewInd
import ConLecheX86.F2.Prove.F11.Blk.IndDeclH56Hop2
import ConLecheX86.F2.Prove.F11.Blk.IndDeclH56Giveup
import ConLecheX86.F2.Prove.F11.Blk.IndDeclPay
import ConLecheX86.Prove.F11.Blk.IndDeclPaySpan
import ConLecheX86.F2.Prove.F11.Blk.RbRegion
import ConLecheX86.F2.Prove.F11.Blk.IndInstPremises
import ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc
import ConLecheX86.Tactic.XentU2
import ConLecheX86.F2.Prove.F11.Blk.RegainBelow
import ConLecheX86.F2.Prove.F11.Blk.RbOutTie
import ConLecheX86.Hand.F2.Prove.F11.Blk.ArmBridgeR
import ConLecheX86.Hand.F2.Prove.F11.Blk.IndDeclModelR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open_if_ns ConLecheX86.Prove.F9.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc declTag)

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

open ConLecheX86.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk.IndDeclCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2

variable [XHost] (A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR)

/-- **A return** of an arm: the model's `kind r σ = .ok ((), σ')` and a grown layout, the cells of the new state
and the stack area as at the entry, the frame `R`. -/
theorem kind_ret {tag : Nat} {x : ConLecheX86.Prove.F9.Decl.KArgs A.toIface} {R : SepProp} {ra : Int64}
    {t st : MachineData} {σ' : DS A.C} {g' : A.G}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : A.P.kind x.r x.σ = .ok ((), σ')) (hg : A.Grows x.σ x.g σ' g')
    (hmem : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((ACellsR A x.S x.B x.d σ' g' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (armCR A tag).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono ?_ hmem
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj]
  refine sepConj_mono_left ?_
  refine entails_trans ?_ (sepExists_intro (σ', g'))
  exact pure_intro ⟨hm, hg⟩

/-- **A give-up** of an arm, at one of the exits, reached with `r14 r15`, DF and `Kept` of the entry. -/
theorem kind_giveup {tag : Nat} {x : ConLecheX86.Prove.F9.Decl.KArgs A.toIface} {R : SepProp} {ra a : Int64}
    {t st : MachineData} {P : SepProp} (ha : GiveUp a)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hk : Kept t st)
    (hmem : st.dmem ⊨ P ∗ R) :
    (armCR A tag).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hk⟩, Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hmem⟩

local macro "xanyR159 " h:ident : tactic =>
  `(tactic| ((repeat (first
                | replace $h := Satisfies.mono (sepConj_mono_right (X86WP.Heap.restrictReg_le _ _ _)) $h
                | replace $h := F7.any_absorb $h)); exact $h))

omit [XHost] in
theorem EnvV.pushAll_wk : ∀ (L : List CInfoH) (V : EnvV), (ConLecheX86.Model.EnvV.pushAll L V).wk = V.wk
  | [], _ => rfl
  | _ :: L, V => by
    simp only [ConLecheX86.Model.EnvV.pushAll, EnvV.pushAll_wk L, ConLecheX86.Model.EnvV.push,
      ConLecheX86.Model.EnvV.pushOvl]

omit [XHost] in
theorem restrictReg_peel (b : BitVec 64) (n : Nat) (A B : SepProp) :
    X86WP.Heap.restrictReg b n (A ∗ B) ⊢ A ∗ X86WP.Heap.restrictReg b n B :=
  entails_trans (X86WP.Heap.restrictReg_sepConj b n A B)
    (sepConj_mono_left (X86WP.Heap.restrictReg_le b n A))

omit [XHost] in
/-- Eight factors out of a narrowed frame, the shape at hop 2: the SHAPE's cell and its two region tails, call
1's frozen signature and the arm's four stack slots come out; `F`, the DECL record and the caller's frame stay
in, which is what the regain at the return reads back (`arm_regain_restrict`'s narrowed factor). -/
theorem restrictReg_peel8 (b : BitVec 64) (n : Nat) (A1 A2 A3 A4 A5 A6 A7 A8 B : SepProp) :
    X86WP.Heap.restrictReg b n (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ B) ⊢
      A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ X86WP.Heap.restrictReg b n B := by
  iterate 8 refine entails_trans (restrictReg_peel _ _ _ _) (sepConj_mono_right ?_)
  exact entails_refl _

theorem ind_room_above {rt2 r1 r2 rt3 rt4 rl : BitVec 64} {Pq Pi G0 F : SepProp} {m : Mem 64}
    (h3 : rt2.toNat ≤ r1.toNat) (h4 : r1.toNat ≤ r2.toNat) (h5 : r2.toNat ≤ rt3.toNat)
    (h6 : rt3.toNat ≤ rt4.toNat) (hrl : rt4.toNat ≤ rl.toNat)
    (hnw : rt2.toNat + (rl.toNat - rt2.toNat) ≤ 2 ^ 64)
    (hPq : Pq ⊢ X86WP.Heap.RoomBytes r1 (r2.toNat - r1.toNat))
    (hPi : Pi ⊢ X86WP.Heap.RoomBytes rt3 (rt4.toNat - rt3.toNat))
    (hG0 : SepProp.NoRO G0)
    (h : m ⊨ (X86WP.Heap.RoomBytes rt2 (r1.toNat - rt2.toNat) ∗ Pq ∗
        X86WP.Heap.RoomBytes r2 (rt3.toNat - r2.toNat) ∗ Pi) ∗
      (G0 ∗ X86WP.Heap.restrictReg rt2 (rl.toNat - rt2.toNat) F)) :
    m ⊨ memRegion rt2 (rt4.toNat - rt2.toNat) ∗
      (G0 ∗ X86WP.Heap.restrictReg rt2 (rl.toNat - rt2.toNat) F) := by
  refine X86WP.Heap.arm_regain_restrict (P1 := SepProp.emp) (P2 := SepProp.emp)
    (rt1 := rt2) (rt2 := rt2) (Nat.le_refl _) (Nat.le_refl _) h3 h4 h5 h6 hrl hnw
    ?hP1 ?hP2 (entails_refl _) hPq (entails_refl _) hPi hG0 ?hsat
  case hP1 => rw [X86WP.Heap.roomBytes_empty]; exact entails_refl _
  case hP2 => rw [X86WP.Heap.roomBytes_empty]; exact entails_refl _
  case hsat =>
    refine Satisfies.mono (sepConj_mono_left ?_) h
    simp only [SepProp.emp_sepConj]
    exact entails_refl _

omit [XHost] in
theorem ind_carve {Rsp KC KW IbR Rec1 Pi1 Pi2 Pq Lo Res1 Res2 C1112 T1 T2 Sig Nar : SepProp} {e : Prop} :
    Rsp ∗ KC ∗ KW ∗ IbR ∗ (Rec1 ∗ (Pi1 ∗ Pi2 ∗ Pq) ∗ ⌜e⌝) ∗ Lo ∗ (Res1 ∗ Res2) ∗ C1112 ∗ T1 ∗ T2 ∗ Sig ∗
        Nar ⊢
      (Res1 ∗ Pq ∗ Res2 ∗ Pi1 ∗ Pi2) ∗
        (((Rec1 ∗ T1 ∗ T2) ∗ (Rsp ∗ KC ∗ KW ∗ IbR ∗ ⌜e⌝ ∗ Lo ∗ C1112 ∗ Sig)) ∗ Nar) := by
  xentU2

omit [XHost] in
/-- **A TRUE OR FALSE PURE FACTOR MAY BE DROPPED**, whatever it says: `⌜φ⌝ ∗ P` holds of a heap exactly when
`φ` holds and `P` holds of that same heap (`SepProp.pure_sepConj`), so the pure takes no cell with it and the
entailment needs no proof of `φ`.  Both directions of the frame's two pures are needed below. -/
theorem pure_drop {φ : Prop} {P : SepProp} : ⌜φ⌝ ∗ P ⊢ P := by
  intro h hh; rw [SepProp.pure_sepConj] at hh; exact hh.2

omit [XHost] in
theorem pure_drop_right {φ : Prop} {P : SepProp} : P ∗ ⌜φ⌝ ⊢ P := by
  rw [sepConj_comm]; exact pure_drop

omit [XHost] in
theorem ind_drop_pures {MR BB Rsp KC KW IbR Lo C F' : SepProp} {e f : Prop} :
    MR ∗ BB ∗ (Rsp ∗ KC ∗ KW ∗ IbR ∗ ⌜e⌝ ∗ Lo ∗ C ∗ ⌜f⌝) ∗ F' ⊢
      MR ∗ BB ∗ (Rsp ∗ KC ∗ KW ∗ IbR ∗ Lo ∗ C) ∗ F' :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (entails_trans pure_drop (sepConj_mono_right pure_drop_right))))))))

omit [XHost] in
theorem pure_at11 {φ : Prop} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 K : SepProp} :
    A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ ⌜φ⌝ ∗ K ⊢ ⌜φ⌝ ∗ SepProp.anyHeap := by
  intro h hh
  rw [SepProp.pure_sepConj]
  refine ⟨?_, trivial⟩
  simp only [SepProp.sepConj_assoc, sepConj_pure_left_comm] at hh
  rw [SepProp.pure_sepConj] at hh
  exact hh.1

omit [XHost] in
/-- The frame's fifth factor -- the records group -- carries hop 2's room-top equation `⌜rt₃ = rt''⌝` as its
own third component.  Same idiom as `pure_at11`: the normaliser floats every pure factor to the front, so one
proof serves whichever position the pure sits in. -/
theorem sat_pure_in5 {φ : Prop} {A1 A2 A3 A4 R1 P1 P2 P3 A6 A7 A8 A9 A10 K : SepProp} {m : Mem 64}
    (h : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ (R1 ∗ (P1 ∗ P2 ∗ P3) ∗ ⌜φ⌝) ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ K) : φ := by
  obtain ⟨hp, hh, -⟩ := h
  simp only [SepProp.sepConj_assoc, sepConj_pure_left_comm] at hh
  rw [SepProp.pure_sepConj] at hh
  exact hh.1

omit [XHost] in
/-- `pure_at11` against a memory: the same fact, as a proposition the leaf can use. -/
theorem sat_pure_at11 {φ : Prop} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 K : SepProp} {m : Mem 64}
    (h : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ ⌜φ⌝ ∗ K) : φ := by
  obtain ⟨hp, hh, -⟩ := h
  have h1 := pure_at11 hp hh
  rw [SepProp.pure_sepConj] at h1
  exact h1.1

omit [XHost] in
/-- Three 8-byte cells below `r` as one 24-byte region (the text's three pushes). -/
theorem region24 (r : BitVec 64) :
    memRegion (r - 24#64) 24 =
      memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (24 : Nat) = 8 + (8 + 8) from rfl, memRegion_split _ 8 _ (by decide),
    memRegion_split _ 8 8 (by decide)]
  have e1 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e2 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  rw [e1, e2]

omit [XHost] in
/-- The room's used part and its free part as one region (the W_IB reset at the entry gives the callees the
whole room from its base). -/
theorem room_join (rb rt rl : BitVec 64) (h1 : rb.toNat ≤ rt.toNat) (h2 : rt.toNat ≤ rl.toNat) :
    memRegion rb (rt.toNat - rb.toNat) ∗ memRegion rt (rl.toNat - rt.toNat) =
      memRegion rb (rl.toNat - rb.toNat) := by
  have e : rb + BitVec.ofNat 64 (rt.toNat - rb.toNat) = rt := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := rt.isLt; have := rb.isLt; omega
  rw [show rl.toNat - rb.toNat = (rt.toNat - rb.toNat) + (rl.toNat - rt.toNat) by omega,
    memRegion_split rb (rt.toNat - rb.toNat) (rl.toNat - rt.toNat) (by have := rl.isLt; omega), e]

/-- The room's access facts carry to a higher top: a callee that made records in `[rt, rt')` leaves the rest of
the room writable, and the three words are at fixed offsets. -/
theorem room_acc [XHost] {S rb rt rl : BitVec 64} (h1 : rb.toNat ≤ rt.toNat) (h2 : rt.toNat ≤ rl.toNat)
    (h : IbRoomAcc S rb rl) : IbRoomAcc S rt rl := by
  obtain ⟨h936, h944, h952, hroom⟩ := h
  refine ⟨h936, h944, h952, ?_⟩
  have e : rb + BitVec.ofNat 64 (rt.toNat - rb.toNat) = rt := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := rt.isLt; have := rb.isLt; omega
  have := hroom.sub (rt.toNat - rb.toNat) (rl.toNat - rt.toNat) (by omega)
  rwa [e] at this

theorem room_acc_up [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; omega

/-- **A chunk of the room is readable**: the room is writable from its base, and a record at `rt + o` of `len`
bytes with `rt + o + len` below the limit lies inside it. -/
theorem chunk_rd [XHost] {rb rt rl a : BitVec 64} (hw : WrOK rb (rl.toNat - rb.toNat))
    (h1 : rb.toNat ≤ rt.toNat) (o len : Nat) (ha : a = rt + BitVec.ofNat 64 o)
    (hle : rt.toNat + o + len ≤ rl.toNat) : RdOK a len := by
  have e : a = rb + BitVec.ofNat 64 (rt.toNat - rb.toNat + o) := by
    rw [ha]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := rt.isLt; have := rb.isLt; have := rl.isLt
    omega
  rw [e]
  exact X86WP.RdOK.of_wr (hw.sub (rt.toNat - rb.toNat + o) len (by omega))

theorem wpS_sepEx {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ y, wpS p Q E s (P y).Satisfies) :
    wpS p Q E s (∃∗ y, P y).Satisfies :=
  fun m ⟨hh, ⟨y, hy⟩, hk⟩ => h y m ⟨hh, hy, hk⟩

theorem wpS_pureL {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) :
    wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- A pure factor floats to the FRONT of a chain of `∗`. -/
theorem sepConj_pure_left (P : SepProp) (ψ : Prop) (B : SepProp) :
    (P ∗ (⌜ψ⌝ ∗ B)) = ⌜ψ⌝ ∗ (P ∗ B) := by
  rw [← SepProp.sepConj_assoc, SepProp.sepConj_comm P, SepProp.sepConj_assoc]

/-- **AN EXISTENTIAL IN THE CALLEE'S CHANNEL FLOATS OUT OF `IAt`.**  `ib_check_block`'s out is
`∃∗ r1 r2, ⌜…⌝ ∗ (…)`, and the call rule leaves it INSIDE the tier's assertion, where
`wpS_sepEx` cannot see it.  `IAt` is a chain of `∗`, so the two laws
`sepConj_sepExists` and `sepExists_sepConj` carry it to the
front. -/
theorem iat_sepEx {α : Type} (T : TierI) {β : Type} (y : IArgs T β) (x : KImg T.V) (φ : Nat)
    (rt : BitVec 64) (Own : SepProp) (A : α → SepProp) (r : BitVec 64) (F : SepProp) :
    IAt T y x φ rt (Own ∗ (∃∗ a, A a)) r F = ∃∗ a, IAt T y x φ rt (Own ∗ A a) r F := by
  simp only [IAt, SepProp.sepConj_sepExists, SepProp.sepExists_sepConj]

/-- The same for the PURE factor the out carries under its existentials (`⌜rt ≤ r1 ≤ r2 ≤ rt'⌝`). -/
theorem iat_pureL (T : TierI) {β : Type} (y : IArgs T β) (x : KImg T.V) (φ : Nat)
    (rt : BitVec 64) (Own : SepProp) (ψ : Prop) (B : SepProp) (r : BitVec 64) (F : SepProp) :
    IAt T y x φ rt (Own ∗ (⌜ψ⌝ ∗ B)) r F = ⌜ψ⌝ ∗ IAt T y x φ rt (Own ∗ B) r F := by
  simp only [IAt, sepConj_pure_left, SepProp.sepConj_assoc]

/-- The pure conjunct of a factor, out of the `∗`-tree the arm's pre is (the shape is the one the mono chain of
the entry's open produces: the view is the right factor of the inner left factor). -/
theorem pure_anyR {Pr : Prop} {a b c d V : SepProp} :
    a ∗ (((b ∗ (⌜Pr⌝ ∗ V)) ∗ c) ∗ d) ⊢ ⌜Pr⌝ ∗ SepProp.anyHeap := by
  intro h hh
  rw [SepProp.pure_sepConj]
  refine ⟨?_, trivial⟩
  simp only [SepProp.sepConj_assoc, sepConj_pure_left_comm] at hh
  rw [SepProp.pure_sepConj] at hh
  exact hh.1

/-- **A pure fact the assertion of a WP judgement carries is available to its proof.** `wpS` asks the property of
every memory the assertion admits; a memory that admits `⌜Pr⌝ ∗ anyHeap` gives `Pr`, and if `Pr` is false there is
no such memory. -/
theorem wpS_pure_of {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {Pr : Prop} {P : SepProp}
    (hin : P ⊢ ⌜Pr⌝ ∗ SepProp.anyHeap)
    (hk : Pr → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies P) := by
  by_cases hPr : Pr
  · exact hk hPr
  · intro m hm
    obtain ⟨h, hh, -⟩ := hm
    have h1 := hin h hh
    rw [SepProp.pure_sepConj] at h1
    exact absurd h1.1 hPr

/-- The type of a live constant decodes (the first conjunct of `CInfoLive`, whatever the constant is). -/
theorem cinfoLive_type {st : Store} {c : CInfoH} (h : G2.CInfoLive st c) : LiveE st c.cv.type := by
  cases c with
  | indInfo cvF2 capsF2 => exact h.1.1.2
  | ctorInfo cvF2 a b T => exact h.1.1.2
  | recInfo cvF2 a b d e => exact h.1.2
  | _ => exact h.elim

/-! ## The one cut -/

inductive ICut | entry

/-- The one cut of `ib_check_ind_decl`: its entry (no loop, no local label). -/
def idCuts (x : ConLecheX86.Prove.F9.Decl.KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts ICut where
  lab
    | .entry => "ib_check_ind_decl"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (armCR A 6).args x t ∧ (armCR A 6).acc x t ∧
        RdOK t.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((armCR A 6).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-! ## The region -/

section Region

variable {W : ConLecheX86.F2.Prove.F7.KView} {Kn : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK Kn I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

theorem ind_close (BR : ArmBridgeR A (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) (ConLecheX86.F2.Prove.F11.Drv.envLinkE W))
    {b : List CInfoH} {nP : Nat} {σ : DS A.C} {σ₂ : DS A.C}
    {c1 c2 c3 c4 c5 c6 c7 : RState} {p : Ind.BlockShape} {cs : List CInfoH} {Q : List ProjTableH}
    {recs : List CInfoH}
    (h1 : @indParamsOk RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I nP b (BR.toR σ.core) = .ok (true, c1))
    (h2 : @readBlockF2 RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I nP b c1 = .ok (.ok p, c2))
    (h3 : @ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I .verified (EnvV.ofT σ.env σ.wk) b p c2
      = .ok (Q, c3))
    (h4 : @blockConstantsF2 RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I p c3 = .ok (cs, c4))
    (h5 : @blockRecsF2 RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I p p.recs c4 = .ok (recs, c5))
    (h6 : @recsReadF2 RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I ((EnvV.ofT σ.env σ.wk).pushAll cs) recs
        (Nat.repeat (@IndCtx.bumpGen RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I) cs.length c5)
      = .ok (true, c6))
    (h7 : Nat.repeat (@IndCtx.bumpGen RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I)
        (if ((EnvV.ofT σ.env σ.wk).pushAll cs).ovl.isEmpty then 0 else 1) c6 = c7)
    (hinst : cs.foldlM (m := Except Exit) (fun (s : DS A.C) c =>
        match Arms.installH A.C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) ({ σ with core := BR.ofR σ.core c7 } : DS A.C) = .ok σ₂) :
    A.P.kind (.indDecl b nP) σ
      = .ok ((), { σ₂ with env := { σ₂.env with tables := σ₂.env.tables ++ Q.toArray } }) := by
  have hd : @checkBlockDeltaF2 RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I .verified (EnvV.ofT σ.env σ.wk) b p c2
      = .ok ((cs, Q), c4) := by
    rw [ConLecheX86.F2.Prove.F11.Drv.checkBlockDelta_eq]
    simp only [bind, StateT.bind, Except.bind, h3, h4]
    rfl
  have hroute := checkIndDelta_of_steps (σ := RState) (EnvV.ofT σ.env σ.wk) b nP h1 h2 hd h5 h6
  have hcore : @checkIndDeltaF2 A.C.CS (ConLecheX86.Model.Arms.indCtxR A.C A.K) (EnvV.ofT σ.env σ.wk) b nP σ.core
      = .ok ((cs, Q), BR.ofR σ.core c7) := by
    rw [BR.delta, ← h7]
    first
      | (rw [hroute]; rfl)
      | rw [hroute]
      | (simp only [hroute]; rfl)
      | simp only [hroute]
      | exact congrArg (Except.map (fun q => (q.1, BR.ofR σ.core q.2))) hroute
  have harm := indArmH_of_partsR (C := A.C) (K := A.K) hcore hinst
  rw [← BR.ind] at harm
  exact harm

theorem tier_stLaws (T : TierI) : @ConLecheX86.Link.Rerun.StLaws RState T.I :=
  @ConLecheX86.Link.Rerun.StLaws.mk RState T.I
    (fun s st => by rw [T.setStore_eq, T.store_eq])
    (fun s => by rw [T.setStore_eq, T.store_eq])
    (fun s a b => by simp only [T.setStore_eq])
    T.store_bumpGen
    T.bumpGen_setStore

/-- **A bumped state has the same store**: `TierI.bumpGen_eq` writes `lgen` and nothing
else, so iterating it leaves the store word for word.  The callee facts come back at the bumped state and the
model's runs end at the unbumped one; this is the one law that moves between them. -/
theorem store_repeat_bumpGen (T : TierI) (n : Nat) (s : RState) :
    (Nat.repeat (@IndCtx.bumpGen RState T.I) n s).store = s.store := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show (@IndCtx.bumpGen RState T.I (Nat.repeat (@IndCtx.bumpGen RState T.I) k s)).store = s.store
    rw [T.bumpGen_eq]
    exact ih

/-- **The route's fourth and fifth steps from the machine's two answers, WITH THE BUMP BETWEEN THEM**.  `blockRecs_recsRead_of_constants` chains the install's
answer and the reading at ONE state; the route binds `bumpLGenN cs.length` between them, so the reading runs at a state the install's answer does not end at.  The
two halves are independent of each other's state: the second run of `blockRecs p p.recs` answers the same
recursors and leaves the state as it was, and the reading half only needs that
the formers and the constructors hold no recursor (`blockConstants_split`, `blockCtors_ctorInfo`), so the rule
over the whole list is the rule over the recursors (`recsRead_app_nonrec`) at WHATEVER state it is run at.
Hence the same proof with the reading at an arbitrary `t`.  Nothing is transported between generations here:
`t` is a binder, and the reading's own run at `t` is what the caller hands over. -/
theorem blockRecs_recsRead_of_constants_at {S : Type} [inst : IndCtx S]
    (L : ConLecheX86.Link.Rerun.StLaws S) (fe : EnvV) {p : Ind.BlockShape} {cs : List CInfoH}
    {s s' t s'' : S} {bb : Bool}
    (h4 : (blockConstantsF2 p : AM S (List CInfoH)) s = .ok (cs, s'))
    (hwf : (IndCtx.store s).WF)
    (h5 : (recsReadF2 fe cs : AM S Bool) t = .ok (bb, s'')) :
    ∃ recs, (blockRecsF2 p p.recs : AM S (List CInfoH)) s' = .ok (recs, s') ∧
      (recsReadF2 fe recs : AM S Bool) t = .ok (bb, s'') := by
  obtain ⟨fs, recs, hfirst, rfl, hfs⟩ := blockConstants_split L h4
  obtain ⟨hwf', -⟩ := ConLecheX86.Link.Rerun.blockRecs_growsF2 L.set_get p p.recs hfirst hwf
  refine ⟨recs, ConLecheX86.Link.Rerun.blockRecs_rerun_eqF2 L.set_get L.get_set L.set_set L.store_bump
    L.bump_setStore p hfirst hwf (Store.Ext.refl _) hwf', ?_⟩
  rw [← recsRead_app_nonrec (fe := fe) (fs ++ blockCtors p) recs t ?_]
  · exact h5
  · intro c hc cvF2 mI rP k rulesF2
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨cv', capsF2, rfl⟩ := hfs c hc
      exact fun hx => nomatch hx
    · obtain ⟨cv', nP', n', nm', rfl⟩ := blockCtors_ctorInfo c hc
      exact fun hx => nomatch hx

/-- **THE ARM'S MODEL ANSWER FROM THE FIVE CALLS, with nothing left to thread.**  `ind_close` asks for the
route's six steps and the install fold; the machine's calls give five answers and no fold.  This closes both
gaps at once:

* the route's fourth and fifth steps (a SECOND run of `blockRecs p p.recs`, then `recsRead` over the
  recursors) follow from `ib_install`'s answer (`blockConstants p`) and `ib_block_reads`' answer
  (`recsRead fe cs`) by `blockRecs_recsRead_of_constants`: the second run answers the same recursors and leaves the state as it was, so no state
  is threaded, and the reading rule does not look at the formers and the constructors;
* the install fold is `ib_install_prefix`'s own model by `foldlM_installH`, which asks only
  for M4a's two core laws `hsw`, `hww`.

`hwf` is the well-formed store at the fourth call, which the tier's invariant gives (`KOK.wf`).  `hcs` is that
the block installs at least one constant, which the fold's law needs (M4b installs the formers first, and a
block has a member). -/
theorem kind_of_calls (BR : ArmBridgeR A (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) (ConLecheX86.F2.Prove.F11.Drv.envLinkE W))
    (hsw : ∀ (c : A.C.CS) (st : Store), A.C.store (A.C.withStore c st) = st)
    (hww : ∀ (c : A.C.CS) (a b : Store), A.C.withStore (A.C.withStore c a) b = A.C.withStore c b)
    (hws : ∀ (c : A.C.CS), A.C.withStore c (A.C.store c) = c)
    {b : List CInfoH} {nP : Nat} {σ : DS A.C} {c1 c2 c3 c4 c5 c6 : RState}
    {p : Ind.BlockShape} {cs : List CInfoH} {Q : List ProjTableH}
    (h1 : @indParamsOk RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I nP b (BR.toR σ.core) = .ok (true, c1))
    (h2 : @readBlockF2 RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I nP b c1 = .ok (.ok p, c2))
    (h3 : @ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I .verified (EnvV.ofT σ.env σ.wk) b p c2
      = .ok (Q, c3))
    (h4 : @blockConstantsF2 RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I p c3 = .ok (cs, c4))
    (hwf : (@IndCtx.store RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I c3).WF)
    (h5 : @recsReadF2 RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I ((EnvV.ofT σ.env σ.wk).pushAll cs) cs
        (Nat.repeat (@IndCtx.bumpGen RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I) cs.length c4)
      = .ok (true, c5))
    (h6 : Nat.repeat (@IndCtx.bumpGen RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I)
        (if ((EnvV.ofT σ.env σ.wk).pushAll cs).ovl.isEmpty then 0 else 1) c5 = c6) :
    A.P.kind (.indDecl b nP) σ = .ok ((),
      { σ with
        core := A.C.withStore (BR.ofR σ.core c6)
          (ConLecheX86.Prove.Env.Block.instAll σ.wk cs (c6.store, σ.env)).1
        env := { (ConLecheX86.Prove.Env.Block.instAll σ.wk cs (c6.store, σ.env)).2 with
          tables := (ConLecheX86.Prove.Env.Block.instAll σ.wk cs (c6.store, σ.env)).2.tables
            ++ Q.toArray } }) := by
  obtain ⟨recs, hrecs, hread⟩ :=
    blockRecs_recsRead_of_constants_at (S := RState) (tier_stLaws (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN))
      ((EnvV.ofT σ.env σ.wk).pushAll cs) h4 hwf h5
  have hst : A.C.store (BR.ofR σ.core c6) = c6.store := by
    rw [BR.store_toR, BR.toR_ofR]
  cases cs with
  | nil =>
    rw [show ConLecheX86.Prove.Env.Block.instAll σ.wk ([] : List CInfoH) (c6.store, σ.env)
        = (c6.store, σ.env) from rfl, ← hst, hws]
    exact ind_close A BR h1 h2 h3 h4 hrecs hread h6 rfl
  | cons c0 cs' =>
    have hfold := ConLecheX86.Prove.Env.Block.foldlM_installH A.C hsw hww c0 cs'
      ({ σ with core := BR.ofR σ.core c6 } : DS A.C)
    simp only [hst] at hfold
    exact ind_close A BR h1 h2 h3 h4 hrecs hread h6 hfold

/-- **THE ARM'S RETURN**, from the model answer and the memory at the return: `kind_ret` with
`ArmBridge.split`'s close.  The assertion is the one the entry split the arm's cells into -- the tier's cells
at the FINAL image, fuel and room top, the split's frame `F`, and beside them the DECL record, the stack area
and the caller's frame `R` -- which is what the last call's return hands back (`IAt` unfolded).  The close
turns the tier's cells back into the arm's view `A.V` at the new state, and `kind_ret` reads the return.
`hV` is `ArmBridge.split`'s close field applied to the final image; `hm` is `kind_of_calls`. -/
theorem ind_arm_ret (BR : ArmBridgeR A (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) (ConLecheX86.F2.Prove.F11.Drv.envLinkE W))
    {x : ConLecheX86.Prove.F9.Decl.KArgs A.toIface} {R F : SepProp} {ra : Int64} {t st : MachineData}
    {img' : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V} {φ' : Nat} {lim rb rt' rl : BitVec 64}
    {σ' : DS A.C} {g' : A.G}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : A.P.kind x.r x.σ = .ok ((), σ')) (hg : A.Grows x.σ x.g σ' g')
    (hV : (KCells (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V x.S x.B img' ∗ KnotWords x.S lim φ' false ∗
        (IbRoom x.S rb rt' rl ∗ memRegion rb (rt'.toNat - rb.toNat))) ∗ F ⊢ A.V x.S x.B σ' g')
    (hmem : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((KCells (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V x.S x.B img' ∗ KnotWords x.S lim φ' false ∗
          (IbRoom x.S rb rt' rl ∗ memRegion rb (rt'.toNat - rb.toNat))) ∗ F) ∗
        (DeclCells x.S x.d ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R))) :
    (armCR A 6).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine kind_ret A hrsp hdf hsaved hkept hm hg ?_
  refine Satisfies.mono ?_ hmem
  refine sepConj_mono_right (entails_trans (sepConj_mono_left hV) ?_)
  simp only [F2.Prove.F9.Arms.ACellsR]
  xent

namespace IndArm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (BR : ArmBridgeR A (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) (ConLecheX86.F2.Prove.F11.Drv.envLinkE W)) (hAt : AtDeclR A)
    {QV : Drv.TablesView} {BK : Drv.BlockRel} {FA : Drv.FlagsView} {PS : Drv.PassShapeB}
    {CR : (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V.Env → BitVec 64 → CInfoH → Prop}
    {CV : ConLecheX86.F2.Prove.F11.Iota.CrecV (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN)}
    (G : IndGlue (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) QV BK FA PS CR)
    {n1 n2 n3 n4 n5 n6 : Nat}
    (hb1 : n1 + 32 ≤ 4096) (hb2 : 80 + n2 + 32 ≤ 4096) (hb3 : 64 + n3 + 32 ≤ 4096)
    (hb4 : n4 + 32 ≤ 4096) (hb5 : 64 + n5 + 32 ≤ 4096) (hb6 : n6 + 32 ≤ 4096)
    (hpo : (F2.Prove.F11.Iota.ParamsOkI.paramsOkIC32 (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) n1).Meets 0
      (Kraken.Labels.label! "ib_params_ok"))
    (hrb : (readBlockIC (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) n2).Meets 0 (Kraken.Labels.label! "ib_read_block"))
    (hcb : (ConLecheX86.F2.Prove.F11.Drv.cbIC W Kn I hI hN QV BK FA PS n3).Meets 0 (Kraken.Labels.label! "ib_check_block"))
    (hin : (installIC (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) CR FA n4).Meets 0 (Kraken.Labels.label! "ib_install"))
    (hbr : (ConLecheX86.F2.Prove.F11.Iota.blockReadsC (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) CV n5).Meets 0 (Kraken.Labels.label! "ib_block_reads"))
    (hip : (installPrefixIC W Kn I hI hN n6).Meets 0 (Kraken.Labels.label! "ib_install_prefix"))
    (x : ConLecheX86.Prove.F9.Decl.KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData)
    (hrbl : ∀ (b : List CInfoH) (nP : Nat), x.r = .indDecl b nP →
      ConLecheX86.Prove.F9.Decl.DeclShape x.d →
      A.toIface.DeclAt x.d x.k x.r →
      A.toIface.Live x.σ x.r →
      A.toIface.Inv x.σ x.g →
      RbLive (BR.toR x.σ.core).store
        ⟨x.S, ⟨x.d.bb, x.d.bw, x.d.top⟩, (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, b, nP,
          BR.toR x.σ.core⟩)
    (hfresh : ConLecheX86.F2.Prove.F11.Drv.FreshPremise (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN))
    (hsw : ∀ (c : A.C.CS) (st : Store), A.C.store (A.C.withStore c st) = st)
    (hww : ∀ (c : A.C.CS) (a b : Store), A.C.withStore (A.C.withStore c a) b = A.C.withStore c b)
    (hws : ∀ (c : A.C.CS), A.C.withStore c (A.C.store c) = c)
    (hovl : ∀ (fe : EnvV) (cs : List CInfoH) (im im' : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V)
      (σ σ' : RState) (j0 : Nat),
      KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V fe im σ →
      KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V (EnvV.pushAll cs fe) im' σ' →
      fe.ovl.length = j0 → CV.ovl im'.env j0 cs)
    (hpal : ∀ (fe : EnvV) (im : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V) (σ : RState) (cc : BitVec 64)
      (cij c : CInfoH) (cs : List CInfoH) (rl : RecRuleH),
      KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V fe im σ → (∀ c ∈ cs, G2.CInfoLive σ.store c) →
      (∀ c ∈ cs, ∃ n, fe.findV σ.store n = some c) →
      fe.findV σ.store rl.ctor = some cij →
      c ∈ cs → rl ∈ ConLecheX86.Prove.F11.Iota.recRules c → CV.crec im.env cc cij →
      ConLecheX86.Prove.F11.Iota.PALive σ.store cij rl)
    (hews : ∀ (fe : EnvV) (im : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V) (σ : RState),
      KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V fe im σ →
      (im.env : ConLecheX86.Prove.Env.EnvImg).ews.length < 2 ^ 32) :
    (idCuts A x R ra t).Region ((armCR A 6).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨⟨h14, h15, hrdik, hkn, hk32, hdsh, hdat, hlive, hlook, hroom⟩, htag⟩ := hargs
  obtain ⟨⟨haccA, haccD⟩, harea⟩ := hacc
  have htag6 : declTag x.r = 6 := htag 6 rfl
  obtain ⟨img, φ, lim, rb, rt, rl, F, hent, hlim⟩ := BR.split x.S x.B x.σ x.g x.lo hlook
  obtain ⟨hbx, hbp, h12, h13, hr14, hr15⟩ := id hsaved
  rw [← hsp] at hroom hal harea
  simp only [ConLecheX86.Prove.F9.Decl.room] at hroom
  refine wpS_of_inv A.toIface (F := ?Finv) (by
      simp only [ConLecheX86.F2.Prove.F9.Arms.armCR, ConLecheX86.Prove.F9.Decl.kindC, ConLecheX86.Prove.F9.Decl.Cells,
        ConLecheX86.Prove.F9.Decl.StackCells, MachineData.noMem]
      xent) ?_
  intro hinv
  refine wpS_pure_of (entails_trans (by
      simp only [ConLecheX86.F2.Prove.F9.Arms.armCR, ConLecheX86.Prove.F9.Decl.kindC, ConLecheX86.Prove.F9.Decl.Cells,
        ConLecheX86.Prove.F9.Decl.StackCells, ConLecheX86.F2.Prove.F9.Arms.ArmsIR.toIface, MachineData.noMem]
      exact sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right hent))))
    pure_anyR) ?_
  intro hPure
  obtain ⟨hrep, hφt, hroomOK, hrbpos, hroomBase, hsize, haccK, hclose⟩ := id hPure
  rw [pure_sepConj_of_true hPure] at hent
  rw [← h14, ← h15, ← hr14, ← hr15] at hent
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((KCells (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V s.regs.r14.toBitVec s.regs.r15.toBitVec img ∗
          KnotWords s.regs.r14.toBitVec lim φ false ∗
          ((s.regs.r14.toBitVec + 936#64) ↦₆₄ rb) ∗ ((s.regs.r14.toBitVec + 944#64) ↦₆₄ rt) ∗
            ((s.regs.r14.toBitVec + 952#64) ↦₆₄ rl) ∗ memRegion rb (rt.toNat - rb.toNat) ∗
          memRegion rt (rl.toNat - rt.toNat)) ∗
        (F ∗ (DeclCells s.regs.r14.toBitVec x.d ∗
          (memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat) ∗
            memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
            memRegion (s.regs.rsp.toBitVec - 8#64) 8) ∗ R)))) ?_ ?_
  · simp only [ConLecheX86.F2.Prove.F9.Arms.armCR, ConLecheX86.Prove.F9.Decl.kindC, ConLecheX86.Prove.F9.Decl.Cells,
      ConLecheX86.Prove.F9.Decl.StackCells, ConLecheX86.F2.Prove.F9.Arms.ArmsIR.toIface, MachineData.noMem]
    rw [← hsp,F2.Prove.F9.Arms.stack_split x.lo s.regs.rsp.toBitVec 24 (by omega),
      show BitVec.ofNat 64 24 = 24#64 from rfl, region24, ← h14, ← h15, ← hr14, ← hr15]
    refine sepConj_mono_right (entails_trans (sepConj_mono_left (sepConj_mono_left
      (sepConj_mono_right hent))) ?_)
    simp only [IbRoom]
    xent
  obtain ⟨-, -, hwarea⟩ := id harea
  obtain ⟨haccK1, haccK2⟩ := haccK haccA
  obtain ⟨hrd936, hwr944, hrd952, hwrroom⟩ := id haccK2
  rw [← h14, ← hr14] at hrd936 hwr944 hrd952
  simp only [DeclCells]
  rw [← h14, ← hr14] at haccD
  obtain ⟨hwrS, hwrdb, hwrbb⟩ := id haccD
  obtain ⟨hdn, hdlen, hdcap, hdbw, hdtop, hdnwB, hdnwD⟩ := id hdsh
  have hwlen : 4 * x.k + 3 < x.d.dw.length := by omega
  have hr1080 : X86WP.RdOK (s.regs.r14.toBitVec + 1080#64) 8 :=
    X86WP.RdOK.of_wr (hwrS.sub 1080 8 (by omega))
  have hrdik' : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.k := by rw [hrdi]; exact hrdik
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [hr14]; exact h14
  have hwsub : ∀ n : Nat, n ≤ s.regs.rsp.toBitVec.toNat + 8 - x.lo.toNat → X86WP.WrOK x.lo n := by
    intro n hn
    refine hwarea.within ?_
    rw [show x.lo - x.lo = 0#64 from by bv_omega]
    simpa using hn
  have hsub32 : (s.regs.rsp.toBitVec - 24#64 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 32 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have harea32 : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) :=
    ⟨by rw [hsub32]; omega, by rw [hsub32]; have := s.regs.rsp.toBitVec.isLt; omega,
      by rw [hsub32]; exact hwsub _ (by omega)⟩
  have hS15 : s.regs.r15.toBitVec = x.B := by rw [hr15]; exact h15
  have hea : x.d.db + BitVec.ofNat 64 (8 * (4 * x.k)) = x.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64 * 8#64 := by
    congr 1
    rw [hrdik']
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hea3 : x.d.db + BitVec.ofNat 64 (8 * (4 * x.k + 3)) = x.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64 * 8#64 + 24#64 := by
    rw [← hea]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hrec0 : X86WP.RdOK (x.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64 * 8#64) 8 := by
    rw [← hea]; exact X86WP.RdOK.of_wr (hwrdb.sub (8 * (4 * x.k)) 8 (by omega))
  have hrec3 : X86WP.RdOK (x.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64 * 8#64 + 24#64) 8 := by
    rw [← hea3]; exact X86WP.RdOK.of_wr (hwrdb.sub (8 * (4 * x.k + 3)) 8 (by omega))
  have htk : (x.d.dw.take (4 * x.k + 3)).getD (4 * x.k) 0#64 = x.d.dw.getD (4 * x.k) 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    first
      | rw [List.getElem?_take (by omega)]
      | rw [List.getElem?_take_of_lt (by omega)]
      | simp [List.getElem?_take]
  rw [WordList.words_cell x.d.db x.d.dw (4 * x.k + 3) hwlen, hea3,
    WordList.words_cell x.d.db (x.d.dw.take (4 * x.k + 3)) (4 * x.k)
      (by rw [List.length_take]; omega), hea, htk]
  xrun hk
  all_goals try xacc
  obtain ⟨blk, nP, hrind⟩ : ∃ bl n, x.r = .indDecl bl n := by
    revert htag6
    cases h : x.r <;>
      first
        | (intro _; exact ⟨_, _, rfl⟩)
        | simp [declTag]
  have hdatx := hdat
  rw [hrind] at hdat
  obtain ⟨hw0, hw2, hbat, -⟩ := id hdat
  have hnp32 : nP < 2 ^ 32 := by
    have := (x.d.dw.getD (4 * x.k) 0#64).isLt
    omega
  have hrbd := hS14 ▸ hrbl blk nP hrind hdsh hdatx hlive hinv
  have ho32 : (x.d.dw.getD (4 * x.k + 3) 0#64).toNat < 2 ^ 32 := by
    obtain ⟨nT, nC, nR, -, -, -, -, -, -, hoTop, -⟩ := hbat
    omega
  have hnPeq : ((x.d.dw.getD (4 * x.k) 0#64) >>> 32).toNat = nP := by
    have e : ((x.d.dw.getD (4 * x.k) 0#64) >>> 32).toNat
        = (x.d.dw.getD (4 * x.k) 0#64).toNat / 2 ^ 32 := by
      first
        | simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        | simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
        | simp [BitVec.toNat_ushiftRight]
    rw [e, hw0]
    omega
  refine F2.Prove.F11.wpS_callI_lend _ (F := ?Fp) (fun _ _ _ _ _ => SepProp.NoRO.pure _)
      (by xtgt) hpo
      (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, Arms.view x.σ, img, BR.toR x.σ.core, φ,
        x.lo, lim, rb, rb, rl,
        (⟨s.regs.r14.toBitVec, ⟨x.d.bb, x.d.bw, x.d.top⟩, (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, blk, nP,
            BR.toR x.σ.core⟩ :
          RbA)⟩ : IArgs (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) RbA)
      ((x.d.bb ↦₆₄* x.d.bw) ∗ ((s.regs.r14.toBitVec + 1112#64) ↦₆₄ x.d.bb))
      ((x.d.bb ↦₆₄ᵣ* x.d.bw) ∗ ((s.regs.r14.toBitVec + 1112#64) ↦₆₄ᵣ x.d.bb))
      SepProp.emp
      ?hl ?hx ?hdup ?hmem ?h14' ?h15' ?hregs ?hrep' ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea'
      ?hal' ?hdf' ?hret ?hend
  case hl => exact Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.pointsTo64 _ _)
  case hx => simp only [F2.Prove.F11.Iota.ParamsOkI.poSig32, Blk.cells]; xent
  case hdup => xent
  case hmem =>
    simp only [IAt, F2.Prove.F11.Iota.ParamsOkI.poSig32, IbRoom, Blk.cells]
    rw [room_join rb rt rl hroomOK.le1 hroomOK.le2]
    xent
  case h14' => rfl
  case h15' => rfl
  case hrep' => exact hrep
  case htop => exact hφt
  case hlo => exact hlim
  case hroom => exact hroomBase
  case hacc => dsimp only; rw [hS14, hS15]; exact haccK1
  case hracc => dsimp only; rw [hS14]; exact haccK2
  case hdf' => first | rfl | exact hdf
  case hneed =>
    simp only [F2.Prove.F11.Iota.ParamsOkI.poSig32]
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  case hxacc =>
    refine ⟨X86WP.RdOK.of_wr hwrbb, X86WP.RdOK.of_wr (hwrS.sub 1112 8 (by omega))⟩
  case harea' => exact harea32
  case hal' =>
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  case hregs => exact ⟨⟨rfl, rfl, hnPeq, hnp32, hbat, hdtop, hdnwB, hrbd⟩, ho32⟩
  case hend =>
    intro ra' a' s' hg hm'
    obtain ⟨hga, hg14, hg15, hgdf, hgk⟩ := hg
    refine Runs.done (Or.inl (kind_giveup A (P := anyHeap) hga ?_ ?_ hgdf ?_ ?_))
    · rw [show s'.regs.r14 = s.regs.r14 from by rw [hg14]; exact F7.callEntry_r14 s ra']; exact hr14
    · rw [show s'.regs.r15 = s.regs.r15 from by rw [hg15]; exact F7.callEntry_r15 s ra']; exact hr15
    · exact ConLecheX86.Prove.Exit.kept_trans hkept (ConLecheX86.Prove.Exit.kept_trans
        (show Kept s ((callEntry s ra').noMem) from by
          first | exact ⟨rfl, rfl, rfl, rfl⟩ | simp [callEntry]) hgk)
    · xanyR159 hm'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM hres hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    cases v
    ·
      have hr0 : s1.regs.rax.toBitVec.toNat = 0 := hres
      xrun hk
      ·
        xend
        simp only [IAt] at hm
        refine kind_giveup A (P := anyHeap) GiveUp.reject ?_ ?_ rfl hkept ?_
        · exact hr14
        · exact hr15
        ·
          replace hm := Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm
          xanyR159 hm
      ·
        exfalso
        rename_i hne
        rw [show BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 from by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega] at hne
        simp at hne
    ·
      have hr1 : s1.regs.rax.toBitVec.toNat = 1 := hres
      xrun hk
      ·
        exfalso
        rename_i hz
        have hzz := congrArg BitVec.toNat hz
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hzz
        omega
      ·
        simp only [IAt]
        xrun hk
        all_goals try xacc
        refine F2.Prove.F11.wpS_callI_lend _ (F := ?Fq) rbOut_noRO (by xtgt) hrb
            (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, Arms.view x.σ, x1, σ1, φ1,
              x.lo, lim, rb, rt1, rl,
              (⟨s.regs.r14.toBitVec, ⟨x.d.bb, x.d.bw, x.d.top⟩, (x.d.dw.getD (4 * x.k + 3) 0#64).toNat,
                blk, nP, σ1⟩ : RbA)⟩ : IArgs (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) RbA)
            ((x.d.bb ↦₆₄* x.d.bw) ∗ ((s.regs.r14.toBitVec + 1112#64) ↦₆₄ x.d.bb))
            ((x.d.bb ↦₆₄ᵣ* x.d.bw) ∗ ((s.regs.r14.toBitVec + 1112#64) ↦₆₄ᵣ x.d.bb))
            SepProp.emp
            ?hl2 ?hx2 ?hdup2 ?hmem2 ?h14b ?h15b ?hregs2 ?hrep2 ?htop2 ?hlo2 ?hneed2 ?hroom2 ?hacc2
            ?hracc2 ?hxacc2 ?harea2 ?hal2 ?hdf2 ?hret2 ?hend2
        case hl2 => exact Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.pointsTo64 _ _)
        case hx2 => simp only [rbSig, Blk.cells]; xent
        case hdup2 => xent
        case hmem2 => simp only [IAt, rbSig, Blk.cells]; xent
        case h14b => rfl
        case h15b => rfl
        case hrep2 => exact hrep1
        case htop2 => exact Nat.le_trans hφ1 hφt
        case hlo2 => exact hlim
        case hroom2 => exact hroom1
        case hacc2 => exact hka1
        case hracc2 =>
          dsimp only
          rw [hS14]
          exact room_acc hroom1.le1 hroom1.le2 haccK2
        case hdf2 => first | rfl | exact hdf
        case hneed2 =>
          simp only [rbSig]
          have := s.regs.rsp.toBitVec.isLt
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        case hxacc2 =>
          refine ⟨X86WP.RdOK.of_wr hwrbb, X86WP.RdOK.of_wr (hwrS.sub 1112 8 (by omega))⟩
        case harea2 => exact harea32
        case hal2 =>
          have := s.regs.rsp.toBitVec.isLt
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        case hregs2 =>
          have hrbd1 := ConLecheX86.F2.Prove.F11.Blk.RbLive.ext hext1 hrbd
          exact ⟨⟨rfl, rfl, hnPeq, hnp32, hbat, hdtop, hdnwB,
            ⟨hrbd1.cv, hrbd1.rhs, hrbd1.rhsLive, hrbd1.ctor⟩⟩, rfl⟩
        case hend2 =>
          intro ra' a' s' hg hm'
          obtain ⟨hga, hg14, hg15, hgdf, hgk⟩ := hg
          refine Runs.done (Or.inl (kind_giveup A (P := anyHeap) hga ?_ ?_ hgdf ?_ ?_))
          · rw [show s'.regs.r14 = s.regs.r14 from by
              rw [hg14]; exact F7.callEntry_r14 _ ra']
            exact hr14
          · rw [show s'.regs.r15 = s.regs.r15 from by
              rw [hg15]; exact F7.callEntry_r15 _ ra']
            exact hr15
          · refine ConLecheX86.Prove.Exit.kept_trans hkept
              (ConLecheX86.Prove.Exit.kept_trans ?_ hgk)
            first | exact ⟨rfl, rfl, rfl, rfl⟩ | simp [callEntry]
          · xanyR159 hm'
        case hret2 =>
          intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
          obtain ⟨p, hv2, hsl, hdsl, hrcl, hcv2⟩ := hres2
          subst hv2
          have hrbd2 := ConLecheX86.F2.Prove.F11.Blk.RbLive.ext hext1 hrbd
          have hnm2 : Drv.PassNames σ2.store p :=
            ⟨fun rc hrc => ⟨hcv2 rc hrc,
                (letI : IndCtx RState := (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I;
                 ConLecheX86.F2.Prove.F11.Blk.PartRules.recs_ruleCtor hM2 hrbd2.ctor hext2 rc hrc)⟩,
              ConLecheX86.F2.Prove.F11.Blk.Elim.readBlock_elim_live (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) hM2 hrbd2.cv hext2
                hrep2.1.wf⟩
          xrun hk
          all_goals try xacc
          simp only [IAt, rbSig, rbOut]
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          simp only [sepConj_assoc]
          simp only [sepConj_pure_left_comm]
          refine wpS_sepEx fun p' => wpS_sepEx fun hdr => wpS_sepEx fun mw => wpS_sepEx fun cw =>
            wpS_sepEx fun rw => wpS_pureL fun hfacts => ?_
          obtain ⟨hpp, hrax, hlay, hsin, hdsin, hrstgt, hrsf, hgs2, hni2, hlv2⟩ := hfacts
          injection hpp with hpp
          subst hpp
          have hgsP : ∃ lv, Dgen.GShape (ConLecheX86.F2.Prove.F11.Blk.rbR ⟨x.d.bb, x.d.bw, x.d.top⟩ rt1 hdr mw cw rw)
              ⟨x.d.bb, x.d.bw, x.d.top⟩ rt1 p lv blk hdr mw cw rw ∧
            G4T.ParamLvlsAt σ2.store p.lps lv :=
            ConLecheX86.F2.Prove.F11.Blk.rbOut_lvl_tie (T := ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) rfl hM2 hgs2 hlv2
          have hniP : Drv.ShNIdxRoom p := hni2
          have hROacc : ROAcc (ConLecheX86.F2.Prove.F11.Blk.rbR ⟨x.d.bb, x.d.bw, x.d.top⟩ rt1 hdr mw cw rw) ∧
              (⟨x.d.bb, x.d.bw, x.d.top⟩ : Blk).acc := by
            obtain ⟨hlen, hms, hcs, hrs, hmlen, hclen, hrlen, htop'⟩ := id hlay
            have hw : X86WP.WrOK rb (rl.toNat - rb.toNat) := haccK2.2.2.2
            have h1 : rb.toNat ≤ rt1.toNat := hroom1.le1
            have h2 : rt2.toNat ≤ rl.toNat := hroom2.le2
            simp only [ConLecheX86.F2.Prove.F11.Blk.rbR, ROAcc, Blk.acc]
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, trivial⟩, X86WP.RdOK.of_wr hwrbb⟩
            · exact chunk_rd hw h1 0 (8 * hdr.length)
                (by simp only [show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero]) (by omega)
            · exact chunk_rd hw h1 72 (8 * mw.length) hms (by omega)
            · exact chunk_rd hw h1 (72 + 40 * (⟨s.regs.r14.toBitVec, ⟨x.d.bb, x.d.bw, x.d.top⟩,
                (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, blk, nP, σ1⟩ : RbA).nT) (8 * cw.length) hcs (by omega)
            · exact chunk_rd hw h1 (72 + 40 * (⟨s.regs.r14.toBitVec, ⟨x.d.bb, x.d.bw, x.d.top⟩,
                  (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, blk, nP, σ1⟩ : RbA).nT +
                24 * (⟨s.regs.r14.toBitVec, ⟨x.d.bb, x.d.bw, x.d.top⟩,
                  (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, blk, nP, σ1⟩ : RbA).nC) (8 * rw.length) hrs (by omega)
            · exact X86WP.RdOK.of_wr hwrbb
          refine wpS_callICPR _ (F := restrictReg rt2 (rl.toNat - rt2.toNat) ?Fr)
            (fun a v s' rt' h1 h2 =>
              ConLecheX86.Prove.Heap.roInside_cbIC_out
                (fun pa pp rax Q r1 r2 => G.qv_noRO pa rax r1 r2 pp Q) _ _ _ _ h1 h2.le2)
            (by xtgt) hcb
              (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, Arms.view x.σ, x2, σ2, φ2,
                x.lo, lim, rb, rt2, rl,
                (⟨.verified, blk, ConLecheX86.F2.Prove.F11.Blk.rbR ⟨x.d.bb, x.d.bw, x.d.top⟩ rt1 hdr mw cw rw,
                  ⟨x.d.bb, x.d.bw, x.d.top⟩, rt1, p, hdr, mw⟩ : Drv.CbA)⟩ :
                IArgs (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) Drv.CbA)
              ((rt1 ↦₆₄* hdr) ∗ (G2.shMembers hdr ↦₆₄* mw) ∗ (G2.shCtors hdr ↦₆₄* cw) ∗
                (shRecs hdr ↦₆₄* rw) ∗ (x.d.bb ↦₆₄* x.d.bw))
              ((rt1 ↦₆₄ᵣ* hdr) ∗ (G2.shMembers hdr ↦₆₄ᵣ* mw) ∗ (G2.shCtors hdr ↦₆₄ᵣ* cw) ∗
                (shRecs hdr ↦₆₄ᵣ* rw) ∗ (x.d.bb ↦₆₄ᵣ* x.d.bw))
              SepProp.emp
              ?hl3 ?hx3 ?hdup3 ?hmem3 ?h14c ?h15c ?hregs3 ?hrep3 ?htop3 ?hlo3 ?hneed3 ?hroom3 ?hrb3 ?hacc3
              ?hracc3 ?hxacc3 ?harea3 ?hal3 ?hdf3 ?hret3 ?hend3
          case hl3 =>
            exact Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.sepConj (Lends.pointsToWords64 _ _)
              (Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.sepConj (Lends.pointsToWords64 _ _)
                (Lends.pointsToWords64 _ _))))
          case hx3 =>
            simp only [ConLecheX86.F2.Prove.F11.Blk.rbR, ROCells, Blk.cells]
            refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_right (sepConj_mono_right
                (Lend.dup (ROPlain.pointsToWords64RO _ _))))))) ?_
            xent
          case hdup3 => xent
          case hmem3 =>
            refine entails_trans ?_ (IAt_restrictReg _ _ _ _ _ _ _ _)
            simp only [IAt, IbRoom]
            xent
          case h14c => rfl
          case h15c => rfl
          case hrep3 => exact hrep2
          case htop3 => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt)
          case hlo3 => exact hlim
          case hroom3 => exact hroom2
          case hrb3 => exact ⟨hrbpos, hsize⟩
          case hacc3 => exact hka2
          case hracc3 =>
            dsimp only
            rw [hS14]
            exact room_acc (Nat.le_trans hroom1.le1 hrt2) hroom2.le2 haccK2
          case hdf3 => first | rfl | exact hdf
          case hneed3 =>
            have := s.regs.rsp.toBitVec.isLt
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
          case harea3 => exact harea32
          case hal3 =>
            have := s.regs.rsp.toBitVec.isLt
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
          case hxacc3 => exact hROacc
          case hregs3 =>
            exact G.cb _ σ2 _ rt1 rt2 p hdr mw cw rw .verified hlay hsin hdsin hrstgt hsl hdsl hrcl hrax
              hdtop hdnwB hgsP hniP hnm2
          case hend3 =>
            intro ra' a' s' hg hm'
            obtain ⟨hga, hg14, hg15, hgdf, hgk⟩ := hg
            refine Runs.done (Or.inl (kind_giveup A (P := anyHeap) hga ?_ ?_ hgdf ?_ ?_))
            · rw [show s'.regs.r14 = s.regs.r14 from by
                rw [hg14]; exact F7.callEntry_r14 _ ra']
              exact hr14
            · rw [show s'.regs.r15 = s.regs.r15 from by
                rw [hg15]; exact F7.callEntry_r15 _ ra']
              exact hr15
            · refine ConLecheX86.Prove.Exit.kept_trans hkept
                (ConLecheX86.Prove.Exit.kept_trans ?_ hgk)
              first | exact ⟨rfl, rfl, rfl, rfl⟩ | simp [callEntry]
            · xanyR159 hm'
          case hret3 =>
            intro s3 v3 σ3 x3 φ3 rt3 hM3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
            rw [iat_sepEx]
            refine wpS_sepEx fun r1 => ?_
            rw [iat_sepEx]
            refine wpS_sepEx fun r2 => ?_
            rw [iat_pureL]
            refine wpS_pureL fun hbound => ?_
            have hown : ((rt1 ↦₆₄* hdr) ∗ (G2.shMembers hdr ↦₆₄* mw) ∗ (G2.shCtors hdr ↦₆₄* cw) ∗
                (shRecs hdr ↦₆₄* rw) ∗ (x.d.bb ↦₆₄* x.d.bw)) ⊢
                WRCells (ConLecheX86.F2.Prove.F11.Blk.rbR ⟨x.d.bb, x.d.bw, x.d.top⟩ rt1 hdr mw cw rw) := by
              simp only [WRCells, ConLecheX86.F2.Prove.F11.Blk.rbR, SepProp.sepConj_emp]
              exact entails_refl _
            refine wpS_ent (entails_trans
              (split_at_install _ QV _ x3 σ3 φ3 rt3 _ _ r1 r2 _ _ _ _ _ _
                hown (G.qv_cells _ _ _ _ _ _))
              (sepExists_elim fun qws => Entails.sepExists_right qws
                (sepConj_mono_right iat_ovl_take))) ?_
            refine wpS_sepEx fun qws => ?_
            refine wpS_pureL fun hQV => ?_
            have hsl3 : G2.ShapeLive σ3.store p := G2.ShapeLive.ext hext3 hsl
            have hdsl3 : Drv.ShapeLive σ3.store p := Drv.ShapeLive.ext hext3 hdsl
            have hrcl3 : ∀ rc ∈ p.recs, RcLive σ3.store rc :=
              fun rc hrc => RcLive.ext hext3 (hrcl rc hrc)
            have hcvR : ∀ rc ∈ p.recs, G2.CVLiveN σ3.store rc.cvR :=
              fun rc hrc => cvLiveN_ext hext3 (hcv2 rc hrc)
            have hrn3 : ∀ rc ∈ p.recs, ∀ rl ∈ rc.rules, IsNameN σ3.store rl.ctor :=
              (ConLecheX86.F2.Prove.F11.Blk.IndInstPremises.inst_new_premises _ hM2 hsl3 hrep3.2.2.1
                (ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.ruleCtorSrc_of_checkBlockQ
                  (I := (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I) hM3)).1
            have hracc3 : IbRoomAcc x.S rt3 rl :=
              room_acc (Nat.le_trans hroom1.le1 (Nat.le_trans hrt2 hrt3)) hroom3.le2 haccK2
            have hFA3 : FA (ConLecheX86.F2.Prove.F11.Blk.rbR ⟨x.d.bb, x.d.bw, x.d.top⟩ rt1 hdr mw cw rw) rt1 p := by
              refine (G.cb ⟨s.regs.r14.toBitVec, ⟨x.d.bb, x.d.bw, x.d.top⟩,
                  (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, blk, nP, σ1⟩ σ3
                { s2 with regs := { s2.regs with rdi := ⟨rt1⟩ } } rt1 rt2 p hdr mw cw rw .verified
                hlay hsin hdsin hrstgt hsl3 hdsl3 hrcl3 rfl
                hdtop hdnwB ?hgs3 hniP (Drv.PassNames.ext hext3 hnm2)).2.2.2.2.2.2.2.2.2.1
              obtain ⟨lv, hG, hP⟩ := hgsP
              exact ⟨lv, hG, Drv.paramLvlsAt_ext hext3 hP⟩
            refine tail456 W Kn I hI hN _ rfl hk hin hbr hip _ _
              ?t4rd ?t4pa ?t4q ?t4blk (iat_ovl_put rfl rfl) ?t4r14 ?t4r15 ?t4regs ?t4rep ?t4top ?t4lo ?t4need
              ?t4room ?t4acc ?t4racc ?t4xacc ?t4area ?t4al ?t4df ?t4end ?t4h56
            case t4rd => exact rd536_of_acc W Kn I hI hN hka3
            case t4pa => exact hrax
            case t4q => rfl
            case t4blk => simp [ConLecheX86.F2.Prove.F11.Blk.rbR]
            case t4r14 => rfl
            case t4r15 => rfl
            case t4regs =>
              obtain ⟨lv4, hG4, -⟩ := hgsP
              refine instGhost_regs _ G _ _ qws _ x3 σ3 φ3 rt3 hQV.1 hsin hsl3
                hdr mw cw rw lv4 blk hG4 hrsf hrstgt hdtop
                hcvR hFA3 hrn3 ?t4lp
                (fun rc hrc rl hrl => (hrcl3 rc hrc).2 rl hrl)
              case t4lp =>
                exact (ConLecheX86.F2.Prove.F11.Blk.IndInstPremises.inst_new_premises _ hM2 hsl3 hrep3.2.2.1
                  (ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.ruleCtorSrc_of_checkBlockQ
                    (I := (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I) hM3)).2
            case t4rep => exact hrep3
            case t4top => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt))
            case t4lo => exact hlim
            case t4room => exact hroom3
            case t4acc => exact hka3
            case t4xacc =>
              exact instGhost_xacc _ _ _ qws _ x3 σ3 φ3 rt3 hROacc.1 hROacc.2 haccK2.2.2.2
                      ⟨Nat.le_of_eq (congrArg BitVec.toNat hQV.2.1), Nat.le_of_eq hQV.2.2⟩
                (Nat.le_trans hroom2.le1 hbound.1) (Nat.le_trans hbound.2.2 hroom3.le2)
            case t4df => rfl
            case t4need =>
              show x.lo.toNat + _ + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat
              have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
              omega
            case t4racc =>
              dsimp only
              rw [hS14]
              exact hracc3
            case t4area => exact harea32
            case t4al =>
              show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
              have := s.regs.rsp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
              omega
            case t4end =>
              intro ra' a' s' hg hm'
              obtain ⟨hga, hg14, hg15, hgdf, hgk⟩ := hg
              refine Runs.done (Or.inl (kind_giveup A (P := anyHeap) hga ?_ ?_ hgdf ?_ ?_))
              · rw [show s'.regs.r14 = s.regs.r14 from by
                  rw [hg14]; exact F7.callEntry_r14 _ ra']
                exact hr14
              · rw [show s'.regs.r15 = s.regs.r15 from by
                  rw [hg15]; exact F7.callEntry_r15 _ ra']
                exact hr15
              · refine ConLecheX86.Prove.Exit.kept_trans hkept
                  (ConLecheX86.Prove.Exit.kept_trans ?_ hgk)
                exact ⟨rfl, rfl, rfl, rfl⟩
              · xanyR159 hm'
            case t4h56 =>
              refine h56_of W Kn I hI hN _ _ ?h5rd ?h514 ?h515 ?h5top ?h5stk ?h5area ?h5al ?h5need
                ?h5cnt ?h5racc ?h5wbr ?h5gu ?h5rej ?h5op2
              case h5rd => exact rd536_of_acc W Kn I hI hN hka3
              case h514 => rfl
              case h515 => rfl
              case h5top => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt))
              case h5stk => exact hlim
              case h5area => exact harea32
              case h5al =>
                show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
                have := s.regs.rsp.toBitVec.isLt
                simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
                omega
              case h5need =>
                show x.lo.toNat + _ + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat
                have := s.regs.rsp.toBitVec.isLt
                simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
                omega
              case h5cnt => exact fun cs s0 σ5 x5 _ _ hrep5 => ovl_sub hrep3 hrep5
              case h5racc =>
                intro rt' hrt'
                dsimp only
                rw [hS14]
                by_cases hle : rt'.toNat ≤ rl.toNat
                · exact room_acc_up hracc3 hrt' hle
                · refine ⟨haccK2.1, haccK2.2.1, haccK2.2.2.1, ?_⟩
                  show X86WP.WrOK rt' (rl.toNat - rt'.toNat)
                  rw [show rl.toNat - rt'.toNat = 0 from by omega]
                  exact X86WP.WrOK.zero _
              case h5wbr =>
                intro cs s0 σ5 x5 φ5 rt5 hM5 hσ5 hrep5 hext5 hφ5 hext5_pk hrt5 hroom5
                have hsl5 : G2.ShapeLive σ5.store p := G2.ShapeLive.ext hext5 hsl3
                have hda : Drv.DeclAgree p := by
                  unfold Drv.DeclAgree
                  intro ms hms
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hms
                  exact ⟨(hdsin.mem i hi).dname, (hdsin.mem i hi).dlps⟩
                have hdnP : ∀ ms ∈ p.members, ms.declared.name = ms.cvT.name :=
                  fun ms hms => (hda ms hms).1
                have hcs := G.csLive σ5.store p cs σ3 s0 hrep5.1.wf2 hsl5 hda
                  (fun rc hrc => cvLiveN_ext hext5 (hcvR rc hrc))
                  (fun rc hrc => RcLive.ext hext5 (hrcl3 rc hrc))
                  (fun rc hrc rl hrl => IsNameN.ext hext5 (hrn3 rc hrc rl hrl)) hM5
                exact ⟨hovl _ _ _ _ _ _ _ hrep3 hrep5 ((ovl_len hrep3).trans (ovl_toNat hrep3).symm),
                  Nat.lt_of_lt_of_le hrbpos hroom5.le1, hcs.2.1,
                  fun c hc => cinfoLive_type (hcs.1 c hc), hsize,
                  fun c hc rl hrl cij cc hfnd hcrec =>
                    hpal _ x5 σ5 cc cij c cs rl hrep5 hcs.1
                      (_root_.PartFound.found_of_nodup _ _ cs σ5.store rfl
                        (hfresh hrep2.2.2.1 hdnP
                          ((store_repeat_bumpGen (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) cs.length s0 ▸ hσ5 ▸ hcs.1 :
                            ∀ c ∈ cs, G2.CInfoLive s0.store c)) hM3 hM5).nodup) hfnd hc hrl hcrec⟩
              case h5gu =>
                intro s5 cs _σ5 x5 rt5 ra' a' s'' hg hm''
                obtain ⟨hga, hg14, hg15, hgdf, hgk⟩ := hg
                refine Runs.done (Or.inl (kind_giveup A (P := anyHeap) hga ?_ ?_ hgdf ?_ ?_))
                · rw [show s''.regs.r14 = s.regs.r14 from by
                    rw [hg14]; exact F7.callEntry_r14 _ ra']
                  exact hr14
                · rw [show s''.regs.r15 = s.regs.r15 from by
                    rw [hg15]; exact F7.callEntry_r15 _ ra']
                  exact hr15
                · refine ConLecheX86.Prove.Exit.kept_trans hkept
                    (ConLecheX86.Prove.Exit.kept_trans ?_ hgk)
                  first
                  | exact ⟨rfl, rfl, rfl, rfl⟩
                  | simp [callEntry, atBlockReads, atInstall, afterCall]
                · xanyR159 hm''
              case h5rej =>
                intro s5 cs σ5 x5 φ5 rt5 tt σ'' x'' φ'' rt'' hM5r hrepr hgeor hkar hextr hφr hextr_pk hrtr hroomr
                  henvr hbxr hbpr hspr h12r h13r h14r h15r hfsr hc1r hc7r hxcr hdfr hmemr
                simp only [IAt] at hmemr
                replace hmemr := Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hmemr
                refine Runs.done (Or.inl (kind_giveup A (P := anyHeap) GiveUp.reject ?_ ?_ hdfr ?_ ?_))
                · rw [h14r]; exact hr14
                · rw [h15r]; exact hr15
                · exact ConLecheX86.Prove.Exit.kept_trans hkept ⟨hfsr, hc1r, hc7r, hxcr⟩
                · xanyR159 hmemr
              case h5op2 =>
                intro s5 cs s0 σ5 x5 φ5 rt5 hM5 hσ5 hrep5 hgeo5 hka5 hext5 hφ5 hext5_pk hrt5 hroom5
                have hlive5 : ∀ σ₂ : RState, σ5.store.Ext σ₂.store →
                    (∀ c ∈ cs, G2.CInfoLive σ₂.store c) ∧
                      (∀ tb ∈ v3, TabLive σ₂.store tb) ∧ (∀ c ∈ cs, RhsLive σ₂.store c) := by
                  intro σ₂ hx2
                  have hx3 : σ3.store.Ext σ₂.store := hext5.trans hx2
                  have hda2 : Drv.DeclAgree p := by
                    unfold Drv.DeclAgree
                    intro ms hms
                    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hms
                    exact ⟨(hdsin.mem i hi).dname, (hdsin.mem i hi).dlps⟩
                  have hsl5 : G2.ShapeLive σ5.store p := G2.ShapeLive.ext hext5 hsl3
                  have hcs := G.csLive σ5.store p cs σ3 s0 hrep5.1.wf2 hsl5 hda2
                    (fun rc hrc => cvLiveN_ext hext5 (hcvR rc hrc))
                    (fun rc hrc => RcLive.ext hext5 (hrcl3 rc hrc))
                    (fun rc hrc rl hrl => IsNameN.ext hext5 (hrn3 rc hrc rl hrl)) hM5
                  have hblk := ConLecheX86.F2.Prove.F11.Blk.PartRecs.blockLive_ext hx2 hcs.1 hcs.2.2
                  exact ⟨hblk.1, fun tb htb => ⟨IsNameN.ext hx3 (hres3 tb htb).1,
                    fun b hb => ConLecheX86.Link.isSome_decodeE_ext hx3 ((hres3 tb htb).2 b hb)⟩,
                    hblk.2⟩
                refine hop2_of W Kn I hI hN (ts := v3) (qv := r1) (qws := qws)
                  (rtIn := rt3)
                  (sh6 := ⟨.verified, ConLecheX86.F2.Prove.F11.Blk.rbR ⟨x.d.bb, x.d.bw, x.d.top⟩ rt1 hdr mw cw rw,
                    ⟨x.d.bb, x.d.bw, x.d.top⟩, rt1, p⟩)
                  _ s5 _ s.regs.r12.toBitVec s.regs.rbp.toBitVec
                  s.regs.rbx.toBitVec ra ?F6 ?hfr5 ?hpay ?hF ?hews6 ?hrdsl ?h14z ?h15z ?htopφ ?hlo6 ?hneed6
                  ?hracc6 ?harea6 ?hal6 ?hslo ?hsfit ?hgive ?hfin
                case hfr5 =>
                  intro σ'' hM6 hx5
                  have hdn : ∀ ms ∈ p.members, ms.declared.name = ms.cvT.name := by
                    intro ms hms
                    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hms
                    exact ((hgsP.choose_spec.1).mem t ht).dname
                  have hs5 : σ5.store = s0.store := by
                    rw [hσ5]; exact store_repeat_bumpGen (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) cs.length s0
                  exact Drv.fresh_of_declKept
                    (hfresh hrep2.2.2.1 hdn
                      ((hs5 ▸ (hlive5 σ5 (Store.Ext.refl _)).1 :
                        ∀ c ∈ cs, G2.CInfoLive s0.store c)) hM3 hM5)
                    (hs5 ▸ (hx5 : (σ5.store).Ext σ''.store))
                    (hs5 ▸ ConLecheX86.Prove.F11.BlockReadsDecl.recsRead_declKeptF2 (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) hM6)
                case hF =>
                  show _ ⊢ slotsAt (s.regs.rsp.toBitVec - 24#64) _ _ _ _ ∗ _
                  simp only [slotsAt]
                  rw [show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 from by bv_omega,
                    show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 from by bv_omega,
                    show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from by bv_omega]
                  refine entails_trans (sepConj_mono_right
                    (restrictReg_peel8 _ _ _ _ _ _ _ _ _ _ _)) ?_
                  xent
                case hpay =>
                  rw [hQV.2.1]
                  refine inPay_hpay (E := x.σ.env) (wk := x.σ.wk) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                    ?hzfe ?hblk ?htopb ?hroacc ?hbacc ?hqacc ?hracc ?hrtle ?hlive ?hzs
                  case hzfe => rfl
                  case hblk => simp [ConLecheX86.F2.Prove.F11.Blk.rbR]
                  case htopb => exact hdtop
                  case hroacc => exact hROacc.1
                  case hbacc => exact hROacc.2
                  case hqacc =>
                    exact (instGhost_xacc _ _ _ qws _ x3 σ3 φ3 rt3 hROacc.1 hROacc.2 haccK2.2.2.2
                      ⟨Nat.le_of_eq (congrArg BitVec.toNat hQV.2.1), Nat.le_of_eq hQV.2.2⟩
                      (Nat.le_trans hroom2.le1 hbound.1) (Nat.le_trans hbound.2.2 hroom3.le2)).2.2
                  case hracc => rw [hS14]; exact hracc3
                  case hrtle => exact hroom5.le2
                  case hlive => exact hlive5
                  case hzs => exact Store.Ext.refl _
                case hews6 => exact hews _ _ _ hrep5
                case hrdsl =>
                  show X86WP.RdOK (s.regs.rsp.toBitVec - 24#64) 32
                  refine X86WP.RdOK.within_wr hwarea ?_
                  have := s.regs.rsp.toBitVec.isLt
                  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
                  omega
                case h14z => rfl
                case h15z => rfl
                case htopφ =>
                  exact Nat.le_trans hφ5 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt)))
                case hlo6 => exact hlim
                case hneed6 =>
                  show x.lo.toNat + _ + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat
                  have := s.regs.rsp.toBitVec.isLt
                  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
                  omega
                case hracc6 =>
                  intro rt' hrt'
                  dsimp only
                  rw [hS14]
                  by_cases hle : rt'.toNat ≤ rl.toNat
                  · exact room_acc_up hracc3 (Nat.le_trans hrt5 hrt') hle
                  · refine ⟨haccK2.1, haccK2.2.1, haccK2.2.2.1, ?_⟩
                    show X86WP.WrOK rt' (rl.toNat - rt'.toNat)
                    rw [show rl.toNat - rt'.toNat = 0 from by omega]
                    exact X86WP.WrOK.zero _
                case harea6 => exact harea32
                case hal6 =>
                  show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
                  have := s.regs.rsp.toBitVec.isLt
                  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
                  omega
                case hslo =>
                  show x.lo.toNat ≤ (s.regs.rsp.toBitVec - 24#64).toNat
                  have := s.regs.rsp.toBitVec.isLt
                  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
                  omega
                case hsfit =>
                  show (s.regs.rsp.toBitVec - 24#64).toNat + 24 < 2 ^ 64
                  have := s.regs.rsp.toBitVec.isLt
                  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
                  omega
                case hgive =>
                  refine fun c h14c h15c hkc ra' a' s'' hg hm =>
                    hop2_giveup A (fun _ hp => Or.inl hp) hr14 hr15 hkept
                      (by simpa [afterCall, atInstall] using h14c)
                      (by simpa [afterCall, atInstall] using h15c)
                      (by simpa [afterCall, atInstall] using hkc)
                      (fun m hmm => ?_) ra' a' s'' hg hm
                  simp only [slots6, slotsAt] at hmm
                  xanyR159 hmm
                case hfin =>
                  intro c hcsp hc13 hc14 hc15 hck a6 σ'' x'' φ'' rt'' t2 E' σ₃ x₃ φ₃ rt₃
                    hrr hgeo5' hext5' hφ5' hext5'_pk hrt5' hrteq hview hcseq htseq hspan hsh hip6 hrep₃ hgeo₃ hka₃ hext₃
                    hφ₃ hext₃_pk hrt₃
                    hroom₃ hbf₃ h12t hbpt hbxt hspt h13t h14t h15t hdft hfst hc1t hc7t hxct hmemt
                  have hwk : a6.wk = x.σ.wk := by
                    have h := congrArg ConLecheX86.Model.EnvV.wk hview
                    simp only [brGhost, instGhost, EnvV.pushAll_wk,
                      ConLecheX86.Model.EnvV.ofT] at h
                    exact h.symm
                  have hEb : a6.E = x.σ.env := by
                    have h := congrArg ConLecheX86.Model.EnvV.base hview
                    simp only [brGhost, instGhost, ConLecheX86.Link.Ind.EnvV.pushAll_base_dc,
                      ConLecheX86.Model.EnvV.ofT] at h
                    exact h.symm
                  have hcs : a6.cs = cs := hcseq
                  simp only [ipStep, bind, StateT.bind, Except.bind, bumpLGenN_run,
                    ipModel, ghost6, Except.ok.injEq, Prod.mk.injEq] at hip6
                  obtain ⟨hE', hσ₃⟩ := hip6
                  rw [hwk, hEb, hcs, htseq] at hE'
                  rw [hwk, hEb, hcs] at hσ₃
                  subst hE'
                  subst hσ₃
                  simp only [ghost6, hwk] at hrep₃
                  rw [hσ5] at hrr
                  have hm := kind_of_calls A BR hsw hww hws hM hM2 hM3 hM5
                    (by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hrep3.1.wf) hrr rfl
                  rw [BR.withStore_ofR] at hm
                  rw [← hrind] at hm
                  simp only [store_repeat_bumpGen] at hm
                  have hgeoc := ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo2 (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo3
                    (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo5 (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo5' hgeo₃))))
                  have hextc := hext1.trans (hext2.trans (hext3.trans (hext5.trans (hext5'.trans hext₃))))
                  have hφc := Nat.le_trans hφ₃ (Nat.le_trans hφ5' (Nat.le_trans hφ5
                    (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1))))
                  have hpkc := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1
                    (hext2.trans (hext3.trans (hext5.trans (hext5'.trans hext₃)))) hext1_pk
                    (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (hext3.trans (hext5.trans (hext5'.trans hext₃)))
                      hext2_pk
                      (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 (hext5.trans (hext5'.trans hext₃)) hext3_pk
                        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext5 (hext5'.trans hext₃) hext5_pk
                          (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext5' hext₃ hext5'_pk hext₃_pk))))
                  have hgrows : EnvGrows x.σ.env
                      (ConLecheX86.Prove.Env.Block.envAfter x.σ.wk σ''.store x.σ.env cs v3) :=
                    ⟨⟨cs, ConLecheX86.Prove.F11.Blk.IPfx.envAfter_consts _ _ _ _ _⟩,
                      ⟨v3, ConLecheX86.Prove.F11.Blk.IPfx.envAfter_tables _ _ _ _ _⟩⟩
                  simp only [ghost6, brGhost, instGhost] at hbf₃ hext₃
                  have hoff3 : x₃.env.off
                      = x''.env.off ++ Env.Block.chainOffs x₃.env.ews x''.env.et a6.cs.length := hbf₃.1
                  have hbf3' : ConLecheX86.Prove.F11.Blk.IPfx.BlockFire x₃.env.ews x₃.env.et x''.env.et
                      a6.cs.length σ''.store := hbf₃.2
                  simp only [store_repeat_bumpGen] at hrep₃ hextc hpkc hgeoc hgrows hext₃
                  have hlen : x''.env.off.length = img.env.off.length := by
                    have h3 : x₃.env.off.length = x''.env.off.length + cs.length := by
                      rw [hoff3, List.length_append, Env.Block.chainOffs_length, hcs]
                    have hA : x₃.env.off.length = x.σ.env.consts.size + cs.length := by
                      rw [hrep₃.2.2.1.rep.off_len]
                      simp only [ConLecheX86.Model.EnvV.ofT,
                        ConLecheX86.Prove.F11.Blk.IPfx.envAfter_consts, Array.size_append,
                        List.size_toArray]
                    have hB : img.env.off.length = x.σ.env.consts.size := hrep.2.2.1.rep.off_len
                    have h4 : x''.env.off.length + cs.length = img.env.off.length + cs.length := by
                      rw [← h3, hA, hB]
                    exact Nat.add_right_cancel h4
                  obtain ⟨g', hV, hg⟩ := hclose x₃
                    { Nat.repeat (@IndCtx.bumpGen RState (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).I)
                        (if ((EnvV.ofT x.σ.env x.σ.wk).pushAll cs).ovl.isEmpty then 0 else 1) σ'' with
                      store :=
                      (ConLecheX86.Prove.Env.Block.instAll x.σ.wk cs (σ''.store, x.σ.env)).1 }
                    φ₃ rt₃ (ConLecheX86.Prove.Env.Block.envAfter x.σ.wk σ''.store x.σ.env cs v3)
                    hgeoc hextc hφc hpkc hroom₃ hgrows
                    (envGrowImg_of_igeom hgeoc)
                    (FireNewInd.envFireNew_mono hext₃.top
                      (fun h hh => by
                        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hh
                        simp [hext₃.node? hv])
                      (FireNewInd.envFireNew_of_blockFire rfl rfl hlen hoff3 hbf3'))
                    (fun _ => by rw [← hS14, ← hS15]; exact hka₃) hrep₃
                  refine Runs.done (Or.inl (ind_arm_ret A BR ?hrsp hdft ?hsaved ?hkept hm hg hV ?hmem))
                  case hrsp =>
                    rw [hspt, hcsp,
                      show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec from by rw [hsp]]
                    show s.regs.rsp.toBitVec - 24#64 + 32#64 = s.regs.rsp.toBitVec + 8#64
                    bv_omega
                  case hsaved =>
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [UInt64.toBitVec_inj.mp hbxt]; exact hbx
                    · rw [UInt64.toBitVec_inj.mp hbpt]; exact hbp
                    · rw [UInt64.toBitVec_inj.mp h12t]; exact h12
                    · rw [h13t, hc13]; exact h13
                    · rw [h14t, hc14]; exact hr14
                    · rw [h15t, hc15]; exact hr15
                  case hkept =>
                    refine ConLecheX86.Prove.Exit.kept_trans hkept
                      (ConLecheX86.Prove.Exit.kept_trans
                        (show Kept s c from by simpa [afterCall, atInstall] using hck)
                        ⟨hfst, hc1t, hc7t, hxct⟩)
                  case hmem =>
                    simp only [IAt, ipWr] at hmemt
                    simp only [DeclCells]
                    rw [← hS14, WordList.words_cell x.d.db x.d.dw (4 * x.k + 3) hwlen, hea3,
                      WordList.words_cell x.d.db (x.d.dw.take (4 * x.k + 3)) (4 * x.k)
                        (by rw [List.length_take]; omega), hea, htk]
                    obtain ⟨hdl6, W', rws, hW6, hlay6, htot6⟩ := hspan
                    simp only [ghost6] at hmemt
                    rw [hW6, wrCells_append, wrCells_one] at hmemt
                    have hqb : r2.toNat - r1.toNat = 8 * qws.length := by
                      have h1 := congrArg BitVec.toNat hQV.2.1
                      have h2 := hQV.2.2
                      omega
                    have hrb1 : rt1 = rb := by
                      have h := hmemt
                      simp only [ConLecheX86.F2.Prove.F11.Iota.ParamsOkI.poSig32] at h
                      exact sat_pure_at11 h
                    have hup := ind_room_above (rt2 := rt2) (r1 := r1) (r2 := r2) (rt3 := rt3)
                      (rt4 := rt5) (rl := rl)
                      hbound.1 hbound.2.1 hbound.2.2
                      (by
                        rw [hdl6] at htot6
                        simp only [brGhost] at htot6
                        omega)
                      hroom5.le2
                      (by have := rl.isLt; have := rt2.isLt; omega)
                      (pay_q_span r1 r2 qws hqb (by have := r2.isLt; omega))
                      (by
                        rw [← hdl6]
                        refine pay_install_span hlay6 ?_
                        simp only [brGhost] at htot6
                        exact htot6)
                      (by
                        simp only [ConLecheX86.F2.Prove.F11.Iota.ParamsOkI.poSig32]
                        exact SepProp.NoRO.sepConj
                          (SepProp.NoRO.sepConj (wrCells_noRO _)
                            (SepProp.NoRO.sepConj (SepProp.NoRO.memRegion _ _)
                              (SepProp.NoRO.memRegion _ _)))
                          (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
                            (SepProp.NoRO.sepConj (hN _ _ _)
                              (SepProp.NoRO.sepConj (KnotWords_noRO _ _ _ _)
                                (SepProp.NoRO.sepConj (IbRoom_noRO _ _ _ _)
                                  (SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
                                    (SepProp.NoRO.sepConj (SepProp.NoRO.memRegion _ _)
                                      (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
                                        (SepProp.NoRO.pure _)))))))))
                      (Satisfies.mono ind_carve hmemt)
                    have hrt3eq : rt₃ = rt5 := by
                      have hp : rt₃ = rt'' := sat_pure_in5 hmemt
                      simp only [brGhost] at hrteq
                      exact hp.trans hrteq
                    have hR6 : a6.R = ConLecheX86.F2.Prove.F11.Blk.rbR ⟨x.d.bb, x.d.bw, x.d.top⟩ rt1 hdr mw cw rw := by
                      have h := congrArg G2.ShA.R hsh
                      simpa only [instGhost] using h
                    rw [hR6] at hup
                    have hbelow := ConLecheX86.F2.Prove.F11.Blk.Part77.regain_below (b := ⟨x.d.bb, x.d.bw, x.d.top⟩) hlay
                      (by have := hlay.clen; omega) hrb1
                      (by
                        have h6 : rt3.toNat ≤ rt5.toNat := by
                          rw [hdl6] at htot6; simp only [brGhost] at htot6; omega
                        have h1 : rt2.toNat ≤ r1.toNat := hbound.1
                        have h2 : r1.toNat ≤ r2.toNat := hbound.2.1
                        have h3 : r2.toNat ≤ rt3.toNat := hbound.2.2
                        omega)
                      hrt3eq hup
                    have hcr : c.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 := by
                      rw [hcsp]; simp only [rsp_afterCall, atInstall]
                    have hrspt : c.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec := by
                      rw [hcr, ← hsp]; exact BitVec.sub_add_cancel _ _
                    simp only [ConLecheX86.F2.Prove.F11.Iota.ParamsOkI.poSig32] at hbelow
                    refine Satisfies.mono ?_ (Satisfies.mono ind_drop_pures hbelow)
                    simp only [brGhost, instGhost, BitVec.add_assoc]
                    rw [hrspt, hS15]
                    xentU2
