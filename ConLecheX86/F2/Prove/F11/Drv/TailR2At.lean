import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Compose.Bridge.Ovl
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
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCuts
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2L
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2V
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Bound
import ConLecheX86.F2.Prove.F11.G2.BoundE
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F11.G2.IdxSortsE
import ConLecheX86.F2.Prove.F11.G2.OvlPushKeep
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Prove.F11.StreamRulesShape
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

open_if_ns ConLecheX86.F2.Prove.F11.Drv

variable [XHost]

private theorem roAcc_app : ∀ {A B : RO}, ROAcc A → ROAcc B → ROAcc (A ++ B)
  | [], _, _, hB => hB
  | _ :: _, _, hA, hB => ⟨hA.1, roAcc_app hA.2 hB⟩

private theorem roPlain_roCells_r2 : ∀ R : RO, ROPlain (ROCells R)
  | [] => ROPlain.emp
  | c :: R => (ROPlain.pointsToWords64RO c.1 c.2).sepConj (roPlain_roCells_r2 R)

private theorem pure_sepConj_assocL (φ : Prop) (Y Z : SepProp) : ((⌜φ⌝ ∗ Y) ∗ Z) = (⌜φ⌝ ∗ (Y ∗ Z)) :=
  sepConj_assoc _ _ _

/-- Opening an `∃∗` at the top of a memory assertion. -/
private theorem wpS_sat_sepExists {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (Satisfies (P x))) :
    wpS p Q E s (Satisfies (∃∗ x, P x)) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := hm
  exact h x m ⟨hh, hx, hk⟩

private theorem wpS_fact {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {φ : Prop} (hf : ∀ m, Satisfies P m → φ)
    (h : φ → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) :=
  fun m hm => h (hf m hm) m hm

/-- Read-only chunks held once can be held twice. -/
private theorem ent_dup_ro {P Q : SepProp} (R : RO) (h : ROCells R ∗ (ROCells R ∗ P) ⊢ Q) : ROCells R ∗ P ⊢ Q :=
  entails_trans (sepConj_mono_left (Lend.dup (roPlain_roCells_r2 R))) (by rw [sepConj_assoc]; exact h)

omit [XHost] in
private theorem inRO_sub {R : RO} {a : BitVec 64} {x : List (BitVec 64)} (h : InRO R a x) (o n : Nat)
    (hn : o + n ≤ x.length) : InRO R (a + BitVec.ofNat 64 (8 * o)) ((x.drop o).take n) := by
  obtain ⟨c, hc, o', rfl, h2, h3⟩ := h
  refine ⟨c, hc, o' + o, ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add]
  · simp only [List.length_take, List.length_drop]
    omega
  · have hl : ((x.drop o).take n).length = n := by simp only [List.length_take, List.length_drop]; omega
    rw [hl]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro j h1 h2
      simp only [List.length_take, List.length_drop] at h1 h2
      simp only [List.getElem_take, List.getElem_drop]
      rw [List.getElem_of_eq h3 (show o + j < x.length by omega)]
      simp only [List.getElem_take, List.getElem_drop]
      congr 1
      omega

omit [XHost] in
/-- A name that decodes is a NAME node. -/
private theorem node_of_liveNm {st : Store} {h : Handle} (hl : Leaf.LiveNm st h) : ∃ v, st.node? h = some (.n v) := by
  unfold Leaf.LiveNm at hl
  rw [Store.decodeN] at hl
  cases hv : st.viewN? h with
  | none => rw [hv] at hl; simp at hl
  | some v => exact ⟨v, ConLecheX86.Link.node?_of_viewN hv⟩

set_option maxHeartbeats 8000000 in
theorem r_nofl_at (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) {k : Nat}
    (hk : XInfixAt F2.Prove.F11.Drv.CheckBlockTailCode.code k)
    (BK : BlockRel) (FA : FlagsView) (V : RecK.ShapeV)
    (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop) (OV : OutAll.OutV)
    (nd nB nI nC nG nR : Nat)
    (hFA : ∀ R b a p, ShapeRd R b a p → FA R a p)
    (hV : ∀ R b a p, ShapeRd R b a p → V.ok p a ∧ (ROAcc R → StreamKCheck.VIn V R p a ∧ V.acc p a))
    (hOV : ∀ R R32 b o gs, ROCoh R → Dgen.GOut R R32 b o gs → ∃ ows tas tms, InRO R o ows ∧ tas.length = tms.length ∧
      (∀ i, i < tas.length → InRO R (tas.getD i 0#64) (tms.getD i [])) ∧ OutAll.OutRep OV gs ows tas tms)
    (w : PW)
    (hFR : ∀ (σ : RState) fe x R m M rP, KRep (tierE W K I hI hN).V fe x σ → Dgen.TmLiveG σ.store M →
      R2O.TmFire R w.Rn32 m M → FR σ.store R m M rP)
    (hnd : 64 + (96 + nB) ≤ nd ∧ 48 + nI ≤ nd ∧ 48 + nC ≤ nd ∧ nG + 128 ≤ nd ∧
      64 + V.need ≤ nd ∧ 48 + nR ≤ nd)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (tierE W K I hI hN).V) (PR : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB)
    (h_bound : (ConLecheX86.F2.Prove.F11.G2.Bound.boundEC (tierE W K I hI hN) L FA nB).Meets 0 (Kraken.Labels.label! "ib_check_bound"))
    (h_idx : (ConLecheX86.F2.Prove.F11.G2.IdxSorts.idxEC (tierE W K I hI hN) L nI).Meets 0 (Kraken.Labels.label! "ib_check_idx_sorts"))
    (h_cons : (ConLecheX86.F2.Prove.F11.G2.consEC (tierE W K I hI hN) L nC).Meets 0 (Kraken.Labels.label! "ib_cons_ctors"))
    (h_nested : RecK.nbC.Meets 0 (Kraken.Labels.label! "ib_block_nested_bit"))
    (h_gen : (ConLecheX86.F2.Prove.F11.Dgen.genRecC (tierE W K I hI hN) L nG).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check"))
    (h_kc : (StreamKCheck.kcC V).Meets 0 (Kraken.Labels.label! "ib_stream_k_check"))
    (h_crb : (crbIC (tierE W K I hI hN) nR).Meets 0 (Kraken.Labels.label! "ib_cons_recs_bare"))
    (h_out : (OutAll.roC OV).Meets 0 (Kraken.Labels.label! "ib_rule_out_all"))
    (a : IArgs (tierE W K I hI hN) TailA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : GN (tierE W K I hI hN)) (hplv : G4T.ParamLvlsAt a.a.St a.a.q.p.lps w.lv) :
    (cuts (tierE W K I hI hN) L PR TailPL TabsQV BK nd FR w a R ra t).Region
      ((tailXC (tierE W K I hI hN) L PR TailPL TabsQV BK nd).Outcome 0 a R ra t) (.nofl g) := by
  xenter hk
  obtain ⟨hregs, hdoneN, hkN⟩ := hpre
  obtain ⟨htsp, hrbx, hrbp, hr12, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hpw, hgf, hrep, hgeo,
    hka, hext, hφ, hext_pk, hrt, hroom⟩ := id hregs
  obtain ⟨⟨-, -, ⟨-, -, -, -, hsl0, hpl0, -, -, hbtop, -⟩, -, hφt, hlim, hneed, -⟩, -, hSt⟩ := id hargs
  obtain ⟨-, hra, hxa, harea⟩ := id hacc
  obtain ⟨hrdpp, hspp, hacRn, hacRn32, hshp, hrdms, hpg, hkfl, hwE⟩ := id hpw
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := harea.2.1
    have := t.regs.rsp.toBitVec.isLt
    omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  have hshIn : G2.ShapeIn (w.Rn ++ a.a.R) a.a.b w.p1 a.a.q.p := R2F.g2shapeIn hshp
  have hsl : G2.ShapeLive g.σ.store a.a.q.p := shapeLive_ext hext hsl0
  have hroR : ROAcc (w.Rn ++ a.a.R) := roAcc_app hacRn hxa.1
  obtain ⟨hdr, mw, cw, hsin, hshdr, ⟨rs, hinrs, hrst⟩, hnor, hrsj⟩ := id hshp
  have hinH := hsin.hdrIn
  have hrdbx : RdOK s.regs.rbx.toBitVec 56 := by rw [hrbx]; exact hrdpp
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion a.lo ((s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  delta FrameM
  xrun hk
  refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) h_bound
    (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨a.a.mode, w.Rn ++ a.a.R, a.a.b, w.p1, a.a.q.p⟩⟩ : IArgs (tierE W K I hI hN) G2.ShA) ?hmem ?h14 ?h15 ?hregs ?hxargs
    ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hxargs => trivial
  case hmem =>
    delta IAt
    dsimp only [G2.boundSig]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨⟨hrbp, hshIn, hsl⟩, hFA _ _ _ _ hshp, hbtop⟩
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (64 + (96 + nB)) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => exact ⟨hroR, hxa.2.1⟩
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of _ hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
  intro s1 v1 σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hk1
  delta IAt
  dsimp only [G2.boundSig]
  xrun hk
  refine F2.Prove.F11.wpS_callIE _ (F := ?F2) (by xtgt) h_idx
    (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
      ⟨a.a.mode, w.Rn ++ a.a.R, a.a.b, w.p1, a.a.q.p⟩⟩ : IArgs (tierE W K I hI hN) G2.ShA) ?hmem ?h14 ?h15 ?hregs ?hxargs
    ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hxargs => trivial
  case hmem =>
    delta IAt
    dsimp only [G2.idxSig]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨hrbp, hshIn, shapeLive_ext hext1 hsl⟩
  case hrep => exact hrep1
  case htop => exact Nat.le_trans (Nat.le_trans hφ1 hφ) hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (48 + nI) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom1
  case hacc => exact hka1
  case hracc => exact hra.mono (Nat.le_trans hrt hrt1) hroom1.le2
  case hxacc => exact hroR
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of _ hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
  intro s2 v2 σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hk2
  delta IAt
  dsimp only [G2.idxSig]
  xrun hk
  refine F2.Prove.F11.wpS_callIE _ (F := ?F3) (by xtgt) h_cons
    (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, rt2, a.rl,
      ⟨a.a.mode, w.Rn ++ a.a.R, a.a.b, w.p1, a.a.q.p⟩⟩ : IArgs (tierE W K I hI hN) G2.ShA) ?hmem ?h14 ?h15 ?hregs ?hxargs
    ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hxargs => trivial
  case hmem =>
    delta IAt
    dsimp only [G2.consSig]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨hrbp, hshIn, shapeLive_ext (hext1.trans hext2) hsl, hbtop⟩
  case hrep => exact hrep2
  case htop => exact Nat.le_trans (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)) hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (48 + nC) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom2
  case hacc => exact hka2
  case hracc => exact hra.mono (Nat.le_trans (Nat.le_trans hrt hrt1) hrt2) hroom2.le2
  case hxacc => exact ⟨hroR, hxa.2.1⟩
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of _ hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
  intro s3 v3 σ3 x3 φ3 rt3 hM3 _ hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 hk3
  delta IAt
  dsimp only [G2.consSig]
  rw [← ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.ro_eq hinH, ← ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.ro_eq hinrs]
  delta ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.PW.rest
  rw [← hrbx]
  simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
  xrun hk
  xcallHe h_nested with (⟨a.a.q.p, a.a.q.kinds, w.p1, hdr, rs⟩ : RecK.NbArgs) (frame := F4)
  case hd => decide
  case hmem =>
    rw [hsplit]
    dsimp only [RecK.nbC, Reg64s.get64]
    simp only [memRegion_zero]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hargs =>
    refine ⟨?_, ?_, hsin.hlen, hsin.k, hsin.nr, hrst⟩
    · show s.regs.rbp.toBitVec = w.p1
      exact hrbp
    · rw [hkfl]; cases nestKindsFlat a.a.q.kinds <;> rfl
  case hacc => exact ⟨ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.roAcc_rd hroR hinH, ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.roAcc_rd hroR hinrs⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea' (by have := harea'.1; omega)
  case hend =>
    intro ra' a' s' hg' _
    exact hg'.elim
  case hret =>
  intro s4 hnb
  dsimp only [RecK.nbC, Reg64s.get64]
  simp only [memRegion_zero, emp_sepConj]
  xrun hk
  have hgin0 : Dgen.GenIn (genY (tierE W K I hI hN) w a (blockNestedBit a.a.q.p a.a.q.kinds)) := hgf
  have hkE : Nest.EnvPfxKeep w.E (L.img x3.env) :=
    Nest.EnvPfxKeep.trans hwE (Nest.EnvPfxKeep.trans hkN (Nest.EnvPfxKeep.trans hk1
      (Nest.EnvPfxKeep.trans hk2 hk3)))
  have hgin' : Dgen.GenIn { genY (tierE W K I hI hN) w a (blockNestedBit a.a.q.p a.a.q.kinds) with
      E := L.img x3.env } := r2_genIn_keepE hkE hgin0
  have hglv : Dgen.GenLive σ3.store { genY (tierE W K I hI hN) w a (blockNestedBit a.a.q.p a.a.q.kinds) with
      E := L.img x3.env } :=
    GenLive.ext (hext.trans (hext1.trans (hext2.trans hext3)))
      (Dgen.genLive_of_q hpl0.2.2.2 (paramLvlsAt_ext' hSt hplv) _ rfl rfl rfl rfl rfl rfl)
  refine F2.Prove.F11.wpS_callIE _ (F := ?F5) (by xtgt) h_gen
    (⟨a.S, a.B, consBlockCtors a.a.q.p.nP a.a.q.p.ctorGroups a.fe, x3, σ3, φ3, a.lo, a.lim,
      a.rb, rt3, a.rl, { genY (tierE W K I hI hN) w a (blockNestedBit a.a.q.p a.a.q.kinds) with
        E := L.img x3.env }⟩ :
      IArgs (tierE W K I hI hN) Dgen.GenA) ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc
    ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hxargs => rfl
  case hmem =>
    delta IAt
    dsimp only [Dgen.genSig, genY, genY0]
    conv => rhs; rw [← ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.ro_eq hinH, ← ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.ro_eq hinrs, hsplit]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hgin', hglv⟩
    all_goals first | rfl | exact hrbp | skip
    have h1 : s4.regs.rax.toBitVec.toNat = (blockNestedBit a.a.q.p a.a.q.kinds).toNat := hnb
    have h2 : (blockNestedBit a.a.q.p a.a.q.kinds).toNat ≤ 1 := Bool.toNat_le _
    show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec))).toNat =
      (blockNestedBit a.a.q.p a.a.q.kinds).toNat
    simp only [BitVec.toNat_setWidth]
    omega
  case hrep => exact hrep3
  case htop => exact Nat.le_trans (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))) hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (nG + 128) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom3
  case hacc => exact hka3
  case hracc => exact hra.mono (Nat.le_trans (Nat.le_trans (Nat.le_trans hrt hrt1) hrt2) hrt3) hroom3.le2
  case hxacc => exact ⟨hroR, hacRn32, hxa.2.1⟩
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of _ hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
  intro s5 v5 σ5 x5 φ5 rt5 hM5 hres5 hrep5 hgeo5 hka5 hext5 hφ5 hext5_pk hrt5 hroom5 _
  delta IAt
  dsimp only [Dgen.genSig, genY, genY0]
  conv => enter [5, 1]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sat_sepExists fun Ro => ?_
  conv => enter [5, 1]; simp only [sepConj_pure_left_comm, pure_sepConj_assocL]
  refine OutAll.wpS_pure_front fun ⟨hgo, hroA⟩ => ?_
  refine wpS_fact (φ := ROCoh (Ro ++ (w.Rn ++ a.a.R))) (fun m hm => R2O.rocoh_of_own hm (by xent)) fun hcoh => ?_
  obtain ⟨ow, how, hol, hon, hoe⟩ := R2F.gOut_out hgo
  obtain ⟨hVok, hVia⟩ := hV _ _ _ _ (R2F.shapeRd_app hshp Ro)
  obtain ⟨hVin, hVacc⟩ := hVia (roAcc_app hroA hroR)
  xrun hk
  xcallHe (kc_lend h_kc Ro (w.Rn ++ a.a.R)) with
    (⟨Ro ++ (w.Rn ++ a.a.R), a.a.q.p, a.a.q.p.recs, v5.2, w.p1, s5.regs.rax.toBitVec, a.lo⟩ :
      StreamKCheck.KcArgs) (frame := F6)
  case hd => decide
  case hmem =>
    rw [hsplit]
    dsimp only [lendC, StreamKCheck.kcC, Reg64s.get64]
    rw [pure_sepConj_of_true rfl]
    simp only [memRegion_zero, F7.callEntry_rsp, X86WP.Mech.callEntry_rsp, Reg64s.get64]
    refine entails_trans (Q := ROCells (w.Rn ++ a.a.R) ∗ ?rest6) ?e1 (ent_dup_ro _ ?e2)
    case e1 => xent
    case e2 => xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hargs =>
    refine ⟨?_, ?_, R2F.krecs_of hshp how hol hon hoe hcoh, hVok, hVin, ?_⟩
    · show s.regs.rbp.toBitVec = w.p1
      exact hrbp
    · rfl
    · show a.lo.toNat + 64 + V.need ≤ (s.regs.rsp.toBitVec - 8#64).toNat
      omega
  case hacc => exact ⟨roAcc_app hroA hroR, hVacc, harea'⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea' (by have := harea'.1; omega)
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of _ hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
  intro s6 hkok
  dsimp only [lendC, StreamKCheck.kcC, Reg64s.get64]
  simp only [memRegion_zero, emp_sepConj, F7.callEntry_rsp, X86WP.Mech.callEntry_rsp, Reg64s.get64]
  have hSr : a.S = s.regs.r14.toBitVec := by rw [h14]; exact hS.symm
  have hrep5' : KRep (tierE W K I hI hN).V v5.1 x5 σ5 := hrep5
  have _hrd := ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2V.ovl_acc hka5 hSr
  rw [ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2V.KCells_ovlE hrep5' hSr]
  have hwr : WrOK s.regs.rsp.toBitVec 8 := by
    have hlo : a.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by have := harea'.1; omega
    have h := harea.2.2.sub (s.regs.rsp.toBitVec.toNat - a.lo.toNat) 8 (by omega)
    rwa [show a.lo + BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = s.regs.rsp.toBitVec by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at h
  rw [memRegion_eight s.regs.rsp.toBitVec]
  conv => enter [5, 1]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sat_sepExists fun v0 => ?_
  xrun hk
  have hnm : ∀ j (hj : j < v5.2.length), ∃ e, InRO (Ro ++ (w.Rn ++ a.a.R))
      (s5.regs.rax.toBitVec + BitVec.ofNat 64 (8 + 32 * j)) e ∧ e.length = 4 ∧ (lo32 e 0).toNat = v5.2[j].1.name := by
    intro j hj
    obtain ⟨_, _, _, _, hall⟩ := hgo
    obtain ⟨_, e, he, hl, hn, _⟩ := hall j hj
    exact ⟨e, he, hl, hn⟩
  xcallIL (fun _ _ _ _ _ => SepProp.NoRO.memRegion _ _) h_crb with
    (⟨a.S, a.B, v5.1, x5, σ5, φ5, a.lo, a.lim, a.rb, rt5, a.rl,
      ⟨Ro ++ (w.Rn ++ a.a.R), a.a.b, w.p1, s5.regs.rax.toBitVec, a.a.q.p, v5.2⟩⟩ : IArgs (tierE W K I hI hN) CrbA)
    (Dgen.ownCells Ro) (ROCells Ro) (ROCells (w.Rn ++ a.a.R) ∗ a.a.b.cells) (frame := F7)
  case hl => exact lends_own Ro
  case hx =>
    show ROCells Ro ∗ (ROCells (w.Rn ++ a.a.R) ∗ a.a.b.cells) ⊢ ROCells (Ro ++ (w.Rn ++ a.a.R)) ∗ a.a.b.cells
    rw [roCells_append Ro (w.Rn ++ a.a.R), sepConj_assoc]
    exact entails_refl _
  case hdup => exact Lend.dup ((roPlain_roCells_r2 _).sepConj (ROPlain.pointsToWords64RO _ _))
  case hmem =>
    delta IAt
    dsimp only
    rw [ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2V.KCells_ovlE hrep5' hSr, hsplit]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, rfl, R2F.recsIn_of hshp how hol hon hoe, R2F.oeNames_of hnm, fun g hg => ?_, hbtop⟩
    · show s.regs.rbp.toBitVec = w.p1
      exact hrbp
    · have h := hres5 g hg
      exact ⟨h.1, node_of_liveNm h.1.2.1⟩
  case hrep => exact hrep5
  case htop => exact Nat.le_trans (Nat.le_trans hφ5 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)))) hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (48 + nR) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom5
  case hacc => exact hka5
  case hracc =>
    exact hra.mono (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans hrt hrt1) hrt2) hrt3) hrt5) hroom5.le2
  case hxacc => exact ⟨roAcc_app hroA hroR, hxa.2.1⟩
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of _ hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
  intro s7 v7 σ7 x7 φ7 rt7 hM7 _ hrep7 hgeo7 hka7 hext7 hφ7 hext7_pk hrt7 hroom7
  delta IAt
  dsimp only
  have hhl : hdr.length = 9 := hsin.hlen
  have hw3 : InRO (w.Rn ++ a.a.R) (w.p1 + 24#64) [hdr.getD 3 0#64] := by
    have h := inRO_sub hinH 3 1 (by omega)
    have e : (hdr.drop 3).take 1 = [hdr.getD 3 0#64] := by
      match hdr, hhl with
      | [_, _, _, _, _, _, _, _, _], _ => rfl
    rwa [e] at h
  have hrd3 : RdOK (w.p1 + 24#64) 8 := by
    have := ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.roAcc_rd hroR hw3; simpa using this
  rw [← ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.ro_eq hw3]
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp]
  rw [← hrbp]
  rw [← hrbp] at hrd3
  have e3 : σ3 = Nat.repeat (@IndCtx.bumpGen RState (tierE W K I hI hN).I)
      (a.a.q.p.ctorGroups.foldl (fun n cg => n + cg.2.length) 0) σ2 := ((Prod.mk.inj (Except.ok.inj
    (show (Except.ok ((), Nat.repeat (@IndCtx.bumpGen RState (tierE W K I hI hN).I)
        (a.a.q.p.ctorGroups.foldl (fun n cg => n + cg.2.length) 0) σ2) : Except _ (Unit × RState)) = Except.ok (v3, σ3) from hM3))).2).symm
  have e7 : σ7 = Nat.repeat (@IndCtx.bumpGen RState (tierE W K I hI hN).I)
      (consBlockRecsBareTemp a.a.q.p 0 v5.2 v5.1 []).2.length σ5 := ((Prod.mk.inj (Except.ok.inj
    (show (Except.ok ((), Nat.repeat (@IndCtx.bumpGen RState (tierE W K I hI hN).I)
        (consBlockRecsBareTemp a.a.q.p 0 v5.2 v5.1 []).2.length σ5) : Except _ (Unit × RState)) = Except.ok (v7, σ7) from hM7))).2).symm
  have hkok' : StreamKCheck.KOK a.a.q.p a.a.q.p.recs v5.2 := hkok
  have hextA : a.σ.store.Ext σ7.store := hext.trans (hext1.trans (hext2.trans (hext3.trans (hext5.trans hext7))))
  have hextA_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans (hext2.trans (hext3.trans (hext5.trans hext7)))) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (hext2.trans (hext3.trans (hext5.trans hext7))) hext1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (hext3.trans (hext5.trans hext7)) hext2_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 (hext5.trans hext7) hext3_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext5 hext7 hext5_pk hext7_pk)))))
  have eh := ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.ro_eq hw3
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp] at eh
  rw [← hrbp] at eh
  xrun hk
  rotate_right
  ·
    have hnr : a.a.q.p.noRules = true := by
      rw [hnor]; exact nr_true_of (v := hdr.getD 3 0#64) (by assumption) (by assumption)
    obtain ⟨ows, tas, tms, hows, htl, htms, hrepo⟩ := hOV _ _ _ _ _ hcoh hgo
    obtain ⟨ow, how, hol, hon, hoe⟩ := R2F.gOut_out hgo
    have hrl32 : a.a.q.p.recs.length < 2 ^ 32 := by rw [← hsin.nr]; exact (lo32 hdr 1).isLt
    have hM5' : (@checkBlockRecF2 RState (tierE W K I hI hN).I a.a.mode
        (consBlockCtors a.a.q.p.nP a.a.q.p.ctorGroups a.fe) a.a.q.p (blockNestedBit a.a.q.p a.a.q.kinds)
        a.a.q.params a.a.q.tbl a.a.q.rd a.a.q.cls a.a.block : RM _)
        (Nat.repeat (@IndCtx.bumpGen RState (tierE W K I hI hN).I) (a.a.q.p.ctorGroups.foldl (fun n cg => n + cg.2.length) 0) σ2) = .ok ((v5.1, v5.2), σ5) := by
      rw [← e3]; exact hM5
    have hn40 : v5.2.length < 2 ^ 40 := ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2L.checkBlockRec_length_lt hM5' hrl32
    have hroAll : ROAcc (Ro ++ (w.Rn ++ a.a.R)) := roAcc_app hroA hroR
    have hRoIn : RoIn (Ro ++ (w.Rn ++ a.a.R))
        ⟨a.S, a.rb, rt7, a.rl, v5.2, s5.regs.rax.toBitVec, ows, tas, tms, a.lo⟩ := ⟨hows, htms⟩
    have hrt7a : a.rt.toNat ≤ rt7.toNat :=
      Nat.le_trans hrt (Nat.le_trans hrt1 (Nat.le_trans hrt2 (Nat.le_trans hrt3 (Nat.le_trans hrt5 hrt7))))
    have hA7 : IbRoomAcc a.S rt7 a.rl := hra.mono hrt7a hroom7.le2
    xcallHe (ro_lend h_out Ro (w.Rn ++ a.a.R)) with
      (⟨a.S, a.rb, rt7, a.rl, v5.2, s5.regs.rax.toBitVec, ows, tas, tms, a.lo⟩ : OutAll.Args) (frame := F8)
    case hd => decide
    case hmem =>
      rw [eh, hsplit]
      dsimp only [lendC, frameC, Reg64s.get64]
      rw [pure_sepConj_of_true hRoIn]
      simp only [memRegion_zero, X86WP.Mech.callEntry_rsp, Reg64s.get64]
      refine entails_trans (Q := ROCells (w.Rn ++ a.a.R) ∗ ?rest8) ?e1 (ent_dup_ro _ ?e2)
      case e1 => xent
      case e2 => xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hargs =>
      refine ⟨?_, rfl, hroom7, hrepo, hn40, ?_⟩
      · show s.regs.r14.toBitVec = a.S
        rw [h14]; exact hS
      · show a.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 8#64).toNat
        omega
    case hacc =>
      refine ⟨hA7, tail_inRO_rd hroAll hows, fun i hi => ?_, harea'⟩
      have hi' : i < v5.2.length := by rw [← hrepo.2.2.1]; exact hi
      have h8 := (hrepo.2.2.2.2 i hi').2.2.1
      have := tail_inRO_rd hroAll (htms i hi)
      rwa [h8] at this
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact StackArea.guard (slack := 0) harea' (by have := harea'.1; omega)
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of _ hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · simp only [← sepConj_assoc] at hm'
        exact any_frame hm'
    case hret =>
    intro s8 hres8
    dsimp only [lendC, frameC, OutAll.roC, Reg64s.get64, OutAll.Args.nb, OutAll.Args.T] at hres8 ⊢
    simp only [memRegion_zero, emp_sepConj, X86WP.Mech.callEntry_rsp, Reg64s.get64]
    obtain ⟨hrax8, hrep8, hnb8⟩ := hres8
    have hn64 : v5.2.length < 2 ^ 64 := Nat.lt_trans hn40 (by decide)
    have hlim := a.rl.isLt
    have hnb' : rt7.toNat + (96 * v5.2.length + 8) < 2 ^ 64 := by
      have : rt7.toNat + (96 * v5.2.length + 8) ≤ a.rl.toNat := hnb8
      omega
    have ht8 : (rt7 + BitVec.ofNat 64 (96 * v5.2.length + 8)).toNat = rt7.toNat + (96 * v5.2.length + 8) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 96 * v5.2.length + 8 < 2 ^ 64)]
      exact Nat.mod_eq_of_lt hnb'
    refine wpS_fact (φ := ROCoh (R2O.newRx rt7 v5.2.length ows tms Ro ++ (w.Rn ++ a.a.R)))
      (fun m hm => R2O.rocoh_of_own hm (by
        simp only [R2O.newRx, Dgen.ownCells, pointsToWords64_nil, emp_sepConj]
        xent)) fun hcoh8 => ?_
    xrun hk
    have hj8 : ∀ j, j < v5.2.length → j < tas.length := fun j hj => by rw [hrepo.2.2.1]; exact hj
    xcut (.recs ⟨σ7, x7, φ7, rt7 + BitVec.ofNat 64 (96 * v5.2.length + 8), v5.1, v5.2, rt7, ruleOutAll v5.2,
      R2O.newRx rt7 v5.2.length ows tms Ro,
      memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ memRegion g.rt (rt1.toNat - g.rt.toNat) ∗
        memRegion rt1 (rt2.toNat - rt1.toNat) ∗ memRegion rt2 (rt3.toNat - rt2.toNat) ∗ Dgen.RoomRest Ro rt3 rt5 ∗
        memRegion rt5 (rt7.toNat - rt5.toNat)⟩)
    · refine ⟨⟨htsp, hrbx, hrbp, hr12, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
        hal, hpw, hgf, hrep7, ?_, hka7, hextA, ?_, hextA_pk, ?_, ?_⟩, hrax8,
          ⟨g.σ, σ1, σ2, σ5, σ5, hdoneN, hM1, hM2, ?_, hkok' σ5, ?_⟩, ?_⟩
      · exact ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo2 (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo3
          (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo5 hgeo7))))
      · exact Nat.le_trans hφ7 (Nat.le_trans hφ5 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))))
      · show a.rt.toNat ≤ (rt7 + BitVec.ofNat 64 (96 * v5.2.length + 8)).toNat
        rw [ht8]; omega
      · have hal7 := hroom7.al_top
        refine ⟨?_, ?_, ?_, hroom7.al_lim⟩
        · have h1 : a.rb.toNat ≤ rt7.toNat := hroom7.le1
          rw [ht8]; omega
        · rw [ht8]; exact hnb8
        · rw [ht8]; omega
      · exact hM5'
      · exact e7
      · refine ⟨by simp [hnr], R2O.newOut_acc hroA hA7 (by have : rt7.toNat + (96 * v5.2.length + 8) ≤ a.rl.toNat := hnb8; omega),
          R2O.room_join (room_join6 hrt hrt1 hrt2 hrt3 hrt5 hrt7) hrt7a hnb', ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2V.ovl_ltE hrep5', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.append_assoc]; exact R2O.newOut_recsIn hcoh hshp hoe hows htms hrepo hn64
        · intro rc hrc
          exact rcLive_ext' hextA (hpl0.2.2.1 rc hrc)
        · intro e he
          exact ConLecheX86.F2.Prove.F11.StreamRecsCheck.gLive_ext hext7 (R2O.genRes_ruleOutAll hres5 e he).2.1
        · intro e he
          exact decNs_isSome_ext hext7 (tail_decNs_of_cvLiveN (R2O.genRes_ruleOutAll hres5 e he).1)
        · exact ⟨σ5.store, tail_lookupOK_of_envOKW (hrep5'.2.2.1 : EnvOKW v5.1 σ5.store x5.img x5.env), hext7⟩
        · intro j hj hg e he hel
          rw [List.append_assoc] at he ⊢
          have hj' : j < v5.2.length := by rwa [R2O.ruleOutAll_length] at hg
          have ho8 : InRO (R2O.newRx rt7 v5.2.length ows tms Ro ++ (w.Rn ++ a.a.R)) rt7
              (BitVec.ofNat 64 v5.2.length :: OutAll.doneE ows (R2O.newT rt7 v5.2.length) v5.2.length) := by
            rw [R2O.newRx_app]
            exact ⟨_, List.mem_cons_self .., 0, by simp, by simp, by simp⟩
          have hte : oeTmaj e = OutAll.tmA (R2O.newT rt7 v5.2.length) j := by
            rw [R2O.entry_tmaj hg hcoh8 ho8 hrep8 he hel]
            simp [hj']
          obtain ⟨-, -, -, -, hall⟩ := hgo
          obtain ⟨-, e0, he0, hel0, -, tm, htm, hok, hds⟩ := hall j hj'
          have hte0 : oeTmaj e0 = tas.getD j 0#64 := R2O.entry_tmaj hj' hcoh hows hrepo he0 hel0
          rw [hte0] at htm
          have hfire := R2O.newOut_fire (top := rt7) (ows := ows) hcoh hj' (htms j (hj8 j hj'))
            (hrepo.2.2.2.2 j hj').2.2.1 ⟨tm, htm, hok, hds⟩
          rw [hte]
          exact hFR σ7 _ x7 _ _ _ _ hrep7
            (tmLiveG_ext hext7 (R2O.genRes_ruleOutAll hres5 _ (List.getElem_mem hg)).2.2) hfire
    · delta FrameM ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.PW.rest
      dsimp only
      rw [← hrbx, hsplit]
      simp only [R2O.newRx, Dgen.ownCells, pointsToWords64_nil, emp_sepConj] at hm ⊢
      simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
        at hm ⊢
      rw [← hrbp]
      xsep hm
  all_goals
    have hnr : a.a.q.p.noRules = false := by
      first
        | exact hnor.trans (nr_false_of_and4 (v := hdr.getD 3 0#64) (by assumption))
        | exact hnor.trans (nr_false_of_and1 (v := hdr.getD 3 0#64) (by assumption))
    xcut (.recs ⟨σ7, x7, φ7, rt7, v5.1, v5.2, s5.regs.rax.toBitVec, v5.2, Ro,
      memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ memRegion g.rt (rt1.toNat - g.rt.toNat) ∗
        memRegion rt1 (rt2.toNat - rt1.toNat) ∗ memRegion rt2 (rt3.toNat - rt2.toNat) ∗ Dgen.RoomRest Ro rt3 rt5 ∗
        memRegion rt5 (rt7.toNat - rt5.toNat)⟩)
    · refine ⟨⟨htsp, hrbx, hrbp, hr12, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
        hal, hpw, hgf, hrep7, ?_, hka7, hextA, ?_, hextA_pk, ?_, hroom7⟩, rfl,
          ⟨g.σ, σ1, σ2, σ5, σ5, hdoneN, hM1, hM2, ?_, hkok' σ5, ?_⟩, ?_⟩
      · exact ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo2 (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo3
          (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo5 hgeo7))))
      · exact Nat.le_trans hφ7 (Nat.le_trans hφ5 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))))
      · exact Nat.le_trans hrt (Nat.le_trans hrt1 (Nat.le_trans hrt2 (Nat.le_trans hrt3 (Nat.le_trans hrt5 hrt7))))
      · rw [← e3]; exact hM5
      · exact e7
      · refine ⟨by simp [hnr], hroA, room_join6 hrt hrt1 hrt2 hrt3 hrt5 hrt7, ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2V.ovl_ltE hrep5', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.append_assoc]; exact R2F.recsIn_of hshp how hol hon hoe
        · intro rc hrc
          exact rcLive_ext' hextA (hpl0.2.2.1 rc hrc)
        · intro e he
          exact ConLecheX86.F2.Prove.F11.StreamRecsCheck.gLive_ext hext7 (hres5 e he).2.1
        · intro e he
          exact decNs_isSome_ext hext7 (tail_decNs_of_cvLiveN (hres5 e he).1)
        · exact ⟨σ5.store, tail_lookupOK_of_envOKW (hrep5'.2.2.1 : EnvOKW v5.1 σ5.store x5.img x5.env), hext7⟩
        · intro j hj hg e he hel
          rw [List.append_assoc] at he ⊢
          obtain ⟨-, -, -, -, hall⟩ := hgo
          obtain ⟨-, e', he', hel', -, tm, htm, hok, hds⟩ := hall j hg
          have ee : e = e' := hcoh _ _ _ he he' (by rw [hel, hel']; rfl)
          subst ee
          exact hFR σ7 _ x7 _ _ _ _ hrep7 (tmLiveG_ext hext7 (hres5 _ (List.getElem_mem hg)).2.2)
            ⟨tm, htm, hok, hds⟩
    · rw [eh] at hm
      delta FrameM ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.PW.rest
      dsimp only
      rw [← hrbx]
      simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
      rw [← hrbp]
      xsep hm

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
