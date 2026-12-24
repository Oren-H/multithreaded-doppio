import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinLib
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinB
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinLend
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoin
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors (code)

variable (T : TierI) [XHost]

omit [XHost] in
/-- The constructors' entries with a name: as many addresses as entries. -/
theorem ja_esAddrs_length (C : Handle) : ∀ (as : List (BitVec 64)) (nfs : List NestCtorNf), as.length = nfs.length →
    (esAddrs as nfs C).length = (nfs.filter (·.ctor == C)).length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, e :: es, h => by
      have ih := ja_esAddrs_length C as es (by simpa using h)
      rw [ja_esAddrs_cons, List.filter_cons]
      by_cases hc : (e.ctor == C) = true <;> simp [hc, ih]

omit [XHost] in
/-- Drop a frame at the level of `⊨`. -/
theorem ja_sat_frame {m : Mem 64} {P Q J : SepProp} (h : P ⊢ Q ∗ J) (hm : m ⊨ P) : m ⊨ Q := by
  have h2 := SepProp.Satisfies.mono h hm
  rw [sepConj_comm] at h2
  exact h2.drop_left

omit [XHost] in
/-- **The CX's eight words as the stores left them** (`CX_NCLS` / `CX_NF` written as two u32 halves). -/
theorem ja_cx_words (X w0 w1 w3 w4 w5 w6 w7 : BitVec 64) (lo hi : BitVec 32) (F : SepProp) :
    ((X + 56#64) ↦₆₄ w7) ∗ (((X + 48#64) ↦₆₄ w6) ∗ (((X + 40#64) ↦₆₄ w5) ∗ (((X + 32#64) ↦₆₄ w4) ∗
      (((X + 24#64) ↦₆₄ w3) ∗ (((X + 20#64) ↦₃₂ hi) ∗ (((X + 16#64) ↦₃₂ lo) ∗ (((X + 8#64) ↦₆₄ w1) ∗
        ((X ↦₆₄ w0) ∗ F)))))))) ⊢
    (X ↦₆₄* [w0, w1, BitVec.ofNat 64 (lo.toNat + hi.toNat * 2 ^ 32), w3, w4, w5, w6, w7]) ∗ F := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  rw [pointsTo64_halves (X + 16#64), ja_w2_ex0, ja_w2_ex32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  xent

variable (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem join_wp {k nd nF nA : Nat} (hnF : 160 + nF ≤ nd) (hnA : 160 + nA ≤ nd)
    (hfo : (ConLecheX86.F2.Prove.F11.G4T.FieldsOf.fieldsOfEC T nF).Meets 0 (Kraken.Labels.label! "ib_class_fields_of"))
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfa : (ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.fieldsAgreeEC T nA).Meets 0 (Kraken.Labels.label! "ib_class_fields_agree"))
    (hJB : JoinBRegion T L k nd)
    (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (g : Rc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf)
    (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go) (s : MachineData) (hpre : JoinPre T L nd a t G g J Fl O s) :
    wpS jA (fun s' => Runs (Host.addrOf (k + 115)) s'
        ((cuts T L nd a R ra t).Tgt (ccPost T L nd a R ra t) (measFiltd T a G J)))
      (fun a' s' => Runs a' s' ((cuts T L nd a R ra t).Tgt (ccPost T L nd a R ra t) (measFiltd T a G J))) s
      (SepProp.Satisfies (JoinMem T a R ra t G g J Fl O s.regs.rsp.toBitVec)) := by
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs0, hacc0⟩, hal⟩, hjr⟩ := hpre
  obtain ⟨hcf, hff, hfi, hew, hfilt, hsl, hP, hnf, hlr, hfvs, hrax, hr0, hrdx, hF1, hF2, hmodel⟩ := hjr
  obtain ⟨hc, hM, hdone, hcctl, hys, hrc, hL, hbx, h12, hbp, h13, htyd⟩ := hcf
  obtain ⟨hj, hct, htm, has, hE1, hE2⟩ := hff
  refine ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_wpS_pack (x := a.a) (c := G.cw.length) (M := J.M) (tm := Fl.tm) (as := Fl.as) (j := J.ys.length)
    (sl := O.sl) (ct := Fl.ct) (P := O.P) (ihs := O.ihs) (by unfold JoinMem; xent) hM hct hsl hP has
    (fun w hw hrdw => ?_)
  dsimp only at hc hM hdone hrc hbx h12 hE2
  obtain ⟨hka0, hra0, -, harea⟩ := id hacc0
  obtain ⟨⟨-, -, -, -, -, -, hneed, -⟩, -⟩ := id hargs0
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by
    have := hneed; rw [hs0] at this; exact this
  rw [hs0] at harea
  have hsp0 := s.regs.rsp.toBitVec.isLt
  have hts : (t.regs.rsp.toBitVec).toNat = s.regs.rsp.toBitVec.toNat + 152 := by
    have := t.regs.rsp.toBitVec.isLt
    have e := congrArg BitVec.toNat htsp
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    lia
  have hsS : StackAt 152 t.regs.rsp.toBitVec := harea.guard (slack := 152) (by lia)
  have hts' : t.regs.rsp.toBitVec - BitVec.ofNat 64 152 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := hsS
  rw [hts'] at hsr hsw
  have hRW : (Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)).toNat ≤ O.F.toNat ∧
      O.F.toNat + 4 * O.fvs.length ≤ g.rt.toNat := ⟨hF1, hF2⟩
  have h88 : memRegion (s.regs.rsp.toBitVec + 88#64) 16 =
      memRegion (s.regs.rsp.toBitVec + 88#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 96#64) 8 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
    congr 2
    rw [BitVec.add_assoc]; rfl
  rw [← hew, hfilt]
  simp only [ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC, Slots0, CcKnot, RoomWith, pure_sepConj_of_true hRW, h88]
  unfold jA
  xstep
  obtain ⟨⟨-, -, hregs0, -, htop0, hlo0, -, -⟩, -⟩ := id hargs0
  obtain ⟨-, -, -, -, -, hms32, hhdr, hshk, hshnp, hshlv, hnames, -, hnft, hrdf, hihr, hmslive, hftlive, hplv⟩ :=
    hregs0
  obtain ⟨hrep, hgeo, hkacc, hext, hφ, hext_pk, hrtA, hroom, henv⟩ := hrc
  have hslm : ClassSlot.minor G.cw.length Fl.ct.1.name O.ihs ∈ a.a.rd.slots := List.mem_of_getElem? hsl
  have hfits := hrdf.2.2 _ hslm
  have hct32 : Fl.ct.2 < 2 ^ 32 := by rw [← hw]; exact BitVec.isLt _
  have hfv32 : ∀ f ∈ O.fvs, f < 2 ^ 32 := fun f hf => by
    obtain ⟨i, ty, hv, -⟩ := hfvs f hf
    exact ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (by unfold LiveE; rw [hv]; rfl)
  have hlive : AllLiveH g.σ.store O.fvs := fun f hf => by
    obtain ⟨i, ty, hv, -⟩ := hfvs f hf
    unfold LiveE; rw [hv]; rfl
  have hF0 : a.rt.toNat ≤ O.F.toNat := by
    have := cc_toNat_add (a := Fl.E) (n := 8 + 8 * J.M.nfs.length) (by lia)
    lia
  jcallEL (fun _ _ _ _ _ => (SepProp.NoRO.pure _).sepConj ((SepProp.NoRO.pointsToWords64 _ _).sepConj
      (SepProp.NoRO.memRegion _ _))) hfo with
    (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨a.a.p, a.a.pa, a.a.hdr, a.a.mws, O.P, O.ihs, O.F, O.fvs⟩⟩ : IArgs T FieldsOf.Args)
    (IbList O.F (O.fvs.map (BitVec.ofNat 32))) (pointsToWords32RO O.F (O.fvs.map (BitVec.ofNat 32)))
    (ShapeRO a.a.pa a.a.hdr a.a.mws ∗ FieldsOf.IhRO O.P O.ihs) (frame := F1)
  case hl => exact lends_words32 _ _
  case hdup => exact Lend.dup ((ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ro_ShapeRO _ _ _).sepConj (ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ro_IhRO _ _))
  case hmem =>
    simp only [IAt]
    xent
  case hx =>
    have hrF : RdOK O.F (4 * (O.fvs.map (BitVec.ofNat 32)).length) := by
      rw [List.length_map]
      refine RdOK.within_wr hra0.2.2.2 ?_
      have := hroom.le2
      rw [BitVec.toNat_sub_of_le (by exact hF0)]
      lia
    have hmap : (O.fvs.map (BitVec.ofNat 32)).map BitVec.toNat = O.fvs := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id O.fvs]
      apply List.map_congr_left
      intro f hf
      simp only [Function.comp, BitVec.toNat_ofNat, id]
      exact Nat.mod_eq_of_lt (hfv32 f hf)
    show pointsToWords32RO O.F (O.fvs.map (BitVec.ofNat 32)) ∗ (ShapeRO a.a.pa a.a.hdr a.a.mws ∗
      FieldsOf.IhRO O.P O.ihs) ⊢ ShapeRO a.a.pa a.a.hdr a.a.mws ∗ (FieldsOf.IhRO O.P O.ihs ∗ HsRO O.F O.fvs)
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (entails_trans (pure_intro ⟨hmap, hrF⟩)
      (sepExists_intro (P := fun vs : List (BitVec 32) =>
        ⌜vs.map BitVec.toNat = O.fvs ∧ RdOK O.F (4 * vs.length)⌝ ∗ pointsToWords32RO O.F vs)
        (O.fvs.map (BitVec.ofNat 32))))))
    have e : ∀ A B C : SepProp, A ∗ (B ∗ C) = B ∗ (C ∗ A) := by intros; ac_rfl
    rw [e]
    exact entails_refl _
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
  case hregs =>
    simp only [MinorSlot.SlotFits] at hfits
    simp only [FieldsOf.sig, FieldsOf.regs, ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_rdi, ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_rsi, ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_rdx, ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_rcx, ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_r8, ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_rdi',
      ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_rsi', ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_rdx', ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_rcx', ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_r8']
    refine ⟨trivial, trivial, ?_, hrdx, ?_, hhdr, hshk, hnames, by rw [hnf]; exact hct32, hfits.2.2.1,
      fun q hq => ⟨(hfits.2.2.2 q hq).1, ?_⟩, hlive⟩
    · rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hfits.2.2.1; lia)
    · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hw, hnf]
    · have := hihr _ _ _ hslm q hq; lia
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ htop0
  case hlo => exact hlo0
  case hneed => show a.lo.toNat + nF + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hkacc
  case hracc => exact ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_roomAcc_mono hra0 hrtA hroom.le2
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 160) (by lia)
    show StackArea a.lo (s.regs.rsp.toBitVec - 8#64)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_r14]; exact h14
    · rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_r15]; exact h15
    · exact ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_end_any hm' (by xent)
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hm1 hres1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1 hxp1
    dsimp only at hm1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1 hxp1
    simp only [IAt, FieldsOf.sig, FieldsOf.out]
    refine ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_sat_pure (by
        conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hout1 => ?_)
    obtain ⟨hrax1, hvl, hkok, hrt1'⟩ := hout1
    simp only [afterCall, MachineData.noMem] at hrax1
    have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    xstep
    xcallRe halloc with (⟨a.rb, rt1, a.rl⟩ : AllocArgs)
    case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [Reg64s.get64, ibAllocC, ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_r14', h14, hS]
      rw [hlo']
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => rfl
    case hargs => exact hroom1
    case hacc =>
      show IbRoomAcc _ _ _
      simp only [ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_r14', h14, hS]
      exact ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_roomAcc_mono hra0 (by lia) hroom1.le2
    case hstk =>
      have := (harea.below (n := 160) (by lia)).guard (slack := 0) (by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      simp only [Reg64s.get64]
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_r14]; exact h14
      · rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_r15]; exact h15
      · exact ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_end_any hm' (by xent)
    case hret =>
      intro s2 hres2
      obtain ⟨hrax2, -⟩ := hres2
      refine ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_sat_pure (by
        conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hal2 => ?_)
      simp only [afterCall, MachineData.noMem, ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_rdi', ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_r14', Reg64s.get64, round8] at hal2 ⊢
      obtain ⟨h64, hax2⟩ := hal2
      have hax : s2.regs.rax = { toBitVec := rt1 } := by rw [← hax2]
      have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
      simp only [hax]
      rw [hlo', hS']
      have hacc1' : IbRoomAcc a.S rt1 a.rl := ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_roomAcc_mono hra0 (by lia) hroom1.le2
      have hw64 : WrOK rt1 64 := hacc1'.2.2.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; exact h64)
      xstep
      rw [hrax1, hrdx]
      refine ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_sat_mono (ja_cx_words _ _ _ _ _ _ _ _ _ _ _) ?_
      have hms' : (BitVec.setWidth 32 (BitVec.ofNat 64 a.a.ms.length)).toNat = a.a.ms.length := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      have hw' : w.toNat % 2 ^ 32 = O.fvs.length := by rw [← BitVec.toNat_setWidth, hw, hnf]
      have hlen : Fl.ew.length = (O.e0 :: O.esr).length := by
        rw [← hfilt, hew]; exact ja_esAddrs_length _ _ _ has
      have hlenN : Fl.ew.length ≤ J.M.nfs.length := by
        rw [hlen, ← hfilt]; exact List.length_filter_le _ _
      have hgt := g.rt.isLt
      have hroomA := (ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_roomOK_alloc hroom1 (n := 64) h64 (by decide)).1
      have hrt64 := (ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_roomOK_alloc hroom1 (n := 64) h64 (by decide)).2
      have hEa : a.rt.toNat ≤ Fl.E.toNat := by lia
      jcallEL (fun _ _ _ _ _ => SepProp.NoRO.memRegion _ _) hfa with
        (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1 + BitVec.ofNat 64 64, a.rl,
          ⟨a.a.mode, a.a.p, a.a.lv, a.a.hdr, a.a.mws, a.a.formerTys, a.a.ms, O.fvs, O.e0 :: O.esr, v, rt1,
            [a.a.pa, a.a.ft, BitVec.ofNat 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 a.a.ms.length)).toNat +
              (BitVec.setWidth 32 w).toNat * 2 ^ 32), a.a.msa, O.F, Fl.E, BitVec.ofNat 64 Fl.ew.length, g.rt]⟩⟩ :
          IArgs T FieldsAgree.Cx)
        ((rt1 ↦₆₄* [a.a.pa, a.a.ft, BitVec.ofNat 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 a.a.ms.length)).toNat +
              (BitVec.setWidth 32 w).toNat * 2 ^ 32), a.a.msa, O.F, Fl.E, BitVec.ofNat 64 Fl.ew.length, g.rt]) ∗
          ((Fl.E ↦₆₄* Fl.ew) ∗ (IbList O.F (O.fvs.map (BitVec.ofNat 32)) ∗ (g.rt ↦₆₄* v.map kindWord))))
        ((rt1 ↦₆₄ᵣ* [a.a.pa, a.a.ft, BitVec.ofNat 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 a.a.ms.length)).toNat +
              (BitVec.setWidth 32 w).toNat * 2 ^ 32), a.a.msa, O.F, Fl.E, BitVec.ofNat 64 Fl.ew.length, g.rt]) ∗
          ((Fl.E ↦₆₄ᵣ* Fl.ew) ∗ (pointsToWords32RO O.F (O.fvs.map (BitVec.ofNat 32)) ∗
            (g.rt ↦₆₄ᵣ* v.map kindWord))))
        (ShapeRO a.a.pa a.a.hdr a.a.mws ∗ (HsRO a.a.ft a.a.formerTys ∗ (msROc a.a.E a.a.msa a.a.ms ∗
          nfsCellsRO Fl.ew (O.e0 :: O.esr)))) (frame := F2)
      case hl =>
        exact Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.sepConj (Lends.pointsToWords64 _ _)
          (Lends.sepConj (lends_words32 _ _) (Lends.pointsToWords64 _ _)))
      case hdup =>
        exact Lend.dup ((ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ro_ShapeRO _ _ _).sepConj ((ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ro_HsRO _ _).sepConj ((ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ro_msROc _ _ _).sepConj
          (ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ro_nfsCellsRO _ _))))
      case hmem =>
        simp only [IAt, ConLecheX86.Prove.F11.G4T.ClassesCtors.EsList]
        xent
      case hx =>
        have hrF : RdOK O.F (4 * O.fvs.length) := by
          refine RdOK.within_wr hra0.2.2.2 ?_
          have := hroom.le2
          rw [BitVec.toNat_sub_of_le (by exact hF0)]
          lia
        have hrE : RdOK Fl.E (8 * Fl.ew.length) := by
          refine RdOK.within_wr hra0.2.2.2 ?_
          have := hroom.le2
          rw [BitVec.toNat_sub_of_le (by exact hEa)]
          lia
        have hrK : RdOK g.rt (8 * v.length) := by
          refine RdOK.within_wr hra0.2.2.2 ?_
          have := hroom1.le2
          rw [BitVec.toNat_sub_of_le (by exact hrtA)]
          lia
        have hrC : RdOK rt1 64 := RdOK.of_wr hw64
        simp only [FieldsAgree.faSig, FieldsAgree.Cx.cells, cxP, cxFT, cxMS, cxFvs, cxEs, cxKinds,
          List.getD_cons_succ, List.getD_cons_zero, List.length_cons, List.length_nil]
        refine entails_trans ?_ (pure_intro ⟨by simpa using hrC, by simpa using hrK⟩)
        refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_left (ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_hsRO_intro hrF hfv32))))))
        refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_nfsTbl_intro hlen hrE)))))))
        refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_msROc_forget a.a.E _ _)))))
        xent
      case h14 => show s.regs.r14.toBitVec = a.S; exact hS'
      case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
      case hregs =>
        simp only [FieldsAgree.faSig, ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_rdi]
        have hst := ConLecheX86.Model.Store.Ext.trans hext hext1
        have hst_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
        refine ⟨by first | rfl | trivial, ⟨by first | rfl | trivial, ?_, ?_, ?_, hvl, hkok, ?_, hhdr, hshk, hshnp,
          hshlv, hnames, hnft⟩, ?_⟩
        · show (BitVec.setWidth 32 (BitVec.ofNat 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 a.a.ms.length)).toNat +
              (BitVec.setWidth 32 w).toNat * 2 ^ 32))).toNat = a.a.ms.length
          rw [hms']
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          lia
        · show (BitVec.setWidth 32 (BitVec.ofNat 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 a.a.ms.length)).toNat +
              (BitVec.setWidth 32 w).toNat * 2 ^ 32) >>> 32)).toNat = O.fvs.length
          rw [hms']
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          lia
        · show (BitVec.ofNat 64 Fl.ew.length).toNat = (O.e0 :: O.esr).length
          rw [BitVec.toNat_ofNat, ← hlen]
          lia
        · exact fun t' n hk' => ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_cfo_range (I := T.I) (p := a.a.p) (fun q hq => hihr _ _ _ hslm q hq) 0 O.fvs hm1 t' n hk'
        · refine ⟨fun f hf => (hlive f hf).ext hext1, fun e he => ?_, fun h hh => (hftlive h hh).ext hst,
            ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_paramLvlsAt_ext hst hplv, fun M hM' => ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_tmLive_ext hst (hmslive M hM').2.2⟩
          rw [← hfilt] at he
          exact ((hmslive J.M (List.mem_of_getElem? hM)).2.1 e (List.mem_filter.1 he).1).ext hst
      case hxargs => trivial
      case hrep => exact hrep1
      case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ htop0)
      case hlo => exact hlo0
      case hneed => show a.lo.toNat + nA + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroomA
      case hacc => exact hacc1
      case hracc =>
        show IbRoomAcc a.S (rt1 + BitVec.ofNat 64 64) a.rl
        exact ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_roomAcc_mono hra0 (by lia) hroomA.le2
      case hxacc => trivial
      case harea =>
        have := harea.below (n := 160) (by lia)
        show StackArea a.lo (s.regs.rsp.toBitVec - 8#64)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
        · rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_r14]; exact h14
        · rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_ce_r15]; exact h15
        · exact ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_end_any hm' (by xent)
      case hret =>
        intro s3 u σ2 x2 φ2 rt2 hm2 hres3 hrep2 hgeo2 hacc2 hext2 hφ2 hext2_pk hrt2 hroom2 hxp2
        dsimp only at hm2 hrep2 hgeo2 hacc2 hext2 hφ2 hext2_pk hrt2 hroom2 hxp2
        have hrt2' : rt1.toNat + 64 ≤ rt2.toNat := by rw [← hrt64]; exact hrt2
        refine wpS_nil (fun m hm => ?_)
        refine hJB a R ra t G J Fl O ⟨⟨σ2, x2, φ2, rt2⟩, v, g.rt, rt1,
          [a.a.pa, a.a.ft, BitVec.ofNat 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 a.a.ms.length)).toNat +
              (BitVec.setWidth 32 w).toNat * 2 ^ 32), a.a.msa, O.F, Fl.E, BitVec.ofNat 64 Fl.ew.length, g.rt]⟩ _
          ⟨⟨htsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs0, hacc0⟩, hal⟩, ?_⟩ ?_
        · refine ⟨⟨hc, hM, hdone, hcctl, hys, ⟨hrep2, ja_igeom_trans T hgeo (ja_igeom_trans T hgeo1 hgeo2), hacc2,
            ConLecheX86.Model.Store.Ext.trans hext (ConLecheX86.Model.Store.Ext.trans hext1 hext2), Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (ConLecheX86.Model.Store.Ext.trans hext1 hext2) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)),
            (show a.rt.toNat ≤ rt2.toNat by lia), hroom2, (show x2.env = a.x.env from hxp2.trans (hxp1.trans henv))⟩,
            hL, hbx, h12, hbp, h13, TyDsLive.ext (ConLecheX86.Model.Store.Ext.trans hext1 hext2) htyd⟩, ⟨hj, hct, htm, has, hE1,
            (show Fl.E.toNat + 8 + 8 * J.M.nfs.length ≤ rt2.toNat by lia)⟩,
            hfi, hew, hfilt, hnf, hvl, hkok, rfl, hrt1', by lia, ?_⟩
          show ccM T a 0 a.a.ms a.σ = _
          rw [hmodel, afterOpenM_eq]
          simp only [bind_assoc]
          rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_bind_of (m := @classFieldsOf RState T.I a.a.p O.ihs 0 O.fvs) hm1]
          rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.ja_bind_of hm2]
        · dsimp only [afterCall]
          simp only [IAt, FieldsAgree.faSig] at hm
          refine ja_sat_frame (J := ?junk) ?ent hm
          case ent =>
            unfold JoinBMem
            simp only [ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC, Slots0, CcKnot, RoomWith, ConLecheX86.Prove.F11.G4T.ClassesCtors.EsList, pure_sepConj_of_true hRW]
            xent

/-- **THE JOIN up to `ib_class_fields_agree`'s return**: given the JoinB point's region, the JOIN's region, for the reader's code placed at `k`, from the contracts of
`ib_class_fields_of` (stack `nF`), `ib_alloc` and `ib_class_fields_agree` (stack `nA`). -/
theorem join_region {k nd nF nA : Nat} (hk : XInfixAt code k) (hnF : 160 + nF ≤ nd) (hnA : 160 + nA ≤ nd)
    (hfo : (ConLecheX86.F2.Prove.F11.G4T.FieldsOf.fieldsOfEC T nF).Meets 0 (Kraken.Labels.label! "ib_class_fields_of"))
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfa : (ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.fieldsAgreeEC T nA).Meets 0 (Kraken.Labels.label! "ib_class_fields_agree"))
    (hJB : JoinBRegion T L k nd) : JoinRegion T L k nd := by
  intro a R ra t G g J Fl O s hpre hmem
  exact runs_of_wpS_cont (jA_at hk) hmem
    (join_wp T L hnF hnA hfo halloc hfa hJB a R ra t G g J Fl O s hpre)

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
