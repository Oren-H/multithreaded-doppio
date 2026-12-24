import ConLecheX86.F2.Prove.F11.G4.P5Grt
import ConLecheX86.F2.Prove.F11.G4.P5Lend
import ConLecheX86.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Code.P5GenRecTy
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P5.Grt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P5

open ConLecheX86.F2.Prove.F11.G4.P5.CodeGrt
open_if_ns ConLecheX86.F2.Prove.F11

/-! ## Read-only views may be held twice (`Lend.dup`) -/

namespace GrtRO

theorem w32 (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => exact ROPlain.emp
  | cons v vs ih => exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

variable [XHost]

theorem hs (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (w32 _ _)

theorem cs (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (CsRO C cs Loc) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.pointsToWords64RO _ _)

theorem nfs (a : BitVec 64) (e : NestCtorNf) : ROPlain (NfsRO a e) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (hs _ _))

theorem nfsCells (as : List (BitVec 64)) (es : List NestCtorNf) : ROPlain (nfsCellsRO as es) := by
  induction as generalizing es with
  | nil => exact ROPlain.emp
  | cons a as ih =>
    cases es with
    | nil => exact ROPlain.emp
    | cons e es => exact (nfs a e).sepConj (ih es)

theorem nfsTbl (T : BitVec 64) (es : List NestCtorNf) : ROPlain (NfsTblRO T es) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (nfsCells _ _))

theorem tmajw (a : BitVec 64) (M : TargetMajor) (tm : List (BitVec 64)) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (TmajROw a M tm Loc) :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj ((hs _ _).sepConj ((hs _ _).sepConj
    ((cs _ _ _).sepConj (nfsTbl _ _)))))

theorem tmaj (a : BitVec 64) (M : TargetMajor) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (TmajRO a M Loc) :=
  ROPlain.sepExists fun tm => tmajw a M tm Loc

theorem ms (Loc : BitVec 64 → List Handle → Prop) : ∀ (a : BitVec 64) (ms : List TargetMajor),
    ROPlain (msRO a ms Loc)
  | _, [] => ROPlain.emp
  | a, M :: ms => (tmaj a M Loc).sepConj (GrtRO.ms Loc _ ms)

end GrtRO

variable [XHost]

/-- **The G's copies the entry reads**: G held, beside it its words, its `pre` list and its MS (read-only copies),
the TMAJ of class `c` (a copy, for `ib_gen_major`) with its words; the rest of the MS copy as `J`. -/
theorem gro_dup (G : BitVec 64) (g : ClassGen) (q : GGhost) (c : Nat) (hc : c < g.cls.length) (F : SepProp) :
    GRO G g q ∗ F ⊢ ∃∗ tm : List (BitVec 64), ∃∗ J : SepProp,
      ⌜GOK g q.gw ∧ RdOK G 64 ∧ RdOK (gPre q.gw) (4 * g.pre.length) ∧ TmOK g.cls[c] tm ∧
        RdOK (gMS q.gw + BitVec.ofNat 64 (64 * c)) 64⌝ ∗
      (GRO G g q ∗ ((G ↦₆₄ᵣ* q.gw) ∗ ((gPre q.gw ↦₃₂ᵣ* P1.u32l g.pre) ∗ (msRO (gMS q.gw) g.cls ∗
        (TmajRO (gMS q.gw + BitVec.ofNat 64 (64 * c)) g.cls[c] ∗
          (((gMS q.gw + BitVec.ofNat 64 (64 * c)) ↦₆₄ᵣ* tm) ∗ (J ∗ F))))))) := by
  have h1 : GRO G g q ⊢ ⌜GOK g q.gw ∧ RdOK G 64⌝ ∗
      (GRO G g q ∗ ((G ↦₆₄ᵣ* q.gw) ∗ (HsRO (gPre q.gw) g.pre ∗ msRO (gMS q.gw) g.cls))) := by
    simp only [GRO, GROw]
    refine Entails.pure_left fun hf => Entails.pure_right ⟨hf.1, hf.2.1⟩ ?_
    rw [pure_sepConj_of_true hf]
    refine entails_trans (sepConj_mono (Lend.dup (ROPlain.pointsToWords64RO _ _)) (sepConj_mono_right
      (sepConj_mono (Lend.dup (GrtRO.ms _ _ _)) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (Lend.dup (GrtRO.hs _ _)))))))) ?_
    xent
  have h2 : HsRO (gPre q.gw) g.pre ⊢ ⌜RdOK (gPre q.gw) (4 * g.pre.length)⌝ ∗ (gPre q.gw ↦₃₂ᵣ* P1.u32l g.pre) := by
    rw [P1.hsRO_eq]; exact Entails.pure_left fun hp => Entails.pure_right hp.2 (entails_refl _)
  have h3 : msRO (gMS q.gw) g.cls ⊢ msRO (gMS q.gw) g.cls ∗ (TmajRO (gMS q.gw + BitVec.ofNat 64 (64 * c)) g.cls[c] ∗
      (msRO (gMS q.gw) (g.cls.take c) ∗ msRO (gMS q.gw + BitVec.ofNat 64 (64 * c) + 64#64) (g.cls.drop (c + 1)))) := by
    refine entails_trans (Lend.dup (GrtRO.ms _ _ _)) (sepConj_mono_right ?_)
    rw [P2.msRO_at _ _ c hc]; xent
  have h4 : ∀ (A : BitVec 64) (M : TargetMajor), TmajRO A M ⊢ ∃∗ tm : List (BitVec 64), ∃∗ J : SepProp,
      ⌜TmOK M tm ∧ RdOK A 64⌝ ∗ (TmajRO A M ∗ ((A ↦₆₄ᵣ* tm) ∗ J)) := by
    intro A M
    refine entails_trans (Lend.dup (GrtRO.tmaj _ _ _)) ?_
    show TmajRO A M ∗ (∃∗ tm, TmajROw A M tm) ⊢ _
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun tm => Entails.sepExists_right tm ?_
    unfold TmajROw
    rw [sepConj_pure_left_comm]
    exact Entails.pure_left fun hp => Entails.sepExists_right _ (Entails.pure_right hp (entails_refl _))
  refine entails_trans (sepConj_mono_left h1) ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun hf => ?_
  refine entails_trans (by xent : _ ⊢ HsRO (gPre q.gw) g.pre ∗ ?F2) ?_
  refine entails_trans (sepConj_mono_left h2) ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun hp2 => ?_
  refine entails_trans (by xent : _ ⊢ msRO (gMS q.gw) g.cls ∗ ?F3) ?_
  refine entails_trans (sepConj_mono_left h3) ?_
  refine entails_trans (by xent : _ ⊢ TmajRO (gMS q.gw + BitVec.ofNat 64 (64 * c)) g.cls[c] ∗ ?F4) ?_
  refine entails_trans (sepConj_mono_left (h4 _ _)) ?_
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun tm => sepExists_elim fun J0 => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun hp4 => ?_
  refine Entails.sepExists_right tm (Entails.sepExists_right (J0 ∗ (msRO (gMS q.gw) (g.cls.take c) ∗
    msRO (gMS q.gw + BitVec.ofNat 64 (64 * c) + 64#64) (g.cls.drop (c + 1)))) ?_)
  refine Entails.pure_right ⟨hf.1, hf.2, hp2, hp4.1, hp4.2⟩ ?_
  xent

omit [XHost] in
/-- The stack area at the frame of four pushed words and 24 bytes of locals, the locals' first two words as u32
halves. -/
theorem frame56 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 4 ∗ (memRegion (r - 52#64) 4 ∗
      (memRegion (r - 48#64) 4 ∗ (memRegion (r - 44#64) 4 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
        (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - 56#64).toNat - lo.toNat))))))))) := by
  rw [P2.frame7 h]
  have hs : ∀ b : BitVec 64, memRegion b 8 = memRegion b 4 ∗ memRegion (b + BitVec.ofNat 64 4) 4 :=
    fun b => memRegion_split b 4 4 (by decide)
  rw [hs (r - 56#64), hs (r - 48#64), show r - 56#64 + BitVec.ofNat 64 4 = r - 52#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 48#64 + BitVec.ofNat 64 4 = r - 44#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  simp only [sepConj_assoc]

omit [XHost] in
/-- The frame at the return: the four saved words, the return cell and the locals give the stack area back. -/
theorem ret_mem {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) (v1 v2 v3 v4 ra : BitVec 64) (X : SepProp) :
    (((r - 32#64) ↦₆₄ v1) ∗ ((r - 24#64) ↦₆₄ v2) ∗ ((r - 16#64) ↦₆₄ v3) ∗ ((r - 8#64) ↦₆₄ v4) ∗ (r ↦₆₄ ra) ∗
      memRegion (r - 56#64) 4 ∗ memRegion (r - 52#64) 4 ∗ memRegion (r - 48#64) 4 ∗ memRegion (r - 44#64) 4 ∗
      memRegion (r - 40#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat) ∗ X) ⊢
      memRegion r 8 ∗ (memRegion lo (r.toNat - lo.toNat) ∗ X) := by
  rw [frame56 h]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

/-- `ib_gen_major`'s some-out opened: the index fvars' list owned at `L`, the rest of its bytes `J'`. -/
theorem out_open (rt rt2 L : BitVec 64) (ifs : List Handle) (n : Nat) (F : SepProp) :
    ((⌜ifs.length = n ∧ P2.InRoom rt rt2 L (4 * ifs.length)⌝ ∗ P2.RoomHas rt rt2 (P1.HsOut L ifs)) ∗ F) ⊢
      ∃∗ J' : SepProp, ⌜ifs.length = n ∧ P2.InRoom rt rt2 L (4 * ifs.length) ∧
        ((X86WP.Heap.pointsToWords32 L (P1.u32l ifs) ∗ J') ⊢ memRegion rt (rt2.toNat - rt.toNat)) ∧
        (∀ x ∈ ifs, x < 2 ^ 32) ∧ RdOK L (4 * ifs.length)⌝ ∗
        ((X86WP.Heap.pointsToWords32 L (P1.u32l ifs) ∗ J') ∗ F) := by
  rw [sepConj_assoc]
  refine Entails.pure_left fun ⟨hn, hin⟩ => ?_
  unfold P2.RoomHas
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun J' => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun hJ => ?_
  rw [P1.hsOut_eq, sepConj_assoc, sepConj_assoc]
  refine Entails.pure_left fun ⟨hlt, hrd⟩ => ?_
  refine Entails.sepExists_right J' (Entails.pure_right ⟨hn, hin, ?_, hlt, hrd⟩ ?_)
  · refine entails_trans (sepConj_mono_left ?_) hJ
    rw [P1.hsOut_eq]; exact Entails.pure_right ⟨hlt, hrd⟩ (entails_refl _)
  · rw [sepConj_assoc]; exact entails_refl _

variable (T : TierI)

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd nc : Nat) (hnc : nc + 64 ≤ nd)
    (htm : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC T nc).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hmaj : (P2.majorIC T nc).Meets 0 (Kraken.Labels.label! "ib_gen_major"))
    (hfv : (mkFVarK T.V nc).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T GrtA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((grtC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal16, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hcl, hgl, hbnd⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 64) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  generalize hO : (grtC T nd).Outcome 0 a R ra t = O
  simp only [grtC, grtSig]
  delta ibC MachineData.noMem
  dsimp only
  rw [← hsp, frame56 h56]
  refine P2.wpS_sat_ent (P' := GRO a.a.G a.a.g a.a.q ∗ ?F0) (by xent) ?_
  refine P2.wpS_sat_ex (gro_dup a.a.G a.a.g a.a.q a.a.c hcl _) fun tm => ?_
  refine P2.wpS_sat_ex (entails_refl _) fun J => ?_
  refine P2.wpS_sat_pure (entails_refl _) fun ⟨hgok, hrG, hrP, htmok, hrM⟩ => ?_
  have hgl8 : 7 < a.a.q.gw.length := by rw [hgok.len]; decide
  have hrG' : RdOK s.regs.rdi.toBitVec (8 * a.a.q.gw.length) := by rw [hdi, hgok.len]; exact hrG
  have hGw : (a.a.G ↦₆₄ᵣ* a.a.q.gw) = (s.regs.rdi.toBitVec ↦₆₄ᵣ* a.a.q.gw) := by rw [hdi]
  rw [hGw]
  xrun hk
  have hrsp56 : StackArea a.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hncls : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 32))).toNat = a.a.g.cls.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hgok.ncls
  xcallI htm with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨gMS a.a.q.gw, a.a.g.cls, a.a.c⟩⟩ : IArgs T P1.TmA) (frame := F1)
  case hmem =>
    delta IAt P1.tmajAtSig
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨rfl, hncls, hsi, fun M hM => (hgl.cls M hM).1⟩
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (nc + 48) + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact hrsp56
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [← hO]
    refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact end_any5 hm' (by xent)
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    delta IAt P1.tmajAtSig
    dsimp only
    rw [if_pos hcl]
    simp only [sepConj_assoc, sepConj_pure_left_comm]
    refine P2.wpS_sat_pure (entails_refl _) fun ⟨hrax1, hrt1e⟩ => ?_
    subst hrt1e
    have hrax1' : s1.regs.rax.toBitVec = gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c) := hrax1
    have hM1' : @targetMajorAtF2 RState T.I a.a.g.cls a.a.c a.σ = .ok (a.a.g.cls[a.a.c], a.σ) := by
      simp only [targetMajorAtF2, List.getElem?_eq_getElem hcl]; rfl
    have hvs : (a.a.g.cls[a.a.c], a.σ) = (v1, σ1) := by
      have := hM1.symm.trans hM1'
      injection this with h; exact h.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvs
    rw [← hrax1'] at hrM ⊢
    have htl : tm.length = 8 := htmok.len
    have hrM' : RdOK s1.regs.rax.toBitVec (8 * tm.length) := by rw [htl]; exact hrM
    xrun hk
    have hnp : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat =
        a.a.g.pre.length := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hgok.npre
    have hφ1' : φ1 ≤ a.φ := hφ1
    xcallI hmaj with (⟨a.S, a.B, a.fe, x1, a.σ, φ1, a.lo, a.lim, a.rb, a.rt, a.rl,
        ⟨a.a.G, a.a.g, a.a.q, s1.regs.rax.toBitVec, a.a.g.cls[a.a.c], a.a.c, a.a.g.pre.length⟩⟩ :
        IArgs T P2.MajA) (frame := F2)
    case hmem =>
      delta IAt P2.majSig
      dsimp only
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨hdi, rfl, hsi, hnp, hgl, hgl.cls _ (List.getElem_mem hcl)⟩
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1' hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + (nc + 48) + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; lia
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hra
    case hxacc => trivial
    case harea => exact hrsp56
    case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [← hO]
      refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_
      · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      · exact end_any5 hm' (by xent)
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      delta IAt P2.majSig
      dsimp only
      rcases v2 with _ | ⟨ifs, maj⟩
      ·
        obtain ⟨hr0, -⟩ := hres2
        have hr0' : s2.regs.rax.toBitVec.toNat = 0 := hr0
        have hrz : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hr0'
        xrun hk
        · rename_i hne
          exfalso
          rw [hrz] at hne
          simp at hne
        · xend
          rw [← hO]
          have hφ2' : φ2 ≤ φ1 := hφ2
          have hrt2' : a.rt.toNat ≤ rt2.toNat := hrt2
          refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none σ2 x2 φ2 rt2 ?_ rfl hsaved hkept
            ⟨@grt_run_none RState T.I a.a.g a.a.c _ _ _ _ hM1' hM2, hr0', hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2, hka2,
              Store.Ext.trans hext1 hext2, Nat.le_trans hφ2' hφ1', (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), hrt2', hroom2⟩ ?_
          · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
            rw [hsp]
          · show m ⊨ _
            simp only [grtSig]
            rw [← hsp]
            have hm2 : m ⊨ ((TmajRO s1.regs.rax.toBitVec a.a.g.cls[a.a.c] ∗ msRO (gMS a.a.q.gw) a.a.g.cls ∗
                (s.regs.rdi.toBitVec ↦₆₄ᵣ* a.a.q.gw) ∗ (gPre a.a.q.gw ↦₃₂ᵣ* P1.u32l a.a.g.pre) ∗
                (s1.regs.rax.toBitVec ↦₆₄ᵣ* tm) ∗ J) ∗
                (((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
                  memRegion (s.regs.rsp.toBitVec - 56#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 52#64) 4 ∗
                  memRegion (s.regs.rsp.toBitVec - 48#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 44#64) 4 ∗
                  memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
                  memRegion a.lo ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat) ∗
                  ((KCells T.V a.S a.B x2 ∗ KnotWords a.S a.lim φ2 false ∗ IbRoom a.S a.rb rt2 a.rl ∗
                    GRO a.a.G a.a.g a.a.q ∗ memRegion a.rt (rt2.toNat - a.rt.toNat)) ∗ R))) :=
              SepProp.Satisfies.mono (by xent) hm
            have hm3 := SepProp.Satisfies.mono (ret_mem h56 _ _ _ _ _ _) (SepProp.Satisfies.drop_left hm2)
            exact SepProp.Satisfies.mono (by xent) hm3
      · obtain ⟨hrm, hlm, hli⟩ := hres2
        dsimp only
        have hrm' : s2.regs.rax.toBitVec.toNat = maj := hrm
        have hwf2 := hrep2.1.wf
        have hm1 : 1 ≤ maj := P2.LiveE.pos hwf2 hlm
        have hm32 : maj < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hlm
        have hra32 : (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = maj := by
          rw [BitVec.toNat_setWidth, hrm', Nat.mod_eq_of_lt hm32]
        xrun hk
        · refine P2.wpS_sat_ex (entails_trans (by xent) (out_open a.rt rt2 s2.regs.rdx.toBitVec ifs
            a.a.g.cls[a.a.c].nIdx _)) fun J' => ?_
          refine P2.wpS_sat_pure (entails_refl _) fun ⟨hn, hin, hJ, hlt, hrd⟩ => ?_
          have hni : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 32))).toNat = ifs.length := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hn]
            exact htmok.nidx
          have hbl : a.a.g.pre.length + ifs.length + 1 < 2 ^ 32 := by
            rw [hn]; exact hbnd _ (List.getElem?_eq_getElem hcl)
          have hφ2' : φ2 ≤ φ1 := hφ2
          have hka2' : KAcc T.V a.S a.B x2 := hka2
          xcallK hfv with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim,
              ⟨a.a.g.pre.length + ifs.length, maj⟩⟩ : KArgs T.V NH) (frame := F3)
          case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
          case h14 => exact h14
          case h15 => exact h15
          case hregs =>
            refine ⟨?_, ?_, hlm⟩
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 32)) +
                BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat =
                a.a.g.pre.length + ifs.length
              rw [BitVec.toNat_add, hni, hnp]; lia
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = maj
              rw [BitVec.toNat_setWidth, hra32, Nat.mod_eq_of_lt (by lia)]
          case hrep => exact hrep2
          case hn => exact Nat.le_trans hφ2' (Nat.le_trans hφ1' hφ)
          case htop => exact Nat.le_trans hφ2' (Nat.le_trans hφ1' hφ)
          case hlo => exact hlim
          case hneed => show a.lo.toNat + nc + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; lia
          case hacc => exact hka2'
          case hxacc => trivial
          case harea => exact hrsp56
          case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; lia
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl ?_)
            rw [← hO]
            refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_
            · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
            · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
            · exact end_any5 hm' (by xent)
          case hret =>
            intro s3 tf σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            delta ConLecheX86.F2.Prove.F7.KAt
            dsimp only
            xrun hk
            have hrdi : ((BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 32)) +
                BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)) + 1#64) <<< 2).toNat =
                4 * (a.a.g.pre.length + ifs.length + 1) := by
              rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_add, hni, hnp, Nat.shiftLeft_eq]
              simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
              lia
            have hroom2' : IbRoomOK a.rb rt2 a.rl := hroom2
            have hrt2' : a.rt.toNat ≤ rt2.toNat := hrt2
            have hsub56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := hr56
            have hlo' : s.regs.rsp.toBitVec - 56#64 -
                BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat) = a.lo := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hsub56]; lia
            xcallRe hal with (⟨a.rb, rt2, a.rl⟩ : AllocArgs)
            case room => exact (s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat
            case hroom => rw [hsub56]; lia
            case hD => lia
            case hmem =>
              simp only [Reg64s.get64, ibAllocC, P2.callEntry_r14']
              rw [hlo', h14]
              xent
            case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; lia
            case hdf => first | rfl | exact hdf
            case hargs => exact hroom2'
            case hacc => show IbRoomAcc _ _ _; rw [P2.callEntry_r14', h14]; exact hra.mono hrt2' hroom2'.le2
            case hstk =>
              have := hrsp56.guard (slack := 0) (by rw [BitVec.toNat_sub, hsub56, BitVec.toNat_ofNat]; lia)
              simp only [Reg64s.get64]
              exact this
            case hend =>
              intro ra' a' s' hg hm'
              refine Runs.done (Or.inl ?_)
              rw [← hO]
              refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_
              · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
              · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
              · exact end_any5 hm' (by xent)
            case hret =>
              intro s4 hres4
              have hrax4 : s4.regs.rax.toBitVec = rt2 := hres4.1
              refine P2.wpS_sat_pure (by
                conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
                exact entails_refl _) (fun hal1 => ?_)
              simp only [Reg64s.get64, P2.callEntry_r14', P2.callEntry_rdi'] at hal1 ⊢
              rw [hlo', h14]
              rw [hrdi] at hal1 ⊢
              have hnb8 : round8 (4 * (a.a.g.pre.length + ifs.length + 1)) ≤ a.rl.toNat - rt2.toNat := by
                have := hroom2'.al_top; have := hroom2'.al_lim; have := hroom2'.le2; have := hal1.1
                unfold round8; lia
              have h8 : round8 (4 * (a.a.g.pre.length + ifs.length + 1)) % 8 = 0 := by unfold round8; lia
              have hro := P2.roomOK_alloc hroom2' hnb8 h8
              have hwb : WrOK rt2 (round8 (4 * (a.a.g.pre.length + ifs.length + 1))) :=
                (hra.mono hrt2' hroom2'.le2).2.2.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
              have hM3' : (@internFVarEF2 RState T.I (a.a.g.pre.length + ifs.length) maj) σ2 = .ok (tf, σ3) := by
                rw [tier_mkFVar]; exact hM3
              have hφ3' : φ3 ≤ φ2 := hφ3
              xrun hk
              xcut (.cp1 (⟨σ3, x3, φ3, rt2 + BitVec.ofNat 64 (round8 (4 * (a.a.g.pre.length + ifs.length + 1))),
                a.a.g.cls[a.a.c], tm, s2.regs.rdx.toBitVec, ifs, J', maj, tf, rt2, 0⟩ : CG T))
              · refine ⟨⟨?_, hdi, hrax1', hsi, rfl, hrax4, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, ?_, hkept, ?_, ?_,
                  ⟨s, hsp, hargs, hacc⟩, ?_, ⟨a.σ, σ2, hM1', hM2, hM3'⟩, List.getElem?_eq_getElem hcl, htmok, hn,
                  hJ, hgok, hrG, hrP, ?_, hrd, hwb, hrt2', hro.2, LiveE.ext hext3 hlm, hres3.2,
                  fun h hh => LiveE.ext hext3 (hli h hh), P2.GLive.ext (Store.Ext.trans hext2 hext3) hgl, hrep3,
                  ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka2' hgeo3,
                  Store.Ext.trans (Store.Ext.trans hext1 hext2) hext3,
                  Nat.le_trans hφ3' (Nat.le_trans hφ2' hφ1'), (ConLecheX86.F2.Prove.F7.KPadsKept.trans (Store.Ext.trans hext1 hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk), hro.1⟩, rfl, ?_, Nat.zero_le _⟩
                · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
                · first | rfl | exact hdf
                · rw [← hsaved.2.2.2.2.1]; exact h14
                · rw [← hsaved.2.2.2.2.2]; exact h15
                · rw [← hsp]; exact hal16
                · rw [← hrax1']; exact hrM
                · first | rfl | decide | simp
              · have hr3 : s3.regs.rax.toBitVec.toNat = tf := hres3.1
                have htf32 : tf < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hres3.2
                have hv3 : BitVec.setWidth 32 s3.regs.rax.toBitVec = BitVec.ofNat 32 tf := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_setWidth, hr3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htf32]
                have hv2 : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.ofNat 32 maj := by
                  apply BitVec.eq_of_toNat_eq; rw [hra32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm32]
                have hrax4' : s4.regs.rax.toBitVec = rt2 := hrax4
                rw [hv3, hv2, hrax4', hrax1', hdi, hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1] at hm
                have hm2 := SepProp.Satisfies.mono (by xent : _ ⊢ (TmajRO (gMS a.a.q.gw +
                  BitVec.ofNat 64 (64 * a.a.c)) a.a.g.cls[a.a.c] ∗ (msRO (gMS a.a.q.gw) a.a.g.cls ∗ J)) ∗ ?F) hm
                have hm3 := SepProp.Satisfies.drop_left hm2
                have e56 : s.regs.rsp.toBitVec - 56#64 + 56#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
                have e48 : s.regs.rsp.toBitVec - 56#64 + 48#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                have e40 : s.regs.rsp.toBitVec - 56#64 + 40#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                have e32 : s.regs.rsp.toBitVec - 56#64 + 32#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                have e24 : s.regs.rsp.toBitVec - 56#64 + 24#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                have e16 : s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                have e12 : s.regs.rsp.toBitVec - 56#64 + 12#64 = s.regs.rsp.toBitVec - 44#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                have e8 : s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                have e4 : s.regs.rsp.toBitVec - 56#64 + 4#64 = s.regs.rsp.toBitVec - 52#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                simp only [cpMem, nbuf, List.take_zero, u32h, List.map_nil, List.length_nil, Nat.mul_zero,
                  Nat.sub_zero, X86WP.Heap.pointsToWords32_nil, BitVec.add_zero, emp_sepConj]
                rw [e56, e48, e40, e32, e24, e16, e12, e8, e4]
                xsep hm3
              · show a.a.g.pre.length - 0 + ifs.length + 2 < 2 ^ 64
                lia
        · rename_i hz
          exfalso
          have h0 : maj = 0 := by rw [← hra32, hz]; rfl
          rw [h0] at hm1
          exact Nat.not_succ_le_zero 0 hm1

end ConLecheX86.F2.Prove.F11.G4.P5.Grt
