import ConLecheX86.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.Prove.F11.G4.P6RO
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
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
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil)

namespace ConLecheX86.F2.Prove.F11.G4.P1
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P1

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code code_eq_text)
open ConLecheX86.Prove.F11.G4.P2 (RoomHas InRoom TmLiveD GLive majSig MajA motSig MotA frame7
  wpS_sat_ex wpS_sat_pure wpS_sat_ent end_any')
open ConLecheX86.F2.Prove.F11.G4.P2 (majorIC motiveTyIC)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdCellsRO slotArrRO slotCellsRO SlotCellsRO)

variable [XHost]

/-! ## The read-only views are read-only plain (so a copy is kept, `Lend.dup`) -/

theorem mt_ro_hs (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

theorem mt_ro_cs (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (CsRO C cs Loc) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.pointsToWords64RO _ _)

theorem mt_ro_nfs (a : BitVec 64) (e : NestCtorNf) : ROPlain (NfsRO a e) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (mt_ro_hs _ _))

theorem mt_ro_nfsCells : ∀ (as : List (BitVec 64)) (es : List NestCtorNf), ROPlain (nfsCellsRO as es)
  | [], _ => ROPlain.emp
  | _ :: _, [] => ROPlain.emp
  | a :: as, e :: es => (mt_ro_nfs a e).sepConj (mt_ro_nfsCells as es)

theorem mt_ro_nfsTbl (T : BitVec 64) (es : List NestCtorNf) : ROPlain (NfsTblRO T es) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (mt_ro_nfsCells _ _))

theorem mt_ro_tmajw (a : BitVec 64) (M : TargetMajor) (tm : List (BitVec 64))
    (Loc : BitVec 64 → List Handle → Prop) : ROPlain (TmajROw a M tm Loc) :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj ((mt_ro_hs _ _).sepConj ((mt_ro_hs _ _).sepConj
    ((mt_ro_cs _ _ _).sepConj (mt_ro_nfsTbl _ _)))))

theorem mt_ro_tmaj (a : BitVec 64) (M : TargetMajor) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (TmajRO a M Loc) :=
  ROPlain.sepExists fun _ => mt_ro_tmajw _ _ _ _

theorem mt_ro_ms : ∀ (a : BitVec 64) (ms : List TargetMajor) (Loc : BitVec 64 → List Handle → Prop),
    ROPlain (msRO a ms Loc)
  | _, [], _ => ROPlain.emp
  | a, M :: ms, Loc => (mt_ro_tmaj a M Loc).sepConj (mt_ro_ms (a + 64#64) ms Loc)

theorem mt_ro_cctls : ∀ (as : List (BitVec 64)) (xss : List (List ClassCtor)), ROPlain (cctlsRO as xss)
  | [], _ => ROPlain.emp
  | _ :: _, [] => ROPlain.emp
  | a :: as, xs :: xss => (P6.roPlain_cctl a xs).sepConj (mt_ro_cctls as xss)

theorem mt_ro_ctors (A : BitVec 64) (xss : List (List ClassCtor)) : ROPlain (CtorsRO A xss) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (mt_ro_cctls _ _))

omit [XHost] in
theorem mt_ro_slotCells (o : BitVec 64) (sl : ClassSlot) (P : BitVec 64) : ROPlain (slotCellsRO o sl P) := by
  cases sl <;>
  exact (ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj
    ((ROPlain.pointsTo32RO _ _).sepConj (ROPlain.pointsTo64RO _ _))))

omit [XHost] in
theorem mt_ro_slotArr : ∀ (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)), ROPlain (slotArrRO A sls Ps)
  | _, [], _ => ROPlain.emp
  | _, _ :: _, [] => ROPlain.emp
  | A, sl :: sls, P :: Ps => (mt_ro_slotCells A sl P).sepConj (mt_ro_slotArr (A + 24#64) sls Ps)

omit [XHost] in
theorem mt_ro_rd (o : BitVec 64) (rd : ClassRead) (ncls : Nat) (SA RC : BitVec 64) (Ps : List (BitVec 64)) :
    ROPlain (RdRO o rd ncls SA RC Ps) :=
  ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj
    (ROPlain.pointsTo64RO _ _)))).sepConj (mt_ro_slotArr _ _ _)

/-- **A G read-only is read-only plain.** -/
theorem mt_ro_gro (a : BitVec 64) (g : ClassGen) (q : GGhost) : ROPlain (GRO a g q) :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj ((mt_ro_hs _ _).sepConj ((mt_ro_ms _ _ _).sepConj
    ((mt_ro_hs _ _).sepConj ((mt_ro_rd _ _ _ _ _ _).sepConj ((mt_ro_ctors _ _).sepConj (mt_ro_hs _ _)))))))

/-! ## What the callees make holds no read-only cell; lending the lists made -/

omit [XHost] in
theorem mt_noRO_roomHas (rt rt' : BitVec 64) (R : SepProp) : SepProp.NoRO (RoomHas rt rt' R) :=
  fun h hh => SepProp.NoRO.memRegion _ _ h (P2.RoomHas.forget h hh)

theorem mt_noRO_hsOut (L : BitVec 64) (hs : List Handle) : SepProp.NoRO (HsOut L hs) :=
  SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj (words32_noRO _ _)

theorem mt_hout_maj (nd : Nat) :
    ∀ (a : MajA) (v : Option (List Handle × Handle)) (s : MachineData) (rt rt' : BitVec 64),
      SepProp.NoRO ((majSig nd).out a v s rt rt')
  | _, none, _, _, _ => SepProp.NoRO.memRegion _ _
  | _, some _, _, _, _ => (SepProp.NoRO.pure _).sepConj (mt_noRO_roomHas _ _ _)

theorem mt_hout_bind :
    ∀ (a : BindA) (v : List Handle) (s : MachineData) (rt rt' : BitVec 64), SepProp.NoRO (bindSig.out a v s rt rt') :=
  fun _ _ _ _ _ => (SepProp.NoRO.pure _).sepConj ((mt_noRO_hsOut _ _).sepConj (SepProp.NoRO.memRegion _ _))

theorem mt_lends_hs (L : BitVec 64) (hs : List Handle) : Lends (HsOut L hs) (HsRO L hs) :=
  Lends.sepExists fun vs => (Lends.pure _).sepConj (lends_words32 L vs)

/-! ## Empty read-only lists (the default TMAJ's) -/

theorem mt_rd0 (a : BitVec 64) : RdOK a 0 := fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem mt_emp_hsRO (L : BitVec 64) : emp ⊢ HsRO L [] := by
  unfold HsRO
  refine entails_trans ?_ (sepExists_intro (P := fun vs : List (BitVec 32) =>
    ⌜vs.map BitVec.toNat = [] ∧ RdOK L (4 * vs.length)⌝ ∗ (L ↦₃₂ᵣ* vs)) [])
  rw [pure_sepConj_of_true ⟨rfl, mt_rd0 _⟩, pointsToWords32RO_nil]
  exact entails_refl _

theorem mt_emp_csRO (C : BitVec 64) (Loc : BitVec 64 → List Handle → Prop) : emp ⊢ CsRO C [] Loc := by
  unfold CsRO
  refine entails_trans ?_ (sepExists_intro (P := fun cw : List (BitVec 64) =>
    ⌜CsRep [] cw ∧ CsLps Loc [] cw ∧ RdOK C (8 * cw.length)⌝ ∗ (C ↦₆₄ᵣ* cw)) [])
  rw [pure_sepConj_of_true ⟨⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
    fun j hj => absurd hj (Nat.not_lt_zero _), mt_rd0 _⟩, pointsToWords64RO_nil]
  exact entails_refl _

theorem mt_emp_nfsTbl (T : BitVec 64) : emp ⊢ NfsTblRO T [] := by
  unfold NfsTblRO
  refine entails_trans ?_ (sepExists_intro (P := fun as : List (BitVec 64) =>
    ⌜as.length = ([] : List NestCtorNf).length ∧ RdOK T (8 * as.length)⌝ ∗ (T ↦₆₄ᵣ* as) ∗ nfsCellsRO as []) [])
  rw [pure_sepConj_of_true ⟨rfl, mt_rd0 _⟩, pointsToWords64RO_nil]
  simp only [nfsCellsRO, emp_sepConj]
  exact entails_refl _

omit [XHost] in
/-- The lists of a TMAJ whose words are the default's are empty, its index count 0. -/
theorem mt_default_lists {M : TargetMajor} {a ls : Handle} (h : TmOK M (tmDefaultWords a ls)) :
    M.ds = [] ∧ M.pfvs = [] ∧ M.ctors = [] ∧ M.nfs = [] ∧ M.nIdx = 0 ∧ M.nPc = 0 := by
  have hpc := h.npc
  have hix := h.nidx
  have hpf := h.npfvs
  have hct := h.nctors
  have hnf := h.nnfs
  have hds := h.nds
  simp only [TmNPc, TmNIdx, TmNPfvs, TmNCtors, TmNNfs, tmDefaultWords, lo32, hi32] at hpc hix hpf hct hnf
  simp at hpc hix hpf hct hnf
  refine ⟨?_, ?_, ?_, ?_, hix.symm, hpc.symm⟩
  · exact List.eq_nil_of_length_eq_zero (by rw [hds]; exact hpc.symm)
  · exact List.eq_nil_of_length_eq_zero hpf.symm
  · exact List.eq_nil_of_length_eq_zero hct.symm
  · exact List.eq_nil_of_length_eq_zero hnf.symm

/-- **A default TMAJ's words, read-only, are a TMAJ read-only.** -/
theorem mt_tmajRO_default {M : TargetMajor} {r : BitVec 64} {a ls : Handle} (h : TmOK M (tmDefaultWords a ls))
    (hr : RdOK r 64) : (r ↦₆₄ᵣ* tmDefaultWords a ls) ⊢ TmajRO r M := by
  obtain ⟨hds, hpf, hct, hnf, -, -⟩ := mt_default_lists h
  unfold TmajRO
  refine entails_trans ?_ (sepExists_intro (P := fun tm => TmajROw r M tm) (tmDefaultWords a ls))
  simp only [TmajROw, hds, hpf, hct, hnf]
  rw [pure_sepConj_of_true (show TmOK M (tmDefaultWords a ls) ∧ RdOK r 64 from ⟨h, hr⟩)]
  refine entails_trans (show (r ↦₆₄ᵣ* tmDefaultWords a ls) ⊢
      (r ↦₆₄ᵣ* tmDefaultWords a ls) ∗ (emp ∗ (emp ∗ (emp ∗ emp))) by
    simp only [sepConj_emp]; exact entails_refl _) ?_
  exact sepConj_mono_right (sepConj_mono (mt_emp_hsRO _) (sepConj_mono (mt_emp_hsRO _)
    (sepConj_mono (mt_emp_csRO _ _) (mt_emp_nfsTbl _))))

/-! ## The G opened and the MS refolded -/

/-- The pure facts of a G read-only (`GROw`'s). -/
def MtGF (a : BitVec 64) (g : ClassGen) (q : GGhost) : Prop :=
  GOK g q.gw ∧ RdOK a 64 ∧ q.rd.slots = g.slots ∧ G4T.MinorSlot.RdFits q.rd q.Ps ∧ RdOK (gRD q.gw) 24 ∧
    RdOK q.SA (24 * q.rd.slots.length)

theorem gro_unf {a : BitVec 64} {g : ClassGen} {q : GGhost} (hf : MtGF a g q) :
    GRO a g q = ((a ↦₆₄ᵣ* q.gw) ∗ HsRO (gParams q.gw) g.params ∗ msRO (gMS q.gw) g.cls ∗
      HsRO (gFormers q.gw) g.formerTys ∗ RdRO (gRD q.gw) q.rd g.cls.length q.SA q.RC q.Ps ∗
      CtorsRO (gCtors q.gw) g.ctors ∗ HsRO (gPre q.gw) g.pre) := by
  simp only [GRO, GROw]
  exact pure_sepConj_of_true hf _

/-- The MS refolded around its TMAJ `t`. -/
theorem mt_msRO_fold (A : BitVec 64) (ms : List TargetMajor) (t : Nat) (ht : t < ms.length)
    (tm : List (BitVec 64)) (hT : TmOK ms[t] tm ∧ RdOK (A + BitVec.ofNat 64 (64 * t)) 64) :
    msRO A (ms.take t) ∗ (((A + BitVec.ofNat 64 (64 * t)) ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) ms[t].ds ∗
      HsRO (tmPfvs tm) ms[t].pfvs ∗ CsRO (tmCtors tm) ms[t].ctors ∗ NfsTblRO (tmNfs tm) ms[t].nfs) ∗
      msRO (A + BitVec.ofNat 64 (64 * t) + 64#64) (ms.drop (t + 1)) ⊢ msRO A ms := by
  rw [P2.msRO_at A ms t ht]
  refine sepConj_mono_right (sepConj_mono_left ?_)
  refine SepProp.entails_trans ?_ (sepExists_intro (P := fun tm => TmajROw _ _ tm) tm)
  simp only [TmajROw, pure_sepConj_of_true hT]
  exact entails_refl _

/-- **The G and the in-range TMAJ, from a copy of the G** (what `ib_gen_major` is lent). -/
theorem gro_tmaj {a : BitVec 64} {g : ClassGen} {q : GGhost} (hf : MtGF a g q) {c : Nat} (hc : c < g.cls.length) :
    GRO a g q ⊢ GRO a g q ∗ TmajRO (gMS q.gw + BitVec.ofNat 64 (64 * c)) g.cls[c] := by
  rw [gro_unf hf, P2.msRO_at _ _ c hc]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_left (Lend.dup (mt_ro_tmaj _ _ _))))))) ?_
  xent

/-! ## The model's steps of `ClassGen.motiveTy` -/

section Model
variable (T : TierI)

omit [XHost] in
theorem mt_bind_inv {α β : Type} {x : RM α} {f : α → RM β} {s s' : RState} {r : β}
    (h : (x >>= f) s = .ok (r, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

omit [XHost] in
/-- A `mapM` that succeeds keeps the length. -/
theorem mt_mapM_length {f : Handle → RM Handle} : ∀ (xs : List Handle) {σ σ' : RState} {bs : List Handle},
    xs.mapM f σ = .ok (bs, σ') → bs.length = xs.length
  | [], σ, σ', bs, h => by
    simp only [List.mapM_nil, Pure.pure, StateT.pure] at h
    cases h; rfl
  | x :: xs, σ, σ', bs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, σ1, -, h2⟩ := mt_bind_inv h
    obtain ⟨bs', σ2, h3, h4⟩ := mt_bind_inv h2
    simp only [Pure.pure, StateT.pure] at h4
    cases h4
    simp only [List.length_cons, mt_mapM_length xs h3]

omit [XHost] in
theorem motiveTy_none {g : ClassGen} {c d : Nat} {σ0 σ1 σ2 : RState} {M : TargetMajor}
    (h1 : @targetMajorAtF2 RState T.I g.cls c σ0 = .ok (M, σ1))
    (h2 : @ConLecheX86.F2.Prove.F11.G4.P2.majorAfter RState T.I g M c d σ1 = .ok (none, σ2)) :
    @ClassGen.motiveTyF2 RState T.I g c d σ0 = .ok (none, σ2) := by
  have hmaj : @ClassGen.majorF2 RState T.I g c d σ0 = .ok (none, σ2) := by
    rw [@ConLecheX86.F2.Prove.F11.G4.P2.major_eq RState T.I g c d, RM.bind_ok h1]; exact h2
  unfold ClassGen.motiveTyF2
  rw [RM.bind_ok hmaj]; rfl

omit [XHost] in
theorem motiveTy_some {g : ClassGen} {c d : Nat} {σ0 σ1 σ2 σ3 σ4 σ5 σ6 : RState} {M : TargetMajor}
    {ifs bs : List Handle} {maj srt body r : Handle}
    (h1 : @targetMajorAtF2 RState T.I g.cls c σ0 = .ok (M, σ1))
    (h2 : @ConLecheX86.F2.Prove.F11.G4.P2.majorAfter RState T.I g M c d σ1 = .ok (some (ifs, maj), σ2))
    (h3 : @internSortEF2 RState T.I g.elim σ2 = .ok (srt, σ3))
    (h4 : @internForallEEF2 RState T.I maj srt σ3 = .ok (body, σ4))
    (h5 : @List.mapM (AM RState) _ Handle Handle (@classBinder RState T.I) ifs σ4 = .ok (bs, σ5))
    (h6 : @closeTelescopeF2 RState T.I bs d body σ5 = .ok (r, σ6)) :
    @ClassGen.motiveTyF2 RState T.I g c d σ0 = .ok (some r, σ6) := by
  have hmaj : @ClassGen.majorF2 RState T.I g c d σ0 = .ok (some (ifs, maj), σ2) := by
    rw [@ConLecheX86.F2.Prove.F11.G4.P2.major_eq RState T.I g c d, RM.bind_ok h1]; exact h2
  unfold ClassGen.motiveTyF2
  rw [RM.bind_ok hmaj]
  dsimp only
  change @internEF2 RState T.I (.sort g.elim) σ2 = _ at h3
  change @internEF2 RState T.I (.forallE maj srt) σ3 = _ at h4
  rw [RM.bind_ok h3, RM.bind_ok h4, RM.bind_ok h5, RM.bind_ok h6]; rfl

end Model

/-! ## Regions joined -/

omit [XHost] in
theorem mt_mr_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) = memRegion a (c.toNat - a.toNat) := by
  have hc := c.isLt
  rw [show c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) by omega,
    memRegion_split a _ _ (by omega)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  rw [Nat.mod_eq_of_lt (a := b.toNat - a.toNat) (by omega)]
  omega

omit [XHost] in
theorem mt_sat_replace {m : DataMem} {P X Y F : SepProp} (h : X ⊢ Y) (hm : m ⊨ P) (hP : P ⊢ X ∗ F) : m ⊨ Y ∗ F :=
  SepProp.Satisfies.mono (SepProp.entails_trans hP (sepConj_mono_left h)) hm

/-- **The room after the major, the binders and the telescope**: the major's records (`HsOut` and the rest `J`,
`[rt, rt2)`), the binders' list and its padding (`[rt2, rt3)`), the telescope's bytes (`[rt3, rt4)`), as bytes. -/
theorem mt_room_join {rt rt2 rt3 rt4 L : BitVec 64} {ifs bs : List Handle} {J : SepProp}
    (hJ : HsOut L ifs ∗ J ⊢ memRegion rt (rt2.toNat - rt.toNat)) (hbl : bs.length = ifs.length)
    (h1 : rt.toNat ≤ rt2.toNat) (hrt3 : rt3.toNat = rt2.toNat + round8 (4 * ifs.length))
    (h4 : rt3.toNat ≤ rt4.toNat) :
    (HsOut L ifs ∗ J) ∗ (HsOut rt2 bs ∗ memRegion (rt2 + BitVec.ofNat 64 (4 * ifs.length))
      (round8 (4 * ifs.length) - 4 * ifs.length)) ∗ memRegion rt3 (rt4.toNat - rt3.toNat) ⊢
      memRegion rt (rt4.toNat - rt.toNat) := by
  have hr4 := rt4.isLt
  have hr8 : 4 * ifs.length ≤ round8 (4 * ifs.length) := by unfold round8; omega
  refine entails_trans (sepConj_mono hJ (sepConj_mono_left (sepConj_mono_left
    (P2.hsOut_memRegion rt2 bs (by rw [hbl]; omega))))) ?_
  rw [hbl, ← memRegion_split rt2 _ _ (by omega),
    show 4 * ifs.length + (round8 (4 * ifs.length) - 4 * ifs.length) = rt3.toNat - rt2.toNat by omega,
    mt_mr_join (by omega) (by omega), mt_mr_join h1 (by omega)]
  exact entails_refl _

omit [XHost] in
theorem mt_words64_mr : ∀ (ws : List (BitVec 64)) (a : BitVec 64), 8 * ws.length ≤ 2 ^ 64 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | [], a, _ => by rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | w :: ws, a, h => by
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega,
      memRegion_split a 8 _ (by simp only [List.length_cons] at h; omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _)
      (mt_words64_mr ws _ (by simp only [List.length_cons] at h; omega))

omit [XHost] in
/-- A word list at `a` followed by the bytes `[b, c)` are the bytes `[a, c)`. -/
theorem mt_words_join {a b c : BitVec 64} {ws : List (BitVec 64)} (hb : b.toNat = a.toNat + 8 * ws.length)
    (hbc : b.toNat ≤ c.toNat) :
    (a ↦₆₄* ws) ∗ memRegion b (c.toNat - b.toNat) ⊢ memRegion a (c.toNat - a.toNat) := by
  have hc := c.isLt
  refine entails_trans (sepConj_mono_left (mt_words64_mr ws a (by omega))) ?_
  rw [show 8 * ws.length = b.toNat - a.toNat by omega, mt_mr_join (by omega) hbc]
  exact entails_refl _

/-! ## The proof: one cut (the entry); both arms of `ib_tmaj_at`, both of `ib_gen_major` -/

variable (T : TierI)

inductive CutMT | entry

def cutsMT (nd : Nat) (a : IArgs T MotA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutMT where
  lab | .entry => "ib_gen_motive_ty"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (motiveTyIC T nd).args a s ∧ (motiveTyIC T nd).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((motiveTyIC T nd).pre a t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

omit [XHost] in
theorem mt_zx {x : BitVec 64} {n : Nat} (h : x.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 x)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]

set_option maxHeartbeats 4000000 in
theorem mt_entry {k : Nat} (hk : XInfixAt code k) (nd nm nM : Nat) (hnm : nm + 48 ≤ nd) (hnM : nM + 48 ≤ nd)
    (htm : (tmajAtC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hmj : (majorIC T nM).Meets 0 (Kraken.Labels.label! "ib_gen_major"))
    (hso : (ConLecheX86.F2.Prove.F11.G4.mkSortK T nd).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hpi : (ConLecheX86.F2.Prove.F11.G4.mkPiK T nd).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hbd : (bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hct : (ConLecheX86.F2.Prove.F11.G4.closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (a : IArgs T MotA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsMT T nd a R ra t).Region ((motiveTyIC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hgl⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 64) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have hf : MtGF a.a.G a.a.g a.a.q := by
    simp only [motiveTyIC, motSig, GRO, GROw] at hmem
    delta ibC MachineData.noMem at hmem
    dsimp only at hmem
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hmem
    exact (sat_pure_sepConj.1 hmem).1
  have hgw8 : a.a.q.gw.length = 8 := hf.1.len
  have hrdG : RdOK s.regs.rdi.toBitVec (8 * a.a.q.gw.length) := by rw [hgw8, hdi]; exact hf.2.1
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
    have := harea.below (n := 64) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by bv_omega] at this
  have hs48 : memRegion (s.regs.rsp.toBitVec - 48#64) 8 =
      memRegion (s.regs.rsp.toBitVec - 48#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 44#64) 4 := by
    rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split _ 4 4 (by decide)]
    rw [show s.regs.rsp.toBitVec - 48#64 + BitVec.ofNat 64 4 = s.regs.rsp.toBitVec - 44#64 by bv_omega]
  generalize hO : (motiveTyIC T nd).Outcome 0 a R ra t = O
  simp only [motiveTyIC, motSig]
  delta ibC MachineData.noMem
  dsimp only
  rw [gro_unf hf, ← hdi, ← hsp, frame7 h56, hs48]
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hnc : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 32))).toNat =
      a.a.g.cls.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    exact hf.1.ncls
  xcallI htm with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl, ⟨gMS a.a.q.gw, a.a.g.cls, a.a.c⟩⟩ :
      IArgs T TmA) (frame := F1)
  case hmem =>
    delta IAt
    simp only [tmajAtSig]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨rfl, hnc, hsi, fun M hM => (hgl.cls M hM).1⟩
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (nm + 48) + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea'
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [← hO]
    refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    change @targetMajorAtF2 RState T.I a.a.g.cls a.a.c a.σ = .ok (v, σ1) at hM1
    change P1.TmLive σ1.store v at hres1
    delta IAt
    simp only [tmajAtSig]
    have hφ1' : φ1 ≤ a.φ := hφ1
    by_cases hc : a.a.c < a.a.g.cls.length
    ·
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      have hv : a.a.g.cls[a.a.c] = v ∧ a.σ = σ1 := by
        simp only [targetMajorAtF2, List.getElem?_eq_getElem hc] at hM1
        cases hM1
        exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hv
      refine wpS_sat_pure (by
        conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun ho => ?_)
      obtain ⟨hrax1, rfl⟩ := ho
      xrun hk
      xcallIL (mt_hout_maj nM) hmj with (⟨a.S, a.B, a.fe, x1, a.σ, φ1, a.lo, a.lim, a.rb, a.rt, a.rl,
          ⟨a.a.G, a.a.g, a.a.q, gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c), a.a.g.cls[a.a.c], a.a.c, a.a.d⟩⟩ :
          IArgs T MajA) emp emp (GRO a.a.G a.a.g a.a.q) (frame := F2)
      case hl => exact Lends.emp
      case hx =>
        show emp ∗ GRO a.a.G a.a.g a.a.q ⊢ GRO a.a.G a.a.g a.a.q ∗ TmajRO _ _
        rw [emp_sepConj]; exact gro_tmaj hf hc
      case hdup => exact Lend.dup (mt_ro_gro _ _ _)
      case hmem =>
        delta IAt
        dsimp only
        rw [gro_unf hf, ← hdi]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨hdi, hrax1, hsi, hdx, hgl, hgl.cls _ (List.getElem_mem hc)⟩
      case hrep => exact hrep1
      case htop => exact Nat.le_trans hφ1' hφ
      case hlo => exact hlim
      case hneed => show a.lo.toNat + (nM + 48) + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
      case hroom => exact hroom1
      case hacc => exact hka1
      case hracc => exact hra
      case hxacc => trivial
      case harea => exact harea'
      case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl ?_)
        rw [← hO]
        refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))
        · rw [F7.callEntry_r14]; exact h14'
        · rw [F7.callEntry_r15]; exact h15'
      case hret =>
        intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
        change @ConLecheX86.F2.Prove.F11.G4.P2.majorAfter RState T.I a.a.g a.a.g.cls[a.a.c] a.a.c a.a.d a.σ = .ok (v2, σ2) at hM2
        change KRep T.V a.fe x2 σ2 at hrep2
        have hφ2' : φ2 ≤ a.φ := Nat.le_trans hφ2 hφ1'
        delta IAt
        dsimp only
        rcases v2 with _ | ⟨ifs, maj⟩
        ·
          have hrax2 : s2.regs.rax.toBitVec.toNat = 0 := hres2.1
          simp only [majSig]
          xrun hk
          · rename_i hnz
            exfalso
            have h0 : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hrax2)
            rw [h0] at hnz
            simp at hnz
          · xend
            rw [← hO]
            refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none σ2 x2 φ2 rt2 ?_ (by first | rfl | exact hdf) ⟨hbx, hbp, h12, h13, h14', h15'⟩
              hkept ⟨motiveTy_none T hM1 hM2, hrax2, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2, hka2, hext2, hφ2', ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hrt2, hroom2⟩ ?_
            · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
              rw [hsp]
            · simp only [motSig]
              rw [← hsp, frame7 h56, hs48]
              xsep hm
        ·
          obtain ⟨hraxm, hlivem, hifs⟩ := hres2
          change s2.regs.rax.toBitVec.toNat = maj at hraxm
          have hwf2 := hrep2.1.wf
          have hm32 : maj < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hlivem
          have hmpos : 1 ≤ maj := P2.LiveE.pos hwf2 hlivem
          simp only [majSig, RoomHas]
          refine wpS_sat_pure (by
            conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
            exact entails_refl _) (fun hout2 => ?_)
          obtain ⟨hnix, hin2⟩ := hout2
          refine wpS_sat_ex (by
            conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
            exact entails_refl _) (fun J => ?_)
          refine wpS_sat_pure (by
            conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
            exact entails_refl _) (fun hJ => ?_)
          rw [gro_unf hf, ← hdi]
          have hel : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64))).toNat = a.a.g.elim := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
            exact hf.1.elim
          xrun hk
          rotate_left
          · have hz : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
            exfalso
            have h0 := congrArg BitVec.toNat hz
            rw [BitVec.toNat_setWidth, hraxm, Nat.mod_eq_of_lt hm32] at h0
            simp only [BitVec.toNat_ofNat] at h0
            simp only [Handle] at *
            omega
          xcallK hso with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨a.a.g.elim⟩⟩ : KArgs T.V G4.U1)
            (frame := F3)
          case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
          case h14 => exact h14
          case h15 => exact h15
          case hregs =>
            refine ⟨?_, P2.isSome_decodeL_ext hext2 hgl.elim⟩
            show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 0))).toNat = _
            rw [BitVec.ushiftRight_zero]; exact hel
          case hrep => exact hrep2
          case hn => exact Nat.le_trans hφ2' hφ
          case htop => exact Nat.le_trans hφ2' hφ
          case hlo => exact hlim
          case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
          case hacc => exact hka2
          case hxacc => trivial
          case harea => exact harea'
          case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl ?_)
            rw [← hO]
            refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))
            · rw [F7.callEntry_r14]; exact h14'
            · rw [F7.callEntry_r15]; exact h15'
          case hret =>
            intro s3 srt σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            delta ConLecheX86.F2.Prove.F7.KAt
            dsimp only
            change @internSortEF2 RState T.I a.a.g.elim σ2 = .ok (srt, σ3) at hM3
            obtain ⟨hrax3, hlive3⟩ : s3.regs.rax.toBitVec.toNat = srt ∧ LiveE σ3.store srt := hres3
            change KRep T.V a.fe x3 σ3 at hrep3
            change KGeom T.V x2 x3 at hgeo3
            change σ2.store.Ext σ3.store at hext3
            have hφ3' : φ3 ≤ a.φ := Nat.le_trans hφ3 hφ2'
            have hs32 : srt < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hlive3
            have hka3 : KAcc T.V a.S a.B x3 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka2 hgeo3
            xrun hk
            xcallK hpi with (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim, ⟨maj, srt⟩⟩ : KArgs T.V F7.HH)
              (frame := F4)
            case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
            case h14 => exact h14
            case h15 => exact h15
            case hregs => exact ⟨mt_zx hraxm hm32, mt_zx hrax3 hs32, hlivem.ext hext3, hlive3⟩
            case hrep => exact hrep3
            case hn => exact Nat.le_trans hφ3' hφ
            case htop => exact Nat.le_trans hφ3' hφ
            case hlo => exact hlim
            case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
            case hacc => exact hka3
            case hxacc => trivial
            case harea => exact harea'
            case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s' hg' hm'
              refine Runs.done (Or.inl ?_)
              rw [← hO]
              refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))
              · rw [F7.callEntry_r14]; exact h14'
              · rw [F7.callEntry_r15]; exact h15'
            case hret =>
              intro s4 body σ4 x4 φ4 hM4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
              delta ConLecheX86.F2.Prove.F7.KAt
              dsimp only
              change @internForallEEF2 RState T.I maj srt σ3 = .ok (body, σ4) at hM4
              obtain ⟨hrax4, hlive4⟩ : s4.regs.rax.toBitVec.toNat = body ∧ LiveE σ4.store body := hres4
              change KRep T.V a.fe x4 σ4 at hrep4
              change KGeom T.V x3 x4 at hgeo4
              change σ3.store.Ext σ4.store at hext4
              have hφ4' : φ4 ≤ a.φ := Nat.le_trans hφ4 hφ3'
              have hb32 : body < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4.1.wf2 hlive4
              have hka4 : KAcc T.V a.S a.B x4 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka3 hgeo4
              have hrax1' : s1.regs.rax.toBitVec = gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c) := hrax1
              rw [P2.msRO_at _ _ a.a.c hc]
              refine wpS_sat_ex (by
                conv => lhs; simp only [TmajRO, sepExists_sepConj, sepConj_sepExists]
                exact entails_refl _) (fun tm => ?_)
              refine wpS_sat_pure (by
                conv => lhs; simp only [TmajROw, sepConj_assoc, sepConj_pure_left_comm]
                exact entails_refl _) (fun hTm => ?_)
              rw [← hrax1']
              rw [← hrax1'] at hTm
              have htm8 : tm.length = 8 := hTm.1.len
              have hTrd : RdOK s1.regs.rax.toBitVec (8 * tm.length) := by rw [htm8]; exact hTm.2
              have hnI : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 32))).toNat = ifs.length := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hnix]
                exact hTm.1.nidx
              have hi32 : ifs.length < 2 ^ 32 := by
                rw [← hnI, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
                exact BitVec.isLt _
              xrun hk
              xcallIL mt_hout_bind hbd with (⟨a.S, a.B, a.fe, x4, σ4, φ4, a.lo, a.lim, a.rb, rt2, a.rl,
                  ⟨s2.regs.rdx.toBitVec, ifs⟩⟩ : IArgs T BindA) (HsOut s2.regs.rdx.toBitVec ifs)
                  (HsRO s2.regs.rdx.toBitVec ifs) emp (frame := F5)
              case hl => exact mt_lends_hs _ _
              case hx => show HsRO _ _ ∗ emp ⊢ HsRO _ _; rw [sepConj_emp]; exact entails_refl _
              case hdup => rw [sepConj_emp]; exact entails_refl _
              case hmem => delta IAt; dsimp only; xent
              case h14 => exact h14
              case h15 => exact h15
              case hregs => exact ⟨rfl, hnI, hi32, fun h hh => ((hifs h hh).ext hext3).ext hext4⟩
              case hrep => exact hrep4
              case htop => exact Nat.le_trans hφ4' hφ
              case hlo => exact hlim
              case hneed => show a.lo.toNat + 32 + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
              case hroom => exact hroom2
              case hacc => exact hka4
              case hracc => exact hra.mono hrt2 hroom2.le2
              case hxacc => trivial
              case harea => exact harea'
              case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
              case hdf => first | rfl | exact hdf
              case hend =>
                intro ra' a' s' hg' hm'
                refine Runs.done (Or.inl ?_)
                rw [← hO]
                refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))
                · rw [F7.callEntry_r14]; exact h14'
                · rw [F7.callEntry_r15]; exact h15'
              case hret =>
                intro s5 bs σ5 x5 φ5 rt3 hM5 hres5 hrep5 hgeo5 hka5 hext5 hφ5 hext5_pk hrt5 hroom5
                delta IAt
                dsimp only
                change @List.mapM (AM RState) _ Handle Handle (@classBinder RState T.I) ifs σ4 = .ok (bs, σ5) at hM5
                change (∀ h ∈ bs, LiveE σ5.store h) at hres5
                change KRep T.V a.fe x5 σ5 at hrep5
                have hφ5' : φ5 ≤ a.φ := Nat.le_trans hφ5 hφ4'
                have hbl : bs.length = ifs.length := mt_mapM_length ifs hM5
                simp only [bindSig]
                refine wpS_sat_pure (by
                  conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
                  exact entails_refl _) (fun hout5 => ?_)
                obtain ⟨hrax5, hrt3⟩ := hout5
                have hrax5' : s5.regs.rax.toBitVec = rt2 := hrax5
                xrun hk
                xcallIL (fun _ _ _ _ _ => SepProp.NoRO.memRegion _ _) hct with (⟨a.S, a.B, a.fe, x5, σ5, φ5, a.lo,
                    a.lim, a.rb, rt3, a.rl, ⟨rt2, bs, a.a.d, body⟩⟩ : IArgs T G4.CtA) (HsOut rt2 bs) (HsRO rt2 bs) emp
                    (frame := F6)
                case hl => exact mt_lends_hs _ _
                case hx => show HsRO _ _ ∗ emp ⊢ HsRO _ _; rw [sepConj_emp]; exact entails_refl _
                case hdup => rw [sepConj_emp]; exact entails_refl _
                case hmem => delta IAt; dsimp only; xent
                case h14 => exact h14
                case h15 => exact h15
                case hregs =>
                  exact ⟨hrax5', hnI.trans hbl.symm, hdx, mt_zx hrax4 hb32, hbl ▸ hi32, hlive4.ext hext5, hres5⟩
                case hrep => exact hrep5
                case htop => exact Nat.le_trans hφ5' hφ
                case hlo => exact hlim
                case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
                case hroom => exact hroom5
                case hacc => exact hka5
                case hracc => exact hra.mono (Nat.le_trans hrt2 hrt5) hroom5.le2
                case hxacc => trivial
                case harea => exact harea'
                case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
                case hdf => first | rfl | exact hdf
                case hend =>
                  intro ra' a' s' hg' hm'
                  refine Runs.done (Or.inl ?_)
                  rw [← hO]
                  refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))
                  · rw [F7.callEntry_r14]; exact h14'
                  · rw [F7.callEntry_r15]; exact h15'
                case hret =>
                  intro s6 r σ6 x6 φ6 rt4 hM6 hres6 hrep6 hgeo6 hka6 hext6 hφ6 hext6_pk hrt6 hroom6
                  delta IAt
                  dsimp only
                  xrun hk
                  xend
                  rw [← hO]
                  change @closeTelescopeF2 RState T.I bs a.a.d body σ5 = .ok (r, σ6) at hM6
                  obtain ⟨hrax6, hlive6⟩ : s6.regs.rax.toBitVec.toNat = r ∧ LiveE σ6.store r := hres6
                  change KRep T.V a.fe x6 σ6 at hrep6
                  have hr32 : r < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep6.1.wf2 hlive6
                  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (some r) σ6 x6 φ6 rt4 ?_ (by first | rfl | exact hdf)
                    ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept
                    ⟨motiveTy_some T hM1 hM2 hM3 hM4 hM5 hM6, ⟨mt_zx hrax6 hr32, hlive6⟩, hrep6,
                      ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2)
                        (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3)) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo4)) hgeo5) hgeo6, hka6,
                      (((hext2.trans hext3).trans hext4).trans hext5).trans hext6, Nat.le_trans hφ6 hφ5', (ConLecheX86.F2.Prove.F7.KPadsKept.trans (((hext2.trans hext3).trans hext4).trans hext5) hext6 (ConLecheX86.F2.Prove.F7.KPadsKept.trans ((hext2.trans hext3).trans hext4) hext5 (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext2.trans hext3) hext4 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk) hext4_pk) hext5_pk) hext6_pk),
                      Nat.le_trans hrt2 (Nat.le_trans hrt5 hrt6), hroom6⟩ ?_
                  · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
                    rw [hsp]
                  · rw [hrax1'] at hm
                    have hm2 := mt_sat_replace (mt_msRO_fold (gMS a.a.q.gw) a.a.g.cls a.a.c hc tm
                      ⟨hTm.1, by rw [← hrax1']; exact hTm.2⟩) hm (by xent)
                    have hJ' : HsOut s2.regs.rdx.toBitVec ifs ∗ J ⊢ memRegion a.rt (rt2.toNat - a.rt.toNat) := hJ
                    have hm3 := mt_sat_replace (mt_room_join hJ' hbl hrt2 hrt3 hrt6) hm2 (by xent)
                    simp only [motSig]
                    rw [gro_unf hf, ← hdi, ← hsp, frame7 h56, hs48]
                    xsep hm3
    ·
      rw [if_neg hc]
      refine wpS_sat_pure (by
        conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun ho => ?_)
      obtain ⟨hrax1, hrt1e, hTmD⟩ := ho
      obtain ⟨hdsD, -, -, -, -, -⟩ := mt_default_lists hTmD
      have hle1 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
      have hrt1e' : rt1.toNat = a.rt.toNat + 64 := hrt1e
      have hrdT : RdOK a.rt 64 := P2.rd_in hra.2.2.2 (Nat.le_refl _) (by omega)
      have hrt1w : rt1.toNat = a.rt.toNat + 8 * (tmDefaultWords v.ind v.lvls).length := hrt1e'
      have hext1' : a.σ.store.Ext σ1.store := hext1
      have hext1'_pk := hext1_pk
      xrun hk
      xcallIL (mt_hout_maj nM) hmj with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
          ⟨a.a.G, a.a.g, a.a.q, a.rt, v, a.a.c, a.a.d⟩⟩ : IArgs T MajA) (a.rt ↦₆₄* tmDefaultWords v.ind v.lvls)
          (a.rt ↦₆₄ᵣ* tmDefaultWords v.ind v.lvls) (GRO a.a.G a.a.g a.a.q) (frame := D2)
      case hl => exact Lends.pointsToWords64 _ _
      case hx =>
        show (a.rt ↦₆₄ᵣ* tmDefaultWords v.ind v.lvls) ∗ GRO a.a.G a.a.g a.a.q ⊢ GRO a.a.G a.a.g a.a.q ∗ TmajRO a.rt v
        refine entails_trans ?_ (sepConj_mono_right (mt_tmajRO_default hTmD hrdT))
        xent
      case hdup => exact Lend.dup (mt_ro_gro _ _ _)
      case hmem =>
        delta IAt
        dsimp only
        rw [gro_unf hf, ← hdi]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs =>
        exact ⟨hdi, hrax1, hsi, hdx, hgl.ext hext1', hres1, fun h hh => absurd (hdsD ▸ hh) List.not_mem_nil⟩
      case hrep => exact hrep1
      case htop => exact Nat.le_trans hφ1' hφ
      case hlo => exact hlim
      case hneed => show a.lo.toNat + (nM + 48) + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
      case hroom => exact hroom1
      case hacc => exact hka1
      case hracc => exact hra.mono hrt1 hroom1.le2
      case hxacc => trivial
      case harea => exact harea'
      case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl ?_)
        rw [← hO]
        refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))
        · rw [F7.callEntry_r14]; exact h14'
        · rw [F7.callEntry_r15]; exact h15'
      case hret =>
        intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
        change @ConLecheX86.F2.Prove.F11.G4.P2.majorAfter RState T.I a.a.g v a.a.c a.a.d σ1 = .ok (v2, σ2) at hM2
        have hext2' : a.σ.store.Ext σ2.store := hext1'.trans hext2
        have hext2'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2 hext1'_pk hext2_pk)
        change KRep T.V a.fe x2 σ2 at hrep2
        have hφ2' : φ2 ≤ a.φ := Nat.le_trans hφ2 hφ1'
        delta IAt
        dsimp only
        rcases v2 with _ | ⟨ifs, maj⟩
        ·
          have hrax2 : s2.regs.rax.toBitVec.toNat = 0 := hres2.1
          simp only [majSig]
          xrun hk
          · rename_i hnz
            exfalso
            have h0 : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hrax2)
            rw [h0] at hnz
            simp at hnz
          · xend
            rw [← hO]
            refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none σ2 x2 φ2 rt2 ?_ (by first | rfl | exact hdf) ⟨hbx, hbp, h12, h13, h14', h15'⟩
              hkept ⟨motiveTy_none T hM1 hM2, hrax2, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2, hka2, hext2', hφ2', hext2'_pk,
                Nat.le_trans hrt1 hrt2, hroom2⟩ ?_
            · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
              rw [hsp]
            · have hm' := mt_sat_replace (mt_words_join hrt1w hrt2) hm (by xent)
              simp only [motSig]
              rw [← hsp, frame7 h56, hs48]
              xsep hm'
        ·
          obtain ⟨hraxm, hlivem, hifs⟩ := hres2
          change s2.regs.rax.toBitVec.toNat = maj at hraxm
          have hwf2 := hrep2.1.wf
          have hm32 : maj < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hlivem
          have hmpos : 1 ≤ maj := P2.LiveE.pos hwf2 hlivem
          simp only [majSig, RoomHas]
          refine wpS_sat_pure (by
            conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
            exact entails_refl _) (fun hout2 => ?_)
          obtain ⟨hnix, hin2⟩ := hout2
          refine wpS_sat_ex (by
            conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
            exact entails_refl _) (fun J => ?_)
          refine wpS_sat_pure (by
            conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
            exact entails_refl _) (fun hJ => ?_)
          rw [gro_unf hf, ← hdi]
          have hel : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64))).toNat = a.a.g.elim := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
            exact hf.1.elim
          xrun hk
          rotate_left
          · have hz : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
            exfalso
            have h0 := congrArg BitVec.toNat hz
            rw [BitVec.toNat_setWidth, hraxm, Nat.mod_eq_of_lt hm32] at h0
            simp only [BitVec.toNat_ofNat] at h0
            simp only [Handle] at *
            omega
          xcallK hso with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨a.a.g.elim⟩⟩ : KArgs T.V G4.U1)
            (frame := D3)
          case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
          case h14 => exact h14
          case h15 => exact h15
          case hregs =>
            refine ⟨?_, P2.isSome_decodeL_ext hext2' hgl.elim⟩
            show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 0))).toNat = _
            rw [BitVec.ushiftRight_zero]; exact hel
          case hrep => exact hrep2
          case hn => exact Nat.le_trans hφ2' hφ
          case htop => exact Nat.le_trans hφ2' hφ
          case hlo => exact hlim
          case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
          case hacc => exact hka2
          case hxacc => trivial
          case harea => exact harea'
          case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl ?_)
            rw [← hO]
            refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))
            · rw [F7.callEntry_r14]; exact h14'
            · rw [F7.callEntry_r15]; exact h15'
          case hret =>
            intro s3 srt σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            delta ConLecheX86.F2.Prove.F7.KAt
            dsimp only
            change @internSortEF2 RState T.I a.a.g.elim σ2 = .ok (srt, σ3) at hM3
            obtain ⟨hrax3, hlive3⟩ : s3.regs.rax.toBitVec.toNat = srt ∧ LiveE σ3.store srt := hres3
            change KRep T.V a.fe x3 σ3 at hrep3
            change KGeom T.V x2 x3 at hgeo3
            change σ2.store.Ext σ3.store at hext3
            have hφ3' : φ3 ≤ a.φ := Nat.le_trans hφ3 hφ2'
            have hs32 : srt < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hlive3
            have hka3 : KAcc T.V a.S a.B x3 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka2 hgeo3
            xrun hk
            xcallK hpi with (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim, ⟨maj, srt⟩⟩ : KArgs T.V F7.HH)
              (frame := D4)
            case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
            case h14 => exact h14
            case h15 => exact h15
            case hregs => exact ⟨mt_zx hraxm hm32, mt_zx hrax3 hs32, hlivem.ext hext3, hlive3⟩
            case hrep => exact hrep3
            case hn => exact Nat.le_trans hφ3' hφ
            case htop => exact Nat.le_trans hφ3' hφ
            case hlo => exact hlim
            case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
            case hacc => exact hka3
            case hxacc => trivial
            case harea => exact harea'
            case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s' hg' hm'
              refine Runs.done (Or.inl ?_)
              rw [← hO]
              refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))
              · rw [F7.callEntry_r14]; exact h14'
              · rw [F7.callEntry_r15]; exact h15'
            case hret =>
              intro s4 body σ4 x4 φ4 hM4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
              delta ConLecheX86.F2.Prove.F7.KAt
              dsimp only
              change @internForallEEF2 RState T.I maj srt σ3 = .ok (body, σ4) at hM4
              obtain ⟨hrax4, hlive4⟩ : s4.regs.rax.toBitVec.toNat = body ∧ LiveE σ4.store body := hres4
              change KRep T.V a.fe x4 σ4 at hrep4
              change KGeom T.V x3 x4 at hgeo4
              change σ3.store.Ext σ4.store at hext4
              have hφ4' : φ4 ≤ a.φ := Nat.le_trans hφ4 hφ3'
              have hb32 : body < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4.1.wf2 hlive4
              have hka4 : KAcc T.V a.S a.B x4 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka3 hgeo4
              have hrax1' : s1.regs.rax.toBitVec = a.rt := hrax1
              rw [show (a.rt ↦₆₄* tmDefaultWords v.ind v.lvls) =
                (s1.regs.rax.toBitVec ↦₆₄* tmDefaultWords v.ind v.lvls) by rw [hrax1']]
              have hTrd : RdOK s1.regs.rax.toBitVec (8 * (tmDefaultWords v.ind v.lvls).length) := by
                rw [hrax1']; exact hrdT
              have hnI : (BitVec.setWidth 64 (BitVec.setWidth 32
                  ((tmDefaultWords v.ind v.lvls).getD 1 0#64 >>> 32))).toNat = ifs.length := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hnix]
                exact hTmD.nidx
              have hi32 : ifs.length < 2 ^ 32 := by
                rw [← hnI, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
                exact BitVec.isLt _
              xrun hk
              xcallIL mt_hout_bind hbd with (⟨a.S, a.B, a.fe, x4, σ4, φ4, a.lo, a.lim, a.rb, rt2, a.rl,
                  ⟨s2.regs.rdx.toBitVec, ifs⟩⟩ : IArgs T BindA) (HsOut s2.regs.rdx.toBitVec ifs)
                  (HsRO s2.regs.rdx.toBitVec ifs) emp (frame := D5)
              case hl => exact mt_lends_hs _ _
              case hx => show HsRO _ _ ∗ emp ⊢ HsRO _ _; rw [sepConj_emp]; exact entails_refl _
              case hdup => rw [sepConj_emp]; exact entails_refl _
              case hmem => delta IAt; dsimp only; xent
              case h14 => exact h14
              case h15 => exact h15
              case hregs => exact ⟨rfl, hnI, hi32, fun h hh => ((hifs h hh).ext hext3).ext hext4⟩
              case hrep => exact hrep4
              case htop => exact Nat.le_trans hφ4' hφ
              case hlo => exact hlim
              case hneed => show a.lo.toNat + 32 + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
              case hroom => exact hroom2
              case hacc => exact hka4
              case hracc => exact hra.mono (Nat.le_trans hrt1 hrt2) hroom2.le2
              case hxacc => trivial
              case harea => exact harea'
              case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
              case hdf => first | rfl | exact hdf
              case hend =>
                intro ra' a' s' hg' hm'
                refine Runs.done (Or.inl ?_)
                rw [← hO]
                refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))
                · rw [F7.callEntry_r14]; exact h14'
                · rw [F7.callEntry_r15]; exact h15'
              case hret =>
                intro s5 bs σ5 x5 φ5 rt3 hM5 hres5 hrep5 hgeo5 hka5 hext5 hφ5 hext5_pk hrt5 hroom5
                delta IAt
                dsimp only
                change @List.mapM (AM RState) _ Handle Handle (@classBinder RState T.I) ifs σ4 = .ok (bs, σ5) at hM5
                change (∀ h ∈ bs, LiveE σ5.store h) at hres5
                change KRep T.V a.fe x5 σ5 at hrep5
                have hφ5' : φ5 ≤ a.φ := Nat.le_trans hφ5 hφ4'
                have hbl : bs.length = ifs.length := mt_mapM_length ifs hM5
                simp only [bindSig]
                refine wpS_sat_pure (by
                  conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
                  exact entails_refl _) (fun hout5 => ?_)
                obtain ⟨hrax5, hrt3⟩ := hout5
                have hrax5' : s5.regs.rax.toBitVec = rt2 := hrax5
                xrun hk
                xcallIL (fun _ _ _ _ _ => SepProp.NoRO.memRegion _ _) hct with (⟨a.S, a.B, a.fe, x5, σ5, φ5, a.lo,
                    a.lim, a.rb, rt3, a.rl, ⟨rt2, bs, a.a.d, body⟩⟩ : IArgs T G4.CtA) (HsOut rt2 bs) (HsRO rt2 bs) emp
                    (frame := D6)
                case hl => exact mt_lends_hs _ _
                case hx => show HsRO _ _ ∗ emp ⊢ HsRO _ _; rw [sepConj_emp]; exact entails_refl _
                case hdup => rw [sepConj_emp]; exact entails_refl _
                case hmem => delta IAt; dsimp only; xent
                case h14 => exact h14
                case h15 => exact h15
                case hregs =>
                  exact ⟨hrax5', hnI.trans hbl.symm, hdx, mt_zx hrax4 hb32, hbl ▸ hi32, hlive4.ext hext5, hres5⟩
                case hrep => exact hrep5
                case htop => exact Nat.le_trans hφ5' hφ
                case hlo => exact hlim
                case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
                case hroom => exact hroom5
                case hacc => exact hka5
                case hracc => exact hra.mono (Nat.le_trans hrt1 (Nat.le_trans hrt2 hrt5)) hroom5.le2
                case hxacc => trivial
                case harea => exact harea'
                case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
                case hdf => first | rfl | exact hdf
                case hend =>
                  intro ra' a' s' hg' hm'
                  refine Runs.done (Or.inl ?_)
                  rw [← hO]
                  refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))
                  · rw [F7.callEntry_r14]; exact h14'
                  · rw [F7.callEntry_r15]; exact h15'
                case hret =>
                  intro s6 r σ6 x6 φ6 rt4 hM6 hres6 hrep6 hgeo6 hka6 hext6 hφ6 hext6_pk hrt6 hroom6
                  delta IAt
                  dsimp only
                  xrun hk
                  xend
                  rw [← hO]
                  change @closeTelescopeF2 RState T.I bs a.a.d body σ5 = .ok (r, σ6) at hM6
                  obtain ⟨hrax6, hlive6⟩ : s6.regs.rax.toBitVec.toNat = r ∧ LiveE σ6.store r := hres6
                  change KRep T.V a.fe x6 σ6 at hrep6
                  have hr32 : r < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep6.1.wf2 hlive6
                  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (some r) σ6 x6 φ6 rt4 ?_ (by first | rfl | exact hdf)
                    ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept
                    ⟨motiveTy_some T hM1 hM2 hM3 hM4 hM5 hM6, ⟨mt_zx hrax6 hr32, hlive6⟩, hrep6,
                      ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2)
                        (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3)) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo4)) hgeo5) hgeo6, hka6,
                      (((hext2'.trans hext3).trans hext4).trans hext5).trans hext6, Nat.le_trans hφ6 hφ5', (ConLecheX86.F2.Prove.F7.KPadsKept.trans (((hext2'.trans hext3).trans hext4).trans hext5) hext6 (ConLecheX86.F2.Prove.F7.KPadsKept.trans ((hext2'.trans hext3).trans hext4) hext5 (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext2'.trans hext3) hext4 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2' hext3 hext2'_pk hext3_pk) hext4_pk) hext5_pk) hext6_pk),
                      Nat.le_trans hrt1 (Nat.le_trans hrt2 (Nat.le_trans hrt5 hrt6)), hroom6⟩ ?_
                  · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
                    rw [hsp]
                  · rw [hrax1'] at hm
                    have hJ' : HsOut s2.regs.rdx.toBitVec ifs ∗ J ⊢ memRegion rt1 (rt2.toNat - rt1.toNat) := hJ
                    have hm3 := mt_sat_replace (mt_room_join hJ' hbl hrt2 hrt3 hrt6) hm (by xent)
                    have hm4 := mt_sat_replace (mt_words_join hrt1w (Nat.le_trans hrt2 (Nat.le_trans hrt5 hrt6)))
                      hm3 (by xent)
                    simp only [motSig]
                    rw [gro_unf hf, ← hdi, ← hsp, frame7 h56, hs48]
                    xsep hm4

theorem motiveTy_meets_code {k : Nat} (hk : XInfixAt code k) (nd nm nM : Nat) (hnm : nm + 48 ≤ nd)
    (hnM : nM + 48 ≤ nd)
    (htm : (tmajAtC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hmj : (majorIC T nM).Meets 0 (Kraken.Labels.label! "ib_gen_major"))
    (hso : (ConLecheX86.F2.Prove.F11.G4.mkSortK T nd).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hpi : (ConLecheX86.F2.Prove.F11.G4.mkPiK T nd).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hbd : (bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hct : (ConLecheX86.F2.Prove.F11.G4.closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele")) :
    (motiveTyIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_motive_ty") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsMT T nd x R ra t).runs_label
    (fun | .entry => mt_entry T hk nd nm nM hnm hnM htm hmj hso hpi hbd hct x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_gen_motive_ty_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k)
    (nd nm nM : Nat) (hnm : nm + 48 ≤ nd) (hnM : nM + 48 ≤ nd) (_hnb : 32 ≤ nd)
    (_hno : ∀ S B (x : KImg T.V), SepProp.NoRO (KCells T.V S B x))
    (htm : (tmajAtC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hmj : (majorIC T nM).Meets 0 (Kraken.Labels.label! "ib_gen_major"))
    (hso : (ConLecheX86.F2.Prove.F11.G4.mkSortK T nd).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hpi : (ConLecheX86.F2.Prove.F11.G4.mkPiK T nd).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hbd : (bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hct : (ConLecheX86.F2.Prove.F11.G4.closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele")) :
    (motiveTyIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_motive_ty") :=
  motiveTy_meets_code T (code_eq_text ▸ hk) nd nm nM hnm hnM htm hmj hso hpi hbd hct

end ConLecheX86.F2.Prove.F11.G4.P1
