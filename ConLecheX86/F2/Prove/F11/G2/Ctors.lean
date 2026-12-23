import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.Ctors
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.Ctors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.F11.G2.Ctors

variable [XHost]

omit [XHost] in
theorem code_eq_text : ConLecheX86.Prove.F11.G2.Ctors.code = ConLecheX86.Text.F2.fn.ib_check_ctors := by rfl

/-! ## Small facts -/

/-! ## The model, one constructor at a time -/

/-- The model's rest after member `i`'s constructor `j`. -/
noncomputable def restC (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (x : CtorsA) (i j : Nat) : RM Unit :=
  (@checkSumCtorsF2 RState I mode fe fe (x.p.members.getD i default).cvT.name (pp x).lps (pp x).nP
      (x.p.members.getD i default).nIdx (pp x).resSort (pp x).isProp (pp x).large (x.p.members.getD i default).cvT
      ((x.p.members.getD i default).ctors.drop j)) >>= fun _ =>
    @checkBlockCtorsF2 RState I mode fe fe (pp x) (x.p.members.drop (i + 1))

/-- The model of the call at member `i`'s constructor `j` (`sumC`'s). -/
noncomputable def stepC (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (x : CtorsA) (i j : Nat) : RM Unit :=
  @checkSumCtorMkF2 RState I mode fe fe (x.p.members.getD i default).cvT.name x.p.lps x.p.nP
    (x.p.members.getD i default).nIdx x.p.resSort x.isProp x.p.large
    ((x.p.members.getD i default).ctors.getD j default).1 ((x.p.members.getD i default).ctors.getD j default).2
    (x.p.members.getD i default).cvT

/-- The model's rest from member `i` on. -/
noncomputable def restM (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (x : CtorsA) (i : Nat) : RM Unit :=
  @checkBlockCtorsF2 RState I mode fe fe (pp x) (x.p.members.drop i)

omit [XHost] in
theorem restM_succ (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (x : CtorsA) (i : Nat)
    (hi : i < x.p.members.length) : restM I mode fe x i = restC I mode fe x i 0 := by
  unfold restM restC
  rw [List.drop_eq_getElem_cons hi, getD_of_lt hi, List.drop_zero]
  rfl

omit [XHost] in
theorem restC_step (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (x : CtorsA) (i j : Nat)
    (hj : j < (x.p.members.getD i default).ctors.length) :
    restC I mode fe x i j = (stepC I mode fe x i j >>= fun _ => restC I mode fe x i (j + 1)) := by
  unfold restC stepC
  generalize x.p.members.getD i default = ms at hj ⊢
  rw [List.drop_eq_getElem_cons hj, getD_of_lt hj]
  simp only [checkSumCtorsF2, bind_assoc]
  rfl

omit [XHost] in
theorem restC_end (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (x : CtorsA) (i j : Nat)
    (hj : (x.p.members.getD i default).ctors.length ≤ j) :
    restC I mode fe x i j = restM I mode fe x (i + 1) := by
  unfold restC restM
  rw [List.drop_eq_nil_of_le hj]
  simp only [checkSumCtorsF2, pure_bind]

omit [XHost] in
theorem restM_end (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (x : CtorsA) (i : Nat)
    (hi : x.p.members.length ≤ i) : restM I mode fe x i = pure () := by
  unfold restM
  rw [List.drop_eq_nil_of_le hi]
  rfl

/-! ## The cuts -/

variable (T : TierI)

/-- The ghost of a loop head: member `i`, constructor `j`, the SHAPE header and member `i`'s MS words, the model
state, the image, the fuel word, the room's top. -/
structure G where
  i : Nat
  j : Nat
  hdr : List (BitVec 64)
  e : List (BitVec 64)
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

inductive Cut (T : TierI) | entry | mem (g : G T) | ctor (g : G T)

/-- The entry's memory beside the chunks. -/
def ERest (a : IArgs T CtorsA) (R : SepProp) (ra : Int64) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ a.a.b.cells ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- A loop head's memory beside the chunks; `c8` the cell `[rsp + 8]`. -/
def LRest (a : IArgs T CtorsA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (c8 : SepProp) :
    SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ c8 ∗
    (s.regs.rsp.toBitVec ↦₆₄ modeW a.a) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ a.a.b.cells ∗
    memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The facts of both loop heads. -/
def Common (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T CtorsA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rbx.toBitVec = a.a.pa ∧
    s.regs.rbp.toBitVec = MsAddr g.hdr g.i ∧ s.regs.r13.toBitVec.toNat = a.a.p.members.length - g.i ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (ctorsC T nd).args a s0 ∧ (ctorsC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ a.a.mode = mode ∧
    InRO a.a.R a.a.pa g.hdr ∧ ShapeHdr a.a.R a.a.b a.a.p g.hdr ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

/-- The whole model. -/
noncomputable abbrev whole (a : IArgs T CtorsA) : RM Unit :=
  @checkBlockCtorsF2 RState T.I a.a.mode a.fe a.fe (pp a.a) a.a.p.members

/-- The facts of the members' loop head, before member `g.i`. -/
def MemRegs (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T CtorsA) (t s : MachineData) (g : G T) : Prop :=
  Common T mode nd a t s g ∧ g.i ≤ a.a.p.members.length ∧
    Done (whole T a) (restM T.I a.a.mode a.fe a.a g.i) a.σ g.σ ∧ BndM a.a.p.members g.i ∧
    g.x.env = a.x.env

/-- The facts of the constructors' loop head, before member `g.i`'s constructor `g.j`. -/
def CtorRegs (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T CtorsA) (t s : MachineData) (g : G T) : Prop :=
  Common T mode nd a t s g ∧ g.i < a.a.p.members.length ∧
    InRO a.a.R (MsAddr g.hdr g.i) g.e ∧ g.e.length = 5 ∧
    (hi32 g.e 2).toNat = (a.a.p.members.getD g.i default).ctors.length ∧
    g.j ≤ (a.a.p.members.getD g.i default).ctors.length ∧
    s.regs.r12.toBitVec = CsAddr g.hdr g.e g.j ∧
    Done (whole T a) (restC T.I a.a.mode a.fe a.a g.i g.j) a.σ g.σ ∧
    BndM a.a.p.members g.i ∧ BndC a.a.p.members g.i g.j ∧ g.x.env = a.x.env

def cuts (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T CtorsA) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_check_ctors" | .mem _ => "ib_check_ctors__mem" | .ctor _ => "ib_check_ctors__ctor"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctorsC T nd).args a s ∧ (ctorsC T nd).acc a s ∧ a.a.mode = mode
    | .mem g => fun s => MemRegs T mode nd a t s g
    | .ctor g => fun s => CtorRegs T mode nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies (ROCells a.a.R ∗ ERest T a R ra s)
    | .mem g => fun s => SepProp.Satisfies (ROCells a.a.R ∗ LRest T a R ra t s g (memRegion
        (s.regs.rsp.toBitVec + 8#64) 8))
    | .ctor g => fun s => SepProp.Satisfies (ROCells a.a.R ∗ LRest T a R ra t s g
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 ((hi32 g.e 2).toNat - g.j)))
  meas
    | .entry => fun _ => 2 ^ 80
    | .mem g => fun _ => (a.a.p.members.length - g.i) * 2 ^ 33
    | .ctor g => fun _ => (a.a.p.members.length - g.i - 1) * 2 ^ 33 + ((hi32 g.e 2).toNat - g.j) + 1

theorem r_entry {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T CtorsA)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T mode nd a R ra t).Region ((ctorsC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hmode⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨hdi, ⟨hdr, hin, hH⟩, hlive⟩, hsi, -⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (64 + (96 + nd)) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have hrh := ro_acc hRacc hin
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := hH
  refine wpS_conseq (fun m hm => take_sat hin hm) ?_
  delta ERest
  rw [frame7 h56, ← hdi]
  rw [← hdi] at hrh
  have hhl8 : 8 < hdr.length := by rw [hhl]; decide
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hk32 : a.a.p.members.length < 2 ^ 32 := by
    have := (lo32 hdr 0).isLt; unfold ShK BlockShape.k at hK; omega
  xcut (.mem ⟨0, 0, hdr, [], a.σ, a.x, a.φ, a.rt⟩)
  · refine ⟨⟨?_, hdi, ?_, ?_, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, hmode,
      hin, ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩, hrep, IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩,
      Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩, Nat.zero_le _, Done.refl _ _, BndM.zero _, rfl⟩
    · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · simp [MsAddr]
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))).toNat = _
      rw [BitVec.ushiftRight_zero, u32_toNat]; unfold ShK BlockShape.k at hK; rw [hK]; rfl
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
  · rw [modeW_eq a.a _ _ hsi hLg, hbx, hbp, h12, h13, hdi] at hm
    refine give_sat hin ?_
    delta LRest
    dsimp only
    xnormt
    simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
    xsep hm
  · show a.a.p.members.length * 2 ^ 33 < 2 ^ 80
    omega

theorem r_mem {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T CtorsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T mode nd a R ra t).Region ((ctorsC T nd).Outcome 0 a R ra t) (.mem g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmode,
    hin, hH, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hik, hdone, hbd, henv⟩ := hpre
  obtain ⟨-, -, ⟨⟨-, -, hlive⟩, -⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (64 + (96 + nd)) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  rw [hts] at hsr hsw
  have hrh := ro_acc hRacc hin
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
  rw [← hrbx] at hrh
  have hhl8 : 8 < g.hdr.length := by rw [hhl]; decide
  delta LRest
  xrun hk
  case ht =>
    rename_i hz
    have hz' : s.regs.r13.toBitVec = 0#64 := by assumption
    have hiN : g.i = a.a.p.members.length := by
      have : s.regs.r13.toBitVec.toNat = 0 := by rw [hz']; rfl
      omega
    xend
    have hres : whole T a a.σ = .ok ((), g.σ) := hdone g.σ (by rw [restM_end _ _ _ _ _ (by omega)]; rfl)
    refine ConLecheX86.F2.Prove.F11.G2.ibXC.out_ret T () g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hres, trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ ⟨BndM.all hbd (by omega), henv⟩ ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    · rw [frame7 (lo := a.lo) (r := t.regs.rsp.toBitVec) (by omega), htsp]
      simp only [ctorsSig]
      xnormt
      have hm' := Satisfies.mono weak_frame hm
      xsep hm'
  case h.hf =>
    rename_i hnz
    have hne : (s.regs.r13.toBitVec == 0#64) = false := by assumption
    have hpos : g.i < a.a.p.members.length := by
      have h0 : s.regs.r13.toBitVec ≠ 0#64 := beq_eq_false_iff_ne.1 hne
      have : s.regs.r13.toBitVec.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    obtain ⟨e, heIn, hel, hname, htype, hdty, hnidx, hnct, hlps, hcs⟩ := hMs g.i hpos
    have hrd := ro_acc hRacc heIn
    have heIn' : InRO a.a.R s.regs.rbp.toBitVec e := by rw [hrbp]; exact heIn
    have hin' : InRO a.a.R s.regs.rbx.toBitVec g.hdr := by rw [hrbx]; exact hin
    have hrd' : RdOK s.regs.rbp.toBitVec (8 * e.length) := by rw [hrbp]; exact hrd
    have hel4 : 4 < e.length := by rw [hel]; decide
    refine wpS_conseq (fun m hm => take2_sat heIn' hin' hm) ?_
    xrun hk
    have hr12 : g.hdr.getD 7 0#64 + BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 0)) * 24#64 =
        CsAddr g.hdr e 0 := by
      rw [BitVec.ushiftRight_zero]; unfold CsAddr; apply BitVec.eq_of_toNat_eq
      have := (BitVec.setWidth 32 (e.getD 2 0#64)).isLt
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, u32_toNat, lo32, ConLecheX86.Prove.F11.G2.shCtors]
      omega
    have hc8 : BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 32)) =
        BitVec.ofNat 64 ((hi32 e 2).toNat - 0) := by
      apply BitVec.eq_of_toNat_eq
      rw [u32_toNat, BitVec.toNat_ofNat, Nat.sub_zero, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    xcut (.ctor ⟨g.i, 0, g.hdr, e, g.σ, g.x, g.φ, g.rt⟩)
    · refine ⟨⟨htsp, hrbx, hrbp, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmode,
        hin, hH, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hpos, heIn, hel, ?_, Nat.zero_le _, hr12, ?_, hbd,
        BndC.zero _ _, henv⟩
      · rw [getD_of_lt hpos]; exact hnct
      · exact Done.congr hdone (restM_succ _ _ _ _ _ hpos).symm
    · rw [hc8] at hm
      refine give2_sat heIn' hin' ?_
      delta LRest
      dsimp only
      xnormt
      xsep hm
    · show (a.a.p.members.length - g.i - 1) * 2 ^ 33 + ((hi32 e 2).toNat - 0) + 1 <
        (a.a.p.members.length - g.i) * 2 ^ 33
      have := (hi32 e 2).isLt
      have h1 : a.a.p.members.length - g.i = (a.a.p.members.length - g.i - 1) + 1 := by omega
      rw [h1, Nat.add_mul]
      omega

omit [XHost] in
theorem LRest_c8 {a : IArgs T CtorsA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T} {c c' : SepProp}
    (h : c ⊢ c') : LRest T a R ra t s g c ⊢ LRest T a R ra t s g c' := by
  unfold LRest
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left h))))))

theorem r_ctor {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hsu : (sumC T nd).Meets 0 (Kraken.Labels.label! "ib_check_sum_ctor"))
    (a : IArgs T CtorsA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T mode nd a R ra t).Region ((ctorsC T nd).Outcome 0 a R ra t) (.ctor g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmode,
    hin, hH, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hpos, heIn, hel, hnct, hj, hr12, hdone, hbd, hbc,
    henv⟩ := hpre
  obtain ⟨-, -, ⟨⟨-, -, hlive⟩, -, htb⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (64 + (96 + nd)) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  rw [hts] at hsr hsw
  have hn32 := (hi32 g.e 2).isLt
  delta LRest
  xrun hk
  case ht =>
    rename_i hz
    have hz' : BitVec.ofNat 64 ((BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).toNat - g.j) = 0#64 := by assumption
    have hjn : (hi32 g.e 2).toNat ≤ g.j := by
      have hX := (BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).isLt
      have h := congrArg BitVec.toNat hz'
      simp only [BitVec.toNat_ofNat] at h
      show (BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).toNat ≤ g.j
      omega
    xcut (.mem ⟨g.i + 1, 0, g.hdr, [], g.σ, g.x, g.φ, g.rt⟩)
    · refine ⟨⟨htsp, hrbx, ?_, ?_, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmode,
        hin, hH, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hpos, ?_,
        BndM.succ hpos hbd hbc (by rw [← hnct]; exact hjn), henv⟩
      · show s.regs.rbp.toBitVec + 40#64 = MsAddr g.hdr (g.i + 1)
        rw [hrbp]; unfold MsAddr; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · show (s.regs.r13.toBitVec - 1#64).toNat = _
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
        have := s.regs.r13.toBitVec.isLt
        omega
      · exact Done.congr hdone (restC_end _ _ _ _ _ _ (by rw [← hnct]; exact hjn)).symm
    · refine Satisfies.mono (sepConj_mono_right (LRest_c8 T (pointsTo64_memRegion _
        (BitVec.ofNat 64 ((BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).toNat - g.j))))) ?_
      delta LRest
      dsimp only
      xnormt
      xsep hm
    · show (a.a.p.members.length - (g.i + 1)) * 2 ^ 33 <
        (a.a.p.members.length - g.i - 1) * 2 ^ 33 + ((hi32 g.e 2).toNat - g.j) + 1
      omega
  case h.hf =>
    rename_i hnz
    have hne : (BitVec.ofNat 64 ((BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).toNat - g.j) == 0#64) = false := by
      assumption
    have hjn : g.j < (hi32 g.e 2).toNat := by
      have h0 := beq_eq_false_iff_ne.1 hne
      have : (BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).toNat - g.j ≠ 0 := by
        intro h; apply h0; rw [h]
      show g.j < (BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).toNat
      omega
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 64) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    refine ConLecheX86.F2.Prove.F11.G2.wpS_callIX T (F := ?F1) (by xtgt) hsu
      (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨⟨a.a.mode, a.a.R, a.a.b, a.a.pa, a.a.p⟩, g.i, g.j, a.a.isProp⟩⟩ : IArgs T SumA)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      delta IAt sumSig
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨⟨hrbx, ⟨g.hdr, hin, hH⟩, ShapeLive.ext hext hlive⟩, hpos, ?_, ⟨g.hdr, hin, hH, hrbp, g.e, heIn, hel, hr12⟩,
        ?_, htb⟩
      · rw [← hnct]; exact hjn
      · show (modeW a.a).toNat = _
        unfold modeW
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        cases a.a.isProp <;> cases a.a.p.large <;> decide
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + (96 + nd) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono hrt hroom.le2
    case hxacc => exact ⟨hRacc, hbacc⟩
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.G2.ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · iterate 9 apply any_absorb
        exact hm'
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
      cases v
      delta IAt sumSig
      dsimp only
      xrun hk
      have hc8 : BitVec.ofNat 64 ((BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).toNat - g.j) - 1#64 =
          BitVec.ofNat 64 ((BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).toNat - (g.j + 1)) := by
        have hX := (BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).isLt
        have hj' : g.j < (BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).toNat := hjn
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have hjl : g.j < (a.a.p.members.getD g.i default).ctors.length := by rw [← hnct]; exact hjn
      xcut (.ctor ⟨g.i, g.j + 1, g.hdr, g.e, σ1, x1, φ1, rt1⟩)
      · refine ⟨⟨htsp, hrbx, hrbp, hr13, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmode,
          hin, hH, hrep1, IGeom.trans T hgeo hgeo1, hka1, ConLecheX86.Model.Store.Ext.trans hext hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk),
          Nat.le_trans hrt hrt1, hroom1⟩, hpos, heIn, hel, hnct,
          (show g.j + 1 ≤ (a.a.p.members.getD g.i default).ctors.length by omega), ?_, ?_, hbd,
          BndC.succ hjl hbc hx1.1, hx1.2.trans henv⟩
        · first | rfl | exact hdf
        · show s.regs.r12.toBitVec + 24#64 = CsAddr g.hdr g.e (g.j + 1)
          rw [hr12]; unfold CsAddr; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · exact Done.bind (Done.congr hdone (restC_step _ _ _ _ _ _ hjl).symm) hM1
      · rw [hc8] at hm
        show m ⊨ _
        delta LRest
        dsimp only
        rw [← junk_join hrt hrt1]
        xnormt
        xsep hm
      · show (a.a.p.members.length - g.i - 1) * 2 ^ 33 + ((hi32 g.e 2).toNat - (g.j + 1)) + 1 <
          (a.a.p.members.length - g.i - 1) * 2 ^ 33 + ((hi32 g.e 2).toNat - g.j) + 1
        omega

/-- **`ib_check_ctors` meets its contract** on every host that holds the file's code, at every placement `k`,
whenever the code at `ib_check_sum_ctor` meets `sumC T nd`. -/
theorem ctors_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hsu : (sumC T nd).Meets 0 (Kraken.Labels.label! "ib_check_sum_ctor")) :
    (ctorsC T nd).Meets 0 (Kraken.Labels.label! "ib_check_ctors") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  refine (cuts T x.a.mode nd x R ra t).runs_label
    (fun | .entry => r_entry T hk _ nd x R ra t | .mem g => r_mem T hk _ nd x R ra t g
         | .ctor g => r_ctor T hk _ nd hsu x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, rfl⟩ ?_
  show t.dmem ⊨ ROCells x.a.R ∗ ERest T x R ra t
  have hm : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 0#64) 0 ∗
      ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb x.rt x.rl ∗
        (ROCells x.a.R ∗ x.a.b.cells) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := hmem
  simp only [memRegion_zero, emp_sepConj] at hm
  delta ERest
  xnormt
  xsep hm

/-- **`ib_check_ctors` meets its contract (THE RESULT).** The code the reader reads from the pinned text of
`ib_check_ctors`, placed anywhere in any host program, meets `ctorsC T nd` whenever the code at
`ib_check_sum_ctor` meets `sumC T nd`: for every model state the bytes stand for (`KRep`) and every block shape
whose header, member records and constructor records the read-only chunks hold, the call returns with M4b's
`checkBlockCtors x.mode fe fe {x.p with isProp := x.isProp} x.p.members` run from that state, or ends at a
give-up. -/
theorem ib_check_ctors_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k) (nd : Nat)
    (hsu : (sumC T nd).Meets 0 (Kraken.Labels.label! "ib_check_sum_ctor")) :
    (ctorsC T nd).Meets 0 (Kraken.Labels.label! "ib_check_ctors") :=
  ctors_meets_code T (code_eq_text ▸ hk) nd hsu

end ConLecheX86.F2.Prove.F11.G2.Ctors
