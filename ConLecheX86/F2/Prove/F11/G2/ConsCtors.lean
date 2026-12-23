import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import X86WP.Heap.Words
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.OvlPushKeep
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.ConsCtors

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.ConsCtors
open_if_ns ConLecheX86.Prove.F11.G2.ConsCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf

variable [XHost]

omit [XHost] in
theorem code_eq_text : ConLecheX86.Prove.F11.G2.ConsCtors.code = ConLecheX86.Text.F2.fn.ib_cons_ctors := by rfl

/-! ## Small facts -/

/-! ## The memory around the calls -/

variable (T : TierI)

omit [XHost] in
theorem iat_pure_l {β : Type} (y : IArgs T β) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) (φp : Prop)
    (X : SepProp) (r : BitVec 64) (F : SepProp) :
    IAt T y x φ rt (emp ∗ (⌜φp⌝ ∗ X)) r F = (⌜φp⌝ ∗ IAt T y x φ rt X r F) := by
  simp only [IAt, emp_sepConj]
  rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, sepConj_pure_left_comm]

omit [XHost] in
theorem iat_pure_r {β : Type} (y : IArgs T β) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) (φp : Prop)
    (X : SepProp) (r : BitVec 64) (F : SepProp) :
    IAt T y x φ rt (X ∗ ⌜φp⌝) r F = (⌜φp⌝ ∗ IAt T y x φ rt X r F) := by
  simp only [IAt]
  rw [sepConj_comm X ⌜φp⌝, sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm,
    sepConj_pure_left_comm]

omit [XHost] in
theorem iat_mono {β : Type} (y : IArgs T β) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) {X X' : SepProp}
    (r : BitVec 64) (F : SepProp) (h : X ⊢ X') : IAt T y x φ rt X r F ⊢ IAt T y x φ rt X' r F := by
  simp only [IAt]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h)))

/-! ## The model: the view, one constructor at a time -/

/-! ## The model: the T15 bumps still to come -/

omit [XHost] in
/-- The state the function ends at: `consC`'s step, `bumpLGenN` over the constructor count, run from the call's. -/
abbrev finalσ (a : IArgs T ShA) : RState :=
  Nat.repeat T.I.bumpGen (a.a.p.ctorGroups.foldl (fun n cg => n + cg.2.length) 0) a.σ

omit [XHost] in
/-- The bumps leave the store alone (`TierI.store_bumpGen`'s word, `n` times). -/
theorem store_repeat (n : Nat) (s : RState) : (Nat.repeat T.I.bumpGen n s).store = s.store := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (T.I.bumpGen (Nat.repeat T.I.bumpGen n s)).store = s.store
    rw [T.bumpGen_eq]; exact ih

omit [XHost] in
/-- Two states the bumps take to one state hold the same store. -/
theorem store_of_gen {n m : Nat} {s s' : RState}
    (h : Nat.repeat T.I.bumpGen n s = Nat.repeat T.I.bumpGen m s') : s.store = s'.store := by
  have := congrArg RState.store h
  rwa [store_repeat, store_repeat] at this

omit [XHost] in
theorem gen_step {a : IArgs T ShA} {i j : Nat} {σ : RState}
    (hj : j < (a.a.p.members.getD i default).ctors.length)
    (h : Nat.repeat T.I.bumpGen (ConLecheX86.Prove.F11.G2.ConsCtors.restCN a.a.p i j) σ = finalσ T a) :
    Nat.repeat T.I.bumpGen (ConLecheX86.Prove.F11.G2.ConsCtors.restCN a.a.p i (j + 1)) (T.I.bumpGen σ) = finalσ T a := by
  rw [← h, ConLecheX86.Prove.F11.G2.ConsCtors.restCN_step _ _ _ hj, ConLecheX86.Prove.F11.G2.ConsCtors.repeat_succ_in]

/-! ## The cuts -/

structure G where
  i : Nat
  j : Nat
  hdr : List (BitVec 64)
  e : List (BitVec 64)
  fe : EnvV
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  σ : RState

inductive Cut (T : TierI) | entry | mem (g : G T) | ctor (g : G T)

/-- The entry's memory beside the chunks. -/
def ERest (a : IArgs T ShA) (R : SepProp) (ra : Int64) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ a.a.b.cells ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- A loop head's memory beside the chunks; `c0` the cell `[rsp]`. -/
def LRest (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (c0 : SepProp) :
    SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ c0 ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ a.a.b.cells ∗
    memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def Common (L : EnvLink T.V) (nd : Nat) (a : IArgs T ShA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rbx.toBitVec = a.a.pa ∧
    s.regs.rbp.toBitVec = MsAddr g.hdr g.i ∧ s.regs.r13.toBitVec.toNat = a.a.p.members.length - g.i ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (consC T nd).args a s0 ∧ (consC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    InRO a.a.R a.a.pa g.hdr ∧ ShapeHdr a.a.R a.a.b a.a.p g.hdr ∧
    KRep T.V g.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧
    ConLecheX86.Prove.F11.Nest.EnvPfxKeep (L.img a.x.env) (L.img g.x.env)

/-- The view the function ends at. -/
abbrev final (a : IArgs T ShA) : EnvV := consBlockCtors a.a.p.nP a.a.p.ctorGroups a.fe

/-- The facts of the members' loop head, before member `g.i`. -/
def MemRegs (L : EnvLink T.V) (nd : Nat) (a : IArgs T ShA) (t s : MachineData) (g : G T) : Prop :=
  Common T L nd a t s g ∧ g.i ≤ a.a.p.members.length ∧ ConLecheX86.Prove.F11.G2.ConsCtors.restMV a.a.p g.i g.fe = final T a ∧
    Nat.repeat T.I.bumpGen (ConLecheX86.Prove.F11.G2.ConsCtors.restMN a.a.p g.i) g.σ = finalσ T a

/-- The member `i` (its MS words `e`): the name, the constructors' count and their CS entries. -/
def MemCtors (a : IArgs T ShA) (g : G T) : Prop :=
  InRO a.a.R (MsAddr g.hdr g.i) g.e ∧ g.e.length = 5 ∧
    (lo32 g.e 0).toNat = (a.a.p.members.getD g.i default).cvT.name ∧
    (hi32 g.e 2).toNat = (a.a.p.members.getD g.i default).ctors.length ∧
    ∀ j (hj : j < (a.a.p.members.getD g.i default).ctors.length),
      CsIn a.a.R a.a.b (CsAddr g.hdr g.e j) ((a.a.p.members.getD g.i default).ctors[j])

/-- The facts of the constructors' loop head, before member `g.i`'s constructor `g.j`. -/
def CtorRegs (L : EnvLink T.V) (nd : Nat) (a : IArgs T ShA) (t s : MachineData) (g : G T) : Prop :=
  Common T L nd a t s g ∧ g.i < a.a.p.members.length ∧ MemCtors T a g ∧
    g.j ≤ (a.a.p.members.getD g.i default).ctors.length ∧
    s.regs.r12.toBitVec = CsAddr g.hdr g.e g.j ∧ ConLecheX86.Prove.F11.G2.ConsCtors.restV a.a.p g.i g.j g.fe = final T a ∧
    Nat.repeat T.I.bumpGen (ConLecheX86.Prove.F11.G2.ConsCtors.restCN a.a.p g.i g.j) g.σ = finalσ T a

def cuts (L : EnvLink T.V) (nd : Nat) (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_cons_ctors" | .mem _ => "ib_cons_ctors__mem" | .ctor _ => "ib_cons_ctors__ctor"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (consC T nd).args a s ∧ (consC T nd).acc a s
    | .mem g => fun s => MemRegs T L nd a t s g
    | .ctor g => fun s => CtorRegs T L nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies (ROCells a.a.R ∗ ERest T a R ra s)
    | .mem g => fun s => SepProp.Satisfies (ROCells a.a.R ∗ LRest T a R ra t s g (memRegion
        s.regs.rsp.toBitVec 8))
    | .ctor g => fun s => SepProp.Satisfies (ROCells a.a.R ∗ LRest T a R ra t s g
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 ((hi32 g.e 2).toNat - g.j)))
  meas
    | .entry => fun _ => 2 ^ 80
    | .mem g => fun _ => (a.a.p.members.length - g.i) * 2 ^ 33
    | .ctor g => fun _ => (a.a.p.members.length - g.i - 1) * 2 ^ 33 + ((hi32 g.e 2).toNat - g.j) + 1

theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G2.ConsCtors.code k) (L : EnvLink T.V) (nd : Nat) (a : IArgs T ShA)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T L nd a R ra t).Region ((consEC T L nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, ⟨hdr, hin, hH⟩, hlive, -⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (48 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  have hrh := ConLecheX86.Prove.F11.G2.ConsCtors.ro_acc hRacc hin
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := hH
  refine wpS_conseq (fun m hm => ConLecheX86.Prove.F11.G2.ConsCtors.take_sat hin hm) ?_
  delta ERest
  rw [ConLecheX86.Prove.F11.G2.ConsCtors.frame5 h40, ← hdi]
  rw [← hdi] at hrh
  have hhl8 : 8 < hdr.length := by rw [hhl]; decide
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hk32 : a.a.p.members.length < 2 ^ 32 := by
    have := (lo32 hdr 0).isLt; unfold ShK BlockShape.k at hK; omega
  xcut (.mem ⟨0, 0, hdr, [], a.fe, a.x, a.φ, a.rt, a.σ⟩)
  · refine ⟨⟨?_, hdi, ?_, ?_, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal,
      hin, ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, Nat.le_refl _, hroom,
       ConLecheX86.Prove.F11.Nest.EnvPfxKeep.refl _⟩,
      Nat.zero_le _, rfl, by rw [ConLecheX86.Prove.F11.G2.ConsCtors.restMN_zero] <;> rfl⟩
    · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · simp [MsAddr]
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))).toNat = _
      rw [BitVec.ushiftRight_zero, ConLecheX86.Prove.F11.G2.ConsCtors.u32_toNat]; unfold ShK BlockShape.k at hK; rw [hK]; rfl
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
  · rw [hbx, hbp, h12, h13, hdi] at hm
    refine ConLecheX86.Prove.F11.G2.ConsCtors.give_sat hin ?_
    delta LRest
    dsimp only
    xnormt
    simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
    xsep hm
  · show a.a.p.members.length * 2 ^ 33 < 2 ^ 80
    omega

theorem r_mem {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G2.ConsCtors.code k) (L : EnvLink T.V) (nd : Nat) (a : IArgs T ShA)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T L nd a R ra t).Region ((consEC T L nd).Outcome 0 a R ra t) (.mem g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
    hin, hH, hrep, hgeo, hka, hφ, hφ_pk, hrt, hroom, hkeep⟩, hik, hview, hgen⟩ := hpre
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [hts] at hsr hsw
  have hrh := ConLecheX86.Prove.F11.G2.ConsCtors.ro_acc hRacc hin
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
    have hfe : g.fe = final T a := by rw [← hview, ConLecheX86.Prove.F11.G2.ConsCtors.restMV_end _ _ _ (by omega)]
    have hσ : g.σ = finalσ T a := by rw [← hgen, ConLecheX86.Prove.F11.G2.ConsCtors.restMN_end _ _ (by omega)] <;> rfl
    have hst : g.σ.store = a.σ.store := by rw [hσ]; exact store_repeat T _ _
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T () g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨by rw [hσ] <;> rfl, trivial, (by show KRep T.V (final T a) g.x g.σ; rw [← hfe]; exact hrep), hgeo, hka,
        (by rw [hst]; exact ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩), hφ, hφ_pk, hrt, hroom⟩ hkeep ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    · rw [ConLecheX86.Prove.F11.G2.ConsCtors.frame5 (lo := a.lo) (r := t.regs.rsp.toBitVec) (by omega), htsp]
      simp only [consSig]
      xnormt
      have hm' := Satisfies.mono ConLecheX86.Prove.F11.G2.ConsCtors.weak_frame hm
      xsep hm'
  case h.hf =>
    rename_i hnz
    have hne : (s.regs.r13.toBitVec == 0#64) = false := by assumption
    have hpos : g.i < a.a.p.members.length := by
      have h0 : s.regs.r13.toBitVec ≠ 0#64 := beq_eq_false_iff_ne.1 hne
      have : s.regs.r13.toBitVec.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    obtain ⟨e, heIn, hel, hname, htype, hdty, hnidx, hnct, hlps, hcs⟩ := hMs g.i hpos
    have hrd := ConLecheX86.Prove.F11.G2.ConsCtors.ro_acc hRacc heIn
    have heIn' : InRO a.a.R s.regs.rbp.toBitVec e := by rw [hrbp]; exact heIn
    have hin' : InRO a.a.R s.regs.rbx.toBitVec g.hdr := by rw [hrbx]; exact hin
    have hrd' : RdOK s.regs.rbp.toBitVec (8 * e.length) := by rw [hrbp]; exact hrd
    have hel4 : 4 < e.length := by rw [hel]; decide
    refine wpS_conseq (fun m hm => ConLecheX86.Prove.F11.G2.ConsCtors.take2_sat heIn' hin' hm) ?_
    xrun hk
    have hr12 : g.hdr.getD 7 0#64 + BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 0)) * 24#64 =
        CsAddr g.hdr e 0 := by
      rw [BitVec.ushiftRight_zero]; unfold CsAddr; apply BitVec.eq_of_toNat_eq
      have := (BitVec.setWidth 32 (e.getD 2 0#64)).isLt
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ConLecheX86.Prove.F11.G2.ConsCtors.u32_toNat, lo32, ConLecheX86.Prove.F11.G2.shCtors]
      omega
    have hc0 : BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 32)) =
        BitVec.ofNat 64 ((hi32 e 2).toNat - 0) := by
      apply BitVec.eq_of_toNat_eq
      rw [ConLecheX86.Prove.F11.G2.ConsCtors.u32_toNat, BitVec.toNat_ofNat, Nat.sub_zero, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    xcut (.ctor ⟨g.i, 0, g.hdr, e, g.fe, g.x, g.φ, g.rt, g.σ⟩)
    · refine ⟨⟨htsp, hrbx, hrbp, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
        hin, hH, hrep, hgeo, hka, hφ, hφ_pk, hrt, hroom, hkeep⟩, hpos, ⟨heIn, hel, ?_, ?_, ?_⟩, Nat.zero_le _, hr12, ?_, ?_⟩
      · rw [ConLecheX86.Prove.F11.G2.ConsCtors.getD_of_lt hpos]; exact hname
      · rw [ConLecheX86.Prove.F11.G2.ConsCtors.getD_of_lt hpos]; exact hnct
      · intro j hj
        have hj' : j < a.a.p.members[g.i].ctors.length := by rw [ConLecheX86.Prove.F11.G2.ConsCtors.getD_of_lt hpos] at hj; exact hj
        have := hcs j hj'
        unfold CsAddr
        simp only [ConLecheX86.Prove.F11.G2.ConsCtors.getD_of_lt hpos]
        exact this
      · rw [← ConLecheX86.Prove.F11.G2.ConsCtors.restMV_succ _ _ _ hpos]; exact hview
      · rw [← ConLecheX86.Prove.F11.G2.ConsCtors.restMN_succ _ _ hpos]; exact hgen
    · rw [hc0] at hm
      refine ConLecheX86.Prove.F11.G2.ConsCtors.give2_sat heIn' hin' ?_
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
theorem LRest_c0 {a : IArgs T ShA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T} {c c' : SepProp}
    (h : c ⊢ c') : LRest T a R ra t s g c ⊢ LRest T a R ra t s g c' := by
  unfold LRest
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left h)))))

omit [XHost] in
/-- **The descriptor describes constructor `j` of member `i`** (`ib_crec_make`'s `DescAt`, with BLOCK, the chunks and no
word records). -/
theorem desc_at {a : IArgs T ShA} {g : G T} {cw : List (BitVec 64)}
    (hjl : g.j < (a.a.p.members.getD g.i default).ctors.length)
    (hname : (lo32 g.e 0).toNat = (a.a.p.members.getD g.i default).cvT.name)
    (hcname : (lo32 cw 0).toNat = (a.a.p.members.getD g.i default).ctors[g.j].fst.name)
    (hctype : (hi32 cw 0).toNat = (a.a.p.members.getD g.i default).ctors[g.j].fst.type)
    (hcnf : (lo32 cw 1).toNat = (a.a.p.members.getD g.i default).ctors[g.j].snd)
    (hclps : a.a.b.LpsL (cw.getD 2 0#64) (a.a.p.members.getD g.i default).ctors[g.j].fst.lps)
    (hNP : (hi32 g.hdr 1).toNat = a.a.p.nP) :
    DescAt a.a.b a.a.R [] (ConLecheX86.Prove.F11.G2.ConsCtors.descW cw g.hdr g.e) (ConLecheX86.Prove.F11.G2.ConsCtors.ctorCI a.a.p g.i g.j) := by
  unfold ConLecheX86.Prove.F11.G2.ConsCtors.ctorCI
  rw [ConLecheX86.Prove.F11.G2.ConsCtors.getD_of_lt hjl]
  refine ⟨rfl, rfl, hcname, hctype, Or.inl hclps, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 1 0#64 >>> 0)) <<< 32 |||
      BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 1 0#64 >>> 32))).toNat = _
    rw [ConLecheX86.Prove.F11.G2.ConsCtors.or_shl32, BitVec.ushiftRight_zero]
    rw [← hNP, ← hcnf]
  · rw [← hNP]; exact (hi32 g.hdr 1).isLt
  · rw [← hcnf]; exact (lo32 cw 1).isLt
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 0 0#64 >>> 0))).toNat = _
    rw [ConLecheX86.Prove.F11.G2.ConsCtors.u32_toNat, BitVec.ushiftRight_zero]
    exact hname

/-- The memory beside the descriptor and the three records after the stores: the frame's five cells and the counter,
the image `x1`, the fuel words at `φ1`, the room at `rt1`, BLOCK, the junk below `g.rt`, the stack below the frame,
the caller's `R`. -/
def DRest (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (x1 : KImg T.V) (φ1 : Nat)
    (rt1 : BitVec 64) : SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 ((hi32 g.e 2).toNat - g.j)) ∗
    KCells T.V a.S a.B x1 ∗ KnotWords a.S a.lim φ1 false ∗ IbRoom a.S a.rb rt1 a.rl ∗ a.a.b.cells ∗
    memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The memory after the descriptor stores. -/
def DMem (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (cw : List (BitVec 64))
    (x1 : KImg T.V) (φ1 : Nat) (rt1 : BitVec 64) : SepProp :=
  (g.rt ↦₆₄* ConLecheX86.Prove.F11.G2.ConsCtors.descW cw g.hdr g.e) ∗ ((s.regs.r12.toBitVec ↦₆₄ᵣ* cw) ∗ ((s.regs.rbp.toBitVec ↦₆₄ᵣ* g.e) ∗
    ((s.regs.rbx.toBitVec ↦₆₄ᵣ* g.hdr) ∗ (ROCells a.a.R ∗ DRest T a R ra t s g x1 φ1 rt1))))

def AfterDesc (L : EnvLink T.V) (nd : Nat) (k : Nat) (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) :
    Prop :=
  ∀ (s3 : MachineData) (cw : List (BitVec 64)) (x1 : KImg T.V) (φ1 : Nat) (rt1 : BitVec 64),
    CtorRegs T L nd a t s g → g.j < (a.a.p.members.getD g.i default).ctors.length →
    InRO a.a.R (CsAddr g.hdr g.e g.j) cw → cw.length = 3 →
    DescAt a.a.b a.a.R [] (ConLecheX86.Prove.F11.G2.ConsCtors.descW cw g.hdr g.e) (ConLecheX86.Prove.F11.G2.ConsCtors.ctorCI a.a.p g.i g.j) →
    CInfoLive g.σ.store (ConLecheX86.Prove.F11.G2.ConsCtors.ctorCI a.a.p g.i g.j) →
    s3.regs.rax.toBitVec = g.rt → s3.regs.rbx = s.regs.rbx → s3.regs.rsp = s.regs.rsp →
    s3.regs.rbp = s.regs.rbp → s3.regs.r12 = s.regs.r12 → s3.regs.r13 = s.regs.r13 →
    s3.regs.r14 = s.regs.r14 → s3.regs.r15 = s.regs.r15 → s3.df = false → Kept s s3 →
    KRep T.V g.fe x1 g.σ → IGeom T g.x x1 → KAcc T.V a.S a.B x1 → φ1 ≤ g.φ →
    ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store g.σ.store g.x.img x1.img →
    rt1.toNat = g.rt.toNat + 64 → IbRoomOK a.rb rt1 a.rl → WrOK g.rt 64 →
    ConLecheX86.Prove.F11.Nest.EnvPfxKeep (L.img a.x.env) (L.img x1.env) →
    wpS (b2tail.drop 1)
      (fun s' => Runs (Host.addrOf (k + List.length ConLecheX86.Prove.F11.G2.ConsCtors.b0 + List.length ConLecheX86.Prove.F11.G2.ConsCtors.b1 + List.length ConLecheX86.Prove.F11.G2.ConsCtors.b2)) s'
        ((cuts T L nd a R ra t).Tgt ((consEC T L nd).Outcome 0 a R ra t)
          ((a.a.p.members.length - g.i - 1) * 2 ^ 33 + ((hi32 g.e 2).toNat - g.j) + 1)))
      (fun a' s' => Runs a' s'
        ((cuts T L nd a R ra t).Tgt ((consEC T L nd).Outcome 0 a R ra t)
          ((a.a.p.members.length - g.i - 1) * 2 ^ 33 + ((hi32 g.e 2).toNat - g.j) + 1)))
      s3 (SepProp.Satisfies (DMem T a R ra t s g cw x1 φ1 rt1))

set_option maxHeartbeats 1000000 in
theorem r_ctor {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G2.ConsCtors.code k) (L : EnvLink T.V) (nd : Nat)
    (hal : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T)
    (hafter : ∀ s, AfterDesc T L nd k a R ra t s g) :
    (cuts T L nd a R ra t).Region ((consEC T L nd).Outcome 0 a R ra t) (.ctor g) := by
  xenter hk
  have hpre0 : CtorRegs T L nd a t s g := hpre
  obtain ⟨⟨htsp, hrbx, hrbp, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16,
    hin, hH, hrep, hgeo, hka, hφ, hφ_pk, hrt, hroom, hkeep⟩, hpos, ⟨heIn, hel, hname, hnct, hcs⟩, hj, hr12, hview,
    hgen⟩ := hpre
  have hstg : g.σ.store = a.σ.store := store_of_gen T hgen
  obtain ⟨-, -, ⟨-, -, hlive, -⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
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
    xcut (.mem ⟨g.i + 1, 0, g.hdr, [], g.fe, g.x, g.φ, g.rt, g.σ⟩)
    · refine ⟨⟨htsp, hrbx, ?_, ?_, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16,
        hin, hH, hrep, hgeo, hka, hφ, hφ_pk, hrt, hroom, hkeep⟩, hpos, ?_, ?_⟩
      · show s.regs.rbp.toBitVec + 40#64 = MsAddr g.hdr (g.i + 1)
        rw [hrbp]; unfold MsAddr; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · show (s.regs.r13.toBitVec - 1#64).toNat = _
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
        have := s.regs.r13.toBitVec.isLt
        omega
      · rw [← ConLecheX86.Prove.F11.G2.ConsCtors.restV_end _ _ _ _ (by rw [← hnct]; exact hjn)]; exact hview
      · rw [← ConLecheX86.Prove.F11.G2.ConsCtors.restCN_end _ _ _ (by rw [← hnct]; exact hjn)]; exact hgen
    · refine Satisfies.mono (sepConj_mono_right (LRest_c0 T (pointsTo64_memRegion _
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
    have hjl : g.j < (a.a.p.members.getD g.i default).ctors.length := by rw [← hnct]; exact hjn
    obtain ⟨cw, hcwIn, hcwl, hcname, hctype, hcnf, hclps⟩ := hcs g.j hjl
    obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
    have hcwIn' : InRO a.a.R s.regs.r12.toBitVec cw := by rw [hr12]; exact hcwIn
    have heIn' : InRO a.a.R s.regs.rbp.toBitVec g.e := by rw [hrbp]; exact heIn
    have hin' : InRO a.a.R s.regs.rbx.toBitVec g.hdr := by rw [hrbx]; exact hin
    have hrdcw : RdOK s.regs.r12.toBitVec (8 * cw.length) := ConLecheX86.Prove.F11.G2.ConsCtors.ro_acc hRacc hcwIn'
    have hrde : RdOK s.regs.rbp.toBitVec (8 * g.e.length) := ConLecheX86.Prove.F11.G2.ConsCtors.ro_acc hRacc heIn'
    have hrdh : RdOK s.regs.rbx.toBitVec (8 * g.hdr.length) := ConLecheX86.Prove.F11.G2.ConsCtors.ro_acc hRacc hin'
    have hcwl2 : 2 < cw.length := by rw [hcwl]; decide
    have hel4 : 4 < g.e.length := by rw [hel]; decide
    have hhl8 : 8 < g.hdr.length := by rw [hhl]; decide
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 48) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    refine wpS_conseq (fun m hm => ConLecheX86.Prove.F11.G2.ConsCtors.take3_sat hcwIn' heIn' hin' hm) ?_
    refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hal (⟨a.S, a.B, g.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl, ⟨64⟩⟩ : IArgs T AlA)

      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
      ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      delta IAt
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs => rfl
    case hxargs => trivial
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono hrt hroom.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · iterate 12 apply any_absorb
        exact hm'
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hkal
      cases v
      have hσ1 : σ1 = g.σ := by cases hM1; rfl
      subst hσ1
      dsimp only at hrep1 hgeo1 hka1 hφ1 hrt1 hroom1 ⊢
      rw [iat_pure_l]
      refine ConLecheX86.Prove.F11.G2.ConsCtors.wpS_pure_mem (fun ⟨hrax, hrt1'⟩ => ?_)
      have hrax' : s1.regs.rax.toBitVec = g.rt := hrax
      have hrt1'' : rt1.toNat = g.rt.toNat + 64 := hrt1'
      clear hrax hrt1'
      rw [show memRegion g.rt (round8 64) = ConLecheX86.Prove.F11.G2.ConsCtors.descRegions g.rt from ConLecheX86.Prove.F11.G2.ConsCtors.desc_split g.rt]
      have hwr : WrOK g.rt 64 := by
        have h1 := (hra.mono hrt hroom.le2).2.2.2
        have h2 := hroom1.le2
        refine h1.within ?_
        rw [BitVec.sub_self]
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]
        omega
      have hdesc := desc_at T hjl hname hcname hctype hcnf hclps hNP
      have hlv := ConLecheX86.Prove.F11.G2.ConsCtors.desc_live hlive hpos hjl
      refine wpS_conseq (M' := SepProp.Satisfies (ConLecheX86.Prove.F11.G2.ConsCtors.descRegions g.rt ∗ ((s.regs.r12.toBitVec ↦₆₄ᵣ* cw) ∗
        ((s.regs.rbp.toBitVec ↦₆₄ᵣ* g.e) ∗ ((s.regs.rbx.toBitVec ↦₆₄ᵣ* g.hdr) ∗
          (ROCells a.a.R ∗ DRest T a R ra t s g x1 φ1 rt1))))))
        (fun m hm => Satisfies.mono ?_ hm) ?_
      · delta IAt DRest
        xent
      · exact ConLecheX86.Prove.F11.G2.ConsCtors.desc_stores (b2tail.drop 1) _ g.rt _ _ _ cw g.hdr g.e _ hrax' rfl rfl rfl hcwl2 hhl8 hel4 hwr
          hrdcw hrdh hrde (fun s3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
            hafter s s3 cw x1 φ1 rt1 hpre0 hjl hcwIn hcwl hdesc (by rw [hstg]; exact hlv) (by rw [h1]; exact hrax') h2 h3 h4 h5 h6 h7 h8
              h9 h10 hrep1 hgeo1 hka1 hφ1 hext1_pk hrt1'' hroom1 hwr
              (hkeep.trans (ConLecheX86.Prove.F11.Nest.EnvPfxKeep.of_eq (congrArg L.img hkal))))

theorem cons_meets_of {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G2.ConsCtors.code k) (L : EnvLink T.V) (nd : Nat)
    (hal : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hafter : ∀ a R ra t s g, AfterDesc T L nd k a R ra t s g) :
    (consEC T L nd).Meets 0 (Kraken.Labels.label! "ib_cons_ctors") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  refine (cuts T L nd x R ra t).runs_label
    (fun | .entry => r_entry T hk L nd x R ra t | .mem g => r_mem T hk L nd x R ra t g
         | .ctor g => r_ctor T hk L nd hal x R ra t g (fun s => hafter x R ra t s g))
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs.1, hacc⟩ ?_
  show t.dmem ⊨ ROCells x.a.R ∗ ERest T x R ra t
  have hm : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 0#64) 0 ∗
      ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb x.rt x.rl ∗
        (ROCells x.a.R ∗ x.a.b.cells) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := hmem
  simp only [memRegion_zero, emp_sepConj] at hm
  delta ERest
  xnormt
  xsep hm

end ConLecheX86.F2.Prove.F11.G2.ConsCtors
