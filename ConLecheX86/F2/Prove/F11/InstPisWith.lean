import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.InstPis
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.InstPis

open_if_ns ConLecheX86.F2.Prove.F11

def b0 : Program := ⸨prog|
ib_inst_pis_with:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  xorl %r12d, %r12d
  movl %edx, %r13d⸩

def b1 : Program := ⸨prog|
ib_inst_pis_with__loop:
  cmpq %rbp, %r12
  jae ib_inst_pis_with__done
  cmpb $7, 0(%r15,%r13,4)
  jne ib_inst_pis_with__none
  movl 8(%r15,%r13,4), %edi
  movl (%rbx,%r12,4), %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %r13d
  addq $1, %r12
  jmp ib_inst_pis_with__loop⸩

def b2 : Program := ⸨prog|
ib_inst_pis_with__none:
  xorl %r13d, %r13d⸩

def b3 : Program := ⸨prog|
ib_inst_pis_with__done:
  movl %r13d, %eax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_inst_pis_with := by rfl

/-! ## The proof of the contract -/

section Contracts

variable [XHost] (T : TierI)

/-! ## Small facts -/

omit [XHost] in
theorem igeom_refl (x : KImg T.V) : IGeom T x x :=
  ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩

omit [XHost] in
theorem igeom_trans {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

omit [XHost] in
/-- **The stack area at a frame of five words** (`[r - 40, r)`: four pushes and the alignment word). -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + 32) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by bv_omega
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have e6 : r.toNat - (8 + 32) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

omit [XHost] in
/-- The same from the loop's `rsp` `r` (the entry's `r + 40`). -/
theorem frame5s {lo r : BitVec 64} (h : lo.toNat + 40 ≤ (r + 40#64).toNat) :
    memRegion lo ((r + 40#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
        memRegion lo (r.toNat - lo.toNat))))) := by
  rw [frame5 h]
  have e1 : r + 40#64 - 40#64 = r := by bv_omega
  have e2 : r + 40#64 - 32#64 = r + 8#64 := by bv_omega
  have e3 : r + 40#64 - 24#64 = r + 16#64 := by bv_omega
  have e4 : r + 40#64 - 16#64 = r + 24#64 := by bv_omega
  have e5 : r + 40#64 - 8#64 = r + 32#64 := by bv_omega
  rw [e1, e2, e3, e4, e5]

/-- The reduction state's cells besides the arena words (`KCells` = the arena words `∗` these). -/
def KRest (S B : BitVec 64) (x : KImg T.V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    T.V.T.cells S x.tv ∗ T.V.envCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ T.V.keptCells S B x.kept

omit [XHost] in
/-- `KCells` with the arena words out, at the base `B'` (`= B`: the register the loads use). -/
theorem kcells_at {S B B' : BitVec 64} {x : KImg T.V} (h : B' = B) :
    KCells T.V S B x = (X86WP.Heap.pointsToWords32 B' x.img.us) ∗ KRest T S B x := by
  subst h; simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KRest, sepConj_assoc]

/-- The list's cells are the read-only list of its handles. -/
theorem hsro_of {L : BitVec 64} {vs : List (BitVec 32)} {hs : List Handle} (hv : vs.map BitVec.toNat = hs)
    (hr : RdOK L (4 * vs.length)) : (L ↦₃₂ᵣ* vs) ⊢ HsRO L hs :=
  Entails.sepExists_intro (P := fun vs => ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗ (L ↦₃₂ᵣ* vs)) vs
    |> SepProp.entails_trans (Entails.pure_right ⟨hv, hr⟩ (Entails.refl _))

omit [XHost] in
/-- Tag byte 7 (`E_PI`): a `Π` node. -/
theorem pi_of_tag {v : NodeE} (h : BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.e v)) = 7#8) :
    ∃ d b, v = .forallE d b := by
  cases v <;> first | exact ⟨_, _, rfl⟩ | (simp [ConLecheX86.Prove.Store.tagOf] at h)

omit [XHost] in
/-- Another tag byte: no `Π` node, the model's tag is not `forallE`. -/
theorem tagE_ne_of {v : NodeE} (h : BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.e v)) ≠ 7#8) :
    tagE v ≠ ETag.forallE := by
  cases v <;> simp_all [tagE, ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
/-- The memory at a return: the five frame words as bytes, the list as its view. -/
theorem ret_mem {m : Mem 64} {c1 c2 c3 c4 c5 v1 v2 v3 v4 v5 : BitVec 64} {M K W I L L' A R : SepProp}
    (hL : L ⊢ L')
    (h : m ⊨ (c1 ↦₆₄ v1) ∗ (c2 ↦₆₄ v2) ∗ (c3 ↦₆₄ v3) ∗ (c4 ↦₆₄ v4) ∗ (c5 ↦₆₄ v5) ∗ M ∗ K ∗ W ∗ I ∗ L ∗ A ∗ R) :
    m ⊨ memRegion c1 8 ∗ memRegion c2 8 ∗ memRegion c3 8 ∗ memRegion c4 8 ∗ memRegion c5 8 ∗ M ∗ K ∗ W ∗ I ∗
      L' ∗ A ∗ R := by
  refine Satisfies.mono ?_ h
  refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) ?_)
  refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) ?_)
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hL))))

/-! ## The cuts -/

/-- The ghost of the loop head after `i` arguments: the current term `t`, the model state, the image, the fuel
word, the list's u32 words. -/
structure G where
  i : Nat
  t : Handle
  σ : RState
  x : KImg T.V
  φ : Nat
  vs : List (BitVec 32)

inductive Cut (T : TierI) | entry | loop (g : G T)

/-- The facts of the loop head (registers and ghost) after `g.i` arguments. -/
def LoopRegs (nd : Nat) (a : IArgs T IPA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rbx.toBitVec = a.a.p ∧
    s.regs.rbp.toBitVec.toNat = a.a.as.length ∧ s.regs.r12.toBitVec.toNat = g.i ∧ g.i ≤ a.a.as.length ∧
    s.regs.r13.toBitVec.toNat = g.t ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (ipwC T nd).args a s0 ∧ (ipwC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    g.vs.map BitVec.toNat = a.a.as ∧ RdOK a.a.p (4 * g.vs.length) ∧
    Done T a.a.as a.a.e a.σ g.i g.t g.σ ∧ LiveE g.σ.store g.t ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img

def cuts (nd : Nat) (a : IArgs T IPA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_inst_pis_with" | .loop _ => "ib_inst_pis_with__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ipwC T nd).args a s ∧ (ipwC T nd).acc a s
    | .loop g => fun s => LoopRegs T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ipwC T nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
        (s.regs.rbx.toBitVec ↦₃₂ᵣ* g.vs) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.as.length - g.i

omit [XHost] in
theorem sat_pure {m : Mem 64} {φ : Prop} {P : SepProp} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨hh, hp, hk⟩ := h
  rw [pure_sepConj] at hp
  exact ⟨hp.1, hh, hp.2, hk⟩

/-- The list's words, out of `HsRO` at the place the contract's `pre` has it. -/
theorem sat_hsro {m : Mem 64} {A B C D F R : SepProp} {L : BitVec 64} {hs : List Handle}
    (h : m ⊨ A ∗ ((B ∗ C ∗ D ∗ HsRO L hs ∗ F) ∗ R)) :
    ∃ vs : List (BitVec 32), (vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)) ∧
      m ⊨ A ∗ ((B ∗ C ∗ D ∗ (L ↦₃₂ᵣ* vs) ∗ F) ∗ R) := by
  unfold HsRO at h
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at h
  obtain ⟨hh, ⟨vs, hv⟩, hk⟩ := h
  have h : m ⊨ _ := ⟨hh, hv, hk⟩
  dsimp only at h
  refine ⟨vs, ?_⟩
  rw [sepConj_assoc ⌜_⌝ _ F, sepConj_pure_left_comm D, sepConj_pure_left_comm C, sepConj_pure_left_comm B,
    sepConj_assoc ⌜_⌝ _ R, sepConj_pure_left_comm A] at h
  exact sat_pure h

theorem wpS_pure_left {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {M : DataMem → Prop} (h : φ → wpS p Q E s M) :
    wpS p Q E s (fun m => φ ∧ M m) :=
  fun m ⟨hp, hm⟩ => h hp m hm

theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T IPA) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts T nd a R ra t).Region ((ipwC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hle, hla⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 48) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  have he32 : a.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hle
  simp only [ipwC, ipSig]
  delta ibC MachineData.noMem
  dsimp only
  refine wpS_conseq (fun m hm => sat_hsro hm) ?_
  refine wpS_exists (fun vs => wpS_pure_left (fun ⟨hvs, hvr⟩ => ?_))
  rw [← hsp, frame5 h40]
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xcut (.loop ⟨0, a.a.e, a.σ, a.x, a.φ, vs⟩)
  · unfold LoopRegs
    refine ⟨?_, hdi, hsi, rfl, Nat.zero_le _, ?_, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
      by rw [← hsp]; exact hal, hvs, hvr, ConLecheX86.F2.Prove.F11.InstPis.Done.zero T _ _ _, hle, hrep, igeom_refl T _, hka,
      ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl⟩
    · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = a.a.e
      simp only [BitVec.toNat_setWidth]
      rw [hdx, Nat.mod_eq_of_lt he32, Nat.mod_eq_of_lt (Nat.lt_trans he32 (by decide))]
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
  · rw [hbx, hbp, h12, h13, ← hdi] at hm
    xsep hm
  · show a.a.as.length - 0 < 2 ^ 64
    have := s.regs.rsi.toBitVec.isLt
    omega

theorem r_loop {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hi1 : (inst1K T.V nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (a : IArgs T IPA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((ipwC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨htsp, hrbx, hrbp, hr12, hi, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hvs, hvr,
    hdone, hlt, hrep, hgeo, hka, hext, hφ, hext_pk⟩ := hpre
  obtain ⟨-, -, ⟨-, -, -, -, hla⟩, -, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 48) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := harea.2.1
    omega
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [hts] at hsr hsw
  xrun hk
  case ht =>
    have hge : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = false := by assumption
    have hiN : g.i = a.a.as.length := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hge; omega
    xend
    have hd' : Done T a.a.as a.a.e a.σ a.a.as.length g.t g.σ := hiN ▸ hdone
    have ht32 : g.t < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlt
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (some g.t) g.σ g.x g.φ a.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨ConLecheX86.F2.Prove.F11.InstPis.Done.last T hd', ⟨?_, hlt⟩, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩ ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = g.t
      simp only [BitVec.toNat_setWidth]
      rw [hr13, Nat.mod_eq_of_lt ht32, Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))]
    · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ HsRO a.a.p a.a.as ∗ memRegion a.rt (a.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
      rw [Nat.sub_self, memRegion_zero, emp_sepConj, htsp, frame5s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; omega)]
      rw [hrbx] at hm
      have hm' := ret_mem (hsro_of hvs hvr) hm
      xsep hm'
  case hf =>
    have hlt' : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = true := by assumption
    have hiL : g.i < a.a.as.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt'; omega
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlt
    have hok := hrep.1
    have hsp : g.t + 3 ≤ g.x.img.us.length := ConLecheX86.F2.Prove.F7.viewE_span hok hv
    have ht32 : g.t < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 hlt
    have hj : s.regs.r13.toBitVec.toNat < g.x.img.us.length := by
      simp only [Handle] at hsp ht32 hr13 ⊢; omega
    have hj2 : s.regs.r13.toBitVec.toNat + 2 < g.x.img.us.length := by
      simp only [Handle] at hsp ht32 hr13 ⊢; omega
    have hj32 : s.regs.r13.toBitVec.toNat < 2 ^ 32 := by
      simp only [Handle] at ht32 hr13 ⊢; omega
    have hBw : WrOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by
      rw [h15, hB]; exact hka.1.2.1
    have hB' : s.regs.r15.toBitVec = a.B := by rw [h15, hB]
    rw [kcells_at T hB']
    xrun hk
    case h =>
      have htag : BitVec.setWidth 8 (g.x.img.us.getD s.regs.r13.toBitVec.toNat 0#32) = 7#8 := by assumption
      have ht8 : BitVec.setWidth 8 (g.x.img.us.getD g.t 0#32) = BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.e v)) :=
        ConLecheX86.F2.Roots.ViewE.tag8_2 hok.arena hv
      rw [hr13, ht8] at htag
      obtain ⟨d, b, rfl⟩ := pi_of_tag htag
      obtain ⟨hdl, hbl, hd3, hb3⟩ := echild2 hok.wf hv (Or.inr (Or.inr rfl))
      have hf : g.x.img.us.getD (g.t + 2) 0#32 = BitVec.ofNat 32 b :=
        (ConLecheX86.F2.Roots.ViewE.fields_of_view2 hok.arena hv).2
      have hb32 : b < 2 ^ 32 := by simp only [Handle] at hb3 ht32 ⊢; omega
      have hd32 : d < 2 ^ 32 := by simp only [Handle] at hd3 ht32 ⊢; omega
      have hl : s.regs.r12.toBitVec.toNat < g.vs.length := by
        rw [hr12, ← List.length_map (f := BitVec.toNat), hvs]; exact hiL
      have hrd : RdOK s.regs.rbx.toBitVec (4 * g.vs.length) := by rw [hrbx]; exact hvr
      rw [words32RO_splitB _ s.regs.r12.toBitVec g.vs hl]
      xrun hk
      have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
        have := harea.below (n := 48) (by omega)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
          at this
      have hvi : (g.vs.getD g.i 0#32).toNat = a.a.as[g.i] := by
        have hl' : g.i < g.vs.length := by rw [← hr12]; exact hl
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl', Option.getD_some]
        simp only [← hvs, List.getElem_map]
      refine wpS_callK T.V (F := ?F) (by xtgt) hi1
        (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨b, a.a.as[g.i], 0⟩⟩ : KArgs T.V HHN)
        ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        rw [kcells_at T hB']
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs =>
        refine ⟨?_, ?_, rfl, hbl, (hla _ (List.getElem_mem hiL)).ext hext⟩
        · show (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = b
          rw [hr13, hf, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          simp only [Handle] at hb32 ⊢
          omega
        · show (BitVec.setWidth 64 (g.vs.getD s.regs.r12.toBitVec.toNat 0#32)).toNat = a.a.as[g.i]
          rw [BitVec.toNat_setWidth, hr12, hvi]
          have := (g.vs.getD g.i 0#32).isLt
          rw [hvi] at this
          omega
      case hrep => exact hrep
      case hn => exact Nat.le_trans hφ hφt
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hka
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · repeat (first | exact hm' | apply any_absorb)
      case hret =>
        intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        obtain ⟨hrax, hlv⟩ := hres1
        have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlv
        simp only [ConLecheX86.F2.Prove.F7.KAt, emp_sepConj]
        xrun hk
        xcut (.loop ⟨g.i + 1, v, σ1, x1, φ1, g.vs⟩)
        · unfold LoopRegs
          refine ⟨htsp, hrbx, hrbp, ?_, show g.i + 1 ≤ _ by omega, ?_, h14, h15, rfl, hkept, hS, hB,
            ⟨s0, hs0, hargs, hacc⟩, hal, hvs, hvr, ConLecheX86.F2.Prove.F11.InstPis.Done.step T hiL hdone hv hM1, hlv, hrep1,
            igeom_trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1,
            ⟨fun h e he => hext1.nodes h e (hext.nodes h e he), Nat.le_trans hext.top hext1.top,
              hext1.cap.trans hext.cap⟩, Nat.le_trans hφ1 hφ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk⟩
          · show (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1
            rw [BitVec.toNat_add, hr12]
            simp only [BitVec.toNat_ofNat]
            have := s.regs.rbp.toBitVec.isLt
            omega
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v
            have hrax' : s1.regs.rax.toBitVec.toNat = v := hrax
            simp only [BitVec.toNat_setWidth]
            rw [hrax', Nat.mod_eq_of_lt hv32, Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide))]
        · rw [← words32RO_splitB _ s.regs.r12.toBitVec g.vs hl] at hm
          xsep hm
        · show a.a.as.length - (g.i + 1) < a.a.as.length - g.i
          omega
    case ht =>
      have htag : (BitVec.setWidth 8 (g.x.img.us.getD s.regs.r13.toBitVec.toNat 0#32) == 7#8) = false := by
        assumption
      have ht8 : BitVec.setWidth 8 (g.x.img.us.getD g.t 0#32) = BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.e v)) :=
        ConLecheX86.F2.Roots.ViewE.tag8_2 hok.arena hv
      rw [hr13, ht8] at htag
      have hn : tagE v ≠ ETag.forallE := tagE_ne_of (by simpa using htag)
      xend
      refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none g.σ g.x g.φ a.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨ConLecheX86.F2.Prove.F11.InstPis.Done.none T hiL hdone hv hn, rfl, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩ ?_
      · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
        rw [htsp]; bv_omega
      · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
          IbRoom a.S a.rb a.rt a.rl ∗ HsRO a.a.p a.a.as ∗ memRegion a.rt (a.rt.toNat - a.rt.toNat) ∗
          memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
        rw [Nat.sub_self, memRegion_zero, emp_sepConj, htsp,
          frame5s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; omega)]
        rw [hrbx, ← kcells_at T hB'] at hm
        have hm' := ret_mem (hsro_of hvs hvr) hm
        xsep hm'

/-- **`ib_inst_pis_with` meets its contract** on every host that holds the file's code, at every placement `k`,
whenever the code at `inst1_m` meets `inst1K T.V nd`. -/
theorem ipw_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hi1 : (inst1K T.V nd).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ipwC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun | .entry => r_entry T hk nd x R ra t | .loop g => r_loop T hk nd hi1 x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Contracts

/-- **`ib_inst_pis_with` meets its contract (THE RESULT).** The code the reader reads from the pinned text of
`ib_inst_pis_with`, placed anywhere in any host program, meets `ipwC T nd`
whenever the code at `inst1_m` meets `inst1K T.V nd`: for every model state the bytes stand for (`KRep`), every term `e` and every read-only list of
`n` live handles at `p`, the call returns with M4b's `instPisWith as e` run from that state at the tier's context
(`rax` = its handle, or 0 for `none`; its end state's image in memory; the list handed back unchanged; the room
unchanged), or ends at a give-up. -/
theorem ib_inst_pis_with_meets [XHost] (T : TierI) (nd : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_inst_pis_with k)
    (hi1 : (inst1K T.V nd).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ipwC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") :=
  ipw_meets_code T (code_eq_text ▸ hk) nd hi1

end ConLecheX86.F2.Prove.F11.InstPis
