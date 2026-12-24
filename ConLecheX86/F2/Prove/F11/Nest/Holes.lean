import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.Code.IbNestHoles
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.Store
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Nest.Holes
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

set_option linter.unusedSimpArgs false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.Proof
open_if_ns ConLecheX86.Prove.F11.Nest.Proof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Proof

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.Nest.Code.IbNestHoles (code_ib_nest_holes code)

/-! ## The model, one member at a time -/

/-- M4b's `internFVarE` at the tier's context is the knot's maker model `mkFVarH`. -/
theorem internFVarE_eq (T : TierI) (i : Nat) (t : Handle) (σ : RState) :
    (@internFVarEF2 RState T.I i t) σ = (M3c.mkFVarHF2 i t) σ := by
  have hs := T.store_eq σ
  have hs2 := T.setStore_eq
  simp only [internFVarEF2, getStore, setStore, M3c.mkFVarHF2, liftW]
  rcases hi : σ.store.mkFVar2 i t with _ | ⟨h, st'⟩
  · simp [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, hs, hi, fail, throw,
      throwThe, MonadExceptOf.throw, StateT.lift, CheckError.exit, Except.bind, Except.pure]
  · simp [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, hs, hi, modify,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, hs2, set, StateT.set, Except.bind, Except.pure]

/-- The model's step at member `mm`: the former's type instantiated, the hole made. -/
theorem go_step (I : IndCtx RState) (ctx : NestCtx) (mm : Nat) (n : Handle) (ns out : List Handle)
    (cv : CValH) (hcv : ctx.formers[mm]? = some cv) (σ σ1 σ2 : RState) (t v : Handle)
    (h1 : @instPisWithF2 RState I ctx.params cv.type σ = .ok (some t, σ1))
    (h2 : @internFVarEF2 RState I (ctx.nP + mm) t σ1 = .ok (v, σ2)) :
    @nestHoles.goF2 RState I ctx mm (n :: ns) out σ = @nestHoles.goF2 RState I ctx (mm + 1) ns (out ++ [v]) σ2 := by
  rw [nestHoles.goF2, hcv]
  dsimp only
  rw [RM.bind_ok h1]
  dsimp only
  rw [RM.bind_ok h2]

/-- The model's step at member `mm` when the former's type does not bind the parameters: `none`. -/
theorem go_none (I : IndCtx RState) (ctx : NestCtx) (mm : Nat) (n : Handle) (ns out : List Handle)
    (cv : CValH) (hcv : ctx.formers[mm]? = some cv) (σ σ1 : RState)
    (h1 : @instPisWithF2 RState I ctx.params cv.type σ = .ok (none, σ1)) :
    @nestHoles.goF2 RState I ctx mm (n :: ns) out σ = .ok (none, σ1) := by
  rw [nestHoles.goF2, hcv]
  dsimp only
  rw [RM.bind_ok h1]
  rfl

/-- The end of the members: the holes made. -/
theorem go_nil (I : IndCtx RState) (ctx : NestCtx) (mm : Nat) (out : List Handle) (σ : RState) :
    @nestHoles.goF2 RState I ctx mm [] out σ = .ok (some out, σ) := by
  rw [nestHoles.goF2]; rfl

/-! ## Small facts -/

theorem IGeom.refl' (T : TierI) (x : KImg T.V) : IGeom T x x :=
  ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩

theorem IGeom.trans' (T : TierI) {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-! ## Opening the memory assertion inside a block -/

section
variable [XHost]

end

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-- The model of `ib_nest_holes`. -/
noncomputable abbrev hm : ConLecheX86.Prove.F11.Nest.NH → EnvV → RM (Option (List Handle)) := fun x _ => @nestHolesF2 RState T.I x.ctx

/-! ## Closing the records at the return -/

/-- The ghost of the loop head after `mm` members: the model state, the image, the fuel word, the room's top, the
holes made, the NCTX words and the formers' cells (fixed at the entry). -/
structure G where
  mm : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  outs : List Handle
  cw : List (BitVec 64)
  fvs : List (BitVec 32)

inductive Cut (T : TierI) | entry | loop (g : G T)

/-- The room's top after the function's own allocation (`round8 (4 k)` bytes at the entry's top). -/
abbrev top8 (a : IArgs T ConLecheX86.Prove.F11.Nest.NH) : BitVec 64 := a.rt + BitVec.ofNat 64 (round8 (4 * a.a.ctx.names.length))

/-- The facts of the loop head (registers and ghost) after `g.mm` members. -/
def LoopRegs (nd : Nat) (a : IArgs T ConLecheX86.Prove.F11.Nest.NH) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
    s.regs.rbx.toBitVec = a.a.C ∧ s.regs.rbp.toBitVec.toNat = a.a.ctx.names.length ∧
    s.regs.r12.toBitVec.toNat = g.mm ∧ s.regs.r13.toBitVec = a.rt ∧
    g.mm ≤ a.a.ctx.names.length ∧ g.outs.length = g.mm ∧ (∀ h ∈ g.outs, h < 2 ^ 32) ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (holesC T nd).args a s0 ∧ (holesC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    @nestHolesF2 RState T.I a.a.ctx a.σ = @nestHoles.goF2 RState T.I a.a.ctx g.mm (a.a.ctx.names.drop g.mm) g.outs g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    (top8 T a).toNat = a.rt.toNat + round8 (4 * a.a.ctx.names.length) ∧ (top8 T a).toNat ≤ g.rt.toNat ∧
    IbRoomOK a.rb g.rt a.rl ∧ ConLecheX86.Prove.F11.Nest.Proof.NPure a.a.C a.a.ctx g.cw ∧
    g.fvs.map BitVec.toNat = a.a.ctx.formers.map (·.type) ∧ RdOK (g.cw.getD 6 0#64) (4 * g.fvs.length)

/-- The memory of the loop head: the five frame words and the return address, the reduction state, the room at
`g.rt`, the NCTX opened at its words (the formers' cells at `fvs`), the written word, the list `H` (its first `mm`
cells written), the callees' part of the room, the stack area, the frame. -/
def loopMem (a : IArgs T ConLecheX86.Prove.F11.Nest.NH) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    (a.a.C ↦₆₄ᵣ* g.cw) ∗ ((a.a.C + 80#64) ↦₆₄ᵣ 0#64) ∗ HsRO (g.cw.getD 1 0#64) a.a.ctx.names ∗
    LpsRO (g.cw.getD 2 0#64) a.a.ctx.lps ∗ HsRO (g.cw.getD 4 0#64) a.a.ctx.params ∗
    NsRO (g.cw.getD 5 0#64) a.a.ctx.nIdxs ∗ ((g.cw.getD 6 0#64) ↦₃₂ᵣ* g.fvs) ∗
    ((a.a.C + 72#64) ↦₆₄ a.a.hw) ∗
    IbList a.rt (g.outs.map (BitVec.ofNat 32)) ∗
    memRegion (a.rt + BitVec.ofNat 64 (4 * g.mm)) (round8 (4 * a.a.ctx.names.length) - 4 * g.mm) ∗
    memRegion (top8 T a) (g.rt.toNat - (top8 T a).toNat) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (nd : Nat) (a : IArgs T ConLecheX86.Prove.F11.Nest.NH) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_nest_holes" | .loop _ => "ib_nest_holes__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (holesC T nd).args a s ∧ (holesC T nd).acc a s
    | .loop g => fun s => LoopRegs T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((holesC T nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (loopMem T a R ra t s g)
  meas
    | .entry => fun _ => a.a.ctx.names.length + 1
    | .loop g => fun _ => a.a.ctx.names.length - g.mm

theorem r_entry {k : Nat} (hk : XInfixAt code_ib_nest_holes k) (nd : Nat) (hnd : 48 ≤ nd)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T ConLecheX86.Prove.F11.Nest.NH) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((ibC T (nhSig nd) (hm T)).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hnk32, hlivep, hlivef⟩, hrep, hφ, hlim, hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  refine ConLecheX86.Prove.F11.Nest.Proof.wpS_sat_ex (by
    conv =>
      lhs
      simp only [holesC, nhSig]
      delta ibWC ibC MachineData.noMem
      dsimp only
      simp only [NctxPre, sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun cw => ?_)
  refine ConLecheX86.Prove.F11.Nest.Proof.wpS_sat_pure (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hnp => ?_)
  refine ConLecheX86.Prove.F11.Nest.Proof.wpS_sat_ex (by
    conv =>
      lhs
      rw [ConLecheX86.Prove.F11.Nest.Proof.hsRO_def (cw.getD 6 0#64)]
      simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun fvs => ?_)
  refine ConLecheX86.Prove.F11.Nest.Proof.wpS_sat_pure (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hfv => ?_)
  have hnp' := hnp
  obtain ⟨hcwl, hk0, hnp0, hpl, hnil, hfl, hlps, hsort, hlvls, hbound, hrdC⟩ := hnp'
  have hcw8 : 8 < cw.length := by lia
  rw [← hsp, ConLecheX86.Prove.F11.Nest.Proof.frame5 h40, ← hdi]
  have hrdC' := hrdC
  rw [← hdi] at hrdC'
  xrun hk
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo' : s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat) =
      a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr40]; lia
  have hkv : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))).toNat = a.a.ctx.names.length := by
    rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth]
    have : (BitVec.setWidth 32 (cw.getD 0 0#64)).toNat < 2 ^ 64 := Nat.lt_trans (BitVec.isLt _) (by decide)
    rw [Nat.mod_eq_of_lt this]; exact hk0
  have h4k : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)) * 4#64).toNat =
      4 * a.a.ctx.names.length := by
    rw [BitVec.toNat_mul, hkv, BitVec.toNat_ofNat]; lia
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat
  case hroom => rw [hr40]; lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, ConLecheX86.Prove.F11.Nest.Proof.callEntry_r14']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; rw [hr40]; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [ConLecheX86.Prove.F11.Nest.Proof.callEntry_r14', h14]; exact hra
  case hstk =>
    have := (harea.below (n := 48) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact ConLecheX86.Prove.F11.Nest.Proof.end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    refine ConLecheX86.Prove.F11.Nest.Proof.wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, F7.callEntry_r14, ConLecheX86.Prove.F11.Nest.Proof.callEntry_rdi, ConLecheX86.Prove.F11.Nest.Proof.callEntry_r14', ConLecheX86.Prove.F11.Nest.Proof.callEntry_rdi', h4k] at hal1 ⊢
    rw [hlo', h14]
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    have hr8le : round8 (4 * a.a.ctx.names.length) ≤ a.rl.toNat - a.rt.toNat :=
      ConLecheX86.Prove.F11.Nest.Proof.round8_le hal1.1 (by have := hroom.al_lim; have := hroom.al_top; have := hroom.le2; lia)
    obtain ⟨hroom8, ht8⟩ := ConLecheX86.Prove.F11.Nest.Proof.roomOK_alloc hroom hr8le (ConLecheX86.Prove.F11.Nest.Proof.round8_mod _)
    xcut (.loop ⟨0, a.σ, a.x, a.φ, top8 T a, [], cw, fvs⟩)
    · unfold LoopRegs
      refine ⟨?_, hdi, hkv, rfl, hal1.2, Nat.zero_le _, rfl, by simp, h14', h15', ?_, hkept, by rw [← h14']; exact h14,
        by rw [← h15']; exact h15, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, rfl, hrep, IGeom.refl' T _,
        hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, ht8, Nat.le_refl _, hroom8, hnp, hfv.1, hfv.2⟩
      · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · first | rfl | exact hdf
    · rw [hbx, hbp, h12, h13, hdi] at hm
      have e0 : a.rt + BitVec.ofNat 64 (4 * 0) = a.rt := by simp
      simp only [loopMem, List.map_nil, X86WP.Heap.pointsToWords32_nil, Nat.mul_zero, Nat.sub_zero, Nat.sub_self,
        memRegion_zero, emp_sepConj, e0, top8]
      xnormt
      xsep hm
    · show a.a.ctx.names.length - 0 < a.a.ctx.names.length + 1
      lia

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code_ib_nest_holes k) (nd dP dM : Nat) (hnd : 48 + max (dP + 48) dM ≤ nd)
    (hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwC T dP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hmf : (mkFVarK T.V dM).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (a : IArgs T ConLecheX86.Prove.F11.Nest.NH) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((ibC T (nhSig nd) (hm T)).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨htsp, hrbx, hrbp, h12v, hr13, hmm, houtl, hout32, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
    hal, hmodel, hrep, hgeo, hka, hext, hφ, hext_pk, ht8, htop, hroom, hnp, hfv1, hfv2⟩ := hpre
  obtain ⟨⟨-, -, ⟨-, hnk32, hlivep, hlivef⟩, -, hφt, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, hxa, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hnp' := hnp
  obtain ⟨hcwl, hk0, hnp0, hpl, hnil, hfl, hlps, hsort, hlvls, hbound, hrdC⟩ := hnp'
  have hcw8 : 8 < g.cw.length := by lia
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := harea.2.1
    lia
  have hxa' : WrOK (s.regs.rbx.toBitVec + 72#64) 8 := by rw [hrbx]; exact hxa
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [hts] at hsr hsw
  unfold loopMem
  rw [← hrbx]
  rw [← hrbx] at hrdC
  xrun hk
  case ht =>
    rename_i hge
    xrun hk
    xend
    have hmk : g.mm = a.a.ctx.names.length := by
      have h1 : ¬ s.regs.r12.toBitVec.toNat < s.regs.rbp.toBitVec.toNat := by
        simpa [BitVec.ult] using hge
      lia
    have hmod : @nestHolesF2 RState T.I a.a.ctx a.σ = .ok (some g.outs, g.σ) := by
      rw [hmodel, hmk, List.drop_length, go_nil]
    have hol : g.outs.length = a.a.ctx.names.length := by lia
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (some g.outs) g.σ g.x g.φ g.rt ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩
      hkept ⟨hmod, ?_, hrep, hgeo, hka, hext, hφ, hext_pk, by lia, hroom⟩ ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show (BitVec.setWidth 32 (1#64)).toNat = 1
      rfl
    · have hx40 : (s.regs.rsp.toBitVec + 40#64).toNat = t.regs.rsp.toBitVec.toNat := by rw [htsp]
      rw [htsp, ConLecheX86.Prove.F11.Nest.Proof.frame5s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by lia)]
      rw [hr13, hrbx] at hm
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
      refine Satisfies.mono ?_ hm'
      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono (ConLecheX86.Prove.F11.Nest.Proof.nctx_close a.a.C a.a.ctx g.cw g.fvs hnp hfv1 hfv2)
          (sepConj_mono_left (ConLecheX86.Prove.F11.Nest.Proof.out_close_some a.a t a.rt g.rt (top8 T a) g.outs hout32 (by rw [hol]; exact ht8)
            htop))))))))
      rw [hol, hmk]
      xent
  rename_i hlt
  have hlt' : g.mm < a.a.ctx.names.length := by
    have h1 : s.regs.r12.toBitVec.toNat < s.regs.rbp.toBitVec.toNat := by simpa [BitVec.ult] using hlt
    lia
  have hflen : g.fvs.length = a.a.ctx.names.length := by
    have := congrArg List.length hfv1; simp only [List.length_map] at this; lia
  have hj : s.regs.r12.toBitVec.toNat < g.fvs.length := by lia
  obtain ⟨cv, hcv⟩ : ∃ cv, a.a.ctx.formers[g.mm]? = some cv := ⟨_, List.getElem?_eq_getElem (by lia)⟩
  have hcvm : cv ∈ a.a.ctx.formers := List.mem_of_getElem? hcv
  have hfvv : (g.fvs.getD s.regs.r12.toBitVec.toNat 0#32).toNat = cv.type := by
    have := congrArg (·[g.mm]?) hfv1
    simp only [List.getElem?_map, hcv] at this
    rw [h12v, List.getD_eq_getElem?_getD]
    cases h : g.fvs[g.mm]? with
    | none => rw [h] at this; simp at this
    | some w => rw [h] at this; simp only [Option.map_some, Option.some.injEq] at this; simpa using this
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hrtg : a.rt.toNat ≤ g.rt.toNat := by lia
  rw [F9.words32RO_splitB (g.cw.getD 6 0#64) s.regs.r12.toBitVec g.fvs hj]
  xrun hk
  xcallI hip with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨g.cw.getD 4 0#64, a.a.ctx.params, cv.type⟩⟩ : IArgs T InstPis.IPA) (frame := F1)
  case hmem =>
    delta IAt InstPis.ipSig
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨rfl, ?_, ?_, (hlivef cv hcvm).ext hext, fun p hp => (hlivep p hp).ext hext⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 32))).toNat = a.a.ctx.params.length
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hpl]
      exact hnp0
    · show (BitVec.setWidth 64 (g.fvs.getD s.regs.r12.toBitVec.toNat 0#32)).toNat = cv.type
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hfvv
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (dP + 48) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact ConLecheX86.Prove.F11.Nest.Proof.IbRoomAcc.mono' hra hrtg hroom.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact ConLecheX86.Prove.F11.Nest.Proof.end_any' hm' (by xent)
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    dsimp only at hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    have hcons : a.a.ctx.names.drop g.mm = a.a.ctx.names[g.mm] :: a.a.ctx.names.drop (g.mm + 1) :=
      List.drop_eq_getElem_cons hlt'
    delta IAt
    dsimp only
    xrun hk
    case ht =>
      rename_i _ hz _
      xend
      obtain rfl : v = none := by
        cases v with
        | none => rfl
        | some h =>
          exfalso
          obtain ⟨hr, hl⟩ : s1.regs.rax.toBitVec.toNat = h ∧ LiveE σ1.store h := hres1
          have h1 := ConLecheX86.Prove.F11.Nest.Proof.LiveE.pos hrep1.1.wf hl
          rw [hz] at hr
          have h0 : h = 0 := by rw [← hr]; rfl
          rw [h0] at h1
          exact absurd h1 (by decide)
      have hmod : @nestHolesF2 RState T.I a.a.ctx a.σ = .ok (none, σ1) := by
        rw [hmodel, hcons]
        exact go_none T.I a.a.ctx g.mm _ _ g.outs cv hcv g.σ σ1 hM1
      refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none σ1 x1 φ1 rt1 ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩
        hkept ⟨hmod, ?_, hrep1, IGeom.trans' T hgeo hgeo1, hka1, hext.trans hext1, by lia, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), by lia, hroom1⟩ ?_
      · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
        rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show (BitVec.setWidth 32 (0#64)).toNat = 0
        rfl
      · have hx40 : (s.regs.rsp.toBitVec + 40#64).toNat = t.regs.rsp.toBitVec.toNat := by rw [htsp]
        rw [htsp, ConLecheX86.Prove.F11.Nest.Proof.frame5s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by lia)]
        rw [hrbx, ← F9.words32RO_splitB _ _ _ hj] at hm
        simp only [InstPis.ipSig] at hm
        have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
            (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))))  hm
        refine Satisfies.mono ?_ hm'
        refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono (ConLecheX86.Prove.F11.Nest.Proof.nctx_close a.a.C a.a.ctx g.cw g.fvs hnp hfv1 hfv2)
            (sepConj_mono_left (ConLecheX86.Prove.F11.Nest.Proof.out_close_none a.a t a.rt rt1 (top8 T a) g.outs a.a.ctx.names.length
              (by lia) ht8 (by lia)))))))))
        rw [houtl, ← ConLecheX86.Prove.F11.Nest.Proof.junk_join (a := top8 T a) (b := g.rt) (c := rt1) htop hrt1]
        xent
    rename_i _ hnz
    obtain ⟨t0, rfl⟩ : ∃ t0, v = some t0 := by
      cases v with
      | none =>
        exfalso
        have h0 : s1.regs.rax.toBitVec.toNat = 0 := hres1
        have : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
        rw [this] at hnz
        exact absurd hnz (by decide)
      | some t0 => exact ⟨t0, rfl⟩
    obtain ⟨hr1, hl1⟩ : s1.regs.rax.toBitVec.toNat = t0 ∧ LiveE σ1.store t0 := hres1
    have ht32 : @LT.lt Nat _ t0 (2 ^ 32) := hl1.lt32 hrep1.1.wf
    have hnpv : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 32))).toNat = a.a.ctx.nP := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hnp0
    have hr12e : s.regs.r12.toBitVec = BitVec.ofNat 64 g.mm := by
      apply BitVec.eq_of_toNat_eq; rw [h12v, BitVec.toNat_ofNat]; lia
    have hea : a.rt + BitVec.ofNat 64 (4 * g.mm) = s.regs.r13.toBitVec + s.regs.r12.toBitVec * 4#64 := by
      rw [hr13, hr12e, F9.ofNat_mul4]
    have hr8 := ConLecheX86.Prove.F11.Nest.Proof.round8_ge (4 * a.a.ctx.names.length)
    have htop8 := (top8 T a).isLt
    rw [ConLecheX86.Prove.F11.Nest.Proof.region_take4 a.rt g.mm (round8 (4 * a.a.ctx.names.length)) (by lia) (by lia), hea]
    xcallK hmf with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨a.a.ctx.nP + g.mm, t0⟩⟩ : KArgs T.V ConLecheX86.Prove.F7.NH)
      (frame := F2)
    case hmem =>
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, ?_, hl1⟩
      · show (s.regs.r12.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 32))).toNat =
          a.a.ctx.nP + g.mm
        rw [BitVec.toNat_add, hnpv, h12v]; lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = t0
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr1]; lia
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case hlo => exact hlim
    case hneed => show a.lo.toNat + dM + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka1
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact ConLecheX86.Prove.F11.Nest.Proof.end_any' hm' (by xent)
    case hret =>
      intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      dsimp only at hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      obtain ⟨hr2, hl2⟩ : s2.regs.rax.toBitVec.toNat = v2 ∧ LiveE σ2.store v2 := hres2
      have hv32 : @LT.lt Nat _ v2 (2 ^ 32) := hl2.lt32 hrep2.1.wf
      have hwH : WrOK (s.regs.r13.toBitVec + s.regs.r12.toBitVec * 4#64) 4 := by
        rw [← hea]
        have hle := hroom.le2
        exact hra.2.2.2.sub (4 * g.mm) 4 (by lia)
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk
      xcut (.loop ⟨g.mm + 1, σ2, x2, φ2, rt1, g.outs ++ [v2], g.cw, g.fvs⟩)
      · unfold LoopRegs
        refine ⟨htsp, hrbx, hrbp, ?_, hr13, by show g.mm + 1 ≤ a.a.ctx.names.length; lia,
          by rw [List.length_append, houtl]; rfl, ?_, h14, h15, ?_,
          hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, ?_, hrep2, ?_, ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hgeo2,
          (hext.trans hext1).trans hext2, by show φ2 ≤ a.φ; lia, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext.trans hext1) hext2 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) hext2_pk), ht8,
          by show (top8 T a).toNat ≤ rt1.toNat; lia, hroom1, hnp, hfv1, hfv2⟩
        · show (s.regs.r12.toBitVec + 1#64).toNat = g.mm + 1
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h12v]
          lia
        · intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact hout32 h hh
          · rw [List.mem_singleton.1 hh]; exact hv32
        · first | rfl | exact hdf
        · rw [hmodel, hcons]
          exact go_step T.I a.a.ctx g.mm _ _ g.outs cv hcv g.σ σ1 σ2 t0 v2 hM1 (by rw [internFVarE_eq]; exact hM2)
        · exact IGeom.trans' T (IGeom.trans' T hgeo hgeo1) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2)
      · have hcell : BitVec.ofNat 32 v2 = BitVec.setWidth 32 s2.regs.rax.toBitVec := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hr2]
        rw [hrbx, ← F9.words32RO_splitB _ _ _ hj] at hm
        simp only [InstPis.ipSig] at hm
        simp only [loopMem, List.map_append, List.map_cons, List.map_nil, ConLecheX86.Prove.F11.Nest.Proof.ibList_snoc, List.length_map, houtl, hea,
          hcell]
        rw [← ConLecheX86.Prove.F11.Nest.Proof.junk_join (a := top8 T a) (b := g.rt) (c := rt1) htop hrt1]
        xnormt
        xsep hm
      · show a.a.ctx.names.length - (g.mm + 1) < a.a.ctx.names.length - g.mm
        lia

theorem holes_meets_code {k : Nat} (hk : XInfixAt code_ib_nest_holes k) (nd dP dM : Nat)
    (hnd : 48 + max (dP + 48) dM ≤ nd)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwC T dP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hmf : (mkFVarK T.V dM).Meets 0 (Kraken.Labels.label! "st_mk_fvar")) :
    (holesC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_holes") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun | .entry => r_entry T hk nd (by lia) hal0 x R ra t
         | .loop g => r_loop T hk nd dP dM hnd hip hmf x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_nest_holes_meets {k : Nat} (_hk : XInfixAt Code.IbNestHoles.code k) (T : TierI) (nd dP dM : Nat)
    (_hnd : 48 + max (dP + 48) dM ≤ nd)
    (_hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (_hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwC T dP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (_hmf : (mkFVarK T.V dM).Meets 0 (Kraken.Labels.label! "st_mk_fvar")) :
    (holesC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_holes") :=
  holes_meets_code T _hk nd dP dM _hnd _hal _hip _hmf

end ConLecheX86.F2.Prove.F11.Nest.Proof
