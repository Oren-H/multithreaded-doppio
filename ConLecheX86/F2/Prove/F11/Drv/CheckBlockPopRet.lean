import ConLecheX86.F2.Prove.F11.Drv.CheckBlockLoops
import ConLecheX86.Prove.F11.RoomRegain
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCuts
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Lvl.Zeroness

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-- The frame of seven words at the loop's `rsp` `r` (the entry's `r + 56`), from `CheckBlockCuts.frame7`.
Stated three times in this row already, in modules this one does not import. -/
theorem frame7s {lo r : BitVec 64} (h : lo.toNat + 56 ≤ (r + 56#64).toNat) :
    memRegion lo ((r + 56#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
        (memRegion (r + 40#64) 8 ∗ (memRegion (r + 48#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))))))) := by
  rw [frame7 h]
  have e1 : r + 56#64 - 56#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 56#64 - 48#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 56#64 - 40#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 56#64 - 32#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 56#64 - 24#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 56#64 - 16#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r + 56#64 - 8#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

/-- The room around the tables, with the two ends named: `xsep` cancels factors, it does not guess a witness,
so `cbIC`'s `∃∗ r1, ∃∗ r2` has to be built before the cancellation. `F` is found by unification, so the
tables' own factor needs no spelling out here. -/
theorem room_ex (a1 rt q1 q2 : BitVec 64) (F : BitVec 64 → BitVec 64 → SepProp)
    (h1 : a1.toNat ≤ q1.toNat) (h2 : q1.toNat ≤ q2.toNat) (h3 : q2.toNat ≤ rt.toNat) :
    RoomBytes a1 (q1.toNat - a1.toNat) ∗ F q1 q2 ∗ RoomBytes q2 (rt.toNat - q2.toNat) ⊢
      ∃∗ r1 : BitVec 64, ∃∗ r2 : BitVec 64,
        ⌜a1.toNat ≤ r1.toNat ∧ r1.toNat ≤ r2.toNat ∧ r2.toNat ≤ rt.toNat⌝ ∗
          (RoomBytes a1 (r1.toNat - a1.toNat) ∗ F r1 r2 ∗ RoomBytes r2 (rt.toNat - r2.toNat)) :=
  Entails.sepExists_right q1 (Entails.sepExists_right q2 (SepProp.pure_intro ⟨h1, h2, h3⟩))

section PopRet

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false)
  (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
  (QV : TablesView) (BK : BlockRel) (FA : FlagsView) (PS : PassShapeB) (nd : Nat)

/-- **The return of `ib_check_block`**. Written here because the family had the two give-ups and no return. -/
theorem cb_ret {a : IArgs (tierE W K I hI hN) CbA} {F : SepProp} {ra : Int64} {t st : MachineData}
    (v : List ProjTableH) (σ' : RState) (x' : KImg (tierE W K I hI hN).V) (φ' : Nat) (rt' : BitVec 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : @checkBlockQ RState I a.a.mode a.fe a.a.block a.a.p a.σ = .ok (v, σ') ∧
      (∀ tb ∈ v, Blk.TabLive σ'.store tb) ∧
      KRep (tierE W K I hI hN).V a.fe x' σ' ∧ IGeom (tierE W K I hI hN) a.x x' ∧
      KAcc (tierE W K I hI hN).V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧
      a.rt.toNat ≤ rt'.toNat ∧ IbRoomOK a.rb rt' a.rl)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗
        IbRoom a.S a.rb rt' a.rl ∗ (ROCells a.a.R ∗ a.a.b.cells) ∗
        (∃∗ r1 : BitVec 64, ∃∗ r2 : BitVec 64,
          ⌜a.rt.toNat ≤ r1.toNat ∧ r1.toNat ≤ r2.toNat ∧ r2.toNat ≤ rt'.toNat⌝ ∗
          (RoomBytes a.rt (r1.toNat - a.rt.toNat) ∗ QV a.a.pa a.a.p st.noMem.regs.rax.toBitVec v r1 r2 ∗
            RoomBytes r2 (rt'.toNat - r2.toNat))) ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) :
    (cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a F ra t ⟨st, ra⟩ := by
  unfold cbIC
  rw [ibWC_outcome]
  exact ConLecheX86.F2.Prove.F11.ibC.out_ret (tierE W K I hI hN) v σ' x' φ' rt' hrsp hdf hsaved hkept hres hm

/-- The memory at the `ovl_pop_to` call: the seven frame words (the overlay count at `rsp`, the tables pointer
at `rsp+8`, the PASS pointer's cell dead), the knot, the room, the argument records the function was handed,
the room given back as the two `RoomBytes` spans around the tables, the stack area below, and the caller's
frame `R` last. -/
def PopCells (a : IArgs (tierE W K I hI hN) CbA) (R : SepProp) (ra : Int64) (t : MachineData)
    (rsp n0 qa q1 q2 rt5 : BitVec 64) (Q : List ProjTableH) (x5 : KImg (tierE W K I hI hN).V) (φ5 : Nat) :
    SepProp :=
  ((rsp + 56#64) ↦₆₄ ra.toBitVec) ∗ ((rsp + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((rsp + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((rsp + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((rsp + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (rsp + 16#64) 8 ∗ ((rsp + 8#64) ↦₆₄ qa) ∗
    (rsp ↦₆₄ n0) ∗
    ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B x5 ∗ KnotWords a.S a.lim φ5 false ∗ IbRoom a.S a.rb rt5 a.rl ∗
    ROCells a.a.R ∗ a.a.b.cells ∗
    RoomBytes a.rt (q1.toNat - a.rt.toNat) ∗ QV a.a.pa a.a.p qa Q q1 q2 ∗
    RoomBytes q2 (rt5.toNat - q2.toNat) ∗
    memRegion a.lo (rsp.toNat - a.lo.toNat) ∗ R

structure PopOK (a : IArgs (tierE W K I hI hN) CbA) (rsp q1 q2 rt5 n0 : BitVec 64)
    (x5 : KImg (tierE W K I hI hN).V) (φ5 : Nat) (σ5 : RState) (fe5 : EnvV) (t : MachineData) : Prop where
  tsp : t.regs.rsp.toBitVec.toNat = rsp.toNat + 56
  al : rsp.toNat % 16 = 0
  sr : RdOK rsp 64
  sw : WrOK rsp 64
  area : StackArea a.lo (rsp - 8#64)
  lim : a.lo.toNat + cStackSlack ≤ a.lim.toNat
  lo : a.lo.toNat + 8 + nd ≤ rsp.toNat
  fuel : a.φ ≤ fuelTop
  rep : KRep (tierE W K I hI hN).V fe5 x5 σ5
  kacc : KAcc (tierE W K I hI hN).V a.S a.B x5
  geom : IGeom (tierE W K I hI hN) a.x x5
  ext : a.σ.store.Ext σ5.store
  phi : φ5 ≤ a.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ5.store a.x.img x5.img
  room : IbRoomOK a.rb rt5 a.rl
  racc : IbRoomAcc a.S rt5 a.rl
  rr : a.rt.toNat ≤ rt5.toNat
  qlo : a.rt.toNat ≤ q1.toNat
  q12 : q1.toNat ≤ q2.toNat
  qhi : q2.toNat ≤ rt5.toNat
  /-- `ovlPopToICN`'s `wargs`: the popped view's lookup facts. The caller gets it from
  `ConLecheX86.Compose.Bridge.ovl_lookupOK_popped`. -/
  lookup : G2.LookupOK σ5.store (fe5.popOvlTo n0.toNat)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- **The `ovl_pop_to` call, the epilogue and the return.** -/
theorem r_pop_ret {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Drv.CheckBlockCode.code k) (no : Nat) (hno : no ≤ nd)
    (hpop : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (tierE W K I hI hN) no).Meets 0 (Kraken.Labels.label! "ovl_pop_to"))
    (a : IArgs (tierE W K I hI hN) CbA) (R : SepProp) (ra : Int64) (t w : MachineData)
    (rsp n0 qa q1 q2 rt5 : BitVec 64) (Q : List ProjTableH) (x5 : KImg (tierE W K I hI hN).V) (φ5 : Nat)
    (σ5 : RState) (fe5 : EnvV)
    (hpok : PopOK W K I hI hN nd a rsp q1 q2 rt5 n0 x5 φ5 σ5 fe5 t)
    (hrsp : w.regs.rsp.toBitVec = rsp)
    (h14 : w.regs.r14 = t.regs.r14) (h15 : w.regs.r15 = t.regs.r15)
    (hS : t.regs.r14.toBitVec = a.S) (hB : t.regs.r15.toBitVec = a.B)
    (hdf : w.df = false) (hkept : Kept t w)
    (hQrun : ∃ σ6 : RState,
      (@bumpLGenN RState I (if a.fe.ovl.length < fe5.ovl.length then 1 else 0)) σ5 = .ok ((), σ6) ∧
      @checkBlockQ RState I a.a.mode a.fe a.a.block a.a.p a.σ = .ok (Q, σ6))
    (htab : ∀ tb ∈ Q, Blk.TabLive σ5.store tb)
    (hQview : fe5.popOvlTo n0.toNat = a.fe)
    (Qj : MachineData → Prop) (E : Int64 → MachineData → Prop)
    (hE : ∀ (st : MachineData) (pc : Int64),
      (cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a R ra t ⟨st, pc⟩ → E pc st)
    (P : SepProp)
    (hP : P ⊢ PopCells W K I hI hN QV a R ra t rsp n0 qa q1 q2 rt5 Q x5 φ5) :
    wpS (⸨prog|
      movq (%rsp), %rdi
      call ovl_pop_to
      movq 8(%rsp), %rax
      addq $24, %rsp
      popq %r13
      popq %r12
      popq %rbp
      popq %rbx
      ret⸩) Qj E w (SepProp.Satisfies P) := by
  obtain ⟨htsp, hal, hsr, hsw, harea, hlim, hlo, hfuel, hrep, hkacc, hgeom, hext, hphi, hext_pk, hroom, hracc, hrr,
    hqlo, hq12, hqhi, hlookup⟩ := hpok
  subst hrsp
  refine wpS_ent' hP ?_
  delta PopCells
  xrun hk
  refine wpS_callIW (tierE W K I hI hN) (F := ?FP) (by xtgt) hpop
    (⟨a.S, a.B, fe5, x5, σ5, φ5, a.lo, a.lim, a.rb, rt5, a.rl, ⟨n0.toNat⟩⟩ :
      IArgs (tierE W K I hI hN) N1)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hwarg ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
    ?hret ?hend
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => rfl
  case hrep => exact hrep
  case htop => exact Nat.le_trans hphi hfuel
  case hlo => exact hlim
  case hneed => show a.lo.toNat + no + 8 ≤ w.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hwarg => exact hlookup
  case hacc => exact hkacc
  case hracc => exact hracc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine hE _ _ (cb_end_of W K I hI hN QV BK FA PS nd hg' ?_ ?_ hkept ?_)
    · first | (rw [F7.callEntry_r14]; exact h14) | exact h14
    · first | (rw [F7.callEntry_r15]; exact h15) | exact h15
    · have h0 := ConLecheX86.Prove.F7.any_frame hm'
      repeat (first | with_reducible exact h0 | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)
  case hret =>
    intro s6 v6 σ6 x6 φ6 rt6 hM6 hres6 hrep6 hgeo6 hka6 hext6 hφ6 hext6_pk hrr6 hroom6
    obtain ⟨σ6', hb6, hQ6⟩ := hQrun
    have hn : (if n0.toNat < fe5.ovl.length then 1 else 0)
        = (if a.fe.ovl.length < fe5.ovl.length then 1 else 0) := by
      rw [← hQview]
      simp only [EnvV.popOvlTo, List.length_drop]
      by_cases hc : n0.toNat < fe5.ovl.length
      · rw [if_pos hc,
          if_pos (show fe5.ovl.length - (fe5.ovl.length - n0.toNat) < fe5.ovl.length by lia)]
      · rw [if_neg hc,
          if_neg (show ¬ (fe5.ovl.length - (fe5.ovl.length - n0.toNat) < fe5.ovl.length) by lia)]
    have hM6' : (@bumpLGenN RState I (if a.fe.ovl.length < fe5.ovl.length then 1 else 0)) σ5
        = .ok (v6, σ6) := by
      rw [← hn, ← G2.ite_bumpLGen_eq_bumpLGenN]
      exact hM6
    obtain rfl : σ6 = σ6' := by
      have hjoin := hM6'.symm.trans hb6
      first
        | (injection hjoin with hjoin'; injection hjoin' with _ hσ; exact hσ)
        | simpa using hjoin
        | (cases hjoin; rfl)
    have hstore : σ6.store = σ5.store := by
      have h1 : σ6 = Nat.repeat (IndCtx.bumpGen (σ := RState))
          (if a.fe.ovl.length < fe5.ovl.length then 1 else 0) σ5 := by
        first
          | (injection hb6 with hb6' ; injection hb6' with _ hb6'' ; exact hb6''.symm)
          | (simpa [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] using hb6.symm)
      rw [h1]
      by_cases hc : a.fe.ovl.length < fe5.ovl.length
      · rw [if_pos hc]
        show (IndCtx.bumpGen (σ := RState) σ5).store = σ5.store
        first
          | (rw [← ConLecheX86.F2.Prove.F11.TierI.store_eq (tierE W K I hI hN) (IndCtx.bumpGen σ5),
                 ← ConLecheX86.F2.Prove.F11.TierI.store_eq (tierE W K I hI hN) σ5]
             exact ConLecheX86.F2.Prove.F11.TierI.store_bumpGen (tierE W K I hI hN) σ5)
          | (rw [ConLecheX86.F2.Prove.F11.TierI.bumpGen_eq (tierE W K I hI hN) σ5])
          | simp only [ConLecheX86.F2.Prove.F11.TierI.bumpGen_eq]
          | rfl
      · rw [if_neg hc]
        show σ5.store = σ5.store
        rfl
    replace htab : ∀ tb ∈ Q, Blk.TabLive σ6.store tb := by rw [hstore]; exact htab
    have hpk6 : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ6.store a.x.img x6.img :=
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext6 hext_pk hext6_pk
    replace hext : a.σ.store.Ext σ6.store := by rw [hstore]; exact hext
    delta IAt
    dsimp only
    simp only [emp_sepConj, sepConj_pure_left_comm]
    refine wpS_pure_l fun hrt6 => ?_
    subst hrt6
    xrun hk
    intro mm hmm
    refine hE _ _ (cb_ret W K I hI hN QV BK FA PS nd Q _ x6 φ6 _ ?hrsp ?hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩
      hkept ⟨hQ6, htab, ?hrep, ConLecheX86.F2.Prove.F11.IGeom.trans (tierE W K I hI hN) hgeom hgeo6, hka6, hext,
        Nat.le_trans hφ6 hphi, hpk6, hrr, hroom6⟩ ?hm)
    case hrep => first | exact hQview ▸ hrep6 | exact hQview.symm ▸ hrep6 | rw [← hQview]; exact hrep6
    case hdf => first | rfl | exact hdf | assumption
    case hrsp => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hm =>
      have htsp' : t.regs.rsp.toBitVec = w.regs.rsp.toBitVec + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [htsp', frame7s (lo := a.lo) (r := w.regs.rsp.toBitVec) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))]
      refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (room_ex a.rt _ q1 q2 _ hqlo hq12 (by lia))))))))) ?_
      xsep hmm

end PopRet

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock
