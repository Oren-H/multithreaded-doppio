import ConLecheX86.F2.Prove.F11.Nest.ContCuts
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.F2.Prove.F11.Nest.SatBridge
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest

variable [XHost]

/-! ## The monad -/

theorem bind_run2 {α β : Type} {s s₁ : RState} {m : RM α} {f : α → RM β} {a : α}
    (h : m s = .ok (a, s₁)) : (m >>= f) s = f a s₁ := by
  have e : (m >>= f) s = (m s) >>= (fun p => f p.1 p.2) := rfl
  rw [e, h]; rfl

theorem end_anyRP {m : DataMem} {P F X : SepProp} (hm : m ⊨ P) (he : P ⊢ F ∗ X) : m ⊨ anyHeap ∗ F :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-! ## The header's range field -/

/-- The 16 bits at byte 2 of a live expression node's header word are the store's loose-bvar range of that
node. -/
theorem viewE_lbr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : Store.fld (hdrAt img.us h) 16 16 = st.lbr h := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Prove.F11.node_of_viewE hv)
  have hH := (hok.arena.node h ent hent).1
  rw [hH.lbr]
  simp only [Store.lbr, Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]

/-- **The value `movzwl 2(%r15,%rdi,4)` leaves in `eax`**: `setWidth 32 (setWidth 16 (u >>> 16))` of the header
unit `u`, compared with a literal, is the range field. -/
theorem fld16_eqU {us : List (BitVec 32)} {j v : Nat} (hv : v < 2 ^ 16)
    (h : BitVec.setWidth 32 (BitVec.setWidth 16 (us.getD j 0#32 >>> 16)) = BitVec.ofNat 32 v) :
    Store.fld (hdrAt us j) 16 16 = v := by
  rw [← rng32u us j, h, BitVec.toNat_ofNat]
  lia

def KRestP (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

/-- `KCells` as the arena's units and the rest. -/
theorem KCells_eqP (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ KRestP V S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KRestP, sepConj_assoc]

/-- A live expression node lies inside the arena. -/
theorem live_factsP {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨-, -, h2, h3, h4⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
  have hu : 3 ≤ (Node.e e).units := by
    unfold Node.units; split
    · lia
    · have : 3 ≤ (Node.e e).words := by
        cases e <;> simp only [Node.words] <;> (try split) <;> lia
      lia
  have := hok.wf2.cap_le
  have := hok.arena.len
  refine ⟨by lia, by lia, by lia, by lia, h4⟩

/-- A callee that answered `true` in `eax` cannot pass a `testl %eax, %eax` / `jz`.  `hre` carries the return
state's `rax` to the register term the branch names (`rfl` at the call site: `afterCall` keeps `rax`). -/
theorem res_ne_zero {σ' : RState} {st : MachineData} {r : BitVec 64} (h1 : resB true σ' st)
    (hre : st.regs.rax.toBitVec = r) (h0 : BitVec.setWidth 32 r = 0#32) : False := by
  have hr : st.regs.rax.toBitVec.toNat = 1 := h1
  rw [hre] at hr
  have h' := congrArg BitVec.toNat h0
  rw [BitVec.toNat_setWidth, hr] at h'
  simp only [BitVec.toNat_ofNat] at h'
  lia

/-! ## `bvarB` when the range field is not saturated -/

/-- **`bvarB` at a live node whose range field is `0` returns `0` and changes nothing.** The saturated branch
is dead, so the body is `getStore`, `viewE?` and `pure`. -/
theorem bvarB_zero (T : TierI) {fuel : Nat} {sg : RState} {y : Handle} {v : NodeE}
    (hv : sg.store.viewE? y = some v) (hz : sg.store.lbr y = 0) :
    @bvarB RState T.I fuel y sg = .ok (0, sg) := by
  have hs : @IndCtx.store RState T.I sg = sg.store := T.store_eq sg
  unfold bvarB
  rw [bind_run2 (@ConLecheX86.Link.Ind.Facts.ExprOpsAux.getStore_apply RState T.I sg), hs, hv, hz]
  rfl

/-! ## The region -/

variable (T : TierI)

/-- `IGeom` is transitive: a local copy of `ConLecheX86.Prove.F11.IGeom.trans`, whose module this file does not import. -/
theorem igeom_trans2 (T : TierI) {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) :
    IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
    T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

set_option maxHeartbeats 8000000 in
theorem r_pc {k : Nat} (hk : XInfixAt contCode k) (nd ndh : Nat) (hnd : 112 + ndh ≤ nd)
    (hhl : (hasLooseBVarInK T ndh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (x : IArgs T NCA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Mid T) (j : Nat) :
    (cuts2 T nd x R ra t).Region ((ncC T nd).Outcome 0 x R ra t) (.pc g j) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, hbx, h14, h15, hdf, hkept⟩, h12, hok, ⟨hpc, hq⟩, hfix⟩ := hpre
  have hrl := t.regs.rsp.toBitVec.isLt
  have hstk : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hfix.need
  have h104 : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hguard : StackAt 112 t.regs.rsp.toBitVec := hfix.area.guard (slack := 112) (by lia)
  have hrd48 : RdOK (s.regs.rbp.toBitVec + 48#64) 8 := by
    refine hguard.1.within ?_
    rw [show s.regs.rbp.toBitVec + 48#64 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 112) = 56#64 by
      rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    decide
  have hrd32 : RdOK (s.regs.rbp.toBitVec + 32#64) 8 := by
    refine hguard.1.within ?_
    rw [show s.regs.rbp.toBitVec + 32#64 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 112) = 40#64 by
      rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    decide
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have hb := hfix.area.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    rw [hsp, h104]; have := hfix.al; lia
  have hneed' : x.lo.toNat + ndh + 8 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp, h104]; lia
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15]; exact hfix.B.symm
  have hBw : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [← hB]; exact hok.acc.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := hBw
  have hArd : RdOK g.A (4 * x.a.args.length) := by
    first | exact hok.args.2.2.2.1 | exact hok.args.2.2.2
  have hA32 : ∀ y ∈ x.a.args, y < 2 ^ 32 := hok.args.2.1
  have hvsl : (x.a.args.map (BitVec.ofNat 32)).length = x.a.args.length := List.length_map _
  have hwf : g.σi.store.WF := hok.rep.1.wf
  have hnpc := hok.nPc32
  rcases Nat.lt_or_ge j g.nPc with hjl | hjg
  ·
    have hlen : (x.a.args.take g.nPc).length = g.nPc := by
      rw [List.length_take, Nat.min_eq_left hok.len]
    have hjl' : j < (x.a.args.take g.nPc).length := by rw [hlen]; exact hjl
    have hyel : (x.a.args.take g.nPc)[j]'hjl' = (x.a.args.take g.nPc).getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl', Option.getD_some]
    have hymem : (x.a.args.take g.nPc).getD j 0 ∈ x.a.args := by
      have hm0 : (x.a.args.take g.nPc)[j]'hjl' ∈ x.a.args.take g.nPc := List.getElem_mem hjl'
      rw [hyel] at hm0
      first
        | exact List.mem_of_mem_take hm0
        | exact List.take_subset _ _ hm0
        | exact (List.take_sublist _ _).mem hm0
    have hlive : LiveE g.σi.store ((x.a.args.take g.nPc).getD j 0) := hok.live _ hymem
    obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.1 hlive
    obtain ⟨hy0, hy3, hwsl, hyws, hy32⟩ :=
      live_factsP hok.rep.1 hlive
    have hjargs : j < x.a.args.length := Nat.lt_of_lt_of_le hjl hok.len
    have hbnd : s.regs.r12.toBitVec.toNat < x.a.args.length := by rw [h12]; exact hjargs
    have hbnd' : s.regs.r12.toBitVec.toNat < (x.a.args.map (BitVec.ofNat 32)).length := by
      rw [hvsl]; exact hbnd
    have hyv : (x.a.args.take g.nPc).getD j 0 = x.a.args.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hjl]
    have hmapj : (x.a.args.map (BitVec.ofNat 32)).getD j 0#32
        = BitVec.ofNat 32 ((x.a.args.take g.nPc).getD j 0) := by
      rw [hyv, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hjargs]
      rfl
    have hy32' : (x.a.args.take g.nPc).getD j 0 < 2 ^ 32 := hA32 _ hymem
    have hrdi : (BitVec.setWidth 64
        ((x.a.args.map (BitVec.ofNat 32)).getD s.regs.r12.toBitVec.toNat 0#32)).toNat =
        (x.a.args.take g.nPc).getD j 0 := by
      rw [h12, hmapj, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      lia
    have hrdiws : (BitVec.setWidth 64
        ((x.a.args.map (BitVec.ofNat 32)).getD s.regs.r12.toBitVec.toNat 0#32)).toNat <
        g.xi.img.us.length := by rw [hrdi]; exact hyws
    simp only [BodyMem, Slots, Lent, ArgsOpen, KCells_eqP]
    rw [← hbp]
    rw [show (X86WP.Heap.pointsToWords32 x.B g.xi.img.us) = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.xi.img.us) from by rw [hB]]
    xrun hk
    ·
      exfalso
      have hult : s.regs.r12.toBitVec.ult (BitVec.ofNat 64 g.nPc) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat, h12] at hult
      lia
    ·
      have hb0 : BitVec.setWidth 32 (BitVec.setWidth 16 (g.xi.img.us.getD (BitVec.setWidth 64
          ((x.a.args.map (BitVec.ofNat 32)).getD s.regs.r12.toBitVec.toNat 0#32)).toNat
          0#32 >>> 16)) = 0#32 := by assumption
      rw [hrdi] at hb0
      have hlbr0 : g.σi.store.lbr ((x.a.args.take g.nPc).getD j 0) = 0 := by
        rw [← viewE_lbr hok.rep.1 hvE]
        exact fld16_eqU (by decide) hb0
      have hbvok : BvOK T x g j := bvarB_zero (fuel := coreWalkFuel) T hvE hlbr0
      xcut (.fv g j)
      · exact ⟨⟨hsp, hbp, hbx, h14, h15, by first | rfl | exact hdf, hkept⟩, h12, hrdi, hok,
          ⟨hpc, hq⟩, hjl, hbvok, hfix⟩
      · simp only [BodyMem, Slots, Lent, ArgsOpen, KCells_eqP]
        rw [← hbp]
        rw [show (X86WP.Heap.pointsToWords32 x.B g.xi.img.us) = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.xi.img.us) from by rw [hB]]
        simp only [X86WP.Heap.memRegion_zero, X86WP.Heap.SepProp.emp_sepConj]
        xsep hm
      · lia
    ·
      xend
      exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | rfl | exact hdf, hkept⟩,
        end_anyRP hm (by xent)⟩
    ·
      have hb65 : BitVec.setWidth 32 (BitVec.setWidth 16 (g.xi.img.us.getD (BitVec.setWidth 64
          ((x.a.args.map (BitVec.ofNat 32)).getD s.regs.r12.toBitVec.toNat 0#32)).toNat
          0#32 >>> 16)) = 65535#32 := by assumption
      rw [hrdi] at hb65
      have hlbrsat : g.σi.store.lbr ((x.a.args.take g.nPc).getD j 0) = satLbr := by
        rw [← viewE_lbr hok.rep.1 hvE]
        exact fld16_eqU (by decide) hb65
      xcallK hhl with (⟨x.S, x.B, x.fe, g.xi, g.σi, g.φi, false, x.lo, x.lim,
          (⟨0, 65536, (x.a.args.take g.nPc).getD j 0⟩ : HlbArgs)⟩ : KArgs T.V HlbArgs) (frame := F2)
      case hmem =>
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        rw [KCells_eqP,
          show (X86WP.Heap.pointsToWords32 x.B g.xi.img.us) = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.xi.img.us) from by rw [hB],
          show s.regs.rsp.toBitVec = s.regs.rbp.toBitVec from hsp.trans hbp.symm]
        xent
      case h14 => rw [h14]; exact hfix.S
      case h15 => rw [h15]; exact hfix.B
      case hregs =>
        refine ⟨?_, ?_, ?_, hlive⟩
        · first | rfl | decide | simp [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        · first | rfl | decide | simp [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        · exact hrdi
      case hrep => exact hok.rep
      case hn => exact Nat.le_trans hok.φle hfix.top
      case htop => exact Nat.le_trans hok.φle hfix.top
      case hlo => exact hfix.slack
      case hneed => exact hneed'
      case hacc => exact hok.acc
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact end_anyRP hm' (by xent)
      case hret =>
        intro s1 bb σ' x' φ' hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        have hmv : hasLooseBVarInH 0 65536 ((x.a.args.take g.nPc).getD j 0) g.σi = .ok (bb, σ') := hm1
        obtain ⟨E, hE⟩ := StreamClosed.dec_of_view hwf hlive
        have hrun : hasLooseBVarInH 0 65536 ((x.a.args.take g.nPc).getD j 0) g.σi =
            .ok (decide (0 < E.bvarBound), g.σi) :=
          ConLecheX86.Prove.F5.HLB.hasLooseBVarInH_run (by
            first
              | show looseBVarInS g.σi.store 65536 ((x.a.args.take g.nPc).getD j 0) 0 =
                  some (decide (0 < E.bvarBound))
              | simp only [reduceIte]
            exact StreamClosed.lbi_spec hwf (by decide) hE)
        have hσ : σ' = g.σi := by
          have h2 := hmv.symm.trans hrun
          simp only [Except.ok.injEq, Prod.mk.injEq] at h2
          exact h2.2
        subst hσ
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        cases bb with
        | true =>
          xrun hk
          ·
            xend
            exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | rfl | exact hdf, hkept⟩,
              end_anyRP hm (by xent)⟩
          ·
            exact (res_ne_zero (σ' := g.σi) (r := s1.regs.rax.toBitVec) hres1 rfl
              (by assumption)).elim
        | false =>
          have hbvok : BvOK T x ⟨g.nPc, g.cs, g.σi, x', φ', g.rti, g.A⟩ j :=
            bvarB_zero_of_window T hwf hlive hy32' hmv
          have hr0 : s1.regs.rax.toBitVec.toNat = 0 := hres1
          have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, hr0]
            rfl
          xrun hk
          xcut (.fv ⟨g.nPc, g.cs, g.σi, x', φ', g.rti, g.A⟩ j)
          · refine ⟨⟨hsp, hbp, hbx, h14, h15, by first | rfl | exact hdf, hkept⟩, h12, hrdi, ?_, ⟨hpc, hq⟩,
              hjl, hbvok, hfix⟩
            exact ⟨hok.cont, hok.len, hok.nPc32, hrep1, igeom_trans2 T hok.geom (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1),
              hok.acc.of_geom hgeo1, hok.ext, Nat.le_trans hφ1 hok.φle,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans hok.ext hext1 hok.ext_pk hext1_pk, hok.rtle, hok.room, hok.live,
              hok.args, hok.n32, hok.us32, hgeo1.2.2.1.trans hok.env, hok.A⟩
          · simp only [BodyMem, Slots, Lent, ArgsOpen]
            rw [← hbp]
            simp only [X86WP.Heap.memRegion_zero, X86WP.Heap.SepProp.emp_sepConj]
            rw [show s.regs.rsp.toBitVec = s.regs.rbp.toBitVec from hsp.trans hbp.symm] at hm
            xsep hm
          · lia
  ·
    have hjeq : j = g.nPc := Nat.le_antisymm hpc.1 hjg
    have hkey : (x.a.args.take g.nPc).allM (pcStep T (hpOf T x)) g.σi = .ok (true, g.σi) := by
      have hp2 := hpc.2
      rw [hjeq, List.take_take, show min g.nPc g.nPc = g.nPc from by lia] at hp2
      exact hp2
    simp only [BodyMem, Slots, Lent, ArgsOpen, KCells_eqP]
    rw [← hbp]
    rw [show (X86WP.Heap.pointsToWords32 x.B g.xi.img.us) = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.xi.img.us) from by rw [hB]]
    xrun hk
    ·
      xcut (.key g)
      · exact ⟨⟨hsp, hbp, hbx, h14, h15, by first | rfl | exact hdf, hkept⟩, hok, ⟨hkey, hq⟩, hfix⟩
      · simp only [BodyMem, Slots, Lent, ArgsOpen, KCells_eqP]
        rw [← hbp]
        rw [show (X86WP.Heap.pointsToWords32 x.B g.xi.img.us) = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.xi.img.us) from by rw [hB]]
        simp only [X86WP.Heap.memRegion_zero, X86WP.Heap.SepProp.emp_sepConj]
        xsep hm
      · lia
    ·
      exfalso
      have hult : s.regs.r12.toBitVec.ult (BitVec.ofNat 64 g.nPc) = true := by assumption
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, h12] at hult
      lia

end ConLecheX86.F2.Prove.F11.Nest.Cont
