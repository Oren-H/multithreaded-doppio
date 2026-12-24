import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.Nest.ContCuts
import ConLecheX86.Prove.F11.G0.FvarModel
import ConLecheX86.M4b.Proof.Facts.ExprOps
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
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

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

/-! ## The monad, and `allM` one element further -/

theorem bind_run' {α β : Type} {s s₁ : RState} {m : RM α} {f : α → RM β} {a : α}
    (h : m s = .ok (a, s₁)) : (m >>= f) s = f a s₁ := by
  have e : (m >>= f) s = (m s) >>= (fun p => f p.1 p.2) := rfl
  rw [e, h]; rfl

theorem allM_nil' {α σ ε : Type} (f : α → StateT σ (Except ε) Bool) (s : σ) :
    List.allM f ([] : List α) s = .ok (true, s) := rfl

theorem allM_cons_true {α σ ε : Type} (f : α → StateT σ (Except ε) Bool) (a : α) (l : List α)
    {s s1 s2 : σ} (h1 : f a s = .ok (true, s1)) (h2 : List.allM f l s1 = .ok (true, s2)) :
    List.allM f (a :: l) s = .ok (true, s2) := by
  simp only [List.allM, bind, StateT.bind, Except.bind, h1, if_true, reduceIte]
  exact h2

/-- **`allM` one element further** (the shape of `K53Erase.mapM_take_succ`): a prefix that answered `true` and
one more element that answers `true`. -/
theorem allM_take_succ {α σ ε : Type} (f : α → StateT σ (Except ε) Bool) (l : List α) (i : Nat)
    (hi : i < l.length) {s s1 s2 : σ} (h1 : (l.take i).allM f s = .ok (true, s1))
    (h2 : f l[i] s1 = .ok (true, s2)) : (l.take (i + 1)).allM f s = .ok (true, s2) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    allM_append_true f (l.take i) [l[i]] h1]
  exact allM_cons_true f _ _ h2 (allM_nil' f s2)

/-! ## Small machine lemmas -/

theorem end_anyR {m : DataMem} {P F X : SepProp} (hm : m ⊨ P) (he : P ⊢ F ∗ X) : m ⊨ anyHeap ∗ F :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- `IGeom` is transitive: a local copy of `ConLecheX86.Prove.F11.IGeom.trans`, whose module this file does not import. -/
theorem igeom_trans (T : TierI) {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) :
    IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
    T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-! ## The region -/

variable (T : TierI)

set_option maxHeartbeats 8000000 in
theorem r_fv {k : Nat} (hk : XInfixAt contCode k) (nd ndf : Nat) (hnd : 112 + ndf ≤ nd)
    (hfr : (fvarRangeK T ndf).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (x : IArgs T NCA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Mid T) (j : Nat) :
    (cuts2 T nd x R ra t).Region ((ncC T nd).Outcome 0 x R ra t) (.fv g j) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, hbx, h14, h15, hdf, hkept⟩, h12, hdi, hok, ⟨hpc, hq⟩, hjl, hbv0, hfix⟩ := hpre
  have hbv : @bvarB RState T.I coreWalkFuel ((x.a.args.take g.nPc).getD j 0) g.σi = .ok (0, g.σi) := hbv0
  have hstk : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hfix.need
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
  have hwf : g.σi.store.WF := hok.rep.1.wf
  have hrl := t.regs.rsp.toBitVec.isLt
  have h104 : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hguard : StackAt 112 t.regs.rsp.toBitVec := hfix.area.guard (slack := 112) (by lia)
  have hrdslot : RdOK (s.regs.rbp.toBitVec + 56#64) 8 := by
    refine hguard.1.within ?_
    rw [show s.regs.rbp.toBitVec + 56#64 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 112) = 64#64 by
      rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    decide
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have hb := hfix.area.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    rw [hsp, h104]; have := hfix.al; lia
  have hneed' : x.lo.toNat + ndf + 8 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp, h104]; lia
  simp only [BodyMem, Slots]
  rw [← hbp]
  xrun hk
  xcallK hfr with (⟨x.S, x.B, x.fe, g.xi, g.σi, g.φi, false, x.lo, x.lim,
      (⟨(x.a.args.take g.nPc).getD j 0⟩ : E1)⟩ : KArgs T.V E1) (frame := F1)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    rw [show s.regs.rsp.toBitVec = s.regs.rbp.toBitVec from hsp.trans hbp.symm]
    xent
  case h14 => rw [h14]; exact hfix.S
  case h15 => rw [h15]; exact hfix.B
  case hregs =>
    first
      | exact ⟨hdi, hlive⟩
      | (refine ⟨?_, hlive⟩
         show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = _
         rw [callEntry_rdi]
         exact hdi)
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
    · exact end_anyR hm' (by xent)
  case hret =>
    intro s1 fb σ' x' φ' hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hmv : @fvarB RState T.I coreWalkFuel ((x.a.args.take g.nPc).getD j 0) g.σi = .ok (fb, σ') := hm1
    obtain rfl : σ' = g.σi := by
      have h32 : (x.a.args.take g.nPc).getD j 0 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.rep.1.wf2 hlive
      have hrun := @ConLecheX86.Prove.F11.G0.Fvar.fvarB_run RState T.I g.σi (by rw [T.store_eq]; exact hwf) _
        (by rw [T.store_eq]; exact hlive) h32
      exact (congrArg Prod.snd (Except.ok.inj (hmv.symm.trans hrun)))
    have hraxv : (afterCall s s1).regs.rax.toBitVec.toNat = fb := hres1
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xrun hk
    ·
      xend
      exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | rfl | exact hdf, hkept⟩,
        end_anyR hm (by xent)⟩
    ·
      have hult : (BitVec.ofNat 64 (hpOf T x)).ult (afterCall s s1).regs.rax.toBitVec = false := by
        assumption
      have hfble : fb ≤ hpOf T x := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat,
          hraxv] at hult
        exact Nat.le_trans hult (Nat.mod_le _ _)
      have hd : decide (fb ≤ hpOf T x) = true := by simp only [decide_eq_true_eq]; exact hfble
      have hstep : pcStep T (hpOf T x) ((x.a.args.take g.nPc).getD j 0) g.σi = .ok (true, g.σi) := by
        simp only [pcStep]
        rw [bind_run' hbv]
        simp only [bne_self_eq_false, Bool.false_eq_true, reduceIte]
        rw [bind_run' hmv]
        simp only [Pure.pure, StateT.pure, hd]
        rfl
      have hpc' : PcOK T x ⟨g.nPc, g.cs, g.σi, x', φ', g.rti, g.A⟩ (j + 1) g.σi := by
        refine ⟨by show j + 1 ≤ g.nPc; lia, ?_⟩
        exact allM_take_succ _ _ _ hjl' hpc.2 (by rw [hyel]; exact hstep)
      have h12' : ((afterCall s s1).regs.r12.toBitVec + 1#64).toNat = j + 1 := by
        have h12a : (afterCall s s1).regs.r12.toBitVec.toNat = j := h12
        have := hok.nPc32
        rw [BitVec.toNat_add]
        simp only [BitVec.toNat_ofNat, h12a]
        lia
      xcut (.pc ⟨g.nPc, g.cs, g.σi, x', φ', g.rti, g.A⟩ (j + 1))
      · refine ⟨⟨hsp, hbp, hbx, h14, h15, by first | rfl | exact hdf, hkept⟩, h12', ?_, ⟨hpc', hq⟩, hfix⟩
        exact ⟨hok.cont, hok.len, hok.nPc32, hrep1, igeom_trans T hok.geom (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1),
          hok.acc.of_geom hgeo1, hok.ext, Nat.le_trans hφ1 hok.φle,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hok.ext hext1 hok.ext_pk hext1_pk, hok.rtle, hok.room, hok.live, hok.args, hok.n32, hok.us32,
          hgeo1.2.2.1.trans hok.env, hok.A⟩
      · simp only [BodyMem, Slots]
        rw [← hbp]
        simp only [X86WP.Heap.memRegion_zero, X86WP.Heap.SepProp.emp_sepConj]
        rw [show s.regs.rsp.toBitVec = s.regs.rbp.toBitVec from hsp.trans hbp.symm] at hm
        xsep hm
      · lia

end ConLecheX86.F2.Prove.F11.Nest.Cont
