import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix NsCells NsAcc)
open ConLecheX86.F2.Prove.F11.NestN.Nctx (NcA ctxSig ctxC)

set_option autoImplicit false

namespace ConLecheX86.F2.Prove.F11.NestN.NctxRet
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN

variable [XHost]

theorem frame5up {lo r : BitVec 64} (h : lo.toNat + 40 ≤ (r + 40#64).toNat) :
    memRegion lo ((r + 40#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
        memRegion lo (r.toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r + 40#64 - BitVec.ofNat 64 (8 + 32) = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + BitVec.ofNat 64 8 = r + 8#64 := rfl
  have e3 : r + 8#64 + BitVec.ofNat 64 8 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 16#64 + BitVec.ofNat 64 8 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 24#64 + BitVec.ofNat 64 8 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : (r + 40#64).toNat - (8 + 32) - lo.toNat = r.toNat - lo.toNat := by
    have h40 : (r + 40#64).toNat - 40 = r.toNat := by
      have : (r + 40#64).toNat = (r.toNat + 40) % 2 ^ 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    lia
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

variable (T : TierI)

/-- **`ctxSig`'s answer facts** from its four parts. -/
theorem ctx_res (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) {ctx : NestCtx} {hs : List Handle}
    {σ' : RState} {s : MachineData} (hh : ∀ h ∈ hs, LiveE σ'.store h) (hp : ∀ f ∈ ctx.params, LiveE σ'.store f)
    (hl : Leaf.LiveLs σ'.store ctx.lvls) (hnk : ctx.nP + ctx.names.length < 2 ^ 32) :
    (ctxSig FA nd).res (ctx, hs) σ' s :=
  ⟨hh, hp, hl, hnk⟩

theorem ret_outcome (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T NcA) (R : SepProp)
    (ra : Int64) (t st : MachineData) (r w1 w2 w3 w4 : BitVec 64) (ctx : NestCtx) (hs : List Handle)
    (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 40#64) (hlo : a.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : @blockNestCtxMkF2 RState T.I a.a.p a.σ = .ok ((ctx, hs), σ') ∧ (ctxSig FA nd).res (ctx, hs) σ' st.noMem ∧
      KRep T.V a.fe x' σ' ∧ IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧
      a.rt.toNat ≤ rt'.toNat ∧ IbRoomOK a.rb rt' a.rl)
    (hpure : a.rt.toNat ≤ st.regs.rax.toBitVec.toNat ∧ st.regs.rax.toBitVec.toNat + 128 ≤ rt'.toNat ∧
      NsAcc st.regs.rax.toBitVec ∧ WrOK (st.regs.rax.toBitVec + 120#64) 8)
    (hm : st.dmem ⊨ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ w1) ∗ ((r + 24#64) ↦₆₄ w2) ∗
      ((r + 16#64) ↦₆₄ w3) ∗ ((r + 8#64) ↦₆₄ w4) ∗ memRegion r 8 ∗
      KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ ROCells a.a.R ∗
      (NctxFix st.regs.rax.toBitVec ctx hs ∗ NsCells st.regs.rax.toBitVec ({} : NestState) ∗
        ((st.regs.rax.toBitVec + 120#64) ↦₆₄ 0#64) ∗
        RoomBytes a.rt (st.regs.rax.toBitVec.toNat - a.rt.toNat) ∗
        RoomBytes (st.regs.rax.toBitVec + 128#64) (rt'.toNat - (st.regs.rax.toBitVec.toNat + 128))) ∗
      memRegion a.lo (r.toNat - a.lo.toNat) ∗ R) :
    (ctxC T FA nd).Outcome 0 a R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (sig := ctxSig FA nd) (m := fun x _ => @blockNestCtxMkF2 RState T.I x.p) (ctx, hs) σ' x' φ'
    rt' hrsp hdf hsaved hkept hres ?_
  have hlo' : a.lo.toNat + 40 ≤ (r + 40#64).toNat := by rw [← hr]; exact hlo
  rw [hr, frame5up hlo']
  dsimp only [ctxSig, MachineData.noMem]
  have hm' := Satisfies.mono
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (Entails.pure_right hpure (Entails.refl _))))))))))))) hm
  xsep hm'

end ConLecheX86.F2.Prove.F11.NestN.NctxRet
