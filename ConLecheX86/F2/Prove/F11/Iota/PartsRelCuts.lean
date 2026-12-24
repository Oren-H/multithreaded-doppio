import ConLecheX86.F2.Prove.F11.Iota.PartsRelForms
import ConLecheX86.F2.Prove.F11.Iota.PartsRelRec
import ConLecheX86.Prove.F11.Iota.ListLvlEqCuts
import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.ListEqForms
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.PartsRelSlice
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.Prove.F11.Iota.ListLvlEq (split40 add40_sub8 add40_sub16 add40_sub24 add40_sub32 add40_sub40
  add48_eq sub40_add40 toNat_sub_k)

namespace ConLecheX86.F2.Prove.F11.Iota.PartsRel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PartsRel

variable [XHost] (T : TierI)

/-- The room the widest callee needs, from the region's own `nd` (the region is stated at `80 + nd`; proved
once over a variable, because `omega` inside the region's post-call context reads every hypothesis). -/
theorem nd48 (nd : Nat) : 32 + nd + 48 ≤ 80 + nd := by lia

/-- The byte below the frame (the callee's return cell), from the frame's base. -/
theorem sub40_sub8 (r : BitVec 64) : r - 40#64 - 8#64 = r - BitVec.ofNat 64 48 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The stack pointer at the return, from the frame's base. -/
theorem sub40_add48 (r : BitVec 64) : r - 40#64 + 48#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- A callee's answer `1`/`0` read as a `Bool`'s `toNat` (the form `resB_true`/`resB_false` ask for). -/
theorem ite_toNat (c : Prop) [Decidable c] :
    (if c then (1#64 : BitVec 64) else 0#64).toNat = (decide c).toNat := by
  by_cases h : c
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

/-- One cut: the entry. The body has no loop and no label another region would start at. -/
inductive Cut
  | entry

/-- The cut table of `ib_iota_parts_rel`. -/
def cuts (L : EnvLink T.V) (nd : Nat) (a : IArgs T PR) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab | .entry => "ib_iota_parts_rel"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (iotaPartsRelCA T L nd).args a s ∧ (iotaPartsRelCA T L nd).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
          ((a.a.base ↦₆₄* a.a.ws) ∗ (a.a.pbase ↦₆₄* a.a.pws)) ∗
            memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 66

/-- **The return** from the frame at `r` (the entry's `rsp - 40`): `addq $8, %rsp`, four pops, `retq`, with the
answer `v` in `rax`, the model's run, and the room at its new top `rt'`. -/
theorem pr_ret {L : EnvLink T.V} {nd : Nat} {a : IArgs T PR} {R : SepProp} {ra : Int64} {t st : MachineData}
    (r : BitVec 64) (v : Bool) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 40#64) (hrsp : st.regs.rsp.toBitVec = r + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hlo : a.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (hM : (@iotaPartsRelF2 RState T.I a.fe a.a.cnP a.a.ci.cv a.a.rl a.a.p' a.a.p a.a.pd) a.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep T.V a.fe x' σ') (hgeo : IGeom T a.x x') (hka : KAcc T.V a.S a.B x')
    (hext : a.σ.store.Ext σ'.store) (hφ : φ' ≤ a.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img) (hrt : a.rt.toNat ≤ rt'.toNat)
    (hroom : IbRoomOK a.rb rt' a.rl) (henv : x'.env = a.x.env)
    {w1 w2 w3 w4 w5 : BitVec 64}
    (hm : st.dmem ⊨ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ w1) ∗ ((r + 24#64) ↦₆₄ w2) ∗
        ((r + 16#64) ↦₆₄ w3) ∗ ((r + 8#64) ↦₆₄ w4) ∗ (r ↦₆₄ w5) ∗
        ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
          (a.a.base ↦₆₄* a.a.ws) ∗ (a.a.pbase ↦₆₄* a.a.pws) ∗
          memRegion a.rt (rt'.toNat - a.rt.toNat) ∗
          memRegion a.lo (r.toNat - a.lo.toNat)) ∗ R)) :
    (iotaPartsRelCA T L nd).Outcome 0 a R ra t ⟨st, ra⟩ := by
  have hrsp' : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 := by rw [hrsp, hr, add48_eq]
  refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T v σ' x' φ' rt' hrsp' hdf hsaved hkept
    ⟨⟨hM, hrax, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, henv⟩ ?_
  rw [split40 hlo, hr, add40_sub8, add40_sub16, add40_sub24, add40_sub32, add40_sub40]
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
  simp only [sigPRA, emp_sepConj]
  xsep hm'

end ConLecheX86.F2.Prove.F11.Iota.PartsRel
