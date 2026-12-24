import ConLecheX86.F2.Prove.F11.Iota.RecOfNone
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11.Iota.RecOfC (frame9)
open ConLecheX86.F2.Prove.F11.Iota.RecOfNone (none_res_field)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Iota.RecOfNoneRun
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota

variable [XHost] (T : TierI)

/-! ## The frame's ten cells as plain regions -/

theorem frameR_cells {b : BitVec 64} {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : SepProp}
    (hf0 : f0 ⊢ memRegion b 8) (hf1 : f1 ⊢ memRegion (b + 8#64) 8)
    (hf2 : f2 ⊢ memRegion (b + 16#64) 8) (hf3 : f3 ⊢ memRegion (b + 24#64) 8)
    (hf4 : f4 ⊢ memRegion (b + 32#64) 8) (hf5 : f5 ⊢ memRegion (b + 40#64) 8)
    (hf6 : f6 ⊢ memRegion (b + 48#64) 8) (hf7 : f7 ⊢ memRegion (b + 56#64) 8)
    (hf8 : f8 ⊢ memRegion (b + 64#64) 8) (hf9 : f9 ⊢ memRegion (b + 72#64) 8) :
    (f9 ∗ f8 ∗ f7 ∗ f6 ∗ f5 ∗ f4 ∗ f3 ∗ f2 ∗ f1 ∗ f0) ⊢
      memRegion (b + 72#64) 8 ∗ memRegion (b + 64#64) 8 ∗ memRegion (b + 56#64) 8 ∗
        memRegion (b + 48#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 32#64) 8 ∗
        memRegion (b + 24#64) 8 ∗ memRegion (b + 16#64) 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion b 8 :=
  sepConj_mono hf9 (sepConj_mono hf8 (sepConj_mono hf7 (sepConj_mono hf6 (sepConj_mono hf5
    (sepConj_mono hf4 (sepConj_mono hf3 (sepConj_mono hf2 (sepConj_mono hf1 hf0))))))))

/-! ## The tail -/

theorem iro_ret_tail {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {nd : Nat} {a : IArgs T IR} {R : SepProp} {ra : Int64}
    {t st : MachineData} (v : Option IotaRec) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (b : BitVec 64) (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : SepProp)
    (hb : b = t.regs.rsp.toBitVec - 72#64)
    (hlo : a.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat)
    (hf0 : f0 ⊢ memRegion b 8) (hf1 : f1 ⊢ memRegion (b + 8#64) 8)
    (hf2 : f2 ⊢ memRegion (b + 16#64) 8) (hf3 : f3 ⊢ memRegion (b + 24#64) 8)
    (hf4 : f4 ⊢ memRegion (b + 32#64) 8) (hf5 : f5 ⊢ memRegion (b + 40#64) 8)
    (hf6 : f6 ⊢ memRegion (b + 48#64) 8) (hf7 : f7 ⊢ memRegion (b + 56#64) 8)
    (hf8 : f8 ⊢ memRegion (b + 64#64) 8) (hf9 : f9 ⊢ memRegion (b + 72#64) 8)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ((@iotaRecOfF2 RState T.I a.a.ci.cv (IR.mI a.a.ci) (IR.rP a.a.ci) : AM RState (Option IotaRec)) a.σ
        = .ok (v, σ') ∧
      (sigIR nd).res v σ' st.noMem ∧ KRep T.V a.fe x' σ' ∧ IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧ IbRoomOK a.rb rt' a.rl) ∧
      x'.env = a.x.env)
    (hm : st.dmem ⊨ (f9 ∗ f8 ∗ f7 ∗ f6 ∗ f5 ∗ f4 ∗ f3 ∗ f2 ∗ f1 ∗ f0) ∗
      ((ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
        (sigIR nd).xcells a.a ∗ (sigIR nd).out a.a v st.noMem a.rt rt' ∗
        memRegion a.lo (b.toNat - a.lo.toNat)) ∗ R)) :
    (iotaRecOfC T L nd).Outcome 0 a R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T v σ' x' φ' rt' hrsp hdf hsaved hkept hres (Satisfies.mono ?_ hm)
  subst hb
  have e72 : t.regs.rsp.toBitVec - 72#64 + 72#64 = t.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e64 : t.regs.rsp.toBitVec - 72#64 + 64#64 = t.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e56 : t.regs.rsp.toBitVec - 72#64 + 56#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e48 : t.regs.rsp.toBitVec - 72#64 + 48#64 = t.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e40 : t.regs.rsp.toBitVec - 72#64 + 40#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : t.regs.rsp.toBitVec - 72#64 + 32#64 = t.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : t.regs.rsp.toBitVec - 72#64 + 24#64 = t.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : t.regs.rsp.toBitVec - 72#64 + 16#64 = t.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 72#64 + 8#64 = t.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine entails_trans (sepConj_mono_left
    (frameR_cells hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9)) ?_
  rw [frame9 (lo := a.lo) (r := t.regs.rsp.toBitVec) hlo]
  simp only [e72, e64, e56, e48, e40, e32, e24, e16, e8]
  xent

theorem iro_ret_none_bytes {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {nd : Nat} {a : IArgs T IR} {R : SepProp} {ra : Int64}
    {t st : MachineData} (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (b : BitVec 64) (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : SepProp)
    (hb : b = t.regs.rsp.toBitVec - 72#64)
    (hlo : a.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat)
    (hf0 : f0 ⊢ memRegion b 8) (hf1 : f1 ⊢ memRegion (b + 8#64) 8)
    (hf2 : f2 ⊢ memRegion (b + 16#64) 8) (hf3 : f3 ⊢ memRegion (b + 24#64) 8)
    (hf4 : f4 ⊢ memRegion (b + 32#64) 8) (hf5 : f5 ⊢ memRegion (b + 40#64) 8)
    (hf6 : f6 ⊢ memRegion (b + 48#64) 8) (hf7 : f7 ⊢ memRegion (b + 56#64) 8)
    (hf8 : f8 ⊢ memRegion (b + 64#64) 8) (hf9 : f9 ⊢ memRegion (b + 72#64) 8)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hrax : st.regs.rax.toBitVec = 0#64)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hmodel : (@iotaRecOfF2 RState T.I a.a.ci.cv (IR.mI a.a.ci) (IR.rP a.a.ci) : AM RState (Option IotaRec)) a.σ
      = .ok (none, σ'))
    (hrep : KRep T.V a.fe x' σ') (hgeo : IGeom T a.x x') (hka : KAcc T.V a.S a.B x')
    (hext : a.σ.store.Ext σ'.store) (hφ : φ' ≤ a.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img) (henv : x'.env = a.x.env)
    (hroom : IbRoomOK a.rb a.rt a.rl)
    (hge : a.rt.toNat ≤ rt'.toNat) (hle : rt'.toNat ≤ a.rl.toNat)
    (hm : st.dmem ⊨ (f9 ∗ f8 ∗ f7 ∗ f6 ∗ f5 ∗ f4 ∗ f3 ∗ f2 ∗ f1 ∗ f0) ∗
      ((ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗
        (((a.S + 936#64) ↦₆₄ a.rb) ∗ ((a.S + 944#64) ↦₆₄ a.rt) ∗ ((a.S + 952#64) ↦₆₄ a.rl) ∗
          (memRegion a.rt (rt'.toNat - a.rt.toNat) ∗ memRegion rt' (a.rl.toNat - rt'.toNat))) ∗
        memRegion a.lo (b.toNat - a.lo.toNat)) ∗ R)) :
    (iotaRecOfC T L nd).Outcome 0 a R ra t ⟨st, ra⟩ := by
  refine iro_ret_tail T none σ' x' φ' a.rt b f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 hb hlo
    hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hrsp hdf hsaved hkept
    ⟨⟨hmodel, none_res_field T (a := a) hrax, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩, henv⟩
    (Satisfies.mono ?_ hm)
  have hfill : memRegion a.lo (b.toNat - a.lo.toNat) ⊢
      (sigIR nd).xcells a.a ∗ (sigIR nd).out a.a (none : Option IotaRec) st.noMem a.rt a.rt ∗
        memRegion a.lo (b.toNat - a.lo.toNat) := by
    show _ ⊢ emp ∗ ⌜a.rt = a.rt⌝ ∗ memRegion a.lo (b.toNat - a.lo.toNat)
    rw [emp_sepConj]
    exact pure_intro rfl
  refine sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right ?_)))
  show (((a.S + 936#64) ↦₆₄ a.rb) ∗ ((a.S + 944#64) ↦₆₄ a.rt) ∗ ((a.S + 952#64) ↦₆₄ a.rl) ∗
      (memRegion a.rt (rt'.toNat - a.rt.toNat) ∗ memRegion rt' (a.rl.toNat - rt'.toNat))) ∗
    memRegion a.lo (b.toNat - a.lo.toNat) ⊢ _
  rw [ConLecheX86.F2.Prove.F11.Iota.RecOfC.junk_join hge hle]
  exact sepConj_mono_right hfill

/-- A pure factor at the head of an assertion, taken out of `m ⊨ ·`. The callees' posts carry their pure facts
inside the assertion; an edge that has stepped to the `retq` floats them to the head
(`simp only [sepConj_pure_left_comm]`) and takes them out with this. -/
theorem sat_pure {φ : Prop} {P : SepProp} {mm : DataMem} (h : mm ⊨ ⌜φ⌝ ∗ P) : φ ∧ (mm ⊨ P) := by
  rw [pure_sepConj] at h
  obtain ⟨hh, ⟨hφ, hp⟩, hk⟩ := h
  exact ⟨hφ, ⟨hh, hp, hk⟩⟩

theorem iro_ret_none_rec {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {nd : Nat} {a : IArgs T IR} {R : SepProp} {ra : Int64}
    {t st : MachineData} (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) (r : SepProp)
    (b : BitVec 64) (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : SepProp)
    (hb : b = t.regs.rsp.toBitVec - 72#64)
    (hlo : a.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat)
    (hf0 : f0 ⊢ memRegion b 8) (hf1 : f1 ⊢ memRegion (b + 8#64) 8)
    (hf2 : f2 ⊢ memRegion (b + 16#64) 8) (hf3 : f3 ⊢ memRegion (b + 24#64) 8)
    (hf4 : f4 ⊢ memRegion (b + 32#64) 8) (hf5 : f5 ⊢ memRegion (b + 40#64) 8)
    (hf6 : f6 ⊢ memRegion (b + 48#64) 8) (hf7 : f7 ⊢ memRegion (b + 56#64) 8)
    (hf8 : f8 ⊢ memRegion (b + 64#64) 8) (hf9 : f9 ⊢ memRegion (b + 72#64) 8)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hrax : st.regs.rax.toBitVec = 0#64)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hmodel : (@iotaRecOfF2 RState T.I a.a.ci.cv (IR.mI a.a.ci) (IR.rP a.a.ci) : AM RState (Option IotaRec)) a.σ
      = .ok (none, σ'))
    (hrep : KRep T.V a.fe x' σ') (hgeo : IGeom T a.x x') (hka : KAcc T.V a.S a.B x')
    (hext : a.σ.store.Ext σ'.store) (hφ : φ' ≤ a.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img) (henv : x'.env = a.x.env)
    (hroom : IbRoomOK a.rb a.rt a.rl)
    (hge : a.rt.toNat ≤ rt'.toNat) (hle : rt'.toNat ≤ a.rl.toNat)
    (hr : r ⊢ memRegion a.rt (rt'.toNat - a.rt.toNat))
    (hm : st.dmem ⊨ (f9 ∗ f8 ∗ f7 ∗ f6 ∗ f5 ∗ f4 ∗ f3 ∗ f2 ∗ f1 ∗ f0) ∗
      ((ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗
        (((a.S + 936#64) ↦₆₄ a.rb) ∗ ((a.S + 944#64) ↦₆₄ a.rt) ∗ ((a.S + 952#64) ↦₆₄ a.rl) ∗
          (r ∗ memRegion rt' (a.rl.toNat - rt'.toNat))) ∗
        memRegion a.lo (b.toNat - a.lo.toNat)) ∗ R)) :
    (iotaRecOfC T L nd).Outcome 0 a R ra t ⟨st, ra⟩ :=
  iro_ret_none_bytes T σ' x' φ' rt' b f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 hb hlo
    hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hrsp hdf hrax hsaved hkept hmodel hrep hgeo hka hext hφ hext_pk henv
    hroom hge hle
    (Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left hr))))))))) hm)

end ConLecheX86.F2.Prove.F11.Iota.RecOfNoneRun
