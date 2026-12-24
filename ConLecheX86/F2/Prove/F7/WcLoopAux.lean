import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Prove.F7.WhnfBase2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.WcLoopAux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.WhnfCore.LoopAux

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.WhnfCore

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-- The memory entries of the cut table behind a constant. -/
def memS (n : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cut (KView.withEnv W) → MachineData → DataMem → Prop :=
  (cuts W K L n y R ra t).mem

/-- The cut table with its memory entries behind `memS`: the same table (`cutsS_eq`, by `rfl`). -/
def cutsS (n : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut (KView.withEnv W)) where
  lab := (cuts W K L n y R ra t).lab
  pre := (cuts W K L n y R ra t).pre
  mem := memS W K L n y R ra t
  meas := (cuts W K L n y R ra t).meas

theorem cutsS_eq (n : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    cutsS W K L n y R ra t = cuts W K L n y R ra t := rfl

theorem com_next {n f : Nat} {y : KArgs (KView.withEnv W) HFD} {t : MachineData} {σ : RState}
    {x : KImg (KView.withEnv W)} {φ : Nat} {P : List Handle} {sp : BitVec 64} {rest : RM Handle} {s : MachineData}
    (hC : Com W K n f y t σ x φ P sp rest s) {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat}
    {P' : List Handle} {sp' : BitVec 64} {rest' : RM Handle} {s' : MachineData}
    (hsp : s'.regs.rsp.toBitVec = sp') (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12.toBitVec.toNat = P'.length) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hkept : Kept t s')
    (hal : sp'.toNat % 16 = 0) (hlim : y.lim.toNat ≤ sp'.toNat + 120)
    (hsppk : sp'.toNat ≤ (ConLecheX86.Prove.F7.WhnfCore.pk t P').toNat)
    (hP : 16 * P'.length + 120 ≤ t.regs.rsp.toBitVec.toNat) (hφ : φ' ≤ φ) (hmod : rest σ = rest' σ')
    (hrep : KRep (KView.withEnv W) y.fe x' σ') (hgeo : KGeom (KView.withEnv W) x x') (hext : σ.store.Ext σ'.store)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ'.store x.img x'.img)
    (hlive : ∀ p ∈ P', ConLecheX86.F2.Prove.F7.KeyE σ'.store p) (hcheap : y.a.f = true → P' = []) :
    Com W K n f y t σ' x' φ' P' sp' rest' s' := by
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, -, hbp0, -, h140, h150, -, -, -, -, -, -, hn, hyn, hφy, hpk0,
    hmod0, -, hgeo0, hext0, hacc0, -, -⟩ := hC
  exact ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, by rw [hbp]; exact hbp0, h12, by rw [h14, h140],
    by rw [h15, h150], hdf, hkept, hal, hlim, hsppk, hP, hn, hyn, by omega,
    ConLecheX86.F2.Prove.F7.KPadsKept.trans hext0 hext hpk0 hext_pk, hmod0.trans hmod, hrep, hgeo0.trans hgeo,
    hext0.trans hext, hacc0.of_geom hgeo, hlive, hcheap⟩

/-! ## The tag dispatch, on the header unit -/

omit [XHost] in
/-- The loop head's tag test found `c`: the node's tag is `c`. -/
theorem tag_eq {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat} (hc : c < 2 ^ 32)
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 c) : tagOf (.e e) = c := by
  rw [ConLecheX86.F2.Prove.F7.Whnf.tag_val har hv] at ht
  have := congrArg BitVec.toNat ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  simp only [BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
/-- The loop head's tag test did not find `c`: the node's tag is not `c`. -/
theorem tag_ne {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat}
    (ht : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == BitVec.ofNat 32 c) = false) :
    tagOf (.e e) ≠ c := by
  rw [ConLecheX86.F2.Prove.F7.Whnf.tag_val har hv] at ht
  intro he
  rw [he] at ht
  simp at ht

end ConLecheX86.F2.Prove.F7.WhnfCore.LoopAux
