import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Prove.F7.WhnfBase2
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.WcR2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

theorem Com.next {n f : Nat} {y : KArgs (KView.withEnv W) HFD} {t : MachineData} {σ : RState}
    {x : KImg (KView.withEnv W)} {φ : Nat} {P : List Handle} {sp : BitVec 64} {rest : RM Handle} {s : MachineData}
    (hC : Com W K n f y t σ x φ P sp rest s) {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat}
    {P' : List Handle} {sp' : BitVec 64} {rest' : RM Handle} {s' : MachineData}
    (hsp : s'.regs.rsp.toBitVec = sp') (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12.toBitVec.toNat = P'.length) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hkept : Kept t s')
    (hal : sp'.toNat % 16 = 0) (hlim : y.lim.toNat ≤ sp'.toNat + 120) (hsppk : sp'.toNat ≤ (pk t P').toNat)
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

omit [XHost] in
/-- A node of four words (`letE`, `proj`, `const`): its eight units inside the arena. -/
theorem node4_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (h4 : (Node.e e).words = 4) : h + 8 ≤ img.us.length := by
  have hs := (live_facts2 hok hv).2.2.2.1
  have hsm : (Node.e e).small = false := by
    cases e <;> first | rfl | (simp [Node.words] at h4)
  rw [units_big hsm, h4] at hs
  exact hs

omit [XHost] in
/-- The fields of a live expression node (`ArenaOK2`'s `FieldsOK2`, in units). -/
theorem fields_of {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) : FieldsOK2 img.us h (.e e) :=
  (live_facts2 hok hv).2.1

/-- The memory entries of the cut table behind a constant (so that `xenter`'s `region_enter_at` finds the memory
assertion as an application: the table's memory entries are existentials over the locals). -/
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

omit [XHost] in
theorem room16L {r v lim : BitVec 64} (h16 : 16 ≤ r.toNat) (hv : v.toNat = r.toNat - 16) (h : v.ult lim = false) :
    lim.toNat + 16 ≤ r.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
  omega

/-- In the full mode the loop goes on as it is. -/
theorem NL_full {f : Nat} {y : KArgs (KView.withEnv W) HFD} (hf : y.a.f = false) (m : Nat) (P : List Handle) (r : Handle) :
    NL W K L f y m P r = ML W K L f y m P r := by
  unfold NL ML nextL
  rw [hf]; rfl

end ConLecheX86.F2.Prove.F7.WhnfCore
