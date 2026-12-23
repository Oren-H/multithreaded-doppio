import ConLecheX86.F2.Prove.F11.G4T.K53
import ConLecheX86.Prove.F9.LpsEqRW
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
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
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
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

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

/-! ## Lists, words, the head constant -/

section DEqPure

theorem dq_toNat_cells32 {l : List Handle} (h : ∀ a ∈ l, a < 2 ^ 32) : (G0.cells32 l).map BitVec.toNat = l := by
  unfold G0.cells32
  rw [List.map_map]
  refine (List.map_congr_left (g := id) fun a ha => ?_).trans (List.map_id _)
  simp only [Function.comp, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (h a ha)

theorem dq_cells32_inj {l1 l2 : List Handle} (h1 : ∀ a ∈ l1, a < 2 ^ 32) (h2 : ∀ a ∈ l2, a < 2 ^ 32)
    (h : G0.cells32 l1 = G0.cells32 l2) : l1 = l2 := by
  rw [← dq_toNat_cells32 h1, ← dq_toNat_cells32 h2, h]

/-- A constant node's name and level list: below it, and they decode. -/
theorem dq_const_kids {st : Store} (hwf : st.WF2) {h n us : Handle} (hv : st.viewE? h = some (.const n us)) :
    n < h ∧ us < h ∧ (st.decodeN n).isSome ∧ (st.decodeLs us).isSome := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hs
  have hd := ConLecheX86.Link.decodeE_of_view hwf.toWF hv
  rw [hE] at hd
  obtain ⟨N, L, hN, hL, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hd.symm
  obtain ⟨nh, ush, h1, h2, h3, -, -⟩ := ConLecheX86.Link.decodeE_const_inv hE
  rw [hv] at h1
  cases h1
  exact ⟨h2, h3, by rw [hN]; rfl, by rw [hL]; rfl⟩

end DEqPure

section DEqRoom

variable [XHost]

/-- Three W_IB lists one after the other: the bytes from the first to the top after the third. -/
theorem dq_three (a b c e : BitVec 64) (va vb vc : List (BitVec 32)) (hb : b = nx a va.length)
    (hc : c = nx b vb.length) (he : e = nx c vc.length)
    (hfit : a.toNat + round8 (4 * va.length) + round8 (4 * vb.length) + round8 (4 * vc.length) < 2 ^ 64) :
    Lst a va ∗ Lst b vb ∗ Lst c vc ⊢ memRegion a (e.toNat - a.toNat) := by
  have hra := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * va.length)
  have hb' : b.toNat = a.toNat + round8 (4 * va.length) := by rw [hb]; exact nx_toNat (by omega)
  have hc' : c.toNat = b.toNat + round8 (4 * vb.length) := by rw [hc]; exact nx_toNat (by omega)
  have h1 : Lst a va ⊢ memRegion a (b.toNat - a.toNat) := by
    have := lst_region a va (by omega)
    rwa [show round8 (4 * va.length) = b.toNat - a.toNat by omega] at this
  have h2 := lst_join a b vb (by omega) (by omega)
  rw [← hc] at h2
  have h3 := lst_join a c vc (by omega) (by omega)
  rw [← he] at h3
  refine SepProp.entails_trans (sepConj_mono_left h1) ?_
  rw [← sepConj_assoc]
  exact SepProp.entails_trans (sepConj_mono_left h2) h3

end DEqRoom

section DEq

variable (T : TierI) [XHost]

set_option hygiene false in
local notation "dQ" => (fun s' : MachineData => Runs (Host.addrOf (k + List.length ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0 +
  List.length ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b1)) s' ((cuts T nd x R ra t).Tgt ((k53C T nd).Outcome 0 x R ra t) (2 ^ 63)))

set_option hygiene false in
local notation "dE" => (fun (a : Int64) (s' : MachineData) => Runs a s'
  ((cuts T nd x R ra t).Tgt ((k53C T nd).Outcome 0 x R ra t) (2 ^ 63)))

end DEq

end ConLecheX86.F2.Prove.F11.G4T.K53
