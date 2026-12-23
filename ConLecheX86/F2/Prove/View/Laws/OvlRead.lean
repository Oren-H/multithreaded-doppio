import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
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
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.F2.Prove.F7 (KView)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.F2.Prove.F11.Iota (ODOK OvlRead CrecV crecV)
open ConLecheX86.Prove.F11.Iota (OD isRec Area recRules RuleSlot)

namespace ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.View

theorem od_off_eq_entOff {e : EnvImg} {D : OD} (hw : D.ows = e.ows) (j : Nat) :
    D.off j = entOff e j := by
  have hx : (e.ows.getD (2 * j + 1) 0#64).toNat < 2 ^ 64 := (e.ows.getD (2 * j + 1) 0#64).isLt
  show (D.ows.getD (2 * j + 1) 0#64).toNat / 2 ^ 32
      = (e.ows.getD (2 * j + 1) 0#64).toNat / 2 ^ 32 % 2 ^ 32
  rw [hw]
  omega

theorem fld_zero_eq {w : BitVec 64} {n k : Nat} (h : fld w 0 n = k) : w.toNat % 2 ^ n = k := by
  unfold fld at h
  rwa [Nat.pow_zero, Nat.div_one] at h

theorem kind_byte_of_fld {w : BitVec 64} {k : Nat} (h : fld w 0 8 = k) : w.toNat % 256 = k := by
  have := fld_zero_eq h
  omega

/-! ## The law -/

variable [XHost]

theorem law_ovlRead (T : TierI) (L : EnvLink T.V) {fe : EnvV} {st : Store} {im : StoreImg2}
    {S B : BitVec 64} {en : T.V.Env} {j0 : Nat} {cs : List CInfoH}
    (hok : T.V.envOK fe st im en)
    (hovl : (crecV T L).ovl en j0 cs) (hacc : T.V.envAcc S B en) :
    ∃ D : OD, ODOK T (crecV T L) S B en j0 cs D := by
  have hrep : EnvRep st fe im (L.img en) := L.ok fe st im en hok
  have hea : EnvAcc (L.img en) := L.acc S B en hacc
  obtain ⟨hn, hcrec⟩ := hovl
  obtain ⟨D, hob', hrb', hows', hrws', hQ'⟩ :
      ∃ D : OD, D.ob = (L.img en).ob ∧ D.rb = (L.img en).rb ∧ D.ows = (L.img en).ows ∧
        D.rws = (L.img en).rws ∧
        D.Q = (((S + 1248#64) ↦₆₄ (L.img en).eb) ∗
          ((S + 1256#64) ↦₆₄ ((L.img en).eb + BitVec.ofNat 64 (8 * (L.img en).et))) ∗
          ((S + 1264#64) ↦₆₄ ((L.img en).eb + BitVec.ofNat 64 (8 * (L.img en).ews.length))) ∗
          ((S + 536#64) ↦₆₄ BitVec.ofNat 64 (L.img en).n) ∗
          ((S + 544#64) ↦₆₄ ((L.img en).rb + BitVec.ofNat 64 (8 * (L.img en).rt))) ∗
          ((S + 1448#64) ↦₆₄ (L.img en).mb) ∗
          ((L.img en).eb ↦₆₄* (L.img en).ews) ∗ ((L.img en).mb ↦₆₄* (L.img en).mws)) :=
    ⟨⟨_, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [L.cells S B en, hob', hrb', hows', hrws', hQ']
    unfold EnvCells
    ac_rfl
  · rw [hob', hows']; exact RdOK.of_wr hea.2.1
  · rw [hrb', hrws']; exact RdOK.of_wr hea.2.2.2
  ·
    rw [hob', hows']; exact Nat.le_of_lt hrep.ob_geom.2
  · rw [hrb', hrws']; exact Nat.le_of_lt hrep.rb_geom.2
  ·
    intro _
    have h1 := hrep.n_le
    have h2 := hrep.ows_len
    rw [hows']
    omega
  ·
    intro j hj
    have hc : CRecOK (L.img en).rws (L.img en).rt (entOff (L.img en) (j0 + j)) cs[j] := hcrec j hj
    have hoffj : D.off (j0 + j) = entOff (L.img en) (j0 + j) := od_off_eq_entOff hows' (j0 + j)
    obtain ⟨c, hcj⟩ : ∃ c, cs[j] = c := ⟨_, rfl⟩
    rw [hcj] at hc
    rw [hoffj, hrb', hrws', hcj]
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
      have h1 := hc.1
      have h2 := hrep.rt_le
      omega
    ·
      exact ⟨(L.img en).rb, entOff (L.img en) (j0 + j), Or.inr ⟨rfl, rfl, hc⟩⟩
    ·
      have hk := hc.2.2.2.2
      show ((L.img en).rws.getD (entOff (L.img en) (j0 + j)) 0).toNat % 256 = 6 ↔ isRec c
      cases c with
      | axiomInfo _ => exact iff_of_false (by have := kind_byte_of_fld hk; omega) (by simp [isRec])
      | defnInfo _ _ _ => exact iff_of_false (by have := kind_byte_of_fld hk.1; omega) (by simp [isRec])
      | thmInfo _ => exact iff_of_false (by have := kind_byte_of_fld hk; omega) (by simp [isRec])
      | indInfo _ _ => exact iff_of_false (by have := kind_byte_of_fld hk.1; omega) (by simp [isRec])
      | ctorInfo _ _ _ _ => exact iff_of_false (by have := kind_byte_of_fld hk.1; omega) (by simp [isRec])
      | recInfo _ _ _ _ _ => exact iff_of_true (kind_byte_of_fld hk.1) (by simp [isRec])
    ·
      rintro cvF2 mI rP kk rulesF2 rfl
      obtain ⟨-, -, -, -, hcount, -⟩ := hc.2.2.2.2
      refine ⟨fld_zero_eq hcount, ?_⟩
      ·
        intro i hi
        exact ⟨_, (L.img en).rws, (L.img en).rt, entOff (L.img en) (j0 + j),
          Or.inr ⟨rfl, rfl, rfl⟩, rfl, hc,
          ⟨cvF2, mI, rP, kk, rulesF2, rfl⟩, List.getElem?_eq_getElem hi, rfl⟩

theorem ovlRead_of_img (T : TierI) (L : EnvLink T.V) : OvlRead T (crecV T L) := by
  intro S B en j0 cs henv hovl hacc
  obtain ⟨fe, st, im, hok⟩ := henv
  exact law_ovlRead T L hok hovl hacc

end ConLecheX86.F2.Prove.View
