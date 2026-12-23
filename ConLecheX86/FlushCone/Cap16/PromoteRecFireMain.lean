import ConLecheX86.FlushCone.Cap16.PromoteRecFire
import ConLecheX86.FlushCone.Cap16.RecFireKind

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  ListAt c5Of RuleAt FireAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.RecInv

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue ConLecheX86.Prove.Cap16.RecRho ConLecheX86.Prove.Cap16.RecMem

variable [X86WP.XHost]

theorem fire_live_new (ws : List (BitVec 64)) (o sb : Nat) (src : Store) (rs' : List Rule) (fi' : Fire)
    (h2 : 2 * pOf ws o + 4 * nOf ws o + 2 ≤ 2 * ws.length)
    (hlen : 2 * pOf ws o + recLen ws (pOf ws o) (nOf ws o) ≤ 2 * ws.length)
    (hn : rs'.length = nOf ws o)
    (hlv : fi'.lev.length = (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws (pOf ws o) (nOf ws o)).1.pins.length)
    (hkd : fi'.kind = (fireOf ws (pOf ws o) (nOf ws o)).1.kind)
    (hr : RunIn ws o (pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi'))
    (hfi : ∀ u ∈ fi'.hs, u < sb) :
    FireLive (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) sb src o := by
  have hF2 := two_le_length_fireU32 (fireOf ws (pOf ws o) (nOf ws o)).1 (fireOf ws (pOf ws o) (nOf ws o)).2.1
  obtain ⟨-, -, hpad⟩ := run_eq ws _ _ h2 hlen
  have hH := length_halves ws
  have hA : 2 * (pOf ws o + 2 * nOf ws o) + 2 ≤ (halves ws).length := by rw [hH]; omega
  have hF := length_fire_old ws _ _ h2 hlen
  have hrl0 : recLen ws (pOf ws o) (nOf ws o) =
      4 * nOf ws o + (fireAt ws (pOf ws o + 2 * nOf ws o)).2.2 := rfl
  have hX : 2 * (pOf ws o + 2 * nOf ws o) + (fireAt ws (pOf ws o + 2 * nOf ws o)).2.2 ≤ (halves ws).length := by
    rw [hH]; omega
  have hpa := pad_add (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length
  have ePw : firePinW ws (pOf ws o + 2 * nOf ws o) =
      pOf ws o + 2 * nOf ws o + 1 + (u32At ws (pOf ws o + 2 * nOf ws o) 1 + 1) / 2 := rfl
  have e3 : fireBase ws o = pOf ws o + 2 * nOf ws o := rfl
  have hfb : fireBase (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) o =
      fireBase ws o := hr.fb_eq
  have hcn : u32At (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi'))
      (pOf ws o + 2 * nOf ws o) 1 = u32At ws (pOf ws o + 2 * nOf ws o) 1 :=
    fire_same ws _ _ rs' fi' h2 hlen hn hlv hpn hkd (pOf ws o + 2 * nOf ws o) 1 1 (by omega) (by omega)
      (by rw [fireU32_count, fireU32_count, hlv])
  have hlv' : fireLv (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) o = fireLv ws o := by
    unfold fireLv
    rw [hfb, RecMem.fld_hi, RecMem.fld_hi]
    exact hcn
  have hpin : firePin (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) o =
      firePin ws o := by
    unfold firePin; rw [hfb, hlv']
  have hbyte : fld ((setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')).getD
      (pOf ws o + 2 * nOf ws o) 0) 0 8 = fi'.kind.toNat % 256 := by
    rw [← kind_byte, RecMem.fld_lo,
      fire_new' ws _ _ rs' fi' h2 hlen hn hlv hpn hkd (pOf ws o + 2 * nOf ws o) 0 0 (by omega) (by omega),
      fireU32_kind]
  have hkb : (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat % 256 = fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 :=
    fireAt_kb ws _ hA
  have hmemL : ∀ j, j < fi'.lev.length → (fi'.kind.toNat % 256 = 1 ∨ fi'.kind.toNat % 256 = 2) →
      (fi'.lev.getD j 0).toNat ∈ fi'.hs := by
    intro j hj hk
    have hm : fi'.lev.getD j 0 ∈ fi'.lev := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem hj
    unfold Fire.hs
    by_cases hk1 : fi'.kind.toNat % 256 = 1
    · rw [if_pos hk1, List.map_append, List.mem_append]
      exact Or.inl (List.mem_map_of_mem hm)
    · have hk2 : fi'.kind.toNat % 256 = 2 := by omega
      rw [if_neg hk1, if_pos hk2]
      exact List.mem_map_of_mem hm
  have hmemP : ∀ j, j < fi'.pins.length → fi'.kind.toNat % 256 = 1 → (fi'.pins.getD j 0).toNat ∈ fi'.hs := by
    intro j hj hk1
    have hm : fi'.pins.getD j 0 ∈ fi'.pins := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem hj
    unfold Fire.hs
    rw [if_pos hk1, List.map_append, List.mem_append]
    exact Or.inr (List.mem_map_of_mem hm)
  unfold FireLive
  intro _ _
  rw [hfb, hlv', hpin, fireLv_eq, firePin_eq, e3, hbyte]
  refine ⟨fun hk i hi hge => ?_, fun hk i hi hge => ?_⟩
  · exfalso
    have hk12 : (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat % 256 = 1 ∨
        (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat % 256 = 2 := by rw [← hkd]; exact hk
    have hk' : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 1 ∨
        fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 2 := by rw [← hkb]; exact hk12
    have hR := fireAt_lev_room ws _ hA hk'
    have hl1 : (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length = u32At ws (pOf ws o + 2 * nOf ws o) 1 :=
      (fireAt_lev ws _ hA (by omega) hk').1
    have hFl := length_fireU32_lev12 (fireOf ws (pOf ws o) (nOf ws o)).2.1 hk12
    have hi' : i < fi'.lev.length := by omega
    have hv : u32At (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi'))
        (pOf ws o + 2 * nOf ws o + 1) i = (fi'.lev.getD i 0).toNat := by
      rw [fire_new' ws _ _ rs' fi' h2 hlen hn hlv hpn hkd (pOf ws o + 2 * nOf ws o + 1) i (2 + i) (by omega)
        (by omega), fireU32_lev _ _ i hi' hk]
    have hlt : (fi'.lev.getD i 0).toNat < sb := hfi _ (hmemL i hi' hk)
    omega
  · exfalso
    have hk1 : (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat % 256 = 1 := by rw [← hkd]; exact hk
    have hk' : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 1 := by rw [← hkb]; exact hk1
    have hFL := fireAt_len ws _ hA hk'
    have hB : 2 * (pOf ws o + 2 * nOf ws o) + 2 + fireLev ws (pOf ws o + 2 * nOf ws o) ≤ (halves ws).length := by
      omega
    have hl1 : (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length = u32At ws (pOf ws o + 2 * nOf ws o) 1 :=
      (fireAt_lev ws _ hA hB (Or.inl hk')).1
    have hp1 : (fireOf ws (pOf ws o) (nOf ws o)).1.pins.length =
        u32At ws (firePinW ws (pOf ws o + 2 * nOf ws o)) 0 := (fireAt_pins ws _ hA hX hk').1
    have hpad1 : (fireOf ws (pOf ws o) (nOf ws o)).2.1.length =
        padLen (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length := by
      rw [hpad, padK_lev12 (Or.inl hk1)]
    have hFl : (fireU32 (fireOf ws (pOf ws o) (nOf ws o)).1 (fireOf ws (pOf ws o) (nOf ws o)).2.1).length =
        3 + (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length + (fireOf ws (pOf ws o) (nOf ws o)).2.1.length +
          (fireOf ws (pOf ws o) (nOf ws o)).1.pins.length := by
      rw [length_fireU32, if_pos hk1]
    have e1 := fireU32_pinc fi' (fireOf ws (pOf ws o) (nOf ws o)).2.1 hk
    have e2 := fireU32_pinc (fireOf ws (pOf ws o) (nOf ws o)).1 (fireOf ws (pOf ws o) (nOf ws o)).2.1 hk1
    rw [hlv, hpn] at e1
    have hpc : u32At (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi'))
        (firePinW ws (pOf ws o + 2 * nOf ws o)) 0 = u32At ws (firePinW ws (pOf ws o + 2 * nOf ws o)) 0 :=
      fire_same ws _ _ rs' fi' h2 hlen hn hlv hpn hkd (firePinW ws (pOf ws o + 2 * nOf ws o)) 0
        (2 + (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length + (fireOf ws (pOf ws o) (nOf ws o)).2.1.length)
        (by omega) (by omega) (by rw [e1, e2])
    rw [hpc] at hi
    have hi' : i < fi'.pins.length := by omega
    have hv : u32At (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi'))
        (firePinW ws (pOf ws o + 2 * nOf ws o)) (i + 1) = (fi'.pins.getD i 0).toNat := by
      rw [fire_new' ws _ _ rs' fi' h2 hlen hn hlv hpn hkd (firePinW ws (pOf ws o + 2 * nOf ws o)) (i + 1)
        (3 + fi'.lev.length + (fireOf ws (pOf ws o) (nOf ws o)).2.1.length + i) (by omega) (by omega),
        fireU32_pin _ _ i hi' hk]
    have hlt : (fi'.pins.getD i 0).toNat < sb := hfi _ (hmemP i hi' hk)
    omega

end ConLecheX86.Prove.Cap16.RecInv
