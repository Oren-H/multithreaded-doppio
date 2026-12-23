import ConLecheX86.F2.Prove.View.HFacts
import ConLecheX86.F2.Prove.F7.ByteLit.Terms
import ConLecheX86.M3a.IotaRecLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F7 ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.View

variable {fe : EnvV} {st : Store} {hs : List (BitVec 32)}

theorem gH_byteArray : gH 103 = some (.e (.const byteArrayName [])) := by decide +kernel
theorem gH_uint8OfNat : gH 104 = some (.e (.const uint8OfNatName [])) := by decide +kernel
theorem gH_nilUInt8 : gH 105 = some (.e (.app (.const listNilName [.zero]) (.const uint8Name []))) := by decide +kernel
theorem gH_consUInt8 : gH 106 = some (.e (.app (.const listConsName [.zero]) (.const uint8Name []))) := by decide +kernel
theorem gH_mkUInt8 : gH 107 = some (.e (.app (.const arrayMkName [.zero]) (.const uint8Name []))) := by decide +kernel

/-- A slot whose pinned value is a term holds a live expression. -/
theorem liveE_of_decode {h : Handle} {e : Expr} (hd : st.decodeE h = some e) : LiveE st h := by
  obtain ⟨v, hv⟩ := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE hd
  show (st.viewE? h).isSome = true
  rw [hv]; rfl

/-- **The four terms of a byte array literal's data are the slots 107, 106, 104 and 105**; the state is left. -/
theorem byteTerms_run (hwf : st.WF) (hbi : PinsOK st hs) (σ : RState) (hσ : σ.store = st) :
    ConLecheX86.F2.Prove.F7.ByteLit.byteTermsHF2 σ =
      .ok (((hs.getD 107 0#32).toNat, (hs.getD 106 0#32).toNat, (hs.getD 104 0#32).toNat, (hs.getD 105 0#32).toNat),
        σ) := by
  subst hσ
  have h104 := hbi.2 104 _ gH_uint8OfNat
  have h105 := hbi.2 105 _ gH_nilUInt8
  have h106 := hbi.2 106 _ gH_consUInt8
  have h107 := hbi.2 107 _ gH_mkUInt8
  obtain ⟨fm, am, -, -, -, hfm, ham⟩ := decodeE_app_inv h107
  obtain ⟨fc, ac, -, -, -, hfc, hac⟩ := decodeE_app_inv h106
  obtain ⟨fn, an, -, -, -, hfn, han⟩ := decodeE_app_inv h105
  obtain rfl : ac = am := decodeE_inj hwf hac ham
  obtain rfl : an = ac := decodeE_inj hwf han hac
  show StateT.run ConLecheX86.F2.Prove.F7.ByteLit.byteTermsHF2 σ = _
  unfold ConLecheX86.F2.Prove.F7.ByteLit.byteTermsHF2
  refine ConLecheX86.F2.Prove.F7.Slc.run_bind_eq (ConLecheX86.F2.Prove.F7.Slc.constZ_hit hwf hfm) ?_
  refine ConLecheX86.F2.Prove.F7.Slc.run_bind_eq (ConLecheX86.F2.Prove.F7.Slc.const0_hit hwf han) ?_
  refine ConLecheX86.F2.Prove.F7.Slc.run_bind_eq (ConLecheX86.F2.Prove.F7.Slc.constZ_hit hwf hfc) ?_
  refine ConLecheX86.F2.Prove.F7.Slc.run_bind_eq (ConLecheX86.F2.Prove.F7.Slc.const0_hit hwf h104) ?_
  refine ConLecheX86.F2.Prove.F7.Slc.run_bind_eq (ConLecheX86.F2.Prove.F7.Slc.constZ_hit hwf hfn) ?_
  refine ConLecheX86.F2.Prove.F7.Slc.run_bind_eq (ConLecheX86.F2.Prove.F7.Slc.mkApp_hit hwf hfm han h107) ?_
  refine ConLecheX86.F2.Prove.F7.Slc.run_bind_eq (ConLecheX86.F2.Prove.F7.Slc.mkApp_hit hwf hfc han h106) ?_
  refine ConLecheX86.F2.Prove.F7.Slc.run_bind_eq (ConLecheX86.F2.Prove.F7.Slc.mkApp_hit hwf hfn han h105) ?_
  rfl

/-- **The type of a string literal is slot 82.** -/
theorem stringTy_run (hwf : st.WF) (hwk : WkOK st fe.wk) (hbi : PinsOK st hs) (σ : RState) (hσ : σ.store = st) :
    (do let si ← nameString fe; let nil ← lsNilF2; mkEF2 (.const si nil)) σ = .ok ((hs.getD 82 0#32).toNat, σ) :=
  constTail_run hwf (k := .stringName) (hbi.2 82 _ gH_string) (hwk .stringName) σ hσ

/-- **The type of a byte array literal is slot 103.** -/
theorem byteArrayTy_run (hwf : st.WF) (hwk : WkOK st fe.wk) (hbi : PinsOK st hs) (σ : RState) (hσ : σ.store = st) :
    (do let bi ← nameByteArray fe; let nil ← lsNilF2; mkEF2 (.const bi nil)) σ =
      .ok ((hs.getD 103 0#32).toNat, σ) :=
  constTail_run hwf (k := .byteArrayName) (hbi.2 103 _ gH_byteArray) (hwk .byteArrayName) σ hσ

/-- The six terms of the slots are live. -/
theorem litSlots_live (hbi : PinsOK st hs) :
    LiveE st (hs.getD 82 0#32).toNat ∧ LiveE st (hs.getD 103 0#32).toNat ∧ LiveE st (hs.getD 104 0#32).toNat ∧
      LiveE st (hs.getD 105 0#32).toNat ∧ LiveE st (hs.getD 106 0#32).toNat ∧ LiveE st (hs.getD 107 0#32).toNat :=
  ⟨liveE_of_decode (hbi.2 82 _ gH_string), liveE_of_decode (hbi.2 103 _ gH_byteArray),
    liveE_of_decode (hbi.2 104 _ gH_uint8OfNat), liveE_of_decode (hbi.2 105 _ gH_nilUInt8),
    liveE_of_decode (hbi.2 106 _ gH_consUInt8), liveE_of_decode (hbi.2 107 _ gH_mkUInt8)⟩

end ConLecheX86.F2.Prove.View
