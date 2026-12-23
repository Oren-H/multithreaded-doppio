import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.PinRec
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F10.B3Words
import ConLecheX86.Prove.F1.DeclView
import X86WP.Heap.Store
import ConLecheX86.M4a.PinnedLink
import X86WP.Loop.Tactic
import ConLecheX86.M4a.Walks

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.Prove.F9.PinsB

/-! ## The quotient records of the pinned table -/

/-- The two lifted pins (records 16, 17). -/
theorem gH_lifted : recsG gH 16 2 = some quotLiftedPins := by
  have h := wkG_gH
  rw [wkG_eq] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨names, -, nA, -, lZ, -, bs, -, ql, hql, cs, -, heq⟩ := h
  rw [wkExpected_eq] at heq
  simp only [WKV.mk.injEq] at heq
  exact heq.2.2.2.2.1 ▸ hql

theorem rec_lifted_type : recG gH (recBase 16) = some (quotAOf true) :=
  recsG_get (j := 0) gH_lifted rfl

theorem rec_lifted_sound : recG gH (recBase 17) = some (quotSoundAOf true) :=
  recsG_get (j := 1) gH_lifted rfl

theorem quotK_len : BasisKind.quotK.decls.length = 5 := by
  have := mapM_some_length gH_basis.2.2.2.2
  simpa using this

theorem slot_lt (k : QuotKind) : k.slot < 5 := by cases k <;> decide

theorem rec_quot (k : QuotKind) : recG gH (recBase (11 + k.slot)) = some (quotPin k) := by
  refine recsG_get gH_basis.2.2.2.2 ?_
  have hl : k.slot < BasisKind.quotK.decls.length := by rw [quotK_len]; exact slot_lt k
  rw [List.getElem?_eq_getElem hl]
  show some _ = some (BasisKind.quotK.decls.getD k.slot (.axiomInfo default))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]

/-- `recBase r = 128 + 32 r` (R0: `BI_PIN_*`). -/
theorem recBase_eq (r : Nat) : recBase r = 128 + 32 * r := rfl

/-! ## The forms of `quotPinOf` -/

/-! ## Handles and names -/

/-- Under `WF`, the handles of a decoded list hold no duplicate exactly when the names hold none. -/
theorem nodupH_decode {st : Store} (hwf : st.WF) :
    ∀ {hs : List Handle} {ns : List Name}, hs.mapM st.decodeN = some ns → nodupH hs = Name.nodup ns
  | [], ns, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: hs, ns, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, hn, ns', hns, rfl⟩ := h
    have ih := nodupH_decode hwf hns
    have hc : hs.contains a = ns'.contains n := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
      have hlen := mapM_some_length hns
      constructor
      · intro hm
        obtain ⟨i, hi, hai⟩ := List.getElem_of_mem hm
        have hb := mapM_getElem? hns i
        rw [List.getElem?_eq_getElem hi, hai, Option.bind_some, hn] at hb
        exact List.mem_of_getElem? hb.symm
      · intro hm
        obtain ⟨i, hi, hin⟩ := List.getElem_of_mem hm
        have hi' : i < hs.length := by omega
        have hb := mapM_getElem? hns i
        rw [List.getElem?_eq_getElem hi', Option.bind_some, List.getElem?_eq_getElem hi, hin] at hb
        have := decodeN_inj hwf hb hn
        rw [← this]; exact List.getElem_mem hi'
    show (!hs.contains a && nodupH hs) = (!ns'.contains n && Name.nodup ns')
    rw [hc, ih]

/-- Under `WF`, a handle that decodes to the name a cell decodes to IS that cell's handle. -/
theorem handle_beq {st : Store} (hwf : st.WF) {a c : Handle} {n m : Name} (ha : st.decodeN a = some n)
    (hc : st.decodeN c = some m) : (a == c) = (n == m) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h; subst h; exact Option.some.inj (ha.symm.trans hc)
  · intro h; subst h; exact decodeN_inj hwf ha hc

/-! ## `quot_hit_at`'s decision -/

def hitB (st : Store) (hs : List (BitVec 32)) (b : Nat) (cv : CValH) (pin : ConstantVal) (ps : List Name) : Bool :=
  (cv.name == (hs.getD (b + 1) 0#32).toNat) && (cv.lps.length == (hs.getD (b + 3) 0#32).toNat) &&
    nodupH cv.lps && st.pinEqE cv.type (pin.type.instantiateLevelParams pin.levelParams (ps.map .param))

theorem hit_link {st : Store} (hwf : st.WF) {hs : List (BitVec 32)} {b : Nat} {pin : ConstantInfo} {cv : CValH}
    {v : ConstantVal} (hp : PinRecAt st hs b pin.toConstantVal) (hv : st.decCV cv = some v) :
    quotPinHitAtH st pin cv = some (hitB st hs b cv pin.toConstantVal v.levelParams) := by
  obtain ⟨hn, hps, -⟩ := decCV_iff.mp hv
  obtain ⟨hpn, -, hpc, -⟩ := hp
  have e1 := handle_beq hwf hn hpn
  have e2 : (cv.lps.length == (hs.getD (b + 3) 0#32).toNat) =
      (v.levelParams.length == pin.toConstantVal.levelParams.length) := by
    rw [hpc, mapM_some_length hps]
  have e3 := nodupH_decode hwf hps
  simp only [quotPinHitAtH, hn, hps, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
    hitB, e1, e2, e3, beqPH, ConstantVal.atLps, beq_self_eq_true, Bool.and_true]
  generalize (v.name == pin.toConstantVal.name) = x1
  generalize (v.levelParams.length == pin.toConstantVal.levelParams.length) = x2
  generalize Name.nodup v.levelParams = x3
  generalize st.pinEqE cv.type _ = x4
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> rfl

end ConLecheX86.Prove.F9.PinsB
