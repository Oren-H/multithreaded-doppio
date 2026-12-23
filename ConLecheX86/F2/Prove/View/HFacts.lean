import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Prove.F7.SlcLink
import ConLecheX86.Prove.View.HFacts

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin (PinsOK gH)

namespace ConLecheX86.F2.Prove.View

open ConLecheX86.Prove.View (wkOK_of_slots gH_lzero gH_nat gH_string gH_natZero gH_natSucc ls_nil_of_decode)

variable {fe : EnvV} {st : Store} {hs : List (BitVec 32)}

/-- **Slots 70 and 71 answer M3a's `const0 Nat.zero` / `const0 Nat.succ`**, second form: `Red.const0F2`. -/
theorem natSlots_of_pins (hwf : st.WF) (hbi : PinsOK st hs) : hs.length = 4096 ∧
    (∀ σ : RState, σ.store = st → Red.const0F2 natZeroName σ = .ok ((hs.getD 70 0#32).toNat, σ) ∧
      Red.const0F2 natSuccName σ = .ok ((hs.getD 71 0#32).toNat, σ)) ∧
    ConLecheX86.Prove.F7.LiveE st (hs.getD 70 0#32).toNat ∧
      ConLecheX86.Prove.F7.LiveE st (hs.getD 71 0#32).toNat := by
  have hd70 : st.decodeE (hs.getD 70 0#32).toNat = some (.const natZeroName []) := hbi.2 70 _ gH_natZero
  have hd71 : st.decodeE (hs.getD 71 0#32).toNat = some (.const natSuccName []) := hbi.2 71 _ gH_natSucc
  refine ⟨hbi.1, fun σ hσ => ?_, ?_, ?_⟩
  · subst hσ
    exact ⟨ConLecheX86.F2.Prove.F7.Slc.const0_hit hwf hd70, ConLecheX86.F2.Prove.F7.Slc.const0_hit hwf hd71⟩
  · obtain ⟨_, _, hv, -⟩ := decodeE_const_inv hd70
    show (st.viewE? (hs.getD 70 0#32).toNat).isSome = true
    rw [hv]; rfl
  · obtain ⟨_, _, hv, -⟩ := decodeE_const_inv hd71
    show (st.viewE? (hs.getD 71 0#32).toNat).isSome = true
    rw [hv]; rfl

/-- **The literal arms' tail answers the slot** (an intern HIT on both nodes; the state is left), second form:
`lsNilF2` / `mkEF2` intern through the find-first `intern2`. -/
theorem constTail_run (hwf : st.WF) {k : WkN} {i : Nat}
    (hd : st.decodeE (hs.getD i 0#32).toNat = some (.const k.name []))
    (hk : st.decodeN (fe.wk.get k) = some k.name) (σ : RState) (hσ : σ.store = st) :
    (do let ni ← (pure (fe.wk.get k) : RM Handle); let nil ← lsNilF2; mkEF2 (.const ni nil)) σ =
      .ok ((hs.getD i 0#32).toNat, σ) := by
  subst hσ
  obtain ⟨nh, ush, hv, -, -, hn, hus⟩ := decodeE_const_inv hd
  have e1 : nh = fe.wk.get k := decodeN_inj hwf hn hk
  subst e1
  have hnil : σ.store.index[Node.ls []]? = some ush := (hwf.index _ _).2 (ls_nil_of_decode hus)
  have hc : σ.store.index[Node.e (.const (fe.wk.get k) ush)]? = some (hs.getD i 0#32).toNat :=
    (hwf.index _ _).2 (node?_of_viewE hv)
  rw [RM.bind_ok]
  refine ⟨fe.wk.get k, σ, rfl, ?_⟩
  rw [RM.bind_ok]
  refine ⟨ush, σ, ?_, ?_⟩
  · unfold lsNilF2
    rw [liftW_ok]
    exact ⟨σ.store, by simp only [Store.internLs2, Store.intern2, hnil], rfl⟩
  · unfold mkEF2
    rw [liftW_ok]
    exact ⟨σ.store, by simp only [Store.internE2, Store.intern2, hc], rfl⟩

theorem inferH_of_slots (hwf : st.WF)
    (hwk : ∀ k : WkN, k.idx < hs.length ∧ (hs.getD k.idx 0#32).toNat = fe.wk.get k)
    (hbi : PinsOK st hs) : ConLecheX86.F2.Prove.F7.Infer.InferH fe st hs := by
  have hok := wkOK_of_slots hwk hbi
  have hd66 : st.decodeL (hs.getD 66 0#32).toNat = some .zero := hbi.2 66 _ gH_lzero
  have hd69 : st.decodeE (hs.getD 69 0#32).toNat = some (.const WkN.natName.name []) := hbi.2 69 _ gH_nat
  have hd82 : st.decodeE (hs.getD 82 0#32).toNat = some (.const WkN.stringName.name []) :=
    hbi.2 82 _ gH_string
  refine ⟨(hwk .sorryAxName).2, (hwk .eagerReduceName).2, ⟨hd66, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hv : st.viewL? (hs.getD 66 0#32).toNat = some .zero := decodeL_inv hd66
    show (st.viewL? (hs.getD 66 0#32).toNat).isSome = true
    rw [hv]; rfl
  · exact constTail_run hwf hd69 (hok .natName)
  · exact constTail_run hwf hd82 (hok .stringName)
  · obtain ⟨_, _, hv, -⟩ := decodeE_const_inv hd69
    show (st.viewE? (hs.getD 69 0#32).toNat).isSome = true
    rw [hv]; rfl
  · obtain ⟨_, _, hv, -⟩ := decodeE_const_inv hd82
    show (st.viewE? (hs.getD 82 0#32).toNat).isSome = true
    rw [hv]; rfl

end ConLecheX86.F2.Prove.View
