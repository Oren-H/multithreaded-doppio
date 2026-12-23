import ConLecheX86.Hand.Prove.Lvl.LlqT
import ConLecheX86.Hand.LlqReplay

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel
open ConLecheX86.Hand.Prove.Lvl.LeqLlq ConLecheX86.Hand.Prove.Lvl.LlqT
open ConLecheX86.Hand.LlqReplay

namespace ConLecheX86.Hand.Prove.Lvl.LlqLaw

/-- **The replay law of `leqCoreLHF2`.** -/
theorem replayLaw : ReplayLaw := by
  intro f l r d σ0 σ1 σ v us0 img hrun hwf0 hl0 _ hl1 hst hl
  obtain ⟨hinv1, -, hrep⟩ := leq_replay hrun (LvInv.of_lsRel hwf0 hl0)
  refine hrep σ (by rw [hst]; exact hinv1.wf) (LvAbove.of_lsRel hl1 hl ?_ (fun _ _ => rfl))
  rw [hst]
  exact NodesLe.refl _

/-- The low half's value. -/
theorem lo32w_toNat (w : BitVec 64) : (lo32w w).toNat = ConLecheX86.Prove.Lvl.LvlC.lo32 w := by
  unfold lo32w ConLecheX86.Prove.Lvl.LvlC.lo32
  rw [BitVec.toNat_setWidth]

/-- The high half's value. -/
theorem hi32w_toNat (w : BitVec 64) : (hi32w w).toNat = ConLecheX86.Prove.Lvl.LvlC.hi32 w := by
  unfold hi32w ConLecheX86.Prove.Lvl.LvlC.hi32
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact w.isLt))

/-- **Every slot's promise is kept when the state goes up**: from a state `σ` at the store `st` with the lsimp
relation to `img` to a state `σ'` above it at `st'` with the lsimp relation to `img'`, both stores `WF`. -/
theorem LlqI.up {st st' : Store} {img img' : StoreImg2} {q : List (BitVec 64)} (h : LlqI st img q)
    {σ σ' : RState} (hs : σ.store = st) (hwf : st.WF) (hl : LsRel σ img.us)
    (hs' : σ'.store = st') (hwf' : st'.WF) (hl' : LsRel σ' img'.us) (hab : LvAbove σ σ') :
    LlqI st' img' q := by
  intro i hi hk σ'' hs'' hl''
  obtain ⟨v, hrun, hc⟩ := h i hi hk σ hs hl
  obtain ⟨-, -, hrep⟩ := leq_replay hrun (LvInv.of_lsRel (by rw [hs]; exact hwf) hl)
  refine ⟨v, hrep σ'' (by rw [hs'']; exact hwf') (hab.trans (LvAbove.of_lsRel hl' hl'' ?_ (fun _ _ => rfl))), hc⟩
  rw [hs', hs'']
  exact NodesLe.refl _

/-- **The table true at a state gives every slot's promise** at its store and an image it has the lsimp relation
to. -/
theorem llqI_of_ok {σ : RState} {img : StoreImg2} {q : List (BitVec 64)} (hwf : σ.store.WF) (hl : LsRel σ img.us)
    (h : LlqOK σ q) : LlqI σ.store img q := by
  intro i _ hk σ' hs' hl'
  obtain ⟨v, hrun, hc⟩ := h i hk
  obtain ⟨-, -, hrep⟩ := leq_replay hrun (LvInv.of_lsRel hwf hl)
  refine ⟨v, ?_, ?_⟩
  · rw [lo32w_toNat, lo32w_toNat, hi32w_toNat]
    refine hrep σ' (by rw [hs']; exact hwf) (LvAbove.of_lsRel hl hl' ?_ (fun _ _ => rfl))
    rw [hs']
    exact NodesLe.refl _
  · rw [hi32w_toNat]
    exact hc.symm

/-- **Every slot's promise gives the table true** at a state at the store with the lsimp relation to the image,
for a table of `2^21` words. -/
theorem ok_of_llqI {σ : RState} {img : StoreImg2} {q : List (BitVec 64)} (hlen : q.length = 2 ^ 21)
    (hl : LsRel σ img.us) (h : LlqI σ.store img q) : LlqOK σ q := by
  intro i hk
  have hi : i < 2 ^ 19 := by
    refine Nat.lt_of_not_le fun hge => hk ?_
    unfold llqKey
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show q.length ≤ 4 * i by omega), Option.getD_none]
  obtain ⟨v, hrun, hc⟩ := h i hi hk σ rfl hl
  refine ⟨v, ?_, ?_⟩
  · rw [lo32w_toNat, lo32w_toNat, hi32w_toNat] at hrun
    exact hrun
  · rw [hi32w_toNat] at hc
    exact hc.symm

variable [XHost]

/-- The answer table's instance on the tables `V` with the answer table added. -/
instance instHasLlq (V : Tables2) : HasLlq (llqT V) := hasLlq V replayLaw

end ConLecheX86.Hand.Prove.Lvl.LlqLaw
