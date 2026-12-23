import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.GoM

open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## The key -/

theorem mkKey_toNat {e d k : Nat} (he : e < 2 ^ 32) (hd : d < 2 ^ 16) :
    (mkKey e d k).toNat = e + d * 2 ^ 32 + kF k * 2 ^ 48 := by
  have hk := kF_lt k
  unfold mkKey
  rw [BitVec.toNat_ofNat]
  omega

/-- `rdx = kF k << 48 | d << 32 | e` is the key `mkKey e d k`. -/
theorem key_regs3 {re rd : BitVec 64} {e d k : Nat} (hre : re.toNat = e) (hrd : rd.toNat = d)
    (he : e < 2 ^ 32) (hd : d < 2 ^ 16) :
    BitVec.ofNat 64 (kF k) <<< 48 ||| rd <<< 32 ||| re = mkKey e d k := by
  apply BitVec.eq_of_toNat_eq
  have hk := kF_lt k
  rw [mkKey_toNat he hd, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, hre, hrd, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : kF k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : kF k * 2 ^ 48 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : d * 2 ^ 32 < 2 ^ 64)]
  generalize kF k = k at hk ⊢
  have e1 : k * 2 ^ 48 = (2 ^ 16 * k) <<< 32 := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm (2 ^ 16) k, Nat.mul_assoc, ← Nat.pow_add]
  have e2 : d * 2 ^ 32 = d <<< 32 := (Nat.shiftLeft_eq _ _).symm
  have e3 : (2 ^ 16 * k ||| d) <<< 32 = 2 ^ 32 * (2 ^ 16 * k + d) := by
    rw [← Nat.two_pow_add_eq_or_of_lt hd, Nat.shiftLeft_eq, Nat.mul_comm]
  rw [e1, e2, ← Nat.shiftLeft_or_distrib, e3, ← Nat.two_pow_add_eq_or_of_lt he]
  omega

/-- The key's fields do not overlap: the key names one visit. -/
theorem mkKey_inj {n e d k e' d' k' : Nat} (he : e < 2 ^ 32) (hd : d < 2 ^ 16) (hk : KOK n k)
    (he' : e' < 2 ^ 32) (hd' : d' < 2 ^ 16) (hk' : KOK n k') (h : mkKey e d k = mkKey e' d' k') :
    e = e' ∧ d = d' ∧ k = k' := by
  have := congrArg BitVec.toNat h
  rw [mkKey_toNat he hd, mkKey_toNat he' hd'] at this
  have h1 := kF_lt k
  have h2 := kF_lt k'
  exact ⟨by omega, by omega, kF_inj hk hk' (by omega)⟩

/-! ## The slot -/

/-- `((HC * key) >> 44) & -16` is the byte offset `16 * slotOf key` of the key's slot. -/
theorem slot_off (key : BitVec 64) :
    ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64).toNat = 16 * slotOf key := by
  unfold slotOf
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, and_mask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hc : key * WHC = 11400714819323198485#64 * key := BitVec.mul_comm _ _
  rw [hc]
  have := (11400714819323198485#64 * key).isLt
  omega

/-! ## The hit -/

/-- **A hit is the visit's value**: a live slot (stamp = the generation) whose key is the visit's gives
`StableAt` of the visit with the slot's result. -/
theorem memo_hit_stable {q : Rest} {args : Array Handle} {n : Nat} {st : Store} {gen : BitVec 32} {ws : List (BitVec 64)}
    (hm : MemoInv q args n st gen ws) {e d k : Nat} {E : Expr} (hdE : st.decodeE e = some E)
    (hq : q.on = true → E.hasLevelParam = false) (he : e < 2 ^ 32) (hd : d < 2 ^ 16) (hk : KOK n k)
    (hkey : wKey ws (slotOf (mkKey e d k)) = mkKey e d k) (hgen : wGen ws (slotOf (mkKey e d k)) = gen) :
    StableAt args n k e d st (wRes ws (slotOf (mkKey e d k))).toNat := by
  have h0 : kslot 0 (slotOf (mkKey e d k)) = slotOf (mkKey e d k) := by show 0 * kSlots + _ = _; omega
  have hp := memo_hit hm (slotOf_lt (mkKey e d k)) (k := 0) (key := mkKey e d k) (by rw [h0]; exact hkey)
    (by rw [h0]; exact hgen)
  rw [h0] at hp
  obtain ⟨E', hE', h⟩ := hp e d k rfl he hd hk
  obtain rfl : E' = E := Option.some.inj (hE'.symm.trans hdE)
  rw [Rest.other_of hq, ite_eq_right Bool.false_ne_true] at h
  exact h.2.2.2

/-! ## Carrying the memo to a larger store, and the put -/

/-- A live slot keeps its meaning when the store grows. -/
theorem revSlot_ext {q : Rest} {As : Array Expr} {args : Array Handle} {n : Nat} (hn : n ≤ args.size) {st st' : Store}
    (hwf : st.WF2) (ha : ArgsDec st args As) (hwf' : st'.WF2) (hx : Ext st st') {key : BitVec 64} {res : BitVec 32}
    (h : RevSlot q args n st key res) : RevSlot q args n st' key res := by
  intro e d k hk he hd hk16
  obtain ⟨E, hE, hs⟩ := h e d k hk he hd hk16
  refine ⟨E, decodeE_ext hx hE, ?_⟩
  split at hs
  · rename_i ho
    rw [ite_eq_left ho]
    exact q.ext hs ⟨E, hE⟩ hwf hwf' hx
  · rename_i ho
    rw [ite_eq_right ho]
    obtain ⟨hdl, hcut, hkn, hs⟩ := hs
    exact ⟨hdl, by rw [lbrCut_ext hx hE]; exact hcut, hkn,
      ConLecheX86.F2.Prove.Walk.StableAt.ext hn hkn hwf.toWF ha hE hs hwf'.toWF hx⟩

/-- **The memo invariant at a larger store.** -/
theorem memoInv_ext {q : Rest} {As : Array Expr} {args : Array Handle} {n : Nat} (hn : n ≤ args.size) {st st' : Store}
    {gen : BitVec 32} {ws : List (BitVec 64)} (hm : MemoInv q args n st gen ws) (hwf : st.WF2)
    (ha : ArgsDec st args As) (hwf' : st'.WF2) (hx : Ext st st') : MemoInv q args n st' gen ws :=
  MemoOK.mono hm fun _ _ h => revSlot_ext hn hwf ha hwf' hx h

/-- **The put of a finished visit keeps the memo invariant** at the final store `st'`: the visit `(e, d, k)` ran
from `st0` (where it was past the cutoff) to `st'` with the result `r` (its low 32 bits written); its node has no level
names when the memo is shared. -/
theorem memoInv_put {q : Rest} {As : Array Expr} {args : Array Handle} {n : Nat} (hn : n ≤ args.size) {st0 st' : Store}
    {gen : BitVec 32} {ws : List (BitVec 64)} (hm : MemoInv q args n st' gen ws) (hlen : ws.length = aWords)
    {e d k : Nat} (he : e < 2 ^ 32) (hd16 : d < 2 ^ 16) (hk16 : KOK n k) (hkn : k ≤ n) (hdl : d ≤ satLbr)
    (hcut : lbrCut st0 e d = false) (hwf0 : st0.WF) (ha0 : ArgsDec st0 args As) {E : Expr}
    (hdE : st0.decodeE e = some E) (hq : q.on = true → E.hasLevelParam = false) {r : Nat} {res : BitVec 32} (hres : res.toNat = r)
    (hrun : instRevGoF2 memoNever args n k e d { st := st0 } = some (r, { st := st' })) (hwf' : st'.WF)
    (hx : Ext st0 st') :
    MemoInv q args n st' gen (wPut ws (slotOf (mkKey e d k)) (mkKey e d k) gen res) := by
  have h0 : kslot 0 (slotOf (mkKey e d k)) = slotOf (mkKey e d k) := by show 0 * kSlots + _ = _; omega
  have hp : RevSlot q args n st' (mkKey e d k) res := by
    intro e' d' k' hk' he' hd' hk''
    obtain ⟨rfl, rfl, rfl⟩ := mkKey_inj he hd16 hk16 he' hd' hk'' hk'
    refine ⟨E, decodeE_ext hx hdE, ?_⟩
    rw [Rest.other_of hq, ite_eq_right Bool.false_ne_true]
    refine ⟨hdl, by rw [lbrCut_ext hx hdE]; exact hcut, hkn, ?_⟩
    rw [hres]
    exact ConLecheX86.F2.Prove.Walk.StableAt.of_run hn hkn hwf0 ha0 hdE hrun hwf'
  have := memo_put hm hlen (by decide) (slotOf_lt (mkKey e d k)) hp
  rw [h0] at this
  exact this

/-- The put keeps (WG). -/
theorem stamps_put_slot {gen : BitVec 32} {ws : List (BitVec 64)} (hs : StampsLe gen ws) (hlen : ws.length = aWords)
    (key : BitVec 64) (res : BitVec 32) : StampsLe gen (wPut ws (slotOf key) key gen res) :=
  stamps_put hs _ (by have := slotOf_lt key; rw [hlen]; simp only [aWords, kWords, kSlots] at *; omega) key res

end ConLecheX86.F2.Prove.Walk.GoM
