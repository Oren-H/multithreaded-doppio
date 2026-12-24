import ConLecheX86.Prove.F11.Nest.ROForms
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.G4T.MajorOfModel
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KArm
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F9.Halves
import X86WP.Heap.LendContract

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open Kraken.X64.Stack Kraken.X64.SysV
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Nest

/-! ## The rule -/

/-! ## The records of the cycle, lent from the writable cells the function wrote -/

section Records

variable [XHost]

/-- A list of 64-bit words is lent read-only. -/
theorem lends_words64 : ∀ (a : BitVec 64) (ws : List (BitVec 64)), Lends (a ↦₆₄* ws) (a ↦₆₄ᵣ* ws)
  | _, [] => by
      rw [X86WP.Heap.pointsToWords64_nil, X86WP.Heap.pointsToWords64RO_nil]; exact Lends.emp
  | a, w :: ws => by
      rw [X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64RO_cons]
      exact Lends.sepConj (Lends.pointsTo64 a w) (lends_words64 _ ws)

/-- **The KEY as the function holds it**: the same words, WRITABLE, with the facts `KeyPRO` asks for. This is
what `ib_alloc`'s bytes become after the stores of `ib_nest_cont__key` and the copy loop. -/
def KeyOwn (A : BitVec 64) (k : NestKey) (nPc : Nat) : SepProp :=
  ∃∗ kw : List (BitVec 64), ∃∗ ds : List (BitVec 32),
    ⌜((kw.length = 3 ∧ (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧
        (lo32 kw 2).toNat = k.ds.length ∧ RdOK A 24) ∧ (hi32 kw 2).toNat = nPc) ∧
      ds.map BitVec.toNat = k.ds ∧ RdOK (kw.getD 1 0#64) (4 * ds.length)⌝ ∗
    ((A ↦₆₄* kw) ∗ X86WP.Heap.pointsToWords32 (kw.getD 1 0#64) ds)

/-- The written KEY is lent as the read-only `KeyPRO` its callees ask for. -/
theorem lends_KeyOwn (A : BitVec 64) (k : NestKey) (nPc : Nat) :
    Lends (KeyOwn A k nPc) (KeyPRO A k nPc) := by
  refine Lends.sepExists fun kw => ?_
  refine Lends.mono (Lends.sepExists fun ds => Lends.sepConj (Lends.pure _)
    (Lends.sepConj (lends_words64 A kw) (ConLecheX86.Prove.F9.Pin.lends_words32 _ ds))) ?_
  refine Entails.sepExists_elim fun ds => Entails.pure_left fun h => ?_
  exact entails_trans (sepConj_mono_right (Entails.sepExists_right ds (pure_intro ⟨h.2.1, h.2.2⟩)))
    (pure_intro h.1)

/-- Handles below `2 ^ 32` survive the trip through `BitVec 32` the copy loop takes them on. -/
theorem map_ofNat_toNat : ∀ (ds : List Handle), (∀ y ∈ ds, y < 2 ^ 32) →
    (ds.map (BitVec.ofNat 32)).map BitVec.toNat = ds
  | [], _ => rfl
  | y :: ys, hds => by
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, map_ofNat_toNat ys fun z hz => hds z (List.mem_cons_of_mem _ hz)⟩
    simpa [BitVec.toNat_ofNat] using Nat.mod_eq_of_lt (hds y (List.mem_cons_self ..))

/-- The low half of a packed word, read back.  Written without `omega`: asked to divide a packed sum, `omega`
introduces a nested quotient `((a + b * 2 ^ 32) / 2 ^ 32) / 2 ^ 32` and cannot close it. -/
theorem pack_lo (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 32 (ConLecheX86.Prove.Store.pack a b)).toNat = a := by
  rw [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.pack_toNat ha hb,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

/-- The high half of a packed word, read back. -/
theorem pack_hi (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 32 (ConLecheX86.Prove.Store.pack a b >>> 32)).toNat = b := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    ConLecheX86.Prove.Store.pack_toNat ha hb, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (by omega : 0 < 2 ^ 32), Nat.div_eq_of_lt ha, Nat.zero_add,
    Nat.mod_eq_of_lt hb]

theorem keyPart_keyOwn (K : BitVec 64) (n us nPc : Nat) (ds : List Handle)
    (hn : n < 2 ^ 32) (hus : us < 2 ^ 32) (hnPc : nPc < 2 ^ 32) (hlen : ds.length = nPc)
    (hds : ∀ y ∈ ds, y < 2 ^ 32) (hrd : RdOK K 24) (hrdd : RdOK (K + 24#64) (4 * nPc)) :
    ((K ↦₆₄* [ConLecheX86.Prove.Store.pack n us, K + 24#64, ConLecheX86.Prove.Store.pack nPc nPc]) ∗
        X86WP.Heap.pointsToWords32 (K + 24#64) (ds.map (BitVec.ofNat 32)))
      ⊢ KeyOwn K ⟨n, us, ds⟩ nPc := by
  have hmap := map_ofNat_toNat ds hds
  refine Entails.sepExists_right [ConLecheX86.Prove.Store.pack n us, K + 24#64,
      ConLecheX86.Prove.Store.pack nPc nPc]
    (Entails.sepExists_right (ds.map (BitVec.ofNat 32)) ?_)
  refine pure_intro ⟨⟨⟨rfl, ?_, ?_, ?_, hrd⟩, ?_⟩, hmap, ?_⟩
  · exact pack_lo n us hn hus
  · exact pack_hi n us hn hus
  · show (BitVec.setWidth 32 (ConLecheX86.Prove.Store.pack nPc nPc)).toNat = ds.length
    rw [hlen]; exact pack_lo nPc nPc hnPc hnPc
  · exact pack_hi nPc nPc hnPc hnPc
  · simpa [List.length_map, hlen] using hrdd

end Records

/-! ## `ib_nest_cont_key` with the KEY handed in writable -/

section Call

variable [XHost] (T : TierI)

end Call

section InstCall

variable [XHost] (T : TierI)

end InstCall

end ConLecheX86.Prove.F11.Nest
