import ConLecheX86.FlushCone.Cap16.PromoteRecMem
import ConLecheX86.FlushCone.Cap16.TopEnvFrame

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Env (EnvImg EnvCells u32At)
open ConLecheX86.Prove.Env.Halves (halves length_halves)
open ConLecheX86.Prove.Cap16.EnvFrame (EnvHole env_carve env_fill)

namespace ConLecheX86.Prove.Cap16.RecMem

open ConLecheX86.Prove.Cap16

variable [XHost]

local notation "P32" => ConLecheX86.Prove.Store.pointsToWords32

/-- The rules the words hold from word `p`, `n` of them. -/
abbrev rulesAt (ws : List (BitVec 64)) (p n : Nat) : List Rule := rulesFrom ((halves ws).drop (2 * p)) n

/-- The fire record by position: at the word just past the `n` rules of two words each. -/
abbrev fireOf (ws : List (BitVec 64)) (p n : Nat) : Fire × List (BitVec 32) × Nat := fireAt ws (p + 2 * n)

/-- The halves the rules and the fire record occupy, from half `2 p`. -/
abbrev recLen (ws : List (BitVec 64)) (p n : Nat) : Nat := 4 * n + (fireOf ws p n).2.2

def RecHole (S : BitVec 64) (e : EnvImg) (p n : Nat) : SepProp :=
  EnvHole S e (2 * p) (recLen e.ews p n) ∗
    P32 (e.eb + BitVec.ofNat 64 (8 * p + 16 * n + (8 + 4 * (fireOf e.ews p n).1.lev.length)))
      (fireOf e.ews p n).2.1

theorem addr3 (b : BitVec 64) (x y z : Nat) (h : x + y = z) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 z := by rw [addN, h]

theorem addr1 (b : BitVec 64) (x z : Nat) (h : x = z) : b + BitVec.ofNat 64 x = b + BitVec.ofNat 64 z := by
  rw [h]

theorem assemble0 (a : BitVec 64) (rs : List Rule) (f : Fire) (pad : List (BitVec 32))
    (hp : pad.length = padK f) :
    P32 a (rs.flatMap ruleU32 ++ fireU32 f pad) =
      RuleCells a rs ∗ (FireCells (a + BitVec.ofNat 64 (16 * rs.length)) f ∗
        P32 (a + BitVec.ofNat 64 (16 * rs.length + (8 + 4 * f.lev.length))) pad) := by
  rw [ConLecheX86.Prove.Store.pointsToWords32_append, ← ruleCells_eq, fireCells_eq _ _ _ hp, length_rules]
  simp only [addN]
  rw [show 4 * (4 * rs.length) = 16 * rs.length by omega]

theorem run_eq (ws : List (BitVec 64)) (p n : Nat) (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length)
    (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length) :
    (halves ws).extract (2 * p) (2 * p + recLen ws p n) =
        (rulesAt ws p n).flatMap ruleU32 ++ fireU32 (fireOf ws p n).1 (fireOf ws p n).2.1 ∧
      (rulesAt ws p n).length = n ∧ (fireOf ws p n).2.1.length = padK (fireOf ws p n).1 := by
  have hl := length_halves ws
  have hL : ((halves ws).drop (2 * p)).length = 2 * ws.length - 2 * p := by rw [List.length_drop]; omega
  obtain ⟨hr1, hr2⟩ := rulesFrom_spec ((halves ws).drop (2 * p)) n (by rw [hL]; omega)
  have hd : ((halves ws).drop (2 * p)).drop (4 * n) = (halves ws).drop (2 * (p + 2 * n)) := by
    rw [drop_drop', show 2 * p + 4 * n = 2 * (p + 2 * n) by omega]
  have hDl : ((halves ws).drop (2 * (p + 2 * n))).length = 2 * ws.length - 2 * (p + 2 * n) := by
    rw [List.length_drop]; omega
  obtain ⟨hf1, hf2⟩ := fireFrom_spec ((halves ws).drop (2 * (p + 2 * n))) (by rw [hDl]; omega)
    (by rw [hDl]; unfold recLen fireOf fireAt at hlen; omega)
  refine ⟨?_, hr2, hf2⟩
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.take_add, hd, ← hr1, ← hf1]

/-- **The carve**: ENV's cells are the callee's rules and fire record, and the rest. -/
theorem rec_carve (S : BitVec 64) (e : EnvImg) (p n : Nat) (h2 : 2 * p + 4 * n + 2 ≤ 2 * e.ews.length)
    (hlen : 2 * p + recLen e.ews p n ≤ 2 * e.ews.length) :
    EnvCells S e = (RuleCells (e.eb + BitVec.ofNat 64 (8 * p)) (rulesAt e.ews p n) ∗
      (FireCells (e.eb + BitVec.ofNat 64 (8 * p + 16 * n)) (fireOf e.ews p n).1 ∗ RecHole S e p n)) := by
  obtain ⟨hx, hn, hp⟩ := run_eq e.ews p n h2 hlen
  rw [env_carve S e (2 * p) (recLen e.ews p n) hlen, hx, assemble0 _ _ _ _ hp, hn,
    addr3 e.eb (4 * (2 * p)) (16 * n + (8 + 4 * (fireOf e.ews p n).1.lev.length))
      (8 * p + 16 * n + (8 + 4 * (fireOf e.ews p n).1.lev.length)) (by omega),
    addr3 e.eb (4 * (2 * p)) (16 * n) (8 * p + 16 * n) (by omega), addr1 e.eb (4 * (2 * p)) (8 * p) (by omega)]
  unfold RecHole
  apply SepProp.Entails.antisymm <;> xent

/-- The run the callee leaves: its rules and fire record, the pad as it was. -/
abbrev recRun (ws : List (BitVec 64)) (p n : Nat) (rs' : List Rule) (fi' : Fire) : List (BitVec 32) :=
  rs'.flatMap ruleU32 ++ fireU32 fi' (fireOf ws p n).2.1

/-- Two records of one kind with one level count have one pad length. -/
theorem padK_congr {f f' : Fire} (hk : f'.kind = f.kind) (hlv : f'.lev.length = f.lev.length) :
    padK f' = padK f := by
  unfold padK; rw [hk, hlv]

/-- The run is as long as before when the callee keeps the kind and the counts. -/
theorem length_recRun (ws : List (BitVec 64)) (p n : Nat) (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length)
    (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length) (rs' : List Rule) (fi' : Fire)
    (hn : rs'.length = n) (hlv : fi'.lev.length = (fireOf ws p n).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws p n).1.pins.length) (hkd : fi'.kind = (fireOf ws p n).1.kind) :
    (recRun ws p n rs' fi').length = recLen ws p n := by
  obtain ⟨hx, hn0, hp⟩ := run_eq ws p n h2 hlen
  have hl := length_halves ws
  have hxl := congrArg List.length hx
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.length_take, List.length_drop,
    List.length_append, length_rules, hn0] at hxl
  unfold recRun
  rw [List.length_append, length_rules, length_fireU32_congr _ hkd hlv hpn, hn]
  omega

/-- **The way back**: the callee's rules and fire record and the rest are ENV's cells of the image whose run
is `recRun`. -/
theorem rec_fill (S : BitVec 64) (e : EnvImg) (p n : Nat) (h2 : 2 * p + 4 * n + 2 ≤ 2 * e.ews.length)
    (hlen : 2 * p + recLen e.ews p n ≤ 2 * e.ews.length) (rs' : List Rule) (fi' : Fire)
    (hn : rs'.length = n) (hlv : fi'.lev.length = (fireOf e.ews p n).1.lev.length)
    (hpn : fi'.pins.length = (fireOf e.ews p n).1.pins.length) (hkd : fi'.kind = (fireOf e.ews p n).1.kind) :
    (RuleCells (e.eb + BitVec.ofNat 64 (8 * p)) rs' ∗
      (FireCells (e.eb + BitVec.ofNat 64 (8 * p + 16 * n)) fi' ∗ RecHole S e p n)) =
      EnvCells S (e.setHalves (2 * p) (recRun e.ews p n rs' fi')) := by
  obtain ⟨hx, hn0, hp⟩ := run_eq e.ews p n h2 hlen
  have hrl := length_recRun e.ews p n h2 hlen rs' fi' hn hlv hpn hkd
  have hp' : (fireOf e.ews p n).2.1.length = padK fi' := by rw [padK_congr hkd hlv]; exact hp
  rw [← env_fill S e (2 * p) (recRun e.ews p n rs' fi') (by rw [hrl]; exact hlen), hrl]
  unfold recRun
  rw [assemble0 _ _ _ _ hp', hn, hlv,
    addr3 e.eb (4 * (2 * p)) (16 * n + (8 + 4 * (fireOf e.ews p n).1.lev.length))
      (8 * p + 16 * n + (8 + 4 * (fireOf e.ews p n).1.lev.length)) (by omega),
    addr3 e.eb (4 * (2 * p)) (16 * n) (8 * p + 16 * n) (by omega), addr1 e.eb (4 * (2 * p)) (8 * p) (by omega)]
  unfold RecHole
  apply SepProp.Entails.antisymm <;> xent

end ConLecheX86.Prove.Cap16.RecMem
