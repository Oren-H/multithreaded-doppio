import ConLecheX86.Prove.F7.IotaRecBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.Red ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.Prove.F7.IotaRec

open ConLecheX86.Prove.F7

section Scan

variable {α : Type} {p : α → Bool} {l : List α} {i : Nat}

/-- `find?` of a list no element of which satisfies `p` is `none`. (`List.find?_eq_none` of core, as an
implication, so that it can be applied without rewriting.) -/
theorem find?_eq_none_of_forall (h : ∀ x ∈ l, p x = false) : l.find? p = none := by
  rw [List.find?_eq_none]
  intro x hx hpx
  rw [h x hx] at hpx
  exact Bool.noConfusion hpx

/-- **The scan runs off the end**: the whole list has been scanned, so `find?` is `none`. -/
theorem scan_all (h : (l.take i).find? p = none) (hle : l.length ≤ i) : l.find? p = none := by
  rwa [List.take_of_length_le hle] at h

end Scan

section Bridge

variable {cj : Handle} {l : List RecRuleH} {i : Nat}

/-- The invariant one step on: rule `i` is not `cj`'s rule either. -/
theorem prefix_all_succ (h : ∀ rl ∈ l.take i, rl.ctor ≠ cj) (hi : i < l.length) (hne : l[i].ctor ≠ cj) :
    ∀ rl ∈ l.take (i + 1), rl.ctor ≠ cj := by
  intro rl hrl
  rw [List.take_add_one, List.mem_append, List.getElem?_eq_getElem hi] at hrl
  rcases hrl with hrl | hrl
  · exact h rl hrl
  · simp only [Option.toList_some, List.mem_singleton] at hrl
    exact hrl ▸ hne

end Bridge

section RuleFields

variable {ws : List (BitVec 64)} {lim r : Nat} {rl : RecRuleH}

/-- Both words of the rule record are below the area's limit. -/
theorem ruleAt_lt (h : RuleAt ws lim r rl) : r + 2 ≤ lim := h.1

/-- Bits 0..31 of word `r` are the rule's constructor. -/
theorem ruleAt_ctor (h : RuleAt ws lim r rl) : fld (ws.getD r 0) 0 32 = rl.ctor := h.2.1

/-- Bits 32..63 of word `r` are the rule's field count. -/
theorem ruleAt_nfields (h : RuleAt ws lim r rl) : fld (ws.getD r 0) 32 32 = rl.nfields := h.2.2.1

/-- Bits 32..63 of word `r + 1` are the rule's fire offset, and the fire record sits there. -/
theorem ruleAt_fire (h : RuleAt ws lim r rl) :
    FireAt ws lim (fld (ws.getD (r + 1) 0) 32 32) rl.fire := h.2.2.2.2

end RuleFields

section FireCount

variable {ws : List (BitVec 64)} {lim f : Nat} {rl : RecRuleH} {L : List Handle}

/-- A fire offset of 0 means `.plain`. -/
theorem fire_plain_of_zero (h : FireAt ws lim f rl.fire) (hf : f = 0) : rl.fire = .plain := by
  cases hfi : rl.fire with
  | plain => rfl
  | levels lvls => rw [hfi] at h; exact absurd hf (by have hp := h.1; omega)
  | nested lvls pins => rw [hfi] at h; exact absurd hf (by have hp := h.1; omega)

/-- **The fire count, zero offset**: the rule's fire record is absent, so the level count the certificate
compares is the constructor's own level count. -/
theorem fire_count_zero (h : FireAt ws lim f rl.fire) (hf : f = 0) :
    recFireLevelCountH rl L = L.length := by
  rw [recFireLevelCountH, fire_plain_of_zero h hf]

/-- **The fire count, nonzero offset**: the fire record at word `f` carries the level count in bits 32..63, and
that is the level count the certificate compares. -/
theorem fire_count_pos (h : FireAt ws lim f rl.fire) (hf : f ≠ 0) :
    recFireLevelCountH rl L = fld (ws.getD f 0) 32 32 := by
  cases hfi : rl.fire with
  | plain => rw [hfi] at h; exact absurd h hf
  | levels lvls => rw [hfi] at h; rw [recFireLevelCountH, hfi]; exact h.2.2.2.1.symm
  | nested lvls pins => rw [hfi] at h; rw [recFireLevelCountH, hfi]; exact h.2.2.2.1.symm

theorem fire_bound (h : FireAt ws lim f rl.fire) (hf : f ≠ 0) : f + 1 ≤ lim := by
  cases hfi : rl.fire with
  | plain => rw [hfi] at h; exact absurd h hf
  | levels lvls => rw [hfi] at h; have := h.2.1; omega
  | nested lvls pins => rw [hfi] at h; have := h.2.1; omega

end FireCount

section CtorLps

variable {ws : List (BitVec 64)} {lim o : Nat} {cvj : CValH} {cnP nF : Nat} {induct : Handle}

/-- **The level-name count cell** of a constructor record: the u32 at the list's offset is `cvj.lps.length`. -/
theorem ctor_lps_count (h : CRecOK ws lim o (.ctorInfo cvj cnP nF induct)) :
    u32At ws (fld (ws.getD (o + 1) 0) 32 32) 0 = cvj.lps.length := h.2.2.1.2.1

/-- The level-name list of a constructor record lies below the area's limit. -/
theorem ctor_lps_fits (h : CRecOK ws lim o (.ctorInfo cvj cnP nF induct)) :
    fld (ws.getD (o + 1) 0) 32 32 + listWords cvj.lps.length ≤ lim := h.2.2.1.1

end CtorLps

section Bounds

theorem fld_lt32 (w : BitVec 64) (lo : Nat) : fld w lo 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)

variable {ws : List (BitVec 64)} {lim r : Nat} {rl : RecRuleH}

/-- A rule's constructor handle fits in 32 bits. -/
theorem ruleAt_ctor_lt (h : RuleAt ws lim r rl) : rl.ctor < 2 ^ 32 := by
  rw [← ruleAt_ctor h]; exact fld_lt32 _ _

/-- A rule's field count fits in 32 bits. -/
theorem ruleAt_nfields_lt (h : RuleAt ws lim r rl) : rl.nfields < 2 ^ 32 := by
  rw [← ruleAt_nfields h]; exact fld_lt32 _ _

end Bounds

section RecRules

variable {ws : List (BitVec 64)} {lim o : Nat} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH}

/-- The rule count of a recursor record is in bits 0..31 of word `o + 4`. -/
theorem recAt_rules_len (h : CRecOK ws lim o (.recInfo cv mI rP isK rules)) :
    fld (ws.getD (o + 4) 0) 0 32 = rules.length := by
  obtain ⟨-, -, -, -, -, -, -, -, hlen, -⟩ := h
  exact hlen

theorem recAt_rules_len_lt (h : CRecOK ws lim o (.recInfo cv mI rP isK rules)) : rules.length < 2 ^ 32 := by
  rw [← recAt_rules_len h]; exact fld_lt32 _ _

end RecRules

section ArgsLive

/-- **The buffer's cells read back as the arguments**: each argument fits in 32 bits. -/
theorem hs_map_ofNat : ∀ {L : List Handle}, (∀ v ∈ L, v < 2 ^ 32) → hs (L.map (BitVec.ofNat 32)) = L := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons a l ihl =>
    intro h
    have ha : a < 2 ^ 32 := h a (by simp)
    have hl := ihl (fun v hv => h v (by simp [hv]))
    show (BitVec.ofNat 32 a).toNat :: hs (l.map (BitVec.ofNat 32)) = a :: l
    rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

end ArgsLive

section CtorArea

end CtorArea

end ConLecheX86.Prove.F7.IotaRec
