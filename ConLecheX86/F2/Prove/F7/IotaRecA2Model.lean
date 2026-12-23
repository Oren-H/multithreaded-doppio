import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.IotaRecA2Model

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.Red ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.Prove.F7.IotaRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

section Scan

variable {α : Type} {p : α → Bool} {l : List α} {i : Nat}

/-- **The scan finds element `i`**: nothing before `i` satisfies `p` and `l[i]` does, so `find?` is `l[i]`. -/
theorem scan_found (h : (l.take i).find? p = none) (hi : i < l.length) (hp : p l[i] = true) :
    l.find? p = some l[i] := by
  have key : (l.take (i + 1)).find? p = some l[i] := by
    rw [List.take_add_one, List.find?_append, h, List.getElem?_eq_getElem hi]
    simp [hp]
  calc l.find? p = (l.take (i + 1) ++ l.drop (i + 1)).find? p := by rw [List.take_append_drop]
    _ = ((l.take (i + 1)).find? p).or ((l.drop (i + 1)).find? p) := List.find?_append
    _ = some l[i] := by rw [key]; rfl

end Scan

section Bridge

variable {cj : Handle} {l : List RecRuleH} {i : Nat}

/-- **No rule for `cj`**: the whole list has been scanned and no rule's constructor is `cj`, so the model's
`rules.find?` is `none` (the hypothesis of the base's `run_norule`). -/
theorem find?_none_of_prefix_all (h : ∀ rl ∈ l.take i, rl.ctor ≠ cj) (hle : l.length ≤ i) :
    l.find? (fun r' => r'.ctor == cj) = none := by
  refine ConLecheX86.Prove.F7.IotaRec.scan_all (ConLecheX86.Prove.F7.IotaRec.find?_eq_none_of_forall ?_) hle
  intro x hx
  simpa only [beq_eq_false_iff_ne, ne_eq] using h x hx

/-- **The rule for `cj` is rule `i`**: nothing before `i` is `cj`'s rule and rule `i` is, so the model's
`rules.find?` is `some l[i]` (the hypothesis of the base's `run_km` and `run_cb`). -/
theorem find?_some_of_prefix (h : ∀ rl ∈ l.take i, rl.ctor ≠ cj) (hi : i < l.length) (heq : l[i].ctor = cj) :
    l.find? (fun r' => r'.ctor == cj) = some l[i] := by
  refine scan_found (ConLecheX86.Prove.F7.IotaRec.find?_eq_none_of_forall ?_) hi (by simpa only [beq_iff_eq] using heq)
  intro x hx
  simpa only [beq_eq_false_iff_ne, ne_eq] using h x hx

end Bridge

section RuleFields

variable {ws : List (BitVec 64)} {lim r : Nat} {rl : RecRuleH}

end RuleFields

section FireCount

variable {ws : List (BitVec 64)} {lim f : Nat} {rl : RecRuleH} {L : List Handle}

/-- The base's `fireAddr` at a nonzero offset is the area's base plus `8 * f`. -/
theorem fireAddr_pos (base : BitVec 64) (hf : f ≠ 0) :
    ConLecheX86.Prove.F7.IotaRec.fireAddr base f = base + BitVec.ofNat 64 (8 * f) := by simp [ConLecheX86.Prove.F7.IotaRec.fireAddr, hf]

end FireCount

section CtorLps

variable {ws : List (BitVec 64)} {lim o : Nat} {cvj : CValH} {cnP nF : Nat} {induct : Handle}

end CtorLps

section Bounds

variable {ws : List (BitVec 64)} {lim r : Nat} {rl : RecRuleH}

end Bounds

section RecRules

variable {ws : List (BitVec 64)} {lim o : Nat} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH}

/-- Rule `i` of a recursor record sits at word `rulesOff ws o + 2 * i`. -/
theorem recAt_rule (h : CRecOK ws lim o (.recInfo cv mI rP isK rules)) (i : Nat) (hi : i < rules.length) :
    RuleAt ws lim (ConLecheX86.Prove.F7.IotaRec.rulesOff ws o + 2 * i) rules[i] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hr⟩ := h
  exact hr i hi

end RecRules

section ArgsLive

/-- The children of a live `app` node lie below it and are live. -/
theorem app_kids_live {st : Store} (hwf : st.WF2) {h f a : Handle}
    (hv : st.viewE? h = some (.app f a)) : f < h ∧ a < h ∧ LiveE st f ∧ LiveE st a := by
  have hn := viewE?_some.mp hv
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hn
  have hd := hwf.decodes h ent hent
  rw [hnode] at hd
  simp only [Store.Decodes] at hd
  rw [Store.decodeE, hv] at hd
  dsimp only at hd
  split at hd
  · rename_i hf
    split at hd
    · rename_i ha
      obtain ⟨hfs, has⟩ := isSome_opt2 hd
      obtain ⟨vf, hvf⟩ := live_of_decodeE hfs
      obtain ⟨va, hva⟩ := live_of_decodeE has
      refine ⟨hf, ha, ?_, ?_⟩
      · show (st.viewE? f).isSome = true
        rw [viewE?_some.mpr hvf]; rfl
      · show (st.viewE? a).isSome = true
        rw [viewE?_some.mpr hva]; rfl
    · simp at hd
  · simp at hd

/-- **Every argument of a spine is live**: `appArgsAccS` pushes only the second child of an `app` node. -/
theorem appArgs_live {st : Store} (hwf : st.WF2) :
    ∀ {h : Handle} {acc L : List Handle}, Red.appArgsAccS st h acc = some L →
      (∀ v ∈ acc, LiveE st v) → ∀ v ∈ L, LiveE st v := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc L hr hacc
    rw [Red.appArgsAccS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      by_cases happ : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := happ
        simp only at hr
        split at hr
        · rename_i hf
          refine ih f hf hr ?_
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact (app_kids_live hwf hv).2.2.2
          · exact hacc w hw
        · cases hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a h => happ ⟨f, a, h⟩
        have hLa : L = acc := by
          cases v <;> first | exact (hna _ _ rfl).elim | (simp only [Option.some.injEq] at hr; exact hr.symm)
        rw [hLa]; exact hacc

end ArgsLive

section CtorArea

theorem crecAt_area {en : EnvImg} {c : CInfoH} {rax rdx : BitVec 64} (h : CRecAt en c rax rdx) :
    ∃ ws lim o, ConLecheX86.Prove.F7.IotaRec.RecArea en rdx ws lim ∧ rax = rdx + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c := by
  obtain ⟨o, h | h⟩ := h
  · exact ⟨en.ews, en.et, o, Or.inl ⟨h.2.1, rfl, rfl⟩, by rw [h.2.1]; exact h.1, h.2.2⟩
  · exact ⟨en.rws, en.rt, o, Or.inr ⟨h.2.1, rfl, rfl⟩, by rw [h.2.1]; exact h.1, h.2.2⟩

end CtorArea

end ConLecheX86.F2.Prove.F7.IotaRec
