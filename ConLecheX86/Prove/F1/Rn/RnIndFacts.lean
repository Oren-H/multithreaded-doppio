import ConLecheX86.Prove.F1.Rn.Seg
import ConLecheX86.Prove.F1.Rn.RecView

open Kraken.X64

open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1.PgView ConLecheX86.Prove.F1.PgLine ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.Rn.RnInd

/-- The three buffers: LISTBUF, INDBUF, RULEBUF. -/
inductive Ar where
  | L | I | R
  deriving DecidableEq

/-- The words of the three buffers. -/
structure Arr where
  L : List (BitVec 64)
  I : List (BitVec 64)
  R : List (BitVec 64)

def Arr.get (A : Arr) : Ar → List (BitVec 64)
  | .L => A.L
  | .I => A.I
  | .R => A.R

def Arr.put (A : Arr) (a : Ar) (W : List (BitVec 64)) : Arr :=
  match a with
  | .L => { A with L := W }
  | .I => { A with I := W }
  | .R => { A with R := W }

theorem Arr.get_put_self (A : Arr) (a : Ar) (W : List (BitVec 64)) : (A.put a W).get a = W := by cases a <;> rfl

theorem Arr.get_put_ne (A : Arr) {a b : Ar} (h : b ≠ a) (W : List (BitVec 64)) : (A.put a W).get b = A.get b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

/-- What a call fixes: the buffers' addresses and words before it, the word offsets and the numbers of the TYPE, CTOR and
REC blocks, the tables of the names and of the expressions. -/
structure Cx where
  lb : BitVec 64
  ib : BitVec 64
  rb : BitVec 64
  W : Arr
  o : Nat
  oc : Nat
  or : Nat
  nt : Nat
  nc : Nat
  nr : Nat
  Tn : List (BitVec 32)
  Te : List (BitVec 32)

/-- A place that `rn_ind` replaces: a list of numbers; the name word or (`e`) the type word of a TYPE, CTOR or REC block;
the `induct` word of a CTOR block; the constructor word or (`e`) the right side of a rule. -/
inductive Slot where
  | l (f : IndField)
  | ty (i : Nat) (e : Bool)
  | ci (c : Nat)
  | ct (c : Nat) (e : Bool)
  | rc (r : Nat) (e : Bool)
  | ru (r u : Nat) (e : Bool)
  deriving DecidableEq

namespace Slot

/-- The buffer of a place. -/
def ar : Slot → Ar
  | .l _ => .L
  | .ru _ _ _ => .R
  | _ => .I

/-- The first word of a place. -/
def start (x : Cx) : Slot → Nat
  | .l f => f.off x.W.I x.lb x.o x.oc x.or
  | .ty i e => x.o + 20 * i + (if e then 14 else 10)
  | .ci c => x.oc + 10 * c + 2
  | .ct c e => x.oc + 10 * c + (if e then 9 else 6)
  | .rc r e => x.or + 15 * r + (if e then 14 else 7)
  | .ru r u e => indRulesOff x.W.I x.rb x.or r + 4 * u + (if e then 3 else 1)

/-- The number of words of a place. -/
def num (x : Cx) : Slot → Nat
  | .l f => f.len x.W.I x.o x.oc x.or
  | _ => 1

/-- The kind of the numbers at a place: 1 names, 3 expressions. -/
def kd : Slot → Nat
  | .ty _ true | .ct _ true | .rc _ true | .ru _ _ true => 3
  | _ => 1

def ok (x : Cx) : Slot → Prop
  | .l f => f.ok x.nt x.nc x.nr
  | .ty i _ => i < x.nt
  | .ci c => c < x.nc ∧ (wn x.W.I (x.oc + 10 * c)).testBit 1 = true
  | .ct c _ => c < x.nc
  | .rc r _ => r < x.nr
  | .ru r u _ => r < x.nr ∧ u < indRulesCnt x.W.I x.or r

/-- Word `j` of buffer `a` belongs to the place. -/
def cov (x : Cx) (s : Slot) (a : Ar) (j : Nat) : Prop := s.ar = a ∧ IndWin (s.start x) (s.num x) j

end Slot

/-- The table of a kind (1 names, else expressions). -/
def Cx.tb (x : Cx) (k : Nat) : List (BitVec 32) := if k = 1 then x.Tn else x.Te

/-- **The facts of the buffers before the call**: the places lie apart and inside the buffers, the pointers of the lists
and of the rules point to their places. -/
structure Good (x : Cx) : Prop where
  apart : IndApart x.W.I x.lb x.rb x.o x.oc x.or x.nt x.nc x.nr
  inb : ∀ s : Slot, s.ok x → s.start x + s.num x ≤ (x.W.get s.ar).length
  len : ∀ a, (x.W.get a).length < 2 ^ 61
  ptr : ∀ f : IndField, f.ok x.nt x.nc x.nr →
    x.W.I.getD (f.q x.o x.oc x.or) 0#64 = x.lb + BitVec.ofNat 64 (8 * f.off x.W.I x.lb x.o x.oc x.or)
  rptr : ∀ r, r < x.nr → x.W.I.getD (x.or + 15 * r + 12) 0#64 =
    x.rb + BitVec.ofNat 64 (8 * indRulesOff x.W.I x.rb x.or r)
  bty : x.o + 20 * x.nt ≤ x.W.I.length
  bct : x.oc + 10 * x.nc ≤ x.W.I.length
  brc : x.or + 15 * x.nr ≤ x.W.I.length

theorem Slot.apart {x : Cx} (A : IndApart x.W.I x.lb x.rb x.o x.oc x.or x.nt x.nc x.nr) {s s' : Slot} (hs : s.ok x)
    (hs' : s'.ok x) (hne : s ≠ s') {a : Ar} {j : Nat} (h : s.cov x a j) (h' : s'.cov x a j) : False := by
  obtain ⟨ha, hw⟩ := h
  obtain ⟨ha', hw'⟩ := h'
  subst ha
  have htc := A.tc j
  have htr := A.tr j
  have hcr := A.cr j
  cases s with
  | l f =>
    cases s' with
    | l f' => exact A.lists f f' hs hs' (fun e => hne (by rw [e])) j hw hw'
    | _ => cases ha'
  | ru r u e =>
    cases s' with
    | ru r' u' e' =>
      obtain ⟨hr, hu⟩ := hs
      obtain ⟨hr', hu'⟩ := hs'
      simp only [Slot.start, Slot.num, IndWin] at hw hw'
      by_cases hrr : r = r'
      · subst hrr
        refine hne ?_
        have : u = u' ∧ e = e' := by
          cases e <;> cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw hw' <;>
            first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
        rw [this.1, this.2]
      · refine A.rules r r' hr hr' hrr j ?_ ?_ <;> unfold IndWin
        · cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> omega
        · cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw' <;> omega
    | _ => cases ha'
  | ty i e =>
    cases s' with
    | l f' => cases ha'
    | ru r' u' e' => cases ha'
    | ty i' e' =>
      simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hw' hs hs'
      refine hne ?_
      have : i = i' ∧ e = e' := by
        cases e <;> cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw hw' <;>
          first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
      rw [this.1, this.2]
    | ci c' =>
      simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hw' hs hs' htc
      cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> exact htc (by omega) (by omega)
    | ct c' e' =>
      simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hw' hs hs' htc
      cases e <;> cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw hw' <;>
        exact htc (by omega) (by omega)
    | rc r' e' =>
      simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hw' hs hs' htr
      cases e <;> cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw hw' <;>
        exact htr (by omega) (by omega)
  | ci c =>
    cases s' with
    | l f' => cases ha'
    | ru r' u' e' => cases ha'
    | ty i' e' =>
      simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hw' hs hs' htc
      cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw' <;> exact htc (by omega) (by omega)
    | ci c' =>
      simp only [Slot.start, Slot.num, IndWin] at hw hw'
      exact hne (by rw [show c = c' by omega])
    | ct c' e' =>
      simp only [Slot.start, Slot.num, IndWin] at hw hw'
      cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw' <;> omega
    | rc r' e' =>
      simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hw' hs hs' hcr
      cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw' <;> exact hcr (by omega) (by omega)
  | ct c e =>
    cases s' with
    | l f' => cases ha'
    | ru r' u' e' => cases ha'
    | ty i' e' =>
      simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hw' hs hs' htc
      cases e <;> cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw hw' <;>
        exact htc (by omega) (by omega)
    | ci c' =>
      simp only [Slot.start, Slot.num, IndWin] at hw hw'
      cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> omega
    | ct c' e' =>
      simp only [Slot.start, Slot.num, IndWin] at hw hw'
      refine hne ?_
      have : c = c' ∧ e = e' := by
        cases e <;> cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw hw' <;>
          first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
      rw [this.1, this.2]
    | rc r' e' =>
      simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hw' hs hs' hcr
      cases e <;> cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw hw' <;>
        exact hcr (by omega) (by omega)
  | rc r e =>
    cases s' with
    | l f' => cases ha'
    | ru r' u' e' => cases ha'
    | ty i' e' =>
      simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hw' hs hs' htr
      cases e <;> cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw hw' <;>
        exact htr (by omega) (by omega)
    | ci c' =>
      simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hw' hs hs' hcr
      cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> exact hcr (by omega) (by omega)
    | ct c' e' =>
      simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hw' hs hs' hcr
      cases e <;> cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw hw' <;>
        exact hcr (by omega) (by omega)
    | rc r' e' =>
      simp only [Slot.start, Slot.num, IndWin] at hw hw'
      refine hne ?_
      have : r = r' ∧ e = e' := by
        cases e <;> cases e' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw hw' <;>
          first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
      rw [this.1, this.2]

/-- **The buffers with the places in `D` replaced.** -/
structure St (x : Cx) (D : Slot → Prop) (V : Arr) : Prop where
  len : ∀ a, (V.get a).length = (x.W.get a).length
  rep : ∀ s, D s → ∀ j, IndWin (s.start x) (s.num x) j →
    (V.get s.ar).getD j 0#64 = wordOf (x.tb s.kd) ((x.W.get s.ar).getD j 0#64)
  keep : ∀ a j, (∀ s, D s → ¬ s.cov x a j) → (V.get a).getD j 0#64 = (x.W.get a).getD j 0#64

theorem St.start (x : Cx) : St x (fun _ => False) x.W :=
  ⟨fun _ => rfl, fun _ h => h.elim, fun _ _ _ => rfl⟩

theorem St.congr {x : Cx} {D D' : Slot → Prop} {V : Arr} (h : St x D V) (e : ∀ s, D s ↔ D' s) : St x D' V :=
  ⟨h.len, fun s hs => h.rep s ((e s).2 hs), fun a j hc => h.keep a j (fun s hs => hc s ((e s).1 hs))⟩

/-- **One call of `rn_ids`**: the place `s` is replaced too. -/
theorem St.step {x : Cx} {D : Slot → Prop} {V : Arr} (h : St x D V) (G : Good x) (hD : ∀ s, D s → s.ok x) {s : Slot}
    (hs : s.ok x) (hn : ¬ D s) :
    St x (fun s' => D s' ∨ s' = s) (V.put s.ar (segOut (x.tb s.kd) (V.get s.ar) (s.start x) (s.num x))) := by
  have hb : s.start x + s.num x ≤ (V.get s.ar).length := by rw [h.len]; exact G.inb s hs
  have hap : ∀ s', D s' → ∀ a j, s'.cov x a j → s.cov x a j → False := fun s' hs' a j h1 h2 =>
    Slot.apart G.apart (hD s' hs') hs (fun e => hn (e ▸ hs')) h1 h2
  refine ⟨fun a => ?_, fun s' hs' j hj => ?_, fun a j hc => ?_⟩
  · by_cases ha : a = s.ar
    · subst ha; rw [Arr.get_put_self, segOut_length hb]; exact h.len _
    · rw [Arr.get_put_ne _ ha]; exact h.len a
  · rcases hs' with hs' | rfl
    · by_cases ha : s'.ar = s.ar
      · rw [ha, Arr.get_put_self, segOut_getD hb, ite_eq_right (show ¬ (s.start x ≤ j ∧ j < s.start x + s.num x) from
          fun hw => hap s' hs' s.ar j ⟨ha, hj⟩ ⟨rfl, hw⟩), ← ha]
        exact h.rep s' hs' j hj
      · rw [Arr.get_put_ne _ ha]; exact h.rep s' hs' j hj
    · rw [Arr.get_put_self, segOut_getD hb, ite_eq_left (show s'.start x ≤ j ∧ j < s'.start x + s'.num x from hj), h.keep]
      exact fun s'' hs'' hc => hap s'' hs'' s'.ar j hc ⟨rfl, hj⟩
  · by_cases ha : a = s.ar
    · subst ha
      rw [Arr.get_put_self, segOut_getD hb, ite_eq_right (show ¬ (s.start x ≤ j ∧ j < s.start x + s.num x) from
        fun hw => hc s (Or.inr rfl) ⟨rfl, hw⟩)]
      exact h.keep _ j (fun s' hs' => hc s' (Or.inl hs'))
    · rw [Arr.get_put_ne _ ha]
      exact h.keep a j (fun s' hs' => hc s' (Or.inl hs'))

/-! ## The words that no place covers -/

section Keep

variable {x : Cx} {D : Slot → Prop} {V : Arr}

/-- A word of a TYPE block that is not a number stays. -/
theorem St.keep_ty (h : St x D V) (G : Good x) (hD : ∀ s, D s → s.ok x) {i f : Nat} (hi : i < x.nt) (hf : f < 20)
    (h1 : f ≠ 10) (h2 : f ≠ 14) : V.I.getD (x.o + 20 * i + f) 0#64 = x.W.I.getD (x.o + 20 * i + f) 0#64 := by
  refine h.keep .I _ (fun s hs hc => ?_)
  have hok := hD s hs
  obtain ⟨ha, hw⟩ := hc
  have htc := G.apart.tc (x.o + 20 * i + f)
  have htr := G.apart.tr (x.o + 20 * i + f)
  cases s with
  | l f => cases ha
  | ru r u e => cases ha
  | ty i' e =>
    simp only [Slot.start, Slot.num, IndWin] at hw
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> omega
  | ci c =>
    simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hok htc
    exact htc (by omega) (by omega)
  | ct c e =>
    simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hok htc
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> exact htc (by omega) (by omega)
  | rc r e =>
    simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hok htr
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> exact htr (by omega) (by omega)

/-- A word of a CTOR block that is not a number stays; so does the `induct` word when its seen bit is clear. -/
theorem St.keep_ct (h : St x D V) (G : Good x) (hD : ∀ s, D s → s.ok x) {c f : Nat} (hc : c < x.nc) (hf : f < 10)
    (h1 : f ≠ 6) (h2 : f ≠ 9) (h3 : f = 2 → ¬ (wn x.W.I (x.oc + 10 * c)).testBit 1 = true) :
    V.I.getD (x.oc + 10 * c + f) 0#64 = x.W.I.getD (x.oc + 10 * c + f) 0#64 := by
  refine h.keep .I _ (fun s hs hcv => ?_)
  have hok := hD s hs
  obtain ⟨ha, hw⟩ := hcv
  have htc := G.apart.tc (x.oc + 10 * c + f)
  have hcr := G.apart.cr (x.oc + 10 * c + f)
  cases s with
  | l f => cases ha
  | ru r u e => cases ha
  | ty i' e =>
    simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hok htc
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> exact htc (by omega) (by omega)
  | ci c' =>
    simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hok
    have e1 : c' = c := by omega
    have e2 : f = 2 := by omega
    subst e1
    exact h3 e2 hok.2
  | ct c' e =>
    simp only [Slot.start, Slot.num, IndWin] at hw
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> omega
  | rc r e =>
    simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hok hcr
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> exact hcr (by omega) (by omega)

/-- A word of a REC block that is not a number stays. -/
theorem St.keep_rc (h : St x D V) (G : Good x) (hD : ∀ s, D s → s.ok x) {r f : Nat} (hr : r < x.nr) (hf : f < 15)
    (h1 : f ≠ 7) (h2 : f ≠ 14) : V.I.getD (x.or + 15 * r + f) 0#64 = x.W.I.getD (x.or + 15 * r + f) 0#64 := by
  refine h.keep .I _ (fun s hs hc => ?_)
  have hok := hD s hs
  obtain ⟨ha, hw⟩ := hc
  have htr := G.apart.tr (x.or + 15 * r + f)
  have hcr := G.apart.cr (x.or + 15 * r + f)
  cases s with
  | l f => cases ha
  | ru r u e => cases ha
  | ty i' e =>
    simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hok htr
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> exact htr (by omega) (by omega)
  | ci c =>
    simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hok hcr
    exact hcr (by omega) (by omega)
  | ct c e =>
    simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hok hcr
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> exact hcr (by omega) (by omega)
  | rc r' e =>
    simp only [Slot.start, Slot.num, IndWin] at hw
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> omega

/-- The field count of a rule stays. -/
theorem St.keep_ru (h : St x D V) (G : Good x) (hD : ∀ s, D s → s.ok x) {r u : Nat} (hr : r < x.nr)
    (hu : u < indRulesCnt x.W.I x.or r) :
    V.R.getD (indRulesOff x.W.I x.rb x.or r + 4 * u + 2) 0#64 =
      x.W.R.getD (indRulesOff x.W.I x.rb x.or r + 4 * u + 2) 0#64 := by
  refine h.keep .R _ (fun s hs hc => ?_)
  have hok := hD s hs
  obtain ⟨ha, hw⟩ := hc
  cases s with
  | ru r' u' e =>
    simp only [Slot.start, Slot.num, IndWin, Slot.ok] at hw hok
    by_cases hrr : r = r'
    · subst hrr
      cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> omega
    · refine G.apart.rules r r' hr hok.1 hrr (indRulesOff x.W.I x.rb x.or r + 4 * u + 2) ?_ ?_ <;> unfold IndWin
      · omega
      · cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw <;> omega
  | _ => cases ha

/-- The pointer and the count of a list stay. -/
theorem St.keep_q (h : St x D V) (G : Good x) (hD : ∀ s, D s → s.ok x) {f : IndField} (hf : f.ok x.nt x.nc x.nr) :
    V.I.getD (f.q x.o x.oc x.or) 0#64 = x.W.I.getD (f.q x.o x.oc x.or) 0#64 ∧
      V.I.getD (f.q x.o x.oc x.or + 1) 0#64 = x.W.I.getD (f.q x.o x.oc x.or + 1) 0#64 := by
  cases f with
  | tA i => exact ⟨h.keep_ty G hD (f := 1) hf (by omega) (by omega) (by omega),
      h.keep_ty G hD (f := 2) hf (by omega) (by omega) (by omega)⟩
  | tC i => exact ⟨h.keep_ty G hD (f := 3) hf (by omega) (by omega) (by omega),
      h.keep_ty G hD (f := 4) hf (by omega) (by omega) (by omega)⟩
  | tL i => exact ⟨h.keep_ty G hD (f := 8) hf (by omega) (by omega) (by omega),
      h.keep_ty G hD (f := 9) hf (by omega) (by omega) (by omega)⟩
  | cL c => exact ⟨h.keep_ct G hD (f := 4) hf (by omega) (by omega) (by omega) (by omega),
      h.keep_ct G hD (f := 5) hf (by omega) (by omega) (by omega) (by omega)⟩
  | rA r => exact ⟨h.keep_rc G hD (f := 1) hf (by omega) (by omega) (by omega),
      h.keep_rc G hD (f := 2) hf (by omega) (by omega) (by omega)⟩
  | rL r => exact ⟨h.keep_rc G hD (f := 5) hf (by omega) (by omega) (by omega),
      h.keep_rc G hD (f := 6) hf (by omega) (by omega) (by omega)⟩

end Keep

/-! ## The record with every place replaced -/

section Final

variable {x : Cx} {V : Arr} {m : RenMap}

structure Fin (x : Cx) (V : Arr) (m : RenMap) : Prop where
  good : Good x
  st : St x (fun s => s.ok x) V
  names : TabOK m.names x.Tn
  exprs : TabOK m.exprs x.Te

theorem Fin.word (F : Fin x V m) (s : Slot) (hs : s.ok x) (hn : s.num x = 1) :
    wn (V.get s.ar) (s.start x) =
      (if s.kd = 1 then m.names.word else m.exprs.word) (wn (x.W.get s.ar) (s.start x)) := by
  have h := F.st.rep s hs (s.start x) (by unfold IndWin; omega)
  show ((V.get s.ar).getD (s.start x) 0#64).toNat = _
  rw [h]
  unfold Cx.tb
  by_cases hk : s.kd = 1
  · rw [ite_eq_left hk, ite_eq_left hk]; exact F.names.word _
  · rw [ite_eq_right hk, ite_eq_right hk]; exact F.exprs.word _

theorem Fin.kty (F : Fin x V m) {i : Nat} (hi : i < x.nt) (f : Nat) (hf : f < 20) (h1 : f ≠ 10) (h2 : f ≠ 14) :
    V.I.getD (x.o + 20 * i + f) 0#64 = x.W.I.getD (x.o + 20 * i + f) 0#64 :=
  F.st.keep_ty F.good (fun _ h => h) hi hf h1 h2

theorem Fin.kct (F : Fin x V m) {c : Nat} (hc : c < x.nc) (f : Nat) (hf : f < 10) (h1 : f ≠ 6) (h2 : f ≠ 9)
    (h3 : f = 2 → ¬ (wn x.W.I (x.oc + 10 * c)).testBit 1 = true) :
    V.I.getD (x.oc + 10 * c + f) 0#64 = x.W.I.getD (x.oc + 10 * c + f) 0#64 :=
  F.st.keep_ct F.good (fun _ h => h) hc hf h1 h2 h3

theorem Fin.krc (F : Fin x V m) {r : Nat} (hr : r < x.nr) (f : Nat) (hf : f < 15) (h1 : f ≠ 7) (h2 : f ≠ 14) :
    V.I.getD (x.or + 15 * r + f) 0#64 = x.W.I.getD (x.or + 15 * r + f) 0#64 :=
  F.st.keep_rc F.good (fun _ h => h) hr hf h1 h2

/-- A list of numbers, renumbered. -/
theorem Fin.list (F : Fin x V m) (f : IndField) (hf : f.ok x.nt x.nc x.nr) {xs : List Nat}
    (h : ListAt rawR x.lb x.W.L (x.W.I.getD (f.q x.o x.oc x.or) 0#64) (x.W.I.getD (f.q x.o x.oc x.or + 1) 0#64) xs) :
    ListAt rawR x.lb V.L (V.I.getD (f.q x.o x.oc x.or) 0#64) (V.I.getD (f.q x.o x.oc x.or + 1) 0#64)
      (xs.map m.names.word) := by
  obtain ⟨e1, e2⟩ := F.st.keep_q F.good (fun _ h => h) hf
  obtain ⟨hc, off, hp, hle, hj⟩ := h
  have hlen : (V.L).length = (x.W.L).length := F.st.len .L
  have hL : (x.W.L).length < 2 ^ 61 := F.good.len .L
  have hoff : f.off x.W.I x.lb x.o x.oc x.or = off := by
    unfold IndField.off
    rw [hp, show x.lb + BitVec.ofNat 64 (8 * off) - x.lb = BitVec.ofNat 64 (8 * off) by
      rw [BitVec.add_comm]; exact BitVec.add_sub_cancel _ _, BitVec.toNat_ofNat]
    omega
  have hcnt : f.len x.W.I x.o x.oc x.or = xs.length := hc
  rw [e1, e2]
  refine ⟨by rw [hc, List.length_map], off, hp, by rw [List.length_map, hlen]; exact hle, fun j hj' => ?_⟩
  rw [List.length_map] at hj'
  have h0 := hj j hj'
  have hr := F.st.rep (.l f) hf (off + j) (by
    show IndWin (f.off x.W.I x.lb x.o x.oc x.or) (f.len x.W.I x.o x.oc x.or) (off + j)
    rw [hoff, hcnt]; unfold IndWin; omega)
  have hw : wn V.L (off + j) = m.names.word (wn x.W.L (off + j)) := by
    show ((V.get Ar.L).getD (off + j) 0#64).toNat = _
    rw [show V.get Ar.L = V.get (Slot.l f).ar from rfl, hr]
    exact F.names.word _
  simp only [rawR, Option.some.injEq] at h0 ⊢
  rw [List.getElem_map, h0, hw]

theorem Fin.below (F : Fin x V m) (f : IndField) (hf : f.ok x.nt x.nc x.nr) {b : BitVec 64} {n : Nat}
    (h : ∃ lo, Obj.ListIn b n 1 (x.W.I.getD (f.q x.o x.oc x.or) 0#64) (x.W.I.getD (f.q x.o x.oc x.or + 1) 0#64) lo) :
    ∃ lo, Obj.ListIn b n 1 (V.I.getD (f.q x.o x.oc x.or) 0#64) (V.I.getD (f.q x.o x.oc x.or + 1) 0#64) lo := by
  obtain ⟨e1, e2⟩ := F.st.keep_q F.good (fun _ h => h) hf
  rw [e1, e2]; exact h

/-- A TYPE block, renumbered. -/
theorem Fin.ty (F : Fin x V m) {i nL nI : Nat} (hi : i < x.nt) {t : IndTypeRec}
    (h : Obj.TyBlk ⟨x.lb, x.W.L, nL⟩ ⟨x.ib, x.W.I, nI⟩ (x.o + 20 * i) t) :
    Obj.TyBlk ⟨x.lb, V.L, nL⟩ ⟨x.ib, V.I, nI⟩ (x.o + 20 * i) (typeIds m.names.word m.exprs.word t) := by
  obtain ⟨h, b1, b3, b8⟩ := h
  have k := F.kty hi
  have wk : ∀ f, f < 20 → f ≠ 10 → f ≠ 14 → wn V.I (x.o + 20 * i + f) = wn x.W.I (x.o + 20 * i + f) :=
    fun f h1 h2 h3 => by show BitVec.toNat _ = BitVec.toNat _; rw [k f h1 h2 h3]
  refine ⟨?_, F.below (.tA i) hi b1, F.below (.tC i) hi b3, F.below (.tL i) hi b8⟩
  exact
    { flags := by have := wk 0 (by omega) (by omega) (by omega); rw [Nat.add_zero] at this; rw [this]; exact h.flags
      all := F.list (.tA i) hi h.all
      ctors := F.list (.tC i) hi h.ctors
      isRec := (wk 5 (by omega) (by omega) (by omega)).trans h.isRec
      isUnsafe := (wk 7 (by omega) (by omega) (by omega)).trans h.isUnsafe
      lps := F.list (.tL i) hi h.lps
      name := by
        have e := h.name
        have w : wn V.I (x.o + 20 * i + 10) = m.names.word (wn x.W.I (x.o + 20 * i + 10)) := F.word (.ty i false) hi rfl
        simp only [rawR, Option.some.injEq] at e ⊢
        rw [w, ← e]; rfl
      numIndices := (wk 11 (by omega) (by omega) (by omega)).trans h.numIndices
      numNested := (wk 12 (by omega) (by omega) (by omega)).trans h.numNested
      numParams := (wk 13 (by omega) (by omega) (by omega)).trans h.numParams
      type := by
        have e := h.type
        have w : wn V.I (x.o + 20 * i + 14) = m.exprs.word (wn x.W.I (x.o + 20 * i + 14)) := F.word (.ty i true) hi rfl
        simp only [rawR, Option.some.injEq] at e ⊢
        rw [w, ← e]; rfl
      isImpredicative := by rw [wk 15 (by omega) (by omega) (by omega)]; exact h.isImpredicative
      isK := by rw [wk 16 (by omega) (by omega) (by omega)]; exact h.isK
      hasProjections := by rw [wk 17 (by omega) (by omega) (by omega)]; exact h.hasProjections
      hasEta := by rw [wk 18 (by omega) (by omega) (by omega)]; exact h.hasEta
      hasLargeElim := by rw [wk 19 (by omega) (by omega) (by omega)]; exact h.hasLargeElim }

/-- A CTOR block, renumbered. -/
theorem Fin.ct (F : Fin x V m) {c nL nI : Nat} (hc : c < x.nc) {r : IndCtorRec}
    (h : Obj.CtBlk ⟨x.lb, x.W.L, nL⟩ ⟨x.ib, x.W.I, nI⟩ (x.oc + 10 * c) r) :
    Obj.CtBlk ⟨x.lb, V.L, nL⟩ ⟨x.ib, V.I, nI⟩ (x.oc + 10 * c) (ctorIds m.names.word m.exprs.word r) := by
  obtain ⟨h, b4⟩ := h
  have wk : ∀ f, f < 10 → f ≠ 6 → f ≠ 9 → f ≠ 2 → wn V.I (x.oc + 10 * c + f) = wn x.W.I (x.oc + 10 * c + f) :=
    fun f h1 h2 h3 h4 => by
      show BitVec.toNat _ = BitVec.toNat _; rw [F.kct hc f h1 h2 h3 (fun e => absurd e h4)]
  have w0 : wn V.I (x.oc + 10 * c) = wn x.W.I (x.oc + 10 * c) := by
    have := wk 0 (by omega) (by omega) (by omega) (by omega); rwa [Nat.add_zero] at this
  refine ⟨?_, F.below (.cL c) hc b4⟩
  exact
    { hasCidx := by rw [w0]; exact h.hasCidx
      hasInduct := by
        rw [w0, h.hasInduct]
        show r.induct.isSome = (r.induct.map m.names.word).isSome
        cases r.induct <;> rfl
      cidx := by rw [wk 1 (by omega) (by omega) (by omega) (by omega)]; exact h.cidx
      induct := by
        show OptIdAt rawR (wn V.I (x.oc + 10 * c + 2)) (r.induct.map m.names.word)
        have e := h.induct
        have b := h.hasInduct
        cases hr : r.induct with
        | none => exact trivial
        | some v =>
          rw [hr] at e b
          have w : wn V.I (x.oc + 10 * c + 2) = m.names.word (wn x.W.I (x.oc + 10 * c + 2)) := F.word (.ci c) ⟨hc, b⟩ rfl
          simp only [OptIdAt, Option.map_some, rawR, Option.some.injEq] at e ⊢
          rw [w, ← e]
      isUnsafe := (wk 3 (by omega) (by omega) (by omega) (by omega)).trans h.isUnsafe
      lps := F.list (.cL c) hc h.lps
      name := by
        have e := h.name
        have w : wn V.I (x.oc + 10 * c + 6) = m.names.word (wn x.W.I (x.oc + 10 * c + 6)) := F.word (.ct c false) hc rfl
        simp only [rawR, Option.some.injEq] at e ⊢
        rw [w, ← e]; rfl
      numFields := (wk 7 (by omega) (by omega) (by omega) (by omega)).trans h.numFields
      numParams := (wk 8 (by omega) (by omega) (by omega) (by omega)).trans h.numParams
      type := by
        have e := h.type
        have w : wn V.I (x.oc + 10 * c + 9) = m.exprs.word (wn x.W.I (x.oc + 10 * c + 9)) := F.word (.ct c true) hc rfl
        simp only [rawR, Option.some.injEq] at e ⊢
        rw [w, ← e]; rfl }

/-- A REC block with its rules, renumbered. -/
theorem Fin.rc (F : Fin x V m) {r nL nI nR : Nat} (hr : r < x.nr) (hnR : nR ≤ x.W.R.length) {rc : IndRecRec}
    (h : Obj.RcBlk ⟨x.lb, x.W.L, nL⟩ ⟨x.ib, x.W.I, nI⟩ ⟨x.rb, x.W.R, nR⟩ (x.or + 15 * r) rc) :
    Obj.RcBlk ⟨x.lb, V.L, nL⟩ ⟨x.ib, V.I, nI⟩ ⟨x.rb, V.R, nR⟩ (x.or + 15 * r)
      (recIds m.names.word m.exprs.word rc) := by
  obtain ⟨h, b1, b5, orr, hin, hcnt, hru⟩ := h
  have wk : ∀ f, f < 15 → f ≠ 7 → f ≠ 14 → wn V.I (x.or + 15 * r + f) = wn x.W.I (x.or + 15 * r + f) :=
    fun f h1 h2 h3 => by show BitVec.toNat _ = BitVec.toNat _; rw [F.krc hr f h1 h2 h3]
  refine ⟨?_, F.below (.rA r) hr b1, F.below (.rL r) hr b5, orr, ?_, ?_, ?_⟩
  · exact
      { all := F.list (.rA r) hr h.all
        isUnsafe := (wk 3 (by omega) (by omega) (by omega)).trans h.isUnsafe
        k := (wk 4 (by omega) (by omega) (by omega)).trans h.k
        lps := F.list (.rL r) hr h.lps
        name := by
          have e := h.name
          have w : wn V.I (x.or + 15 * r + 7) = m.names.word (wn x.W.I (x.or + 15 * r + 7)) := F.word (.rc r false) hr rfl
          simp only [rawR, Option.some.injEq] at e ⊢
          rw [w, ← e]; rfl
        numIndices := (wk 8 (by omega) (by omega) (by omega)).trans h.numIndices
        numMinors := (wk 9 (by omega) (by omega) (by omega)).trans h.numMinors
        numMotives := (wk 10 (by omega) (by omega) (by omega)).trans h.numMotives
        numParams := (wk 11 (by omega) (by omega) (by omega)).trans h.numParams
        type := by
          have e := h.type
          have w : wn V.I (x.or + 15 * r + 14) = m.exprs.word (wn x.W.I (x.or + 15 * r + 14)) := F.word (.rc r true) hr rfl
          simp only [rawR, Option.some.injEq] at e ⊢
          rw [w, ← e]; rfl }
  · show Obj.ListIn x.rb nR 4 (V.I.getD (x.or + 15 * r + 12) 0#64) (V.I.getD (x.or + 15 * r + 13) 0#64) orr
    rw [F.krc hr 12 (by omega) (by omega) (by omega), F.krc hr 13 (by omega) (by omega) (by omega)]
    exact hin
  · show wn V.I (x.or + 15 * r + 13) = (rc.rules.map (ruleIds m.names.word m.exprs.word)).length
    rw [wk 13 (by omega) (by omega) (by omega), List.length_map]; exact hcnt
  · intro u hu
    have hu' : u < rc.rules.length := by
      have : (rc.rules.map (ruleIds m.names.word m.exprs.word)).length = rc.rules.length := List.length_map _
      exact this ▸ hu
    obtain ⟨hp, hle⟩ := hin
    have hc13 : (x.W.I.getD (x.or + 15 * r + 13) 0#64).toNat = rc.rules.length := hcnt
    have hR : (x.W.R).length < 2 ^ 61 := F.good.len .R
    have hoff : indRulesOff x.W.I x.rb x.or r = orr := by
      unfold indRulesOff
      rw [show x.W.I.getD (x.or + 15 * r + 12) 0#64 = _ from hp,
        show x.rb + BitVec.ofNat 64 (8 * orr) - x.rb = BitVec.ofNat 64 (8 * orr) by
          rw [BitVec.add_comm]; exact BitVec.add_sub_cancel _ _, BitVec.toNat_ofNat]
      have : orr + 4 * (x.W.I.getD (x.or + 15 * r + 13) 0#64).toNat ≤ nR := hle
      omega
    have hcn : u < indRulesCnt x.W.I x.or r := by unfold indRulesCnt; rw [hc13]; exact hu'
    obtain ⟨e1, e2, e3⟩ := hru u hu'
    have w1 : wn V.R (indRulesOff x.W.I x.rb x.or r + 4 * u + 1) =
        m.names.word (wn x.W.R (indRulesOff x.W.I x.rb x.or r + 4 * u + 1)) := F.word (.ru r u false) ⟨hr, hcn⟩ rfl
    have w3 : wn V.R (indRulesOff x.W.I x.rb x.or r + 4 * u + 3) =
        m.exprs.word (wn x.W.R (indRulesOff x.W.I x.rb x.or r + 4 * u + 3)) := F.word (.ru r u true) ⟨hr, hcn⟩ rfl
    have w2 := F.st.keep_ru F.good (fun _ h => h) hr hcn
    rw [hoff] at w1 w2 w3
    have hu2 : u < (rc.rules.map (ruleIds m.names.word m.exprs.word)).length := hu
    show Obj.RuAt V.R (orr + 4 * u) ((rc.rules.map (ruleIds m.names.word m.exprs.word))[u]'hu2)
    rw [List.getElem_map]
    exact ⟨by rw [w1, e1]; rfl, by show BitVec.toNat _ = _; rw [w2]; exact e2, by rw [w3, e3]; rfl⟩

theorem Fin.apart (F : Fin x V m) : IndApart V.I x.lb x.rb x.o x.oc x.or x.nt x.nc x.nr := by
  have A := F.good.apart
  have e1 : ∀ s : IndField, s.ok x.nt x.nc x.nr → s.off V.I x.lb x.o x.oc x.or = s.off x.W.I x.lb x.o x.oc x.or :=
    fun s hs => by unfold IndField.off; rw [(F.st.keep_q F.good (fun _ h => h) hs).1]
  have e2 : ∀ s : IndField, s.ok x.nt x.nc x.nr → s.len V.I x.o x.oc x.or = s.len x.W.I x.o x.oc x.or :=
    fun s hs => by unfold IndField.len; rw [(F.st.keep_q F.good (fun _ h => h) hs).2]
  have e3 : ∀ r, r < x.nr → indRulesOff V.I x.rb x.or r = indRulesOff x.W.I x.rb x.or r := fun r hr => by
    unfold indRulesOff; rw [F.krc hr 12 (by omega) (by omega) (by omega)]
  have e4 : ∀ r, r < x.nr → indRulesCnt V.I x.or r = indRulesCnt x.W.I x.or r := fun r hr => by
    unfold indRulesCnt; rw [F.krc hr 13 (by omega) (by omega) (by omega)]
  refine ⟨A.tc, A.tr, A.cr, fun s s' hs hs' hne j => ?_, fun r r' hr hr' hne j => ?_⟩
  · rw [e1 s hs, e2 s hs, e1 s' hs', e2 s' hs']; exact A.lists s s' hs hs' hne j
  · rw [e3 r hr, e4 r hr, e3 r' hr', e4 r' hr']; exact A.rules r r' hr hr' hne j

end Final

/-- The context of a call on the image `wi` whose blocks start at the word offsets `ot`, `oc`, `oR`. -/
def cxOf (wi : LImg) (ot oc oR nt nc nr : Nat) (T : TabImg) : Cx :=
  ⟨wi.c.LA.b, wi.c.IA.b, wi.c.RA.b, ⟨wi.c.LA.W, wi.c.IA.W, wi.c.RA.W⟩, ot, oc, oR, nt, nc, nr, T.names, T.exprs⟩

/-- LREC's words 2 to 7: the three block lists. -/
structure LrAt (lr : List (BitVec 64)) (ib : BitVec 64) (ot oc oR nt nc nr : Nat) : Prop where
  len : lr.length = 12
  w2 : lr.getD 2 0#64 = ib + BitVec.ofNat 64 (8 * ot)
  w3 : (lr.getD 3 0#64).toNat = nt
  w4 : lr.getD 4 0#64 = ib + BitVec.ofNat 64 (8 * oc)
  w5 : (lr.getD 5 0#64).toNat = nc
  w6 : lr.getD 6 0#64 = ib + BitVec.ofNat 64 (8 * oR)
  w7 : (lr.getD 7 0#64).toNat = nr

structure Blks (c : Obj.Cells) (ot oc oR : Nat) (ts : List IndTypeRec) (cs : List IndCtorRec) (rs : List IndRecRec) :
    Prop where
  bty : ot + 20 * ts.length ≤ c.IA.n
  bct : oc + 10 * cs.length ≤ c.IA.n
  brc : oR + 15 * rs.length ≤ c.IA.n
  ty : ∀ i (hi : i < ts.length), Obj.TyBlk c.LA c.IA (ot + 20 * i) ts[i]
  ct : ∀ i (hi : i < cs.length), Obj.CtBlk c.LA c.IA (oc + 10 * i) cs[i]
  rc : ∀ i (hi : i < rs.length), Obj.RcBlk c.LA c.IA c.RA (oR + 15 * i) rs[i]

theorem off_eq {b p : BitVec 64} {o : Nat} (h : p = b + BitVec.ofNat 64 (8 * o)) (ho : 8 * o < 2 ^ 64) :
    (p - b).toNat / 8 = o := by
  rw [h, show b + BitVec.ofNat 64 (8 * o) - b = BitVec.ofNat 64 (8 * o) by
    rw [BitVec.add_comm]; exact BitVec.add_sub_cancel _ _, BitVec.toNat_ofNat]
  omega

theorem lr8 (lr : List (BitVec 64)) {j : Nat} (h1 : j ≠ 1) (h8 : j < 8) :
    ((lr.set 1 0#64).take 8).getD j 0#64 = lr.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h8, ite_true, List.getElem?_set_ne (Ne.symm h1)]

theorem good_of {wi : LImg} {ts : List IndTypeRec} {cs : List IndCtorRec} {rs : List IndRecRec}
    (h : PgLine.IndAt wi wi.lr ts cs rs) (hok : wi.c.OK) (T : TabImg) :
    ∃ ot oc oR, LrAt wi.lr wi.c.IA.b ot oc oR ts.length cs.length rs.length ∧ Blks wi.c ot oc oR ts cs rs ∧
      Good (cxOf wi ot oc oR ts.length cs.length rs.length T) := by
  obtain ⟨hl, hrec, hap⟩ := h
  rw [Obj.IndLRec_def] at hrec
  obtain ⟨ts', cs', rs', hd, -, -, -, ⟨ot, lt, ct, bt⟩, ⟨oc, lc, cc, bc⟩, ⟨oR, lr, cr, br⟩⟩ := hrec
  cases hd
  have A := hap ts cs rs rfl ot oc oR lt lc lr
  obtain ⟨⟨hLn, hLb⟩, ⟨hIn, hIb⟩, ⟨hRn, hRb⟩⟩ := hok
  obtain ⟨p2, b2⟩ := lt
  obtain ⟨p4, b4⟩ := lc
  obtain ⟨p6, b6⟩ := lr
  have c3 : (((wi.lr.set 1 0#64).take 8).getD 3 0#64).toNat = ts.length := ct
  have c5 : (((wi.lr.set 1 0#64).take 8).getD 5 0#64).toNat = cs.length := cc
  have c7 : (((wi.lr.set 1 0#64).take 8).getD 7 0#64).toNat = rs.length := cr
  rw [c3] at b2
  rw [c5] at b4
  rw [c7] at b6
  rw [lr8 _ (by omega) (by omega)] at p2 p4 p6 c3 c5 c7
  have hq : ∀ f : IndField, f.ok ts.length cs.length rs.length →
      ∃ lo, Obj.ListIn wi.c.LA.b wi.c.LA.n 1 (wi.c.IA.W.getD (f.q ot oc oR) 0#64)
        (wi.c.IA.W.getD (f.q ot oc oR + 1) 0#64) lo := by
    intro f hf
    cases f with
    | tA i => exact (bt i hf).2.1
    | tC i => exact (bt i hf).2.2.1
    | tL i => exact (bt i hf).2.2.2
    | cL c => exact (bc c hf).2
    | rA r => exact (br r hf).2.1
    | rL r => exact (br r hf).2.2.1
  have hlist : ∀ f : IndField, f.ok ts.length cs.length rs.length →
      wi.c.IA.W.getD (f.q ot oc oR) 0#64 = wi.c.LA.b + BitVec.ofNat 64 (8 * f.off wi.c.IA.W wi.c.LA.b ot oc oR) ∧
        f.off wi.c.IA.W wi.c.LA.b ot oc oR + f.len wi.c.IA.W ot oc oR ≤ wi.c.LA.W.length := by
    intro f hf
    obtain ⟨lo, hp, hle⟩ := hq f hf
    have e : f.off wi.c.IA.W wi.c.LA.b ot oc oR = lo := off_eq hp (by omega)
    rw [e]
    refine ⟨hp, ?_⟩
    unfold IndField.len
    omega
  have hrules : ∀ r, r < rs.length →
      wi.c.IA.W.getD (oR + 15 * r + 12) 0#64 =
          wi.c.RA.b + BitVec.ofNat 64 (8 * indRulesOff wi.c.IA.W wi.c.RA.b oR r) ∧
        indRulesOff wi.c.IA.W wi.c.RA.b oR r + 4 * indRulesCnt wi.c.IA.W oR r ≤ wi.c.RA.W.length := by
    intro r hr
    obtain ⟨-, -, -, orr, ⟨hp, hle⟩, -, -⟩ := br r hr
    have e : indRulesOff wi.c.IA.W wi.c.RA.b oR r = orr := off_eq hp (by omega)
    rw [e]
    refine ⟨hp, ?_⟩
    unfold indRulesCnt
    omega
  refine ⟨ot, oc, oR, ⟨hl, p2, c3, p4, c5, p6, c7⟩, ⟨b2, b4, b6, bt, bc, br⟩, ?_⟩
  refine ⟨A, fun s hs => ?_, fun a => ?_, fun f hf => (hlist f hf).1, fun r hr => (hrules r hr).1, ?_, ?_, ?_⟩
  · cases s with
    | l f => exact (hlist f hs).2
    | ty i e =>
      have hi : i < ts.length := hs
      show ot + 20 * i + (if e then 14 else 10) + 1 ≤ wi.c.IA.W.length
      cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
    | ci c =>
      have hi : c < cs.length := hs.1
      show oc + 10 * c + 2 + 1 ≤ wi.c.IA.W.length
      omega
    | ct c e =>
      have hi : c < cs.length := hs
      show oc + 10 * c + (if e then 9 else 6) + 1 ≤ wi.c.IA.W.length
      cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
    | rc r e =>
      have hi : r < rs.length := hs
      show oR + 15 * r + (if e then 14 else 7) + 1 ≤ wi.c.IA.W.length
      cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
    | ru r u e =>
      obtain ⟨hr, hu⟩ := hs
      have hr' : r < rs.length := hr
      have hu' : u < indRulesCnt wi.c.IA.W oR r := hu
      have := (hrules r hr').2
      show indRulesOff wi.c.IA.W wi.c.RA.b oR r + 4 * u + (if e then 3 else 1) + 1 ≤ wi.c.RA.W.length
      cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  · cases a
    · show wi.c.LA.W.length < 2 ^ 61; omega
    · show wi.c.IA.W.length < 2 ^ 61; omega
    · show wi.c.RA.W.length < 2 ^ 61; omega
  · show ot + 20 * ts.length ≤ wi.c.IA.W.length; omega
  · show oc + 10 * cs.length ≤ wi.c.IA.W.length; omega
  · show oR + 15 * rs.length ≤ wi.c.IA.W.length; omega

/-- **The record after the call**: with every place replaced, the image stands for the renumbered record. -/
theorem recAt_of {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {ts : List IndTypeRec} {cs : List IndCtorRec}
    {rs : List IndRecRec} {idx : Option (IdxKey × Nat)} {T : TabImg} {m : RenMap} {ot oc oR : Nat} {V : Arr}
    (h : RecAt base L wi (.decl (.ind ts cs rs)) idx) (hl : LrAt wi.lr wi.c.IA.b ot oc oR ts.length cs.length rs.length)
    (hb : Blks wi.c ot oc oR ts cs rs) (F : Fin (cxOf wi ot oc oR ts.length cs.length rs.length T) V m) :
    RecAt base L (rewords wi wi.lr V.L V.I V.R) (renPl m (.decl (.ind ts cs rs))) idx ∧
      Reworded wi (rewords wi wi.lr V.L V.I V.R) := by
  have eL : V.L.length = wi.c.LA.W.length := F.st.len .L
  have eI : V.I.length = wi.c.IA.W.length := F.st.len .I
  have eR : V.R.length = wi.c.RA.W.length := F.st.len .R
  obtain ⟨⟨hLn, hLb⟩, ⟨hIn, hIb⟩, ⟨hRn, hRb⟩⟩ := h.ok
  have htl : (ts.map (typeIds m.names.word m.exprs.word)).length = ts.length := List.length_map _
  have hcl : (cs.map (ctorIds m.names.word m.exprs.word)).length = cs.length := List.length_map _
  have hrl : (rs.map (recIds m.names.word m.exprs.word)).length = rs.length := List.length_map _
  refine ⟨⟨?_, h.word1, ?_, ?_, h.len, ?_⟩, ⟨rfl, rfl, eL, eI, eR⟩⟩
  · obtain ⟨h0, hlen, -, -⟩ := h.words
    refine ⟨h0, hlen, ?_, ?_⟩
    · rw [Obj.IndLRec_def]
      refine ⟨_, _, _, rfl, ?_, ?_, ?_, ⟨ot, ?_, ?_, ?_⟩, ⟨oc, ?_, ?_, ?_⟩, ⟨oR, ?_, ?_, ?_⟩⟩
      · show ((wi.lr.set 1 0#64).take 8).length = 8
        rw [List.length_take, List.length_set, hl.len]; rfl
      · show ((wi.lr.set 1 0#64).take 8).getD 0 0#64 = 22#64
        rw [lr8 _ (by omega) (by omega)]
        exact BitVec.eq_of_toNat_eq h0
      · show ((wi.lr.set 1 0#64).take 8).getD 1 0#64 = 0#64
        rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
          List.getElem?_set_self (by rw [hl.len]; omega)]
        rfl
      · show Obj.ListIn wi.c.IA.b wi.c.IA.n 20 (((wi.lr.set 1 0#64).take 8).getD 2 0#64)
          (((wi.lr.set 1 0#64).take 8).getD 3 0#64) ot
        rw [lr8 _ (by omega) (by omega), lr8 _ (by omega) (by omega)]
        exact ⟨hl.w2, by rw [hl.w3]; exact hb.bty⟩
      · show (((wi.lr.set 1 0#64).take 8).getD 3 0#64).toNat = _
        rw [lr8 _ (by omega) (by omega), hl.w3, htl]
      · intro i hi
        have hi' : i < ts.length := htl ▸ hi
        rw [List.getElem_map]
        exact F.ty hi' (hb.ty i hi')
      · show Obj.ListIn wi.c.IA.b wi.c.IA.n 10 (((wi.lr.set 1 0#64).take 8).getD 4 0#64)
          (((wi.lr.set 1 0#64).take 8).getD 5 0#64) oc
        rw [lr8 _ (by omega) (by omega), lr8 _ (by omega) (by omega)]
        exact ⟨hl.w4, by rw [hl.w5]; exact hb.bct⟩
      · show (((wi.lr.set 1 0#64).take 8).getD 5 0#64).toNat = _
        rw [lr8 _ (by omega) (by omega), hl.w5, hcl]
      · intro i hi
        have hi' : i < cs.length := hcl ▸ hi
        rw [List.getElem_map]
        exact F.ct hi' (hb.ct i hi')
      · show Obj.ListIn wi.c.IA.b wi.c.IA.n 15 (((wi.lr.set 1 0#64).take 8).getD 6 0#64)
          (((wi.lr.set 1 0#64).take 8).getD 7 0#64) oR
        rw [lr8 _ (by omega) (by omega), lr8 _ (by omega) (by omega)]
        exact ⟨hl.w6, by rw [hl.w7]; exact hb.brc⟩
      · show (((wi.lr.set 1 0#64).take 8).getD 7 0#64).toNat = _
        rw [lr8 _ (by omega) (by omega), hl.w7, hrl]
      · intro i hi
        have hi' : i < rs.length := hrl ▸ hi
        rw [List.getElem_map]
        exact F.rc hi' hRn (hb.rc i hi')
    · intro ts' cs' rs' hd ot' oc' oR' l1 l2 l3
      cases hd
      obtain ⟨p1, b1⟩ := l1
      obtain ⟨p2, b2⟩ := l2
      obtain ⟨p3, b3⟩ := l3
      have q1 : wi.lr.getD 2 0#64 = wi.c.IA.b + BitVec.ofNat 64 (8 * ot') := by
        rw [← lr8 wi.lr (j := 2) (by omega) (by omega)]; exact p1
      have q2 : wi.lr.getD 4 0#64 = wi.c.IA.b + BitVec.ofNat 64 (8 * oc') := by
        rw [← lr8 wi.lr (j := 4) (by omega) (by omega)]; exact p2
      have q3 : wi.lr.getD 6 0#64 = wi.c.IA.b + BitVec.ofNat 64 (8 * oR') := by
        rw [← lr8 wi.lr (j := 6) (by omega) (by omega)]; exact p3
      have b1' : ot' ≤ wi.c.IA.n := Nat.le_trans (Nat.le_add_right _ _) b1
      have b2' : oc' ≤ wi.c.IA.n := Nat.le_trans (Nat.le_add_right _ _) b2
      have b3' : oR' ≤ wi.c.IA.n := Nat.le_trans (Nat.le_add_right _ _) b3
      have t1 := hb.bty
      have t2 := hb.bct
      have t3 := hb.brc
      have u1 : ot' = ot := (off_eq q1 (by omega)).symm.trans (off_eq hl.w2 (by omega))
      have u2 : oc' = oc := (off_eq q2 (by omega)).symm.trans (off_eq hl.w4 (by omega))
      have u3 : oR' = oR := (off_eq q3 (by omega)).symm.trans (off_eq hl.w6 (by omega))
      subst u1 u2 u3
      rw [htl, hcl, hrl]
      exact F.apart
  · rw [plCode_renPl]; exact h.code
  · rw [plCode_renPl]; exact h.ne
  · exact ⟨⟨by show wi.c.LA.n ≤ V.L.length; rw [eL]; exact hLn, by show _ + 8 * V.L.length < _; rw [eL]; exact hLb⟩,
      ⟨by show wi.c.IA.n ≤ V.I.length; rw [eI]; exact hIn, by show _ + 8 * V.I.length < _; rw [eI]; exact hIb⟩,
      ⟨by show wi.c.RA.n ≤ V.R.length; rw [eR]; exact hRn, by show _ + 8 * V.R.length < _; rw [eR]; exact hRb⟩⟩

end ConLecheX86.Prove.F1.Rn.RnInd
