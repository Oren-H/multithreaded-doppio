import ConLecheX86.Prove.F9.PinCrecSpec
import ConLecheX86.M3a.SharedLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F9.PinCrec

/-! ## The answer on a found record -/

/-- **`crecModel` with the lookup `o` in place of `findN st V a.N`.** -/
def crecModelO (st : Store) (o : Option CInfoH) (a : CrecA) : Bool :=
  match a.k with
  | .ax => axPinH st o a.ci.toConstantVal
  | .ind => indPinH st o a.ci.toConstantVal
  | .ctor => ctorPinH st a.nP a.nF o a.ci.toConstantVal
  | .recr => recPinH st a.nP a.nF o a.ci.toConstantVal

theorem crecModel_eq_O (st : Store) (V : EnvV) (a : CrecA) :
    crecModel st V a = crecModelO st (findN st V a.N) a := rfl

/-! ## The con-leche side: con-leche's matches with the counts as arguments -/

/-- `| some (.ctorInfo cv a b _) => a == nP && b == nF && matchesPin cv pin | _ => false`. -/
def ctorPinC (nP nF : Nat) (o : Option ConstantInfo) (pin : ConstantVal) : Bool :=
  match o with
  | some (.ctorInfo cv a b _) => a == nP && b == nF && ConstantVal.matchesPin cv pin
  | _ => false

/-- `| some (.recInfo cv a b _ _) => a == mI && b == rP && matchesPin cv pin | _ => false`. -/
def recPinC (mI rP : Nat) (o : Option ConstantInfo) (pin : ConstantVal) : Bool :=
  match o with
  | some (.recInfo cv a b _ _) => a == mI && b == rP && ConstantVal.matchesPin cv pin
  | _ => false

/-- `crecModelO` on con-leche's lookup. -/
def crecModelC (o : Option ConstantInfo) (a : CrecA) : Bool :=
  match a.k with
  | .ax => axPin o a.ci.toConstantVal
  | .ind => indPin o a.ci.toConstantVal
  | .ctor => ctorPinC a.nP a.nF o a.ci.toConstantVal
  | .recr => recPinC a.nP a.nF o a.ci.toConstantVal

theorem ctorPinH_C {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo} (hr : FindRel st o o')
    (nP nF : Nat) (pin : ConstantVal) : ctorPinH st nP nF o pin = ctorPinC nP nF o' pin := by
  cases ho : o with
  | none => rw [hr.none ho]; rfl
  | some c =>
    obtain ⟨ci, hci, rfl⟩ := hr.some ho
    have hcs := decCI_some hci
    cases c <;> cases ci <;> simp only at hcs <;> simp only [ctorPinH, ctorPinC] <;>
      first | rfl | skip
    obtain ⟨hv, rfl, rfl, _⟩ := hcs
    rw [matchesPinH_eq hv]

theorem recPinH_C {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo} (hr : FindRel st o o')
    (mI rP : Nat) (pin : ConstantVal) : recPinH st mI rP o pin = recPinC mI rP o' pin := by
  cases ho : o with
  | none => rw [hr.none ho]; rfl
  | some c =>
    obtain ⟨ci, hci, rfl⟩ := hr.some ho
    have hcs := decCI_some hci
    cases c <;> cases ci <;> simp only at hcs <;> simp only [recPinH, recPinC] <;>
      first | rfl | skip
    obtain ⟨hv, rfl, rfl, _⟩ := hcs
    rw [matchesPinH_eq hv]

/-- **A lookup that decodes to con-leche's gives con-leche's answer.** -/
theorem crecModelO_rel {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo} (hr : FindRel st o o')
    (a : CrecA) : crecModelO st o a = crecModelC o' a := by
  obtain ⟨n, N, b, ci, k, nP, nF⟩ := a
  cases k
  · exact axPinH_eq hr _
  · exact indPinH_eq hr _
  · exact ctorPinH_C hr _ _ _
  · exact recPinH_C hr _ _ _

/-- **Two lookups that decode to the same con-leche lookup give the same answer.** -/
theorem crecModelO_congr {st : Store} {o q : Option CInfoH} {o' : Option ConstantInfo} (ho : FindRel st o o')
    (hq : FindRel st q o') (a : CrecA) : crecModelO st o a = crecModelO st q a := by
  rw [crecModelO_rel ho, crecModelO_rel hq]

/-- The view's lookup by handle decodes to con-leche's lookup by the decoded name. -/
theorem findV_rel {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {n : Handle} {N : Name}
    (hd : st.decodeN n = some N) : FindRel st (V.findV st n) (env.find? N) := by
  refine ⟨hV.find n N hd, fun c hc => ?_⟩
  obtain ⟨C, hC⟩ := SharedL.findV_decCI hV hc
  rw [hC]; rfl

/-- **(0) The answer at the machine's lookup**: `findN` (by decoded name) and `findV` (by handle) give the same
answer. -/
theorem crecModel_findV {st : Store} {V : EnvV} {env : Env} {a : CrecA} (hV : EnvOKV st V env)
    (hd : st.decodeN a.n = some a.N) : crecModel st V a = crecModelO st (V.findV st a.n) a := by
  rw [crecModel_eq_O]
  exact crecModelO_congr (findN_rel hV.decode a.N) (findV_rel hV hd) a

/-! ## The answer, step by step -/

/-- **(1) No record: `false`.** -/
theorem crecModelO_none (st : Store) (a : CrecA) : crecModelO st none a = false := by
  obtain ⟨n, N, b, ci, k, nP, nF⟩ := a
  cases k <;> rfl

/-- **(2) The kind byte differs from `rdx`: `false`.** -/
theorem crecModelO_kind_ne {st : Store} {a : CrecA} {c : CInfoH} (hk : ckOf c ≠ a.k.code) :
    crecModelO st (some c) a = false := by
  obtain ⟨n, N, b, ci, k, nP, nF⟩ := a
  cases k <;> cases c <;> first | rfl | exact absurd rfl hk

/-- A word is its two halves. -/
theorem toNat_halves (w : BitVec 64) : w.toNat = fld w 0 32 + 2 ^ 32 * fld w 32 32 := by
  have hlt := w.isLt
  have h1 : w.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hlt)
  have e : fld w 32 32 = w.toNat / 2 ^ 32 := by
    show w.toNat / 2 ^ 32 % 2 ^ 32 = _; exact Nat.mod_eq_of_lt h1
  have e0 : fld w 0 32 = w.toNat % 2 ^ 32 := by
    show w.toNat / 2 ^ 0 % 2 ^ 32 = _; rw [Nat.pow_zero, Nat.div_one]
  rw [e, e0]; exact (Nat.mod_add_div _ _).symm

theorem fld_lt32 (w : BitVec 64) (lo : Nat) : fld w lo 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Two pairs of u32 halves are equal as words exactly when they are equal half by half. -/
theorem halves_inj {x y X Y : Nat} (hx : x < 2 ^ 32) (hX : X < 2 ^ 32) :
    x + 2 ^ 32 * y = X + 2 ^ 32 * Y ↔ x = X ∧ y = Y := by
  constructor
  · intro h; omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- The count word of a CTOR or REC CREC against `rcx = nP | nF << 32`. -/
theorem cnt_word_iff {ws : List (BitVec 64)} {o x y nP nF : Nat} (h0 : fld (ws.getD (o + 3) 0#64) 0 32 = x)
    (h1 : fld (ws.getD (o + 3) 0#64) 32 32 = y) (hP : nP < 2 ^ 32) :
    (ws.getD (o + 3) 0#64).toNat = nP + 2 ^ 32 * nF ↔ x = nP ∧ y = nF := by
  rw [toNat_halves, h0, h1]
  exact halves_inj (h0 ▸ fld_lt32 _ _) hP

/-- **(3) A CTOR or REC whose count word differs from `rcx`: `false`.** -/
theorem crecModelO_cnt_ne {st : Store} {a : CrecA} {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH}
    (hk : ckOf c = a.k.code) (hcr : a.k = .ctor ∨ a.k = .recr) (hw : KindAt ws lim o c) (hP : a.nP < 2 ^ 32)
    (hF : a.nF < 2 ^ 32) (hne : (ws.getD (o + 3) 0#64).toNat ≠ a.nP + 2 ^ 32 * a.nF) :
    crecModelO st (some c) a = false := by
  obtain ⟨n, N, b, ci, k, nP, nF⟩ := a
  rcases hcr with h | h <;> subst h
  · cases c <;> try (exfalso; revert hk; simp [ckOf, CK.code]; done)
    rename_i cv np nf ind
    obtain ⟨-, -, h0, h1⟩ := hw
    have key : ¬ (np = nP ∧ nf = nF) := fun e => hne ((cnt_word_iff h0 h1 hP).mpr e)
    show (np == nP && nf == nF && matchesPinH st cv ci.toConstantVal) = false
    by_cases e1 : np = nP
    · have e2 : nf ≠ nF := fun e2 => key ⟨e1, e2⟩
      simp [e2]
    · simp [e1]
  · cases c <;> try (exfalso; revert hk; simp [ckOf, CK.code]; done)
    rename_i cv mI rP isK rules
    obtain ⟨-, -, h0, h1, -⟩ := hw
    have key : ¬ (mI = nP ∧ rP = nF) := fun e => hne ((cnt_word_iff h0 h1 hP).mpr e)
    show (mI == nP && rP == nF && matchesPinH st cv ci.toConstantVal) = false
    by_cases e1 : mI = nP
    · have e2 : rP ≠ nF := fun e2 => key ⟨e1, e2⟩
      simp [e2]
    · simp [e1]

theorem crecModelO_cv {st : Store} {a : CrecA} {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH}
    (hk : ckOf c = a.k.code) (hw : KindAt ws lim o c) (hP : a.nP < 2 ^ 32) (hF : a.nF < 2 ^ 32)
    (h3 : (a.k = .ctor ∨ a.k = .recr) → (ws.getD (o + 3) 0#64).toNat = a.nP + 2 ^ 32 * a.nF) :
    crecModelO st (some c) a = matchesPinH st c.cv a.ci.toConstantVal := by
  obtain ⟨n, N, b, ci, k, nP, nF⟩ := a
  cases k <;> cases c <;> try (exfalso; revert hk; simp [ckOf, CK.code]; done)
  · rfl
  · rfl
  · rename_i cv np nf ind
    obtain ⟨-, -, h0, h1⟩ := hw
    obtain ⟨rfl, rfl⟩ := (cnt_word_iff h0 h1 hP).mp (h3 (Or.inl rfl))
    show (np == np && nf == nf && matchesPinH st cv ci.toConstantVal) = matchesPinH st cv ci.toConstantVal
    simp
  · rename_i cv mI rP isK rules
    obtain ⟨-, -, h0, h1, -⟩ := hw
    obtain ⟨rfl, rfl⟩ := (cnt_word_iff h0 h1 hP).mp (h3 (Or.inr rfl))
    show (mI == mI && rP == rP && matchesPinH st cv ci.toConstantVal) = matchesPinH st cv ci.toConstantVal
    simp

end ConLecheX86.Prove.F9.PinCrec
