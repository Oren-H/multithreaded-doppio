import ConLecheX86.Prove.F10.HoistTabC16

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.HoistC16

theorem homeOf_lt (lg n : Nat) (hlg : lg ≤ 64) : homeOf lg n < 2 ^ lg := by
  unfold homeOf
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  have e : lg + (64 - lg) = 64 := by omega
  rw [e]
  exact BitVec.isLt _

theorem probeAt_lt (lg n d : Nat) : probeAt lg n d < 2 ^ lg := by
  unfold probeAt
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem probeAt_zero (lg n : Nat) (hlg : lg ≤ 64) : probeAt lg n 0 = homeOf lg n := by
  unfold probeAt
  rw [Nat.zero_mul, Nat.add_zero]
  exact Nat.mod_eq_of_lt (homeOf_lt lg n hlg)

theorem probeAt_succ (lg n d : Nat) : probeAt lg n (d + 1) = (probeAt lg n d + (stepW n).toNat) % 2 ^ lg := by
  unfold probeAt
  rw [Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]

/-- A key's step is odd. -/
theorem stepW_odd (n : Nat) : (stepW n).toNat % 2 = 1 := by
  have h : (stepW n).getLsbD 0 = true := by
    unfold stepW
    rw [BitVec.getLsbD_or]
    simp
  rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_true_eq] at h
  exact h

theorem stepW_coprime (lg n : Nat) : Nat.Coprime (2 ^ lg) (stepW n).toNat := by
  refine Nat.Coprime.pow_left lg ?_
  rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, stepW_odd]
  exact Nat.gcd_one_left 2

/-- **The machine's step**: the slot's index and the key's step added, the mask taken. -/
theorem probeAt_next (lg n d : Nat) (hlg : lg ≤ 64) :
    (stepW n + BitVec.ofNat 64 (probeAt lg n d)) &&& BitVec.ofNat 64 (2 ^ lg - 1) =
      BitVec.ofNat 64 (probeAt lg n (d + 1)) := by
  have h64 : 2 ^ lg ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hlg
  have hpos := Nat.two_pow_pos lg
  have hP := probeAt_lt lg n d
  have hP1 := probeAt_lt lg n (d + 1)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.add_comm, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := probeAt lg n d) (by omega), Nat.mod_eq_of_lt (a := 2 ^ lg - 1) (by omega),
    Nat.mod_eq_of_lt (a := probeAt lg n (d + 1)) (by omega), Nat.and_two_pow_sub_one_eq_mod, probeAt_succ,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hlg)]

/-- The key half of an IX slot, for any position. -/
theorem lo32_ixEnc_mod (n p : Nat) : lo32 (ixEnc n p) = n % 2 ^ 32 := by
  unfold lo32 ixEnc
  rw [BitVec.toNat_ofNat]
  omega

theorem lo32_ixEnc {n p : Nat} (hn : n < 2 ^ 32) (hp : p + 1 < 2 ^ 32) : lo32 (ixEnc n p) = n := by
  rw [lo32_ixEnc_mod]
  exact Nat.mod_eq_of_lt hn

theorem hi32_ixEnc {n p : Nat} (hn : n < 2 ^ 32) (hp : p + 1 < 2 ^ 32) : hi32 (ixEnc n p) = p + 1 := by
  unfold hi32 ixEnc
  rw [BitVec.toNat_ofNat]
  omega

theorem ixEnc_ne_zero {n p : Nat} (hn : n < 2 ^ 32) (hp : p + 1 < 2 ^ 32) : ixEnc n p ≠ 0 := by
  intro h
  have h2 := congrArg BitVec.toNat h
  unfold ixEnc at h2
  rw [BitVec.toNat_ofNat] at h2
  have h3 : (0 : BitVec 64).toNat = 0 := rfl
  rw [h3] at h2
  omega

/-! ## Helpers: list slots, probe arithmetic, counting -/

private theorem getD_set_self' {l : List (BitVec 64)} {i : Nat} {a x : BitVec 64} (hi : i < l.length) :
    (l.set i a).getD i x = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

private theorem getD_set_ne' {l : List (BitVec 64)} {i j : Nat} {a x : BitVec 64} (hij : i ≠ j) :
    (l.set i a).getD j x = l.getD j x := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

private theorem getD_eq_getElem' {l : List (BitVec 64)} {i : Nat} {x : BitVec 64} (hi : i < l.length) :
    l.getD i x = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- The probe sequence is periodic with period `2^lg`. -/
theorem probeAt_mod (lg n d : Nat) : probeAt lg n d = probeAt lg n (d % 2 ^ lg) := by
  have h : d * (stepW n).toNat % 2 ^ lg = d % 2 ^ lg * (stepW n).toNat % 2 ^ lg :=
    (Nat.mod_mul_mod d _ _).symm
  unfold probeAt
  rw [Nat.add_mod, h, ← Nat.add_mod]

private theorem probeAt_inj_le {lg n e₁ e₂ : Nat} (h12 : e₁ ≤ e₂) (h2 : e₂ < 2 ^ lg)
    (h : probeAt lg n e₁ = probeAt lg n e₂) : e₁ = e₂ := by
  unfold probeAt at h
  have h3 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  have h4 : homeOf lg n + e₂ * (stepW n).toNat - (homeOf lg n + e₁ * (stepW n).toNat) = (e₂ - e₁) * (stepW n).toNat := by
    rw [Nat.sub_mul]; omega
  rw [h4] at h3
  have h5 := (stepW_coprime lg n).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h3)
  have h6 := Nat.eq_zero_of_dvd_of_lt h5 (by omega)
  omega

/-- The first `2^lg` probes are pairwise distinct. -/
theorem probeAt_inj {lg n e₁ e₂ : Nat} (h1 : e₁ < 2 ^ lg) (h2 : e₂ < 2 ^ lg)
    (h : probeAt lg n e₁ = probeAt lg n e₂) : e₁ = e₂ := by
  rcases Nat.le_total e₁ e₂ with h12 | h21
  · exact probeAt_inj_le h12 h2 h
  · exact (probeAt_inj_le h21 h1 h.symm).symm

/-- `d` distinct indices whose slots satisfy `q` give `d ≤ countP q`. -/
private theorem countP_ge_of_inj {q : BitVec 64 → Bool} (hq0 : q 0 = false) (g : Nat → Nat) :
    ∀ (d : Nat) (l : List (BitVec 64)), (∀ e₁ e₂, e₁ < d → e₂ < d → g e₁ = g e₂ → e₁ = e₂) →
      (∀ e, e < d → g e < l.length ∧ q (l.getD (g e) 0) = true) → d ≤ l.countP q := by
  intro d
  induction d with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ d ih =>
    intro l hinj hall
    obtain ⟨hlt, hqd⟩ := hall d (Nat.lt_succ_self d)
    have hqd' : q l[g d] = true := by rw [← getD_eq_getElem' (x := 0) hlt]; exact hqd
    have hset := List.countP_set (p := q) (a := (0 : BitVec 64)) hlt
    rw [ite_eq_left hqd', hq0] at hset
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hset
    have hpos : 0 < l.countP q := List.countP_pos_iff.mpr ⟨l[g d], List.getElem_mem hlt, hqd'⟩
    have hih := ih (l.set (g d) 0)
      (fun e₁ e₂ h1 h2 h => hinj e₁ e₂ (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) h)
      (by
        intro e he
        obtain ⟨hlt', hq'⟩ := hall e (Nat.lt_succ_of_lt he)
        have hne : g d ≠ g e := by
          intro hc
          have := hinj d e (Nat.lt_succ_self d) (Nat.lt_succ_of_lt he) hc
          omega
        refine ⟨by rw [List.length_set]; exact hlt', ?_⟩
        rw [getD_set_ne' hne]
        exact hq')
    omega

private theorem probe_le_countP {q : BitVec 64 → Bool} (hq0 : q 0 = false) {lg n d : Nat}
    {l : List (BitVec 64)} (hlen : l.length = 2 ^ lg) (hd : d ≤ 2 ^ lg)
    (hb : ∀ e, e < d → q (l.getD (probeAt lg n e) 0) = true) : d ≤ l.countP q :=
  countP_ge_of_inj hq0 (probeAt lg n) d l
    (fun _ _ h1 h2 h => probeAt_inj (by omega) (by omega) h)
    (fun e he => ⟨by rw [hlen]; exact probeAt_lt lg n e, hb e he⟩)

/-- A probe sequence that meets a slot failing `q` after slots satisfying it stops within `2^lg` steps. -/
private theorem probe_stop_lt {lg n d : Nat} {P : Nat → Prop}
    (hb : ∀ e, e < d → P (probeAt lg n e)) (hz : ¬ P (probeAt lg n d)) : d < 2 ^ lg := by
  apply Nat.lt_of_not_le
  intro hge
  apply hz
  rw [probeAt_mod]
  exact hb _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hge)

/-- `countP` after writing a slot that satisfies `q` over one that does not. -/
private theorem countP_set_up {q : BitVec 64 → Bool} {l : List (BitVec 64)} {i : Nat} {a : BitVec 64}
    (hi : i < l.length) (hold : q (l.getD i 0) = false) (hnew : q a = true) :
    (l.set i a).countP q = l.countP q + 1 := by
  have hold' : q l[i] = false := by rw [← getD_eq_getElem' (x := 0) hi]; exact hold
  rw [List.countP_set hi, hold', hnew]
  simp

/-! ## IX -/

theorem ix_found {lg : Nat} {ixs : List (BitVec 64)} {f : Handle → Option Nat} {cnt i : Nat}
    (h : IXOK lg ixs f cnt) (hi : i < 2 ^ lg) (hne : ixs.getD i 0 ≠ 0) :
    1 ≤ hi32 (ixs.getD i 0) ∧ f (lo32 (ixs.getD i 0)) = some (hi32 (ixs.getD i 0) - 1) := by
  obtain ⟨n, p, hn, hp, heq, hf⟩ := h.sound i hi hne
  rw [heq, lo32_ixEnc hn hp, hi32_ixEnc hn hp]
  exact ⟨by omega, by rw [hf, Nat.add_sub_cancel]⟩

/-- No entry of the map encodes as the empty slot `0` (the side condition of `ix_absent` and `ix_insert`). -/
def IXNoZero (f : Handle → Option Nat) : Prop := ∀ m q, f m = some q → ixEnc m q ≠ 0

theorem IXNoZero.empty : IXNoZero (fun _ => none) := fun _ _ h => by cases h

theorem IXNoZero.insert {f : Handle → Option Nat} {n p : Nat} (h : IXNoZero f) (hn : n < 2 ^ 32)
    (hp : p + 1 < 2 ^ 32) : IXNoZero (fun x => if x = n then some p else f x) := by
  intro m q hmq
  by_cases hm : m = n
  · subst hm
    simp only [ite_eq_left] at hmq
    cases hmq
    exact ixEnc_ne_zero hn hp
  · simp only [ite_eq_right hm] at hmq
    exact h m q hmq

theorem IXNoZero.congr {f g : Handle → Option Nat} (h : IXNoZero f) (hfg : ∀ n, f n = g n) : IXNoZero g :=
  fun m q hmq => h m q (by rw [hfg]; exact hmq)

theorem ix_absent {lg : Nat} {ixs : List (BitVec 64)} {f : Handle → Option Nat} {cnt n d : Nat}
    (h : IXOK lg ixs f cnt) (hnz : IXNoZero f) (hn : n < 2 ^ 32)
    (hb : ∀ e, e < d → ixs.getD (probeAt lg n e) 0 ≠ 0 ∧ lo32 (ixs.getD (probeAt lg n e) 0) ≠ n)
    (hz : ixs.getD (probeAt lg n d) 0 = 0) : f n = none := by
  cases hfn : f n with
  | none => rfl
  | some p =>
    exfalso
    obtain ⟨d0, _, hslot, hprev⟩ := h.complete n p hfn
    rcases Nat.lt_trichotomy d0 d with hlt | heq | hgt
    · apply (hb d0 hlt).2
      rw [hslot, lo32_ixEnc_mod, Nat.mod_eq_of_lt hn]
    · subst heq
      exact hnz n p hfn (hslot.symm.trans hz)
    · exact hprev d hgt hz

theorem ix_insert {lg : Nat} {ixs : List (BitVec 64)} {f : Handle → Option Nat} {cnt n d p : Nat}
    (h : IXOK lg ixs f cnt) (hnz : IXNoZero f) (hn : n < 2 ^ 32) (hp : p + 1 < 2 ^ 32) (hfn : f n = none)
    (hb : ∀ e, e < d → ixs.getD (probeAt lg n e) 0 ≠ 0) (hz : ixs.getD (probeAt lg n d) 0 = 0) :
    IXOK lg (ixs.set (probeAt lg n d) (ixEnc n p)) (fun x => if x = n then some p else f x) (cnt + 1) := by
  have hd : d < 2 ^ lg := probe_stop_lt (P := fun i => ixs.getD i 0 ≠ 0) hb (fun hc => hc hz)
  have hi0 : probeAt lg n d < ixs.length := by rw [h.len]; exact probeAt_lt lg n d
  have hne0 : ixEnc n p ≠ 0 := ixEnc_ne_zero hn hp
  refine ⟨by rw [List.length_set]; exact h.len, ?_, ?_, ?_⟩
  ·
    intro i hi hne
    by_cases hii : probeAt lg n d = i
    · subst hii
      rw [getD_set_self' hi0]
      exact ⟨n, p, hn, hp, rfl, by rw [ite_eq_left rfl]⟩
    · rw [getD_set_ne' hii] at hne ⊢
      obtain ⟨n', p', hn', hp', heq, hf⟩ := h.sound i hi hne
      refine ⟨n', p', hn', hp', heq, ?_⟩
      by_cases hnn : n' = n
      · subst hnn
        rw [hfn] at hf
        cases hf
      · rw [ite_eq_right hnn]
        exact hf
  ·
    intro m q hmq
    by_cases hm : m = n
    · subst hm
      rw [ite_eq_left rfl] at hmq
      cases hmq
      refine ⟨d, hd, getD_set_self' hi0, ?_⟩
      intro e he
      have hne : probeAt lg m d ≠ probeAt lg m e := by
        intro hc
        have := probeAt_inj hd (by omega) hc
        omega
      rw [getD_set_ne' hne]
      exact hb e he
    · rw [ite_eq_right hm] at hmq
      obtain ⟨d1, hd1, hslot, hprev⟩ := h.complete m q hmq
      refine ⟨d1, hd1, ?_, ?_⟩
      · have hne : probeAt lg n d ≠ probeAt lg m d1 := by
          intro hc
          rw [← hc, hz] at hslot
          exact hnz m q hmq hslot.symm
        rw [getD_set_ne' hne]
        exact hslot
      · intro e he
        by_cases hc : probeAt lg n d = probeAt lg m e
        · rw [← hc, getD_set_self' hi0]
          exact hne0
        · rw [getD_set_ne' hc]
          exact hprev e he
  ·
    rw [h.count]
    refine (countP_set_up hi0 ?_ ?_).symm
    · rw [hz]; rfl
    · simpa using hne0

theorem ix_probe_le {lg : Nat} {ixs : List (BitVec 64)} {f : Handle → Option Nat} {cnt n d : Nat}
    (h : IXOK lg ixs f cnt) (hd : d ≤ 2 ^ lg) (hb : ∀ e, e < d → ixs.getD (probeAt lg n e) 0 ≠ 0) : d ≤ cnt := by
  rw [h.count]
  exact probe_le_countP (q := (· != 0)) rfl h.len hd (fun e he => by simpa using hb e he)

theorem ix_empty (lg : Nat) : IXOK lg (List.replicate (2 ^ lg) 0) (fun _ => none) 0 := by
  have hz : ∀ i, (List.replicate (2 ^ lg) (0 : BitVec 64)).getD i 0 = 0 := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  refine ⟨List.length_replicate, ?_, ?_, ?_⟩
  · intro i _ hne
    exact absurd (hz i) hne
  · intro n p hnp
    cases hnp
  · rw [List.countP_replicate]
    simp

theorem IXOK.congr {lg : Nat} {ixs : List (BitVec 64)} {f g : Handle → Option Nat} {cnt : Nat}
    (h : IXOK lg ixs f cnt) (hfg : ∀ n, f n = g n) : IXOK lg ixs g cnt := by
  refine ⟨h.len, ?_, ?_, h.count⟩
  · intro i hi hne
    obtain ⟨n, p, hn, hp, heq, hf⟩ := h.sound i hi hne
    exact ⟨n, p, hn, hp, heq, by rw [← hfg]; exact hf⟩
  · intro n p hnp
    exact h.complete n p (by rw [hfg]; exact hnp)

/-! ## VIS -/

theorem lo32_vEnc {gen e : Nat} (he : e < 2 ^ 32) (hg : gen < 2 ^ 32) : lo32 (vEnc gen e) = e := by
  unfold lo32 vEnc
  rw [BitVec.toNat_ofNat]
  omega

theorem hi32_vEnc {gen e : Nat} (he : e < 2 ^ 32) (hg : gen < 2 ^ 32) : hi32 (vEnc gen e) = gen := by
  unfold hi32 vEnc
  rw [BitVec.toNat_ofNat]
  omega

private theorem hi32_zero : hi32 0 = 0 := rfl

theorem vis_found {vlg : Nat} {vs : List (BitVec 64)} {gen : Nat} {seen : Std.HashSet Handle} {vcnt i : Nat}
    (h : VISOK vlg vs gen seen vcnt) (hi : i < 2 ^ vlg) (ht : hi32 (vs.getD i 0) = gen) :
    seen.contains (lo32 (vs.getD i 0)) = true :=
  h.sound i hi ht

theorem vis_absent {vlg : Nat} {vs : List (BitVec 64)} {gen : Nat} {seen : Std.HashSet Handle} {vcnt e d : Nat}
    (h : VISOK vlg vs gen seen vcnt) (he : e < 2 ^ 32)
    (hb : ∀ d', d' < d → hi32 (vs.getD (probeAt vlg e d') 0) = gen ∧ lo32 (vs.getD (probeAt vlg e d') 0) ≠ e)
    (hz : hi32 (vs.getD (probeAt vlg e d) 0) ≠ gen) : seen.contains e = false := by
  cases hs : seen.contains e with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨_, d0, _, hslot, hprev⟩ := h.complete e hs
    rcases Nat.lt_trichotomy d0 d with hlt | heq | hgt
    · apply (hb d0 hlt).2
      rw [hslot, lo32_vEnc he h.gen_lt]
    · subst heq
      apply hz
      rw [hslot, hi32_vEnc he h.gen_lt]
    · exact hz (hprev d hgt)

theorem vis_insert {vlg : Nat} {vs : List (BitVec 64)} {gen : Nat} {seen : Std.HashSet Handle} {vcnt e d : Nat}
    (h : VISOK vlg vs gen seen vcnt) (he : e < 2 ^ 32) (hs : seen.contains e = false)
    (hb : ∀ d', d' < d → hi32 (vs.getD (probeAt vlg e d') 0) = gen)
    (hz : hi32 (vs.getD (probeAt vlg e d) 0) ≠ gen) :
    VISOK vlg (vs.set (probeAt vlg e d) (vEnc gen e)) gen (seen.insert e) (vcnt + 1) := by
  have hd : d < 2 ^ vlg := probe_stop_lt (P := fun i => hi32 (vs.getD i 0) = gen) hb hz
  have hi0 : probeAt vlg e d < vs.length := by rw [h.pre.len]; exact probeAt_lt vlg e d
  have hlo := lo32_vEnc he h.gen_lt
  have hhi := hi32_vEnc he h.gen_lt
  refine ⟨⟨by rw [List.length_set]; exact h.pre.len, ?_⟩, h.gen_pos, h.gen_lt, ?_, ?_, ?_⟩
  ·
    intro i hi
    by_cases hii : probeAt vlg e d = i
    · subst hii
      rw [getD_set_self' hi0, hhi]
      exact Nat.le_refl _
    · rw [getD_set_ne' hii]
      exact h.pre.tags i hi
  ·
    intro i hi ht
    rw [Std.HashSet.contains_insert]
    by_cases hii : probeAt vlg e d = i
    · subst hii
      rw [getD_set_self' hi0, hlo]
      simp
    · rw [getD_set_ne' hii] at ht ⊢
      rw [h.sound i hi ht]
      simp
  ·
    intro x hx
    rw [Std.HashSet.contains_insert] at hx
    by_cases hxe : x = e
    · subst hxe
      refine ⟨he, d, hd, getD_set_self' hi0, ?_⟩
      intro d' hd'
      have hne : probeAt vlg x d ≠ probeAt vlg x d' := by
        intro hc
        have := probeAt_inj hd (by omega) hc
        omega
      rw [getD_set_ne' hne]
      exact hb d' hd'
    · have hx' : seen.contains x = true := by
        have hb' : (e == x) = false := beq_false_of_ne (Ne.symm hxe)
        rw [hb'] at hx
        simpa using hx
      obtain ⟨hxlt, d1, hd1, hslot, hprev⟩ := h.complete x hx'
      refine ⟨hxlt, d1, hd1, ?_, ?_⟩
      · have hne : probeAt vlg e d ≠ probeAt vlg x d1 := by
          intro hc
          apply hz
          rw [hc, hslot, hi32_vEnc hxlt h.gen_lt]
        rw [getD_set_ne' hne]
        exact hslot
      · intro d' hd'
        by_cases hc : probeAt vlg e d = probeAt vlg x d'
        · rw [← hc, getD_set_self' hi0, hhi]
        · rw [getD_set_ne' hc]
          exact hprev d' hd'
  ·
    rw [h.count]
    refine (countP_set_up hi0 ?_ ?_).symm
    · simpa using hz
    · simpa using hhi

theorem vis_probe_le {vlg : Nat} {vs : List (BitVec 64)} {gen : Nat} {seen : Std.HashSet Handle} {vcnt e d : Nat}
    (h : VISOK vlg vs gen seen vcnt) (hd : d ≤ 2 ^ vlg)
    (hb : ∀ d', d' < d → hi32 (vs.getD (probeAt vlg e d') 0) = gen) : d ≤ vcnt := by
  rw [h.count]
  have hq0 : (fun w => hi32 w == gen) 0 = false := by
    simp only [hi32_zero]
    have := h.gen_pos
    simp; omega
  exact probe_le_countP hq0 h.pre.len hd (fun d' hd' => by simpa using hb d' hd')

theorem vis_newgen {vlg : Nat} {vs : List (BitVec 64)} {gen : Nat} (h : VISPre vlg vs gen) (hg : gen + 1 < 2 ^ 32) :
    VISOK vlg vs (gen + 1) ∅ 0 := by
  refine ⟨⟨h.len, fun i hi => Nat.le_succ_of_le (h.tags i hi)⟩, Nat.le_add_left 1 gen, hg, ?_, ?_, ?_⟩
  · intro i hi ht
    have := h.tags i hi
    omega
  · intro x hx
    rw [Std.HashSet.contains_empty] at hx
    cases hx
  · symm
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
    have ht := h.tags i (by rw [← h.len]; exact hi)
    rw [getD_eq_getElem' hi, hia] at ht
    simp
    omega

theorem VISOK.toPre {vlg : Nat} {vs : List (BitVec 64)} {gen : Nat} {seen : Std.HashSet Handle} {vcnt : Nat}
    (h : VISOK vlg vs gen seen vcnt) : VISPre vlg vs gen := h.pre

theorem vis_zero (vlg : Nat) : VISPre vlg (List.replicate (2 ^ vlg) 0) 0 := by
  refine ⟨List.length_replicate, ?_⟩
  intro i _
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> exact Nat.le_refl _

end ConLecheX86.Prove.F10.HoistC16
