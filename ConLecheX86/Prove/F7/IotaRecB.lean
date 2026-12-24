-- Follows con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE) in part.
import ConLecheX86.Prove.F7.IotaRecBase
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Env.Base
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.Prove.F7.IotaRecB

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaRec

/-! ## The model of region B -/

section Model

variable (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool)
  (args : Array Handle) (cj usj : Handle) (cnP : Nat) (induct : Handle) (rl : RecRuleH) (margs : Array Handle)
  (usL : List Handle)

end Model

section Runs

variable {α β : Type}

end Runs

section ModelRuns

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
  {args : Array Handle} {cj usj : Handle} {cvj : CValH} {cnP : Nat} {induct : Handle} {rl : RecRuleH}
  {margs : Array Handle} {usL : List Handle} {σ σ' : RState}

end ModelRuns

section Facts

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem zx_ofNat32 {v : Nat} (h : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

theorem any_here {X B : SepProp} : X ∗ B ⊢ X ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

theorem any_skip {A B X : SepProp} (h : B ⊢ X ∗ anyHeap) : A ∗ B ⊢ X ∗ anyHeap := by
  refine SepProp.entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc, sepConj_comm A X, sepConj_assoc]
  exact any_here

theorem any_last {X : SepProp} : X ⊢ X ∗ anyHeap := by
  have h := sepConj_mono_right (P := X) (entails_anyHeap emp)
  rwa [sepConj_emp] at h

theorem any_chain {P Q A : SepProp} (h1 : P ⊢ Q ∗ anyHeap) (h2 : Q ⊢ A ∗ anyHeap) : P ⊢ A ∗ anyHeap := by
  refine SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h2) ?_)
  rw [sepConj_assoc]
  exact any_here

/-- `andq $-16`: the multiple of 16 at or below. -/
theorem mask16 (a : BitVec 64) : (a &&& 18446744073709551600#64).toNat = 16 * (a.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hM : (18446744073709551600#64).toNat = 18446744073709551600 := rfl
  rw [hM]
  have h1 : (a.toNat &&& 18446744073709551600) % 2 ^ 4 = 0 := by
    rw [Nat.and_mod_two_pow]; simp
  have h2 : (a.toNat &&& 18446744073709551600) / 2 ^ 4 = a.toNat / 16 := by
    rw [Nat.and_div_two_pow, show (18446744073709551600 : Nat) / 2 ^ 4 = 2 ^ 60 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    have := a.isLt; lia
  lia

theorem decodeLList_mem {st : Store} :
    ∀ (us : List Handle) {L : List ConLeche.Level}, st.decodeLList us = some L → ∀ u ∈ us, (st.decodeL u).isSome
  | [], _, _, u, hu => absurd hu List.not_mem_nil
  | v :: vs, L, h, u, hu => by
    rw [Store.decodeLList] at h
    obtain ⟨a, b, ha, hb, -⟩ := ConLecheX86.Link.opt2_eq_some.1 h
    rcases List.mem_cons.1 hu with rfl | hu'
    · rw [ha]; rfl
    · exact decodeLList_mem vs hb u hu'

/-- The frame's 256 bytes (the frame, the pushes, the return cell) are writable. -/
theorem frame_wr [XHost] {lo r b : BitVec 64} (ha : StackArea lo r) (hb : b.toNat + 248 = r.toNat)
    (hl : lo.toNat ≤ b.toNat) : WrOK b 256 := by
  obtain ⟨_, h2, hw⟩ := ha
  refine hw.within ?_
  have := b.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]
  lia

theorem rdok_u32 [XHost] {a ea : BitVec 64} {N p m : Nat} (hw : WrOK a N)
    (he : ea = a + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 (4 * m)) (hb : 8 * p + 4 * m + 4 ≤ N) (hN : N ≤ 2 ^ 64) :
    RdOK ea 4 := by
  refine RdOK.within_wr hw ?_
  have e : ea - a = BitVec.ofNat 64 (8 * p + 4 * m) := by
    rw [he, BitVec.ofNat_add]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  lia

theorem decodeL_isSome_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hd : (st.decodeL h).isSome) :
    (st'.decodeL h).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  rw [ConLecheX86.Link.decodeL_ext hx hu]; rfl

theorem viewL_isSome_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hd : (st.viewL? h).isSome) :
    (st'.viewL? h).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  rw [hx.viewL? hu]; rfl

end Facts

/-! ## Part 3: the cut table of region B -/

section Cuts

/-- The levels of a fire record (none for `.plain`). -/
def fireLvls : RecRuleFireH → List Handle
  | .nested lvls _ => lvls
  | .levels lvls => lvls
  | .plain => []

theorem fire_at {ws : List (BitVec 64)} {lim f : Nat} {fi : RecRuleFireH} (h : FireAt ws lim f fi)
    (hp : fi ≠ .plain) :
    0 < f ∧ f + 1 + ((fireLvls fi).length + 1) / 2 ≤ lim ∧
      ∀ i (hi : i < (fireLvls fi).length), u32At ws (f + 1) i = (fireLvls fi)[i] := by
  cases fi with
  | plain => exact absurd rfl hp
  | levels lvls => exact ⟨h.1, h.2.1, h.2.2.2.2⟩
  | nested lvls pins => exact ⟨h.1, h.2.1, h.2.2.2.2.1⟩

theorem nl_fire {rl : RecRuleH} {L : List Handle} (hp : rl.fire ≠ .plain) :
    recFireLevelCountH rl L = (fireLvls rl.fire).length := by
  unfold recFireLevelCountH
  cases h : rl.fire with
  | plain => exact absurd h hp
  | levels lvls => rfl
  | nested lvls pins => rfl

theorem nl_plain {rl : RecRuleH} {L : List Handle} (hp : rl.fire = .plain) : recFireLevelCountH rl L = L.length := by
  unfold recFireLevelCountH; rw [hp]

theorem fireLive_lvls {st : Store} {fi : RecRuleFireH} (h : FireLive st fi) :
    ∀ l ∈ fireLvls fi, (st.decodeL l).isSome := by
  cases fi with
  | plain => intro l hl; simp [fireLvls] at hl
  | levels lvls => exact h
  | nested lvls pins => exact h.1

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

/-- A wrapper the stepper's searches do not look into (they run `omega` and `assumption` over the context). -/
structure lp_Hide (p : Prop) : Prop where
  out : p

omit [XHost] in
/-- A level handle the store views lies below `2^32` (`movl` keeps it). -/
theorem lp_viewL_lt32 {st : Store} (hwf : st.WF) {h : Handle} (hv : (st.viewL? h).isSome) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
  exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewL hv)).2

omit [XHost] in
/-- The head of a dropped list of cells: cell `i`'s handle. -/
theorem sb_drop_get {cs : List (BitVec 32)} {ps : List Handle} {i : Nat} (h : hs (cs.drop i) = ps.drop i)
    (hc : i < cs.length) (hp : i < ps.length) : (cs.getD i 0#32).toNat = ps[i] := by
  have e := congrArg (fun l : List Nat => l[0]?) h
  simp only [hs, List.getElem?_map, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hc,
    List.getElem?_eq_getElem hp, Option.map_some, Option.some.injEq] at e
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  exact e

omit [XHost] in
/-- One more cell dropped. -/
theorem sb_drop_succ {cs : List (BitVec 32)} {ps : List Handle} {i : Nat} (h : hs (cs.drop i) = ps.drop i) :
    hs (cs.drop (i + 1)) = ps.drop (i + 1) := by
  have e := congrArg (List.drop 1) h
  simp only [hs, ← List.map_drop, List.drop_drop] at e ⊢
  exact e

omit [XHost] in
/-- A level node's handle lies below `2^32`. -/
theorem sb_viewL_lt32 {st : Store} (hwf : st.WF) {h : Handle} (hv : (st.viewL? h).isSome) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
  exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewL hv)).2

omit [XHost] in
theorem sb_pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := hpick_region_of_pts32 (Q := (a ↦₃₂ v) ∗ emp) (F := emp) (SepProp.entails_refl _)
  rw [sepConj_emp, sepConj_emp] at h
  exact h

omit [XHost] in
theorem sb_words32_region (a : BitVec 64) (cs : List (BitVec 32)) (h : 4 * cs.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 a cs ⊢ memRegion a (4 * cs.length) := by
  induction cs generalizing a with
  | nil =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | cons w cs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons,
      show 4 * (cs.length + 1) = 4 + 4 * cs.length by lia,
      memRegion_split a 4 (4 * cs.length) (by simp only [List.length_cons] at h; lia)]
    exact sepConj_mono (sb_pts32_region a w) (ih (a + 4#64) (by simp only [List.length_cons] at h; lia))

omit [XHost] in
theorem sb_b_false {r : BitVec 64} {b : Bool} (hb : r.toNat = b.toNat) (h : BitVec.setWidth 32 r = 0#32) :
    b = false := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, hb] at e
  cases b <;> simp_all

omit [XHost] in
theorem sb_b_true {r : BitVec 64} {b : Bool} (hb : r.toNat = b.toNat)
    (h : (BitVec.setWidth 32 r == 0#32) = false) : b = true := by
  cases b
  · exfalso; apply absurd h; simp only [beq_iff_eq, Bool.not_eq_false]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hb]; rfl
  · rfl

omit [XHost] in
theorem sb_mono_frame {P Q A A' T : SepProp} (h1 : P ⊢ A ∗ Q) (h2 : A ⊢ A') (h3 : A' ∗ Q ⊢ T) : P ⊢ T :=
  SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h2) h3)

theorem c3_bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- **The memory's existential opened in front of a run** (at the fourth conjunct). -/
theorem c3_wpS_split {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C X F : SepProp} {Pc : α → SepProp} (hX : X ⊢ ∃∗ c, Pc c)
    (h : ∀ c, wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ Pc c ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ X ∗ F)) := by
  intro m hm
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left hX)))) hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm'
  obtain ⟨hh, ⟨c, hc⟩, hk⟩ := hm'
  exact h c m ⟨hh, hc, hk⟩

/-- The answer of `iotaNoCertH` (not K) at a found record `c`. -/
def nc_val (c : CInfoH) (m : Nat) : Bool :=
  match c with
  | .indInfo cvT caps => caps.neverZero && cvT.lps.length == m
  | _ => false

omit [XHost] in
/-- The kind byte is not 4: not an IND. -/
theorem nc_kind_ne {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hok : CRecOK ws lim o c)
    (h : (BitVec.ofNat 8 (fld (ws.getD o 0#64) 0 8) == 4#8) = false) (m : Nat) : nc_val c m = false := by
  cases c with
  | indInfo cvT caps =>
    have hk : fld (ws.getD o 0#64) 0 8 = 4 := hok.2.2.2.2.1
    rw [hk] at h; exact absurd h (by decide)
  | _ => rfl

omit [XHost] in
/-- The kind byte is 4: an IND. -/
theorem nc_kind_eq {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hok : CRecOK ws lim o c)
    (h : BitVec.ofNat 8 (fld (ws.getD o 0#64) 0 8) = 4#8) : ∃ cv caps, c = .indInfo cv caps := by
  have hK := hok.2.2.2.2
  cases c with
  | indInfo cvT caps => exact ⟨cvT, caps, rfl⟩
  | axiomInfo _ => have hk : fld (ws.getD o 0#64) 0 8 = 1 := hK; rw [hk] at h; exact absurd h (by decide)
  | defnInfo _ _ _ => have hk : fld (ws.getD o 0#64) 0 8 = 2 := hK.1; rw [hk] at h; exact absurd h (by decide)
  | thmInfo _ => have hk : fld (ws.getD o 0#64) 0 8 = 3 := hK; rw [hk] at h; exact absurd h (by decide)
  | ctorInfo _ _ _ _ => have hk : fld (ws.getD o 0#64) 0 8 = 5 := hK.1; rw [hk] at h; exact absurd h (by decide)
  | recInfo _ _ _ _ _ => have hk : fld (ws.getD o 0#64) 0 8 = 6 := hK.1; rw [hk] at h; exact absurd h (by decide)

omit [XHost] in
/-- The never-zero bit set. -/
theorem nc_zx (p : Nat) (h : p < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 p) = BitVec.ofNat 64 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

end Cuts

end ConLecheX86.Prove.F7.IotaRecB
