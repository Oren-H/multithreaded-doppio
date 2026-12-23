import ConLecheX86.Prove.F11.G4.P4Majors
import ConLecheX86.Prove.F11.G4.P4Facts
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F11.Nest.EForm
import X86WP.Heap.Store

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.Prove.F11.G4.P4

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4.P1 (hsRO_eq u32l sat_pure_sepConj)
open ConLecheX86.Prove.F11.G4.P4.MajorsCode (code code_eq_text)

theorem wpS_fact [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (hf : ∀ h, P.holds h → φ) (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨h0, hp, hk⟩ := hm
  exact h (hf h0 hp) m ⟨h0, hp, hk⟩

theorem holds_l {P Q : SepProp} {h : Heap} (hh : (P ∗ Q).holds h) : ∃ h', P.holds h' := by
  obtain ⟨h1, -, -, -, hp, -⟩ := hh; exact ⟨h1, hp⟩

theorem holds_r {P Q : SepProp} {h : Heap} (hh : (P ∗ Q).holds h) : ∃ h', Q.holds h' := by
  obtain ⟨-, h2, -, -, -, hq⟩ := hh; exact ⟨h2, hq⟩

theorem majSegs_le_h [XHost] (x : MjA) : ∀ (vs : List TargetMajor) (tms : List (List (BitVec 64)))
    (r r' : BitVec 64) (h : Heap), (majSegs x vs tms r r').holds h → r.toNat ≤ r'.toNat
  | [], [], r, r', h, hh => by
    have e : r = r' := hh.2
    subst e; exact Nat.le_refl _
  | [], _ :: _, _, _, _, hh => hh.2.elim
  | _ :: _, [], _, _, _, hh => hh.2.elim
  | v :: vs, tm :: tms, r, r', h, hh => by
    obtain ⟨q, q2, h1, h2, -, -, ⟨-, hp⟩, h3⟩ := hh
    obtain ⟨-, h4h, -, -, -, h4⟩ := h3
    obtain ⟨-, h5h, -, -, -, h5⟩ := h4
    obtain ⟨-, h6, -, -, -, h7⟩ := h5
    have := majSegs_le_h x vs tms q2 r' h6 h7
    have := hp.2.2.2.2.2.1
    have := hp.2.2.2.2.2.2
    omega

theorem ctsOut_le_h [XHost] {Loc : BitVec 64 → List Handle → Prop} {rt rt' c : BitVec 64}
    {cs : List (CValH × Nat)} {h : Heap} (hh : (Nest.CtsOut Loc rt rt' c cs).holds h) :
    rt.toNat ≤ c.toNat ∧ c.toNat + 8 ≤ rt'.toNat := by
  obtain ⟨cw, h1, -, -, -, ⟨-, hp⟩, -⟩ := hh
  exact ⟨hp.2.2.1, by have := hp.2.2.2; omega⟩

/-- **An outside major's segment, closed**: the segments of the keys done (to `q`), the TMAJ words at `q`, the ds
list at `q + 64` in two parts, the CS bytes up to `q1`, the family check's bytes `[q1, q2)`. -/
theorem seg_close [XHost] (x : MjA) (msd : List TargetMajor) (tms : List (List (BitVec 64))) (m : TargetMajor)
    (tm : List (BitVec 64)) (r q q1 q2 c : BitVec 64) (avs : List (BitVec 32)) (n : Nat)
    (hl : msd.length = tms.length) (hmn : m.member = none)
    (hp : TmOK m tm ∧ tmPfvs tm = x.L ∧ tmNfs tm = 0#64 ∧ m.pfvs = x.params ∧ m.nfs = [] ∧
      q.toNat + 64 ≤ q1.toNat ∧ q1.toNat ≤ q2.toNat)
    (hr : m.ds = List.take m.nPc (List.map BitVec.toNat avs) ∧ tmDs tm = q + 64#64 ∧ tmCtors tm = c + 8#64 ∧
      (q + 64#64).toNat + 4 * avs.length ≤ c.toNat) :
    (majSegs x msd tms r q ∗ ((q ↦₆₄* tm) ∗ (IbList (q + 64#64) (avs.take n) ∗
      (IbList (q + 64#64 + BitVec.ofNat 64 (4 * (avs.take n).length)) (avs.drop n) ∗
      (Nest.CtsOut (Nest.LpsEnv (x.ma 0).E) (q + 64#64 + BitVec.ofNat 64 (4 * avs.length)) q1 c m.ctors ∗
        memRegion q1 (q2.toNat - q1.toNat)))))) ⊢
      majSegs x (msd ++ [m]) (tms ++ [tm]) r q2 := by
  refine entails_trans (sepConj_mono_right ?_) (majSegs_snoc x m tm msd tms r q q2 hl)
  simp only [majSegs]
  refine entails_trans ?_ (sepExists_intro q1)
  refine entails_trans ?_ (sepExists_intro q2)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
  refine entails_trans ?_ (pure_intro ⟨h1, h2, h3, h4, h5, h6, h7⟩)
  have e0 : (⌜q2 = q2⌝ : SepProp) = emp := by rw [← sepConj_emp ⌜q2 = q2⌝, pure_sepConj_of_true rfl]
  rw [e0, sepConj_emp]
  refine sepConj_mono_right ?_
  simp only [G4T.IbTargetMajorOf.MajRest, hmn]
  rw [← sepConj_assoc, ← sepConj_assoc]
  refine sepConj_mono_left ?_
  refine entails_trans ?_ (sepExists_intro avs)
  refine entails_trans ?_ (sepExists_intro c)
  refine entails_trans ?_ (pure_intro hr)
  rw [← X86WP.Heap.WordList.words32_append, List.take_append_drop]
  exact entails_refl _

variable [XHost] (T : TierI) (L : Leaf.EnvLink T.V)

omit [XHost] in
theorem addr_succ (K : BitVec 64) (c i : Nat) :
    K + BitVec.ofNat 64 (c * i) + BitVec.ofNat 64 c = K + BitVec.ofNat 64 (c * (i + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_succ]; omega

omit [XHost] in
theorem sub1 (x : BitVec 64) (n : Nat) (h : x.toNat = n) (h1 : 1 ≤ n) : (x - 1#64).toNat = n - 1 := by
  have := x.isLt
  rw [BitVec.toNat_sub, h]; simp only [BitVec.toNat_ofNat]; omega

theorem kparts_eq (K : BitVec 64) (kw : List (BitVec 64)) (i : Nat) (h : 3 * i ≤ kw.length) :
    (K ↦₆₄ᵣ* kw) = ((K ↦₆₄ᵣ* kw.take (3 * i)) ∗ ((K + BitVec.ofNat 64 (24 * i)) ↦₆₄ᵣ* kw.drop (3 * i))) := by
  conv => lhs; rw [← List.take_append_drop (3 * i) kw]
  rw [pointsToWords64RO_append, List.length_take, Nat.min_eq_left h, show 8 * (3 * i) = 24 * i by omega]

theorem kparts_succ (K : BitVec 64) (kw : List (BitVec 64)) (i : Nat) (h : 3 * (i + 1) ≤ kw.length) :
    ((K ↦₆₄ᵣ* kw.take (3 * i)) ∗ ((K + BitVec.ofNat 64 (24 * i)) ↦₆₄ᵣ* kw.drop (3 * i))) =
      ((K ↦₆₄ᵣ* kw.take (3 * (i + 1))) ∗ ((K + BitVec.ofNat 64 (24 * (i + 1))) ↦₆₄ᵣ* kw.drop (3 * (i + 1)))) := by
  rw [← kparts_eq K kw i (by omega), ← kparts_eq K kw (i + 1) h]

theorem pts32_memRegion' (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

/-- The frame's 24 bytes at `32(%rsp)` with the one-name list written in their first 4. -/
theorem frame24 (a : BitVec 64) (v : BitVec 32) (h : 4 + 20 ≤ 2 ^ 64) :
    ((a ↦₃₂ v) ∗ memRegion (a + BitVec.ofNat 64 4) 20) ⊢ memRegion a 24 := by
  show _ ⊢ memRegion a (4 + 20)
  rw [memRegion_split a 4 20 h]
  exact sepConj_mono_left (pts32_memRegion' a v)

omit [XHost] in
theorem meas_pin (n i j : Nat) (hi : i < n) (hj : j < 2 ^ 32) :
    (n - i) * 2 ^ 34 - 2 ^ 33 - (j + 1) < (n - i) * 2 ^ 34 - 2 ^ 33 - j := by
  omega

omit [XHost] in
theorem meas_next (n i j : Nat) (hi : i < n) (hj : j < 2 ^ 32) :
    (n - (i + 1)) * 2 ^ 34 < (n - i) * 2 ^ 34 - 2 ^ 33 - j := by
  have e : n - i = (n - (i + 1)) + 1 := by omega
  rw [e, Nat.add_mul, Nat.one_mul]
  omega

omit [XHost] in
/-- An owned u32 list split at a 64-bit index register `j` (as `F9.words32RO_splitB`). -/
theorem words32_splitB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) :
    IbList a vs =
      IbList a (vs.take j.toNat) ∗ ((a + j * 4#64) ↦₃₂ vs.getD j.toNat 0#32) ∗
        IbList (a + j * 4#64 + 4#64) (vs.drop (j.toNat + 1)) := by
  conv => lhs; rw [← List.take_append_drop j.toNat vs]
  unfold IbList
  rw [X86WP.Heap.WordList.words32_append, List.drop_eq_getElem_cons hj, X86WP.Heap.pointsToWords32_cons,
    List.length_take, Nat.min_eq_left (Nat.le_of_lt hj), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]
  have e : BitVec.ofNat 64 (4 * j.toNat) = j * 4#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]; omega
  rw [e]

/-- The ds list of an outside major, split at `j`, with its CS bytes: `MajRest` again. -/
theorem rest_close (x : MjA) (m : TargetMajor) (tm : List (BitVec 64)) (r q c : BitVec 64)
    (avs : List (BitVec 32)) (j : BitVec 64) (hj : j.toNat < avs.length) (hmn : m.member = none)
    (hr : m.ds = List.take m.nPc (List.map BitVec.toNat avs) ∧ tmDs tm = r ∧ tmCtors tm = c + 8#64 ∧
      r.toNat + 4 * avs.length ≤ c.toNat) :
    ((IbList r (avs.take j.toNat) ∗ ((r + j * 4#64) ↦₃₂ avs.getD j.toNat 0#32) ∗
        IbList (r + j * 4#64 + 4#64) (avs.drop (j.toNat + 1))) ∗
      Nest.CtsOut (Nest.LpsEnv (x.ma 0).E) (r + BitVec.ofNat 64 (4 * avs.length)) q c m.ctors) ⊢
      G4T.IbTargetMajorOf.MajRest (x.ma 0) m tm r q := by
  simp only [G4T.IbTargetMajorOf.MajRest, hmn]
  refine entails_trans ?_ (sepExists_intro avs)
  refine entails_trans ?_ (sepExists_intro c)
  refine entails_trans ?_ (pure_intro hr)
  rw [← words32_splitB r j avs hj]
  exact entails_refl _

end ConLecheX86.Prove.F11.G4.P4
