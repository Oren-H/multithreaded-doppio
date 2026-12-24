import ConLecheX86.F2.Compose.FrPost.AreasZero
import ConLecheX86.F2.Compose.SketchC
import ConLecheX86.F2.Walk.Support
import ConLecheX86.F2.Entries.JunctionAreas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs bytesOf textImage)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Entries.BridgeProof
open ConLecheX86.Prove.F0.Layout (zeroAreas at')
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK padOf)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf mapOf_is)
open ConLecheX86.F2.Compose.C (PartsF2 KeepCells)
open ConLecheX86.F2.Compose (Again0 AgainAny again0_any)
open ConLecheX86.F2.Walk.Support
open ConLecheX86.F2.Compose.FrPost.AreasZero

namespace ConLecheX86.F2.Compose.FrPost.AreasJunction

/-! ## Where the cells lie -/

theorem supp_bytes {Q : BitVec 64 → HeapCell → Prop} (p : BitVec 64) (bs : List (BitVec 8)) (hq : ∀ x b, (x - p).toNat < bs.length → Q x (.rw b)) :
    Supp Q (p ↦ₛ bs) := by
  intro h hh
  obtain ⟨-, rfl⟩ := pointsToBytes_holds.mp hh
  refine ⟨fun x c hc => ?_, fun _ => rfl⟩
  simp only [Heap.bytesK] at hc
  split at hc
  · rename_i hx
    cases hc
    exact hq x _ hx
  · cases hc

theorem supp_emp {Q : BitVec 64 → HeapCell → Prop} : Supp Q emp := by
  intro h hh
  have e : h = Heap.empty := hh
  subst e
  exact ⟨fun x c hc => (by cases hc), fun _ => rfl⟩

theorem supp_exists {α : Sort _} {Q : BitVec 64 → HeapCell → Prop} {P : α → SepProp} (h : ∀ v, Supp Q (P v)) : Supp Q (∃∗ v, P v) :=
  fun g ⟨v, hv⟩ => h v g hv

theorem supp_zeroAreas {Q : BitVec 64 → HeapCell → Prop} (W : BitVec 64) (l : List (Nat × Nat))
    (hq : ∀ p ∈ l, ∀ x b, (x - at' W p.1).toNat < p.2 → Q x (.rw b)) : Supp Q (zeroAreas W l) := by
  induction l with
  | nil => exact supp_emp
  | cons p l ih =>
    obtain ⟨o, n⟩ := p
    refine supp_sepConj (supp_bytes _ _ fun x b hx => ?_) (ih fun p hp => hq p (List.mem_cons_of_mem _ hp))
    rw [List.length_replicate] at hx
    exact hq (o, n) List.mem_cons_self x b hx

/-- Where the kept words lie: in the state block, or in the place of its copy with the word behind it. -/
def KeptAt (a : CallArgs) (x : BitVec 64) : Prop := (x - Wof a).toNat < 4096 ∨ (57737216 ≤ (x - Wof a).toNat ∧ (x - Wof a).toNat < 57741320)

/-- **The areas' cells**: read-write cells of the work region, none of them where the kept words lie. -/
theorem areasZ_supp [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (hB : BootOK a)
    (hS : ConLecheX86.Check.SliceOk a.work a.wlen) :
    Supp (fun x c => RegionCell code ro k0 k1 a x c ∧ (∃ b, c = .rw b) ∧ ¬ KeptAt a x) (AreasZ a) := by
  refine supp_zeroAreas _ _ fun p hp x b hx => ?_
  obtain ⟨hlo, hhi⟩ := zeroList_place (mapOf_is hok) a.b.size p hp
  have hap := zeroList_apart (mapOf_is hok) a.b.size p hp
  have hB' : (padOf a.work).toNat + 2097152 ≤ a.wlen := hB
  have hS' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hS
  have hL : Lof a = a.wlen - (padOf a.work).toNat := rfl
  have hW : (Wof a).toNat = (a.work.toNat + (padOf a.work).toNat) % 2 ^ 64 := by show (a.work + padOf a.work).toNat = _; rw [BitVec.toNat_add]
  have e := toNat_eq_add_sub x (at' (Wof a) p.1)
  have e1 : (at' (Wof a) p.1).toNat = ((Wof a).toNat + p.1) % 2 ^ 64 := by
    show (Wof a + BitVec.ofNat 64 p.1).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (x - Wof a).toNat = p.1 + (x - at' (Wof a) p.1).toNat := by
    rw [BitVec.toNat_sub]
    have := (Wof a).isLt; have := x.isLt
    omega
  refine ⟨?_, ⟨b, rfl⟩, by unfold KeptAt; omega⟩
  show InBlock a.work a.wlen x.toNat
  refine ⟨(padOf a.work).toNat + p.1 + (x - at' (Wof a) p.1).toNat, by omega, ?_⟩
  omega

/-- A word of the state block. -/
theorem supp_word {S p v : BitVec 64} (o : Nat) (hp : p = S + BitVec.ofNat 64 o) (ho : o + 8 ≤ 4096) : Supp (fun x _ => (x - S).toNat < 4096) (p ↦₆₄ v) := by
  refine supp_pt64 _ _ fun j hj b => ?_
  rw [hp, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := S.isLt
  omega

/-- A word at an offset of the state block or of the copy's place. -/
theorem supp_mono {Q Q' : BitVec 64 → HeapCell → Prop} {P : SepProp} (h : ∀ x c, Q x c → Q' x c) (hP : Supp Q P) : Supp Q' P :=
  fun g hg => ⟨fun x c hc => h x c ((hP g hg).1 x c hc), (hP g hg).2⟩

/-- A byte of a block, by its distance from the base. -/
theorem off_word (w : BitVec 64) (o j : Nat) (h : o + j < 2 ^ 64) : (w + BitVec.ofNat 64 o + BitVec.ofNat 64 j - w).toNat = o + j := by
  have := w.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The copy's place and the word behind it. -/
theorem again0_supp (a : CallArgs) : Supp (fun x _ => KeptAt a x) (Again0 (Wof a)) := by
  unfold Again0
  refine supp_sepConj (supp_memRegion _ _ fun x b hx => Or.inr ?_) (supp_pt64 _ _ fun j hj b => Or.inr ?_)
  · rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hx
    rw [BitVec.toNat_sub]
    have := (Wof a).isLt; have := x.isLt
    omega
  · rw [off_word (Wof a) 57741312 j (by omega)]; omega

/-- The words that `fr_main` hands back beside the junction lie in the state block and in the copy's place. -/
theorem keepCells_supp (a : CallArgs) (top B : BitVec 64) : Supp (fun x _ => KeptAt a x) (KeepCells a top B) := by
  have w : ∀ {p v : BitVec 64} (o : Nat), p = Wof a + BitVec.ofNat 64 o → o + 8 ≤ 4096 → Supp (fun x _ => KeptAt a x) (p ↦₆₄ v) :=
    fun o hp ho => supp_mono (fun _ _ h => Or.inl h) (supp_word o hp ho)
  unfold KeepCells
  exact supp_sepConj (w 1216 rfl (by decide)) <| supp_sepConj (w 2144 rfl (by decide)) <|
    supp_sepConj (supp_exists fun v => w 4088 rfl (by decide)) <| supp_sepConj (w 512 rfl (by decide)) <|
    supp_sepConj (w 1208 rfl (by decide)) <| supp_sepConj (w 1408 rfl (by decide)) <| supp_sepConj (w 520 rfl (by decide)) (again0_supp a)

/-! ## A supported part and other cells of the region, on one supported heap -/

/-- **A supported part and other cells of the region, on one supported heap.** `P` gives `F` supported in `R` beside the kept cells `K`; it also gives `A`, whose cells are read-write cells
of `R` outside `Z`; the kept cells lie in `Z`. Then the cells of `A` that `F` does not hold are taken out of the rest and put beside `F`. -/
theorem supported_meet {R : BitVec 64 → HeapCell → Prop} {Z : BitVec 64 → Prop} {P F K A : SepProp}
    (h1 : P ⊢ SupportedIn R F ∗ (K ∗ anyHeap)) (h2 : P ⊢ A ∗ anyHeap)
    (hA : Supp (fun x c => R x c ∧ (∃ b, c = .rw b) ∧ ¬ Z x) A) (hK : Supp (fun x _ => Z x) K) :
    P ⊢ SupportedIn R (meet (F ∗ anyHeap) (A ∗ anyHeap)) ∗ (K ∗ anyHeap) := by
  intro h hp
  obtain ⟨f, _, hd, e, ⟨hF, hs, hm⟩, k, r, hd2, rfl, hKk, -⟩ := h1 h hp
  obtain ⟨s, t, hd3, e3, hAs, -⟩ := h2 h hp
  have ex : ∀ x, (f.phys x).or ((k.phys x).or (r.phys x)) = (s.phys x).or (t.phys x) := fun x => congrFun (congrArg Heap.phys (e.symm.trans e3)) x
  have key : ∀ x, s.phys x = none ∨ ∃ b, s.phys x = some (.rw b) ∧ k.phys x = none ∧
      ((f.phys x = some (.rw b) ∧ r.phys x = none) ∨ (f.phys x = none ∧ r.phys x = some (.rw b))) := by
    intro x
    rcases hsx : s.phys x with - | c
    · exact Or.inl rfl
    · right
      obtain ⟨-, ⟨b, rfl⟩, hz⟩ := (hA s hAs).1 x c hsx
      have hk : k.phys x = none := by
        rcases hkx : k.phys x with - | c'
        · rfl
        · exact absurd ((hK k hKk).1 x c' hkx) hz
      have k1 := ex x
      have k2 : Heap.CellDisjoint (f.phys x) ((k.phys x).or (r.phys x)) := hd.1 x
      rw [hsx, hk, Option.none_or, Option.some_or] at k1
      rw [hk, Option.none_or] at k2
      refine ⟨b, rfl, hk, ?_⟩
      rcases hf : f.phys x with - | c'
      · rw [hf, Option.none_or] at k1; exact Or.inr ⟨rfl, k1⟩
      · rw [hf, Option.some_or] at k1
        rw [hf, k1] at k2
        rcases k2 with k2 | k2 | ⟨b', k2, -⟩
        · cases k2
        · exact Or.inl ⟨k1, k2⟩
        · cases k2
  let g : Heap := { phys := fun x => if s.phys x = none then f.phys x else s.phys x, mapped := fun _ => false }
  let r' : Heap := { phys := fun x => if s.phys x = none then r.phys x else none, mapped := r.mapped }
  let q1 : Heap := { phys := fun x => if f.phys x = none then s.phys x else none, mapped := fun _ => false }
  let q2 : Heap := { phys := fun x => if s.phys x = none then f.phys x else none, mapped := fun _ => false }
  have hdkr : k.Disjoint r' := by
    refine ⟨fun x => ?_, hd2.2⟩
    show Heap.CellDisjoint (k.phys x) (if s.phys x = none then r.phys x else none)
    split
    · exact hd2.1 x
    · exact Or.inr (Or.inl rfl)
  refine ⟨g, k.union r', ⟨fun x => ?_, fun _ => Or.inl rfl⟩, ?_, ⟨⟨⟨f, q1, ⟨fun x => ?_, fun _ => Or.inr rfl⟩, ?_, hF, trivial⟩,
    ⟨s, q2, ⟨fun x => ?_, fun _ => Or.inr rfl⟩, ?_, hAs, trivial⟩⟩, fun x c hc => ?_, fun _ => rfl⟩, k, r', hdkr, rfl, hKk, trivial⟩
  · show Heap.CellDisjoint (if s.phys x = none then f.phys x else s.phys x) ((k.phys x).or (if s.phys x = none then r.phys x else none))
    rcases key x with e0 | ⟨b, e0, ek, -⟩
    · rw [ite_eq_left e0, ite_eq_left e0]; exact hd.1 x
    · rw [ek, e0, ite_eq_right (Option.some_ne_none _), ite_eq_right (Option.some_ne_none _)]; exact Or.inr (Or.inl rfl)
  · rw [e]
    refine Heap.ext (funext fun x => ?_) (funext fun x => ?_)
    · show (f.phys x).or ((k.phys x).or (r.phys x)) = (if s.phys x = none then f.phys x else s.phys x).or ((k.phys x).or (if s.phys x = none then r.phys x else none))
      rcases key x with e0 | ⟨b, e0, ek, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
      · rw [ite_eq_left e0, ite_eq_left e0]
      · rw [e0, ite_eq_right (Option.some_ne_none _), e1]; rfl
      · rw [e0, ite_eq_right (Option.some_ne_none _), e1, ek, e2]; rfl
    · show (f.mapped x || (k.mapped x || r.mapped x)) = (false || (k.mapped x || r.mapped x))
      rw [hm x]
  · show Heap.CellDisjoint (f.phys x) (if f.phys x = none then s.phys x else none)
    by_cases e0 : f.phys x = none
    · exact Or.inl e0
    · rw [ite_eq_right e0]; exact Or.inr (Or.inl rfl)
  · refine Heap.ext (funext fun x => ?_) (funext fun x => ?_)
    · show (if s.phys x = none then f.phys x else s.phys x) = (f.phys x).or (if f.phys x = none then s.phys x else none)
      rcases key x with e0 | ⟨b, e0, ek, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
      · rw [ite_eq_left e0, e0]; cases f.phys x <;> rfl
      · rw [e0, e1]; rfl
      · rw [e0, e1]; rfl
    · show false = (f.mapped x || false); rw [hm x]; rfl
  · show Heap.CellDisjoint (s.phys x) (if s.phys x = none then f.phys x else none)
    by_cases e0 : s.phys x = none
    · exact Or.inl e0
    · rw [ite_eq_right e0]; exact Or.inr (Or.inl rfl)
  · refine Heap.ext (funext fun x => ?_) (funext fun x => ?_)
    · show (if s.phys x = none then f.phys x else s.phys x) = (s.phys x).or (if s.phys x = none then f.phys x else none)
      by_cases e0 : s.phys x = none
      · rw [ite_eq_left e0, ite_eq_left e0, e0, Option.none_or]
      · rw [ite_eq_right e0, ite_eq_right e0, Option.or_none]
    · show false = (s.mapped x || false); rw [(hA s hAs).2 x]; rfl
  · have hc' : (if s.phys x = none then f.phys x else s.phys x) = some c := hc
    split at hc'
    · exact hs x c hc'
    · exact ((hA s hAs).1 x c hc').1

/-- **The supported front beside the kept words, and the areas from the same heap**: the front with the areas, supported, beside the kept words. -/
theorem front_areas [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (hB : BootOK a)
    (hS : ConLecheX86.Check.SliceOk a.work a.wlen) {P F : SepProp} {top B : BitVec 64}
    (h1 : P ⊢ SupportedIn (RegionCell code ro k0 k1 a) F ∗ KeepCells a top B ∗ anyHeap) (h2 : P ⊢ AreasZ a ∗ anyHeap) :
    P ⊢ SupportedIn (RegionCell code ro k0 k1 a) (meet (F ∗ anyHeap) (AreasZ a ∗ anyHeap)) ∗ KeepCells a top B ∗ anyHeap :=
  supported_meet h1 h2 (areasZ_supp hok hB hS) (keepCells_supp a top B)

/-! ## The junction of the parts with the areas -/

/-- The copy's place and the word behind it are cells of the work region. -/
theorem againAny_supportedIn [Host] {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (hB : BootOK a) (hS : ConLecheX86.Check.SliceOk a.work a.wlen) (hL : 57741320 ≤ Lof a) :
    AgainAny (Wof a) ⊢ SupportedIn (RegionCell code ro k0 k1 a) (AgainAny (Wof a)) := by
  have hB' : (padOf a.work).toNat + 2097152 ≤ a.wlen := hB
  have hS' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hS
  have hL' : Lof a = a.wlen - (padOf a.work).toNat := rfl
  have hW : (Wof a).toNat = (a.work.toNat + (padOf a.work).toNat) % 2 ^ 64 := by show (a.work + padOf a.work).toNat = _; rw [BitVec.toNat_add]
  have key : ∀ x b, (x - Wof a).toNat < 57741320 → RegionCell code ro k0 k1 a x (.rw b) := by
    intro x b hx
    rw [BitVec.toNat_sub] at hx
    have := (Wof a).isLt; have := x.isLt
    exact ⟨(padOf a.work).toNat + (x - Wof a).toNat, by rw [BitVec.toNat_sub]; omega, by rw [BitVec.toNat_sub]; omega⟩
  refine supportedIn_intro ?_
  unfold AgainAny
  refine supp_sepConj (supp_memRegion _ _ fun x b hx => key x b ?_) (supp_exists fun v => supp_pt64 _ _ fun j hj b => key _ b ?_)
  · rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hx
    rw [BitVec.toNat_sub]
    have := (Wof a).isLt; have := x.isLt
    omega
  · rw [off_word (Wof a) 57741312 j (by omega)]; omega

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- **The supported front with the areas, beside the extra words and the copy's place with the word 0, is the supported junction.** The form of `Walk.Support.jp_supportedIn'`. -/
theorem ja_supportedIn [XHost] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (a : CallArgs)
    (hB : BootOK a) (hS : ConLecheX86.Check.SliceOk a.work a.wlen) (hE : P.ElOK a) :
    SupportedIn (RegionCell code ro k0 k1 a)
        (meet ((FrontOutRQ (P.M a).I (P.Q a) a.b a.pb (Wof a) (P.B a) (P.lo a)
          (P.top a - 8#64) ∗ P.TierIn a) ∗ anyHeap) (AreasZ a ∗ anyHeap)) ∗ (ExtraCells a (P.top a) (P.B a) ∗ Again0 (Wof a)) ⊢
      SupportedIn (RegionCell code ro k0 k1 a) (JA P a) := by
  refine entails_trans (sepConj_mono_right (entails_trans (sepConj_mono (extra_supportedIn (code := code) (ro := ro) (k0 := k0) (k1 := k1) a _ _ hB (P.ret_in a hB hE hS))
    (entails_trans (again0_any _) (againAny_supportedIn a hB hS (P.again_in a hE)))) supportedIn_sepConj)) ?_
  exact entails_trans supportedIn_sepConj (supportedIn_mono (pure_intro hE))

/-- `Walk.Support.supportedIn_frontOutE` with the areas: the front read at a state whose `rsp` is `top - 8`. -/
theorem supportedIn_frontOutE_areas [XHost] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (a : CallArgs)
    (e : MachineData) (hrsp : e.regs.rsp.toBitVec = P.top a - 8#64) :
    SupportedIn (RegionCell code ro k0 k1 a)
        (meet ((FrontOutQ (P.M a).I (P.Q a) a.b a.pb (Wof a) (P.B a) (P.lo a) e ∗ P.TierIn a) ∗ anyHeap) (AreasZ a ∗ anyHeap)) ⊢
      SupportedIn (RegionCell code ro k0 k1 a)
        (meet ((FrontOutRQ (P.M a).I (P.Q a) a.b a.pb (Wof a) (P.B a) (P.lo a) (P.top a - 8#64) ∗ P.TierIn a) ∗ anyHeap)
          (AreasZ a ∗ anyHeap)) := by
  unfold FrontOutQ
  rw [hrsp]
  exact fun _ h => h

/-! ## The fold's goal -/

end ConLecheX86.F2.Compose.FrPost.AreasJunction

/-! ## The axioms of what this file adds -/
