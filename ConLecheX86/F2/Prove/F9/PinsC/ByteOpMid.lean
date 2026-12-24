import ConLecheX86.F2.Prove.F9.PinsC.ByteOpCuts
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Heap.Words
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Hand.F2.Prove.F9.ArmsBase2R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F1.Decl (DeclCells DeclRd)

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

variable [XHost]

/-- A load whose fact the proof supplies: the stepping takes it from the context. -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} (a : BitVec 64) (w : Width) (v : w.type) (hr : MemRd (Satisfies P) a w v)
    (h : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := h hr

/-- A judgement over the memories of `P` may use one of them (a satisfiable frame of the cells). -/
theorem wpS_mem {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} (h : ∀ m, Satisfies P m → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) :=
  fun m hm => h m hm m hm

/-- The stack at a cut between the prologue and the epilogue: the callees' area, their return cell, the frame. -/
theorem mid_stack {lo t0 s0 : BitVec 64} (hsp : s0 + 104#64 = t0) (hsa : StackArea lo t0)
    (hneed : lo.toNat + 2048 ≤ t0.toNat) (hal : t0.toNat % 16 = 8) :
    StackArea lo (s0 - 8#64) ∧ StackAt 0 (s0 - 8#64) ∧ X86WP.RdOK s0 112 ∧ X86WP.WrOK s0 112 ∧
      s0.toNat % 16 = 0 ∧ lo.toNat + 1936 ≤ (s0 - 8#64).toNat ∧ lo.toNat + 112 ≤ t0.toNat := by
  have ht := t0.isLt
  have hr8 : s0 - 8#64 = t0 - BitVec.ofNat 64 112 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hroom : lo.toNat + 112 ≤ t0.toNat := by lia
  have h8 : StackArea lo (s0 - 8#64) := by rw [hr8]; exact hsa.below hroom
  have hg := hsa.guard (slack := 112) hroom
  have he : s0 - (t0 - BitVec.ofNat 64 112) = 8#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨h8, h8.guard (by have := h8.1; lia), hg.1.within (by rw [he]; decide), hg.2.within (by rw [he]; decide), ?_,
    ?_, hroom⟩
  · rw [← hsp] at hal; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [hr8]; have := t0.isLt; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia

/-- **The slots of the table of built-in handles at a state of the arms**: their words, what they stand for, the
access fact; with the store's well-formedness and the well-known names. -/
theorem slots_of {A : ArmsIR} {T : Tables2} (hP : PinsCIR A T) {S B : BitVec 64} {σ : DS A.C} {g : A.G}
    {lo : BitVec 64} (hlo : A.LoOK g lo) (hH : VHeldR A S B σ g) :
    ∃ (hs : List (BitVec 32)) (F0 : SepProp),
      (A.V S B σ g ⊢ X86WP.Heap.pointsToWords32 (S + 8192#64) hs ∗ F0) ∧ PinsOK (stOR A σ) hs ∧
      (A.Acc S B → X86WP.RdOK (S + 8192#64) 16384) ∧ (stOR A σ).WF ∧ WkOK (stOR A σ) (A.fv σ g).wk ∧ (stOR A σ).ctx = [] := by
  obtain ⟨x1, F1, hV1, hS1, hB1, hst1, hfv1, hlo1, hrep1, hacc1, -, -⟩ := hP.split S B σ g lo hlo hH
  refine ⟨x1.hs, (StoreCells2 x1.B x1.S x1.img ∗ T.cells x1.S x1.tv ∗ ConLecheX86.Prove.Env.EnvCells x1.S x1.e ∗
    ConLecheX86.Prove.Env.FuelCell x1.S x1.f ∗ ConLecheX86.Prove.F9.PinsC.LimitCell x1.S x1.lim ∗
    ConLecheX86.Prove.F9.PinsC.WalkArea x1.S x1.gen x1.wb x1.ws ∗ ConLecheX86.Prove.Store.LitCell x1.S x1.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells x1.S x1.num) ∗ F1, ?_, by rw [← hst1]; exact hrep1.pins, ?_,
    by rw [← hst1]; exact hrep1.img.wf, by rw [← hst1, ← hfv1]; exact hrep1.okv.wk, by rw [← hst1]; exact hrep1.closed⟩
  · refine entails_trans hV1 ?_
    simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
    rw [hS1]
    exact Entails.of_eq (by ac_rfl)
  · intro hA
    have h := (hacc1 hA).2.2.2.1
    rw [hS1, hrep1.pins.1] at h
    exact h

/-- The read of slot `j`, from any assertion that holds the arms' cells. -/
theorem rd_slot {A : ArmsIR} {P Rest F0 : SepProp} {S B : BitVec 64} {σ : DS A.C} {g : A.G}
    {hs : List (BitVec 32)} {st : Store} (hpo : PinsOK st hs)
    (hV : A.V S B σ g ⊢ X86WP.Heap.pointsToWords32 (S + 8192#64) hs ∗ F0) (j : Nat) (hj : j < 4096)
    {ea : BitVec 64} (hea : ea = S + BitVec.ofNat 64 (8192 + 4 * j)) (hPV : P ⊢ A.V S B σ g ∗ Rest) :
    MemRd (Satisfies P) ea .W32 (hs.getD j 0#32) := by
  have hl : hs.length = 4096 := hpo.1
  have h2 : P ⊢ X86WP.Heap.pointsToWords32 (S + 8192#64) hs ∗ (F0 ∗ Rest) :=
    entails_trans hPV (entails_trans (sepConj_mono_left hV) (Entails.of_eq (by rw [sepConj_assoc])))
  have := X86WP.Heap.MemRd.of_words32_in (ea := ea) (off := 4 * j) h2 (by subst hea; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by lia)
  rwa [show 4 * j / 4 = j by lia] at this

/-- The access fact of slot `j`. -/
theorem ac_slot {S : BitVec 64} (h : X86WP.RdOK (S + 8192#64) 16384) (j : Nat) (hj : j < 4096) {ea : BitVec 64}
    (hea : ea = S + BitVec.ofNat 64 (8192 + 4 * j)) : X86WP.RdOK ea 4 := by
  refine h.within ?_
  subst hea
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

section Decl
variable {A : ArmsIR} {P Rest : SepProp} {S B : BitVec 64} {d : ConLecheX86.Prove.F1.Decl.DeclImg} {σ : DS A.C}
  {g : A.G} (hPV : P ⊢ ACellsR A S B d σ g ∗ Rest)
include hPV

/-- The base word of the table of declaration records. -/
theorem rd_db : MemRd (Satisfies P) (S + 1080#64) .W64 d.db :=
  MemRd.of_pts64 (F := _) (entails_trans hPV (by simp only [ACellsR, DeclCells]; xent))

/-- The base word of the area of the records' lists. -/
theorem rd_bb : MemRd (Satisfies P) (S + 1112#64) .W64 d.bb :=
  MemRd.of_pts64 (F := _) (entails_trans hPV (by simp only [ACellsR, DeclCells]; xent))

/-- A read inside word `i` of the declaration records. -/
theorem rd_dw (i : Nat) (hi : i < d.dw.length) (off : Nat) (w : Width) (hoff : off + w.bytes ≤ 8) {ea : BitVec 64}
    (hea : ea = d.db + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 off) :
    MemRd (Satisfies P) ea w ((d.dw.getD i 0#64 >>> (8 * off)).setWidth w.bits) := by
  subst hea
  have h1 : P ⊢ (d.db ↦₆₄* d.dw) ∗ _ := entails_trans hPV (by simp only [ACellsR, DeclCells]; xent)
  rw [X86WP.Heap.WordList.words_cell d.db d.dw i hi, sepConj_assoc] at h1
  have := MemRd.of_pts64_at (off := off) h1 hoff
  rwa [wordOfBytes_bytesW64 _ _ _ hoff] at this

theorem rd_cnt {Lp : BitVec 64} {lps : List Handle} (h : A.LpsL S B d Lp lps) :
    MemRd (Satisfies P) Lp .W32 (BitVec.ofNat 32 lps.length) :=
  fun m hm => A.lps_cnt S B d σ g Lp lps Rest h m (Satisfies.mono (by simpa only [ACellsR] using hPV) hm)

end Decl

/-- What a name decodes from is a name node. -/
theorem nodeN_of_decodeN {st : Store} {h : Handle} {N : Name} (hd : st.decodeN h = some N) :
    ∃ v, st.node? h = some (.n v) := by
  rw [Store.decodeN] at hd
  cases hv : st.viewN? h with
  | none => simp [hv] at hd
  | some w =>
    refine ⟨w, ?_⟩
    simp only [Store.viewN?] at hv
    split at hv
    · rename_i v hn
      simp only [Option.some.injEq] at hv
      rw [hn, hv]
    · simp at hv

/-- A name slot's handle: a name node that stands for the slot's name. -/
theorem slot_name {st : Store} {hs : List (BitVec 32)} (h : PinsOK st hs) {j : Nat} {N : Name}
    (hj : ConLecheX86.Link.gN gH j = some N) :
    st.decodeN (hs.getD j 0#32).toNat = some N ∧ ∃ v, st.node? (hs.getD j 0#32).toNat = some (.n v) := by
  have hd := h.name hj
  exact ⟨hd, nodeN_of_decodeN hd⟩

/-! ## The environment tests of the three operations -/

omit [XHost] in
/-- `ByteArray.size`: one test. -/
theorem envOk_size {env : Env} (h : byteArraySupported env = true) :
    envOk (byteOpNames.getD 0 .anonymous) env = true := by
  have h0 : byteOpNames.getD 0 .anonymous = byteArraySizeName := rfl
  rw [h0]
  simp only [envOk, byteOpGuard, byteOpTowerOk, ite_true, h, beq_self_eq_true, Bool.true_or, Bool.and_self]

omit [XHost] in
theorem envOk_tower {o : Nat} (ho : o < 3) (h0 : o ≠ 0) {env : Env} (h1 : preTower o env = true)
    (h2 : (env.find? bitVecName).isSome = true) (h3 : (env.find? finName).isSome = true)
    (h4 : byteTowerOk env = true) : envOk (byteOpNames.getD o .anonymous) env = true := by
  have hc : o = 1 ∨ o = 2 := by lia
  rcases hc with rfl | rfl
  · have hn : byteOpNames.getD 1 .anonymous = byteArrayGetAsNatName := rfl
    have hne : ¬ byteArrayGetAsNatName = byteArraySizeName := by decide
    rw [hn]
    simp only [preTower, ite_true] at h1
    simp only [envOk, byteOpGuard, byteOpTowerOk, hne, ite_false, ite_true, h1, h2, h3, h4, Bool.or_true, Bool.and_self]
  · have hn : byteOpNames.getD 2 .anonymous = uint8OfNatName := rfl
    have hne : ¬ uint8OfNatName = byteArraySizeName := by decide
    have hne' : ¬ uint8OfNatName = byteArrayGetAsNatName := by decide
    rw [hn]
    simp only [preTower, Bool.and_eq_true, show ¬ (2 : Nat) = 1 by decide, ite_false] at h1
    simp only [envOk, byteOpGuard, byteOpTowerOk, hne, hne', ite_false, h1, h2, h3, h4, Bool.or_true, Bool.and_self]

/-! ## The callees as tests -/

variable (A : ArmsIR)

/-- `byte_arr_ok`: the constants of a byte array literal but `UInt8.ofNat` are stored with their expected types. -/
def tBA : Contract (AArgsR A Unit) := envTC A 1024 (fun _ _ => True) resZ (fun _ env => byteArraySupported env)
/-- `nat_lit_ok`: a `Nat` literal's constants are stored as expected. -/
def tNL : Contract (AArgsR A Unit) := envTC A 1024 (fun _ _ => True) resZ (fun _ env => natLitSupported env)
/-- `byte_tower_ok`: the projections that a byte's number is read through are the expected ones. -/
def tTW : Contract (AArgsR A Unit) := envTC A 1024 (fun _ _ => True) resZ (fun _ env => byteTowerOk env)
/-- `lit_name_ok`: the constant of this name is stored with the shape a literal's constant must have. -/
def tLN : Contract (AArgsR A (Handle × Name)) :=
  envTC A 1024 (fun x t => (t.regs.rdi.toBitVec.setWidth 32).toNat = x.a.1 ∧
      (∃ v, (stOR A x.σ).node? x.a.1 = some (.n v)) ∧ (stOR A x.σ).decodeN x.a.1 = some x.a.2) resZ
    (fun a env => litNameOk env a.2)
/-- `env_find`: the constant of this name is stored. -/
def tEF : Contract (AArgsR A (Handle × Name)) :=
  envTC A 1024 (fun x t => t.regs.rdi.toBitVec.toNat = x.a.1 ∧
      (∃ v, (stOR A x.σ).node? x.a.1 = some (.n v)) ∧ (stOR A x.σ).decodeN x.a.1 = some x.a.2) resNZ
    (fun a env => (env.find? a.2).isSome)

variable {A} {T : Tables2} (hP : PinsCIR A T) {l : Int64}
include hP

theorem tBA_of (h : (byteArrC T).Meets 0 l) : (tBA A).Meets 0 l :=
  envTC_of_q hP h (by show beNeed ≤ 1024; decide) id (fun _ => rfl) (fun _ => trivial)
    (fun _ _ x1 _ _ _ => ⟨trivial, fun b hb => (Option.some.inj hb).symm⟩)
theorem tNL_of (h : (natLitC T).Meets 0 l) : (tNL A).Meets 0 l :=
  envTC_of_q hP h (by show beNeed ≤ 1024; decide) id (fun _ => rfl) (fun _ => trivial)
    (fun _ _ x1 _ _ _ => ⟨trivial, fun b hb => (Option.some.inj hb).symm⟩)
theorem tTW_of (h : (byteTowerC T).Meets 0 l) : (tTW A).Meets 0 l :=
  envTC_of_q hP h (by show beNeed ≤ 1024; decide) id (fun _ => rfl) (fun _ => trivial)
    (fun _ _ x1 _ _ _ => ⟨trivial, fun b hb => (Option.some.inj hb).symm⟩)
theorem tLN_of (h : (litNameC T).Meets 0 l) : (tLN A).Meets 0 l :=
  envTC_of_q hP h (by show beNeed ≤ 1024; decide) Prod.fst (fun _ => rfl) (fun _ => trivial)
    (fun y _ x1 hst _ hr => ⟨⟨hr.1, by rw [hst]; exact hr.2.1⟩, fun b hb => by
      have hb' : (x1.st.decodeN y.a.1).map (litNameOk x1.env) = some b := hb
      rw [hst, hr.2.2, Option.map_some, Option.some.injEq] at hb'
      exact hb'.symm⟩)
theorem tEF_of (h : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 l) : (tEF A).Meets 0 l := envTC_of_find hP h

omit hP in
/-- Two tests at one view hold together. -/
theorem EnvT.and {x : AArgsR A (RecK × Nat)} {φ ψ : Env → Bool} (h1 : EnvT A x φ) (h2 : EnvT A x ψ) :
    EnvT A x (fun env => φ env && ψ env) := by
  obtain ⟨e1, hd1, h1⟩ := h1
  obtain ⟨e2, hd2, h2⟩ := h2
  rw [hd1, Option.some.injEq] at hd2
  subst hd2
  exact ⟨e1, hd1, by simp only [h1, h2, Bool.and_self]⟩

omit hP in
theorem EnvT.mono {x : AArgsR A (RecK × Nat)} {φ ψ : Env → Bool} (h : EnvT A x φ)
    (hi : ∀ env, φ env = true → ψ env = true) : EnvT A x ψ := by
  obtain ⟨e, hd, h⟩ := h
  exact ⟨e, hd, hi e h⟩

omit hP in
/-- A growth of the layout alone keeps the facts of the middle cuts. -/
theorem Mid.step (hFL : NatOpCertify.FvLiftQ A) {x : AArgsR A (RecK × Nat)} {cv : CValH} {N : Name} {g g' : A.G}
    (h : Mid A x cv N g) (hg : A.Grows x.σ g x.σ g') : Mid A x cv N g' :=
  ⟨h.o3, h.nN, h.wf, h.dN, A.grows_trans h.grows hg, A.lo_grows _ _ _ _ _ hg h.lo,
    (hFL x.σ g x.σ.core g' hg).trans h.fv⟩

omit hP in
/-- A test's answer `true` at a middle cut is a fact of the environment of the entry's view. -/
theorem Mid.test {x : AArgsR A (RecK × Nat)} {cv : CValH} {N : Name} {g : A.G} (h : Mid A x cv N g) {env : Env}
    {φ : Env → Bool} {b : Bool} (hd : (A.fv x.σ g).decode (stOR A x.σ) = some env) (hb : b = φ env) (ht : b = true) :
    EnvT A x φ := ⟨env, by rw [← h.fv]; exact hd, by rw [← hb]; exact ht⟩

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
