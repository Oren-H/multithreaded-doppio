import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Leaf.FamKeyCode2
import ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel2
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.Env.Contracts
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F11.Leaf.FamKeyCells2
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Leaf.FamKey
open_if_ns ConLecheX86.Prove.F11.Leaf.FamKey ConLecheX86.Prove.F11.Leaf

open ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel
open ConLecheX86.F2.Prove.F11.Leaf.FamKeyCells
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK ListAt KindAt u32At)
open ConLecheX86.F2.Prove.Env (EnvRep)

set_option maxHeartbeats 4000000

/-- `xcallX hc with y (frame := f)`: a call to a function in the form `xa (rmC ..) p`. -/
local syntax "xcallX " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallX $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15
      ?hregs ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## Small facts -/

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
local syntax "xdropF " term : tactic
macro_rules
  | `(tactic| xdropF $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | with_reducible exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-- **The stack area at the frame of four pushed words and 56 bytes** (`[b, b + 88)`, `b + 88` the entry's `rsp`). -/
theorem frame11 {lo b : BitVec 64} (hlo : lo.toNat ≤ b.toNat) (hb : b.toNat + 88 < 2 ^ 64) :
    memRegion lo ((b + 88#64).toNat - lo.toNat) = memRegion b 8 ∗ (memRegion (b + 8#64) 8 ∗
      (memRegion (b + 16#64) 8 ∗ (memRegion (b + 24#64) 8 ∗ (memRegion (b + 32#64) 8 ∗
        (memRegion (b + 40#64) 8 ∗ (memRegion (b + 48#64) 8 ∗ (memRegion (b + 56#64) 8 ∗
          (memRegion (b + 64#64) 8 ∗ (memRegion (b + 72#64) 8 ∗ (memRegion (b + 80#64) 8 ∗
            memRegion lo (b.toNat - lo.toNat))))))))))) := by
  have e88 : (b + 88#64).toNat = b.toNat + 88 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 88) (by rw [e88]; lia)]
  have e0 : b + 88#64 - BitVec.ofNat 64 88 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e0, e88, show b.toNat + 88 - 88 - lo.toNat = b.toNat - lo.toNat by lia,
    memRegion_split _ 8 80 (by decide), memRegion_split _ 8 72 (by decide), memRegion_split _ 8 64 (by decide),
    memRegion_split _ 8 56 (by decide), memRegion_split _ 8 48 (by decide), memRegion_split _ 8 40 (by decide),
    memRegion_split _ 8 32 (by decide), memRegion_split _ 8 24 (by decide), memRegion_split _ 8 16 (by decide),
    memRegion_split _ 8 8 (by decide)]
  have e1 : b + BitVec.ofNat 64 8 = b + 8#64 := rfl
  have e2 : b + 8#64 + BitVec.ofNat 64 8 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 16#64 + BitVec.ofNat 64 8 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 24#64 + BitVec.ofNat 64 8 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 32#64 + BitVec.ofNat 64 8 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 40#64 + BitVec.ofNat 64 8 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 48#64 + BitVec.ofNat 64 8 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 56#64 + BitVec.ofNat 64 8 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 64#64 + BitVec.ofNat 64 8 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : b + 72#64 + BitVec.ofNat 64 8 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  simp only [sepConj_assoc]

/-- `frame11` at the entry's `rsp` `r` (the cells below it). -/
theorem frame11r {lo r : BitVec 64} (h : lo.toNat + 88 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 88#64) 8 ∗ (memRegion (r - 80#64) 8 ∗
      (memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗ (memRegion (r - 56#64) 8 ∗
        (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
          (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
            memRegion lo ((r - 88#64).toNat - lo.toNat))))))))))) := by
  have hr := r.isLt
  have e : (r - 88#64).toNat = r.toNat - 88 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hf := frame11 (lo := lo) (b := r - 88#64) (by lia) (by lia)
  rw [show r - 88#64 + 88#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hf
  rw [hf, show r - 88#64 + 8#64 = r - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 88#64 + 16#64 = r - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 88#64 + 24#64 = r - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 88#64 + 32#64 = r - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 88#64 + 40#64 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 88#64 + 48#64 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 88#64 + 56#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 88#64 + 64#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 88#64 + 72#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 88#64 + 80#64 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem ofNat_of_toNat {v : BitVec 64} {n : Nat} (h : v.toNat = n) : v = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A stack region less its top 8 bytes (`r - 8` the slot of a call's return address). -/
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hsub : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; lia
  rw [memRegion_split_below (n := 8) (by lia), hsub]

theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- A load of a u32 cell of a list handed over read-only or owned. -/
theorem rd_list32 {P F : SepProp} {ro : Bool} {A : BitVec 64} {vs : List (BitVec 32)}
    (h : P ⊢ ListCells ro A vs ∗ F) {i : Nat} (hi : i < vs.length) :
    X86WP.MemRd (SepProp.Satisfies P) (A + BitVec.ofNat 64 (4 * i)) .W32 (vs.getD i 0#32) := by
  cases ro with
  | false =>
    simp only [ListCells, Bool.false_eq_true, ↓reduceIte] at h
    rw [X86WP.Heap.WordList.words32_cell A vs i hi, sepConj_assoc] at h
    exact MemRd.of_pts32 h
  | true =>
    simp only [ListCells, ↓reduceIte] at h
    rw [ConLecheX86.Prove.F9.words32RO_split A vs i hi, ConLecheX86.Prove.F9.ofNat_mul4] at h
    refine MemRd.of_pts32RO (F := (A ↦₃₂ᵣ* vs.take i) ∗
      ((A + BitVec.ofNat 64 (4 * i) + 4#64) ↦₃₂ᵣ* vs.drop (i + 1)) ∗ F) (SepProp.entails_trans h ?_)
    xent

/-- `rd_list32` under a WP judgement: the load's fact in the context. -/
theorem wpS_rdL [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {ro : Bool} {A : BitVec 64} {vs : List (BitVec 32)}
    (h : P ⊢ ListCells ro A vs ∗ F) {i : Nat} (hi : i < vs.length)
    (k : X86WP.MemRd (SepProp.Satisfies P) (A + BitVec.ofNat 64 (4 * i)) .W32 (vs.getD i 0#32) →
      wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies P) := k (rd_list32 h hi)

/-- A load of any width at byte 0 of word `j` of a word list. -/
theorem rd_word_low {Q F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (h : Q ⊢ (a ↦₆₄* ws) ∗ F) (j : Nat)
    (w : Width) (hj : j < ws.length) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (8 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w ((ws.getD j 0#64).setWidth w.bits) := by
  subst haddr
  rw [ConLecheX86.Prove.Store.words_cell a ws j hj, SepProp.sepConj_assoc] at h
  exact MemRd.of_pts64_low h

/-- A load of width `w` at byte `o` of word `j` of a word list. -/
theorem rd_word_at {Q F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (h : Q ⊢ (a ↦₆₄* ws) ∗ F) (j o : Nat)
    (w : Width) (hj : j < ws.length) (hin : o + w.bytes ≤ 8) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w ((ws.getD j 0#64 >>> (8 * o)).setWidth w.bits) := by
  subst haddr
  rw [ConLecheX86.Prove.Store.words_cell a ws j hj, SepProp.sepConj_assoc] at h
  have := MemRd.of_pts64_at (off := o) h hin
  rwa [wordOfBytes_bytesW64 _ _ _ hin] at this

theorem wpS_open1 [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

/-- `m ⊨ anyHeap ∗ R` from a memory that holds `R` and more. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem find_pre [XHost] (X : ConLecheX86.F2.Prove.Env.FindArgs) (s : MachineData) (r : Int64) :
    ConLecheX86.F2.Prove.Env.envFindC.pre X (callEntry s r).noMem =
      StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec X.img ∗
      ConLecheX86.Prove.Env.EnvCells s.regs.r14.toBitVec X.e ∗
      ConLecheX86.Prove.Env.FuelCell s.regs.r14.toBitVec X.f := rfl

theorem find_post [XHost] (X : ConLecheX86.F2.Prove.Env.FindArgs) (s : MachineData) (r : Int64) (s2 : MachineData) :
    ConLecheX86.F2.Prove.Env.envFindC.post X (callEntry s r).noMem s2 = ∃∗ f' : Nat, ⌜f' ≤ X.f⌝ ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec X.img ∗
        ConLecheX86.Prove.Env.EnvCells s.regs.r14.toBitVec X.e ∗
        ConLecheX86.Prove.Env.FuelCell s.regs.r14.toBitVec f') := rfl

theorem crec_uni [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    (hrep : EnvRep st V img e) (hacc : EnvAcc e) (h : CRecAt e c rax rdx) (S : BitVec 64) :
    ∃ ws lim o, rax = rdx + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      rdx.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK rdx (8 * ws.length) ∧
      (EnvCells S e ⊢ (rdx ↦₆₄* ws) ∗ anyHeap) ∧
      (∀ p ks, ListAt ws lim p ks → EnvListAt e (rdx + BitVec.ofNat 64 (8 * p)) ks) := by
  obtain ⟨o, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := h
  · subst h2
    refine ⟨e.ews, e.et, o, h1, h3, hrep.et_le, hrep.eb_geom.2, RdOK.of_wr hacc.1, ?_,
      fun p ks hl => ⟨p, Or.inl ⟨rfl, hl⟩⟩⟩
    have : EnvCells S e ⊢ (e.eb ↦₆₄* e.ews) ∗ ?Fa := by unfold EnvCells; xent
    exact SepProp.entails_trans this (sepConj_mono_right (entails_anyHeap _))
  · subst h2
    refine ⟨e.rws, e.rt, o, h1, h3, hrep.rt_le, (Nat.le_of_lt hrep.rb_geom.2), RdOK.of_wr hacc.2.2.2, ?_,
      fun p ks hl => ⟨p, Or.inr ⟨rfl, hl⟩⟩⟩
    have : EnvCells S e ⊢ (e.rb ↦₆₄* e.rws) ∗ ?Fb := by unfold EnvCells; xent
    exact SepProp.entails_trans this (sepConj_mono_right (entails_anyHeap _))

/-- A record whose kind byte is 4 is an IND record. -/
theorem ind_of_kind {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 4) : ∃ cv caps, c = .indInfo cv caps := by
  obtain ⟨-, -, -, -, hK⟩ := h
  cases c <;> simp only [KindAt] at hK
  all_goals first
    | exact ⟨_, _, rfl⟩
    | (exfalso; have := hK.1; lia)
    | (exfalso; lia)

/-- The low byte of a word is its field `0, 8`. -/
theorem fld_lo8 (w : BitVec 64) : fld w 0 8 = (w.setWidth 8).toNat := by
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]

/-- A sub-span of a readable word array, at word `j`, byte `off`. -/
theorem rdok_at [XHost] {base : BitVec 64} {N : Nat} (h : RdOK base N) {j off n : Nat} (hj : 8 * j + off + n ≤ N)
    {addr : BitVec 64} (haddr : addr = base + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 off) : RdOK addr n := by
  have e : addr = base + BitVec.ofNat 64 (8 * j + off) := by
    rw [haddr, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e]; exact h.sub _ _ hj

/-- A level-list node (second form): its count word is word 1, units `h + 2` (low half) and `h + 3`, inside the
arena; the low unit is the count (below `2^32`). -/
theorem ls_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {vs : List Handle}
    (hv : st.viewLs? h = some vs) :
    h + 4 ≤ img.us.length ∧ img.us.getD (h + 2) 0 = BitVec.ofNat 32 vs.length ∧ vs.length < 2 ^ 32 := by
  have hn : st.node? h = some (.ls vs) := by
    cases hn : st.node? h with
    | none => simp [Store.viewLs?, hn] at hv
    | some w => cases w <;> simp_all [Store.viewLs?]
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs : (h : Nat) + ent.node.units ≤ st.top := (hok.wf2.span h ent he).2
  have hw : 4 ≤ ent.node.units := by
    rw [hnode]; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte]; lia
  have hfit := hok.wf2.fits h ent he
  rw [hnode] at hfit
  simp only [Node.fits, decide_eq_true_eq] at hfit
  have hf := (hok.arena.node h ent he).2
  rw [hnode] at hf
  have := hok.wf2.top_le
  rw [hok.arena.len]
  refine ⟨by lia, ?_, hfit⟩
  have hl := ConLecheX86.Prove.Store.u64At_low img.us (h + 2)
  rw [hf.1, BitVec.toNat_ofNat] at hl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← hl]
  have : vs.length < 2 ^ 64 := by lia
  lia

/-- A level-list view survives a store extension. -/
theorem viewLs_ext {st st' : Store} (hx : st.Ext st') {h : Nat} {vs : List Handle} (hv : st.viewLs? h = some vs) :
    st'.viewLs? h = some vs := by
  have hn : st.node? h = some (.ls vs) := by
    cases hn : st.node? h with
    | none => simp [Store.viewLs?, hn] at hv
    | some w => cases w <;> simp_all [Store.viewLs?]
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hn' : st'.node? h = some (.ls vs) := by
    simp only [Store.node?, Option.map_eq_some_iff]; exact ⟨ent, hx.nodes _ _ he, hnode⟩
  simp [Store.viewLs?, hn']

/-- The room at its top is the room from that floor. -/
theorem ibfrom_of_room {S rb rt rl : BitVec 64} (h : IbRoomOK rb rt rl) : IbRoom S rb rt rl ⊢ IbFrom S rb rl rt := by
  unfold IbFrom
  refine Entails.sepExists_right rt ?_
  rw [Nat.sub_self, memRegion_zero, sepConj_emp]
  exact SepProp.pure_intro ⟨h, Nat.le_refl _⟩

/-- A zero-extended u32 read of a word's low half is the word's field `0, 32`. -/
theorem zx_lo32 (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = fld w 0 32 := by
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]; lia

/-- A zero-extended u32 read of a word's high half is the word's field `32, 32`. -/
theorem zx_hi32 (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = fld w 32 32 := by
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia

/-- The cells of a knot image besides the arena. -/
def KRestF [XHost] (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

/-- `KCells` as the arena's units and the rest (second form of `Whnf.KCells_eq`). -/
theorem KCells_eqF [XHost] (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ KRestF V S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KRestF, sepConj_assoc]

/-- A live expression node lies inside the arena (second form of `Whnf.live_facts`: units). -/
theorem live_factsF {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨-, -, h2, h3, h4⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have hu : 3 ≤ (Node.e e).units := by
    unfold Node.units; split
    · lia
    · have : 3 ≤ (Node.e e).words := by
        cases e <;> simp only [Node.words] <;> (try split) <;> lia
      lia
  have := hok.wf2.cap_le
  have := hok.arena.len
  refine ⟨by lia, by lia, by lia, by lia, h4⟩

/-- The tag byte of a live expression node, zero-extended (second form of `Whnf.tag_val`: the header unit). -/
theorem tag_valF {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [ConLecheX86.Prove.Store.tagOf]
  exact ConLecheX86.F2.Prove.F5.HLB.tagXu (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv).1 hlt

/-- A WP judgement with an entailment of its own memory assertion in the context. -/
theorem wpS_haveE [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P X G : SepProp} (h : P ⊢ X ∗ G) (k : (P ⊢ X ∗ G) → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies P) := k h

/-! ## The model, at the tier -/

section Proof

variable [XHost] (T : TierI)

/-- The parameters and the family names as handles. -/
abbrev dsH (x : FkA) : List Handle := x.dsw.map BitVec.toNat
abbrev csH (x : FkA) : List Handle := x.csw.map BitVec.toNat

/-- The whole model. -/
noncomputable abbrev whole (a : IArgs T FkA) : RM Unit :=
  @familyKeyChecksF2 RState T.I a.a.mode a.fe a.a.d a.a.us (dsH a.a) (csH a.a)

/-- The rest from family `i`. -/
noncomputable abbrev rO (a : IArgs T FkA) (i : Nat) : RM Unit :=
  @restO RState T.I a.a.mode a.fe a.a.d a.a.us (dsH a.a) (csH a.a) i

/-- The rest from family `i`'s argument `j`, the telescope at `tc`. -/
noncomputable abbrev rI (a : IArgs T FkA) (i : Nat) (tc : Handle) (j : Nat) : RM Unit :=
  @restI RState T.I a.a.mode a.fe a.a.d a.a.us (dsH a.a) (csH a.a) i tc j

/-- What the loops have done: every run of the rest from `σi` is a run of the whole model from `σ0`. -/
def Done (w r : RM Unit) (σ0 σi : RState) : Prop :=
  ∀ σ', r σi = .ok ((), σ') → w σ0 = .ok ((), σ')

omit [XHost] in
theorem Done.congr {w r r' : RM Unit} {σ0 σi : RState} (hd : Done w r σ0 σi) (e : r' = r) :
    Done w r' σ0 σi := e ▸ hd

omit [XHost] in
theorem Done.step {w r r' : RM Unit} {σ0 σi σj : RState} (hd : Done w r σ0 σi) (e : r σi = r' σj) :
    Done w r' σ0 σj := fun σ' h => hd σ' (by rw [e]; exact h)

/-! ## The cuts -/

/-- The ghost of a loop head: family `i`, argument `j`, the telescope `tc`, the model state, the image, the fuel
word, the room's top. -/
structure G where
  i : Nat
  j : Nat
  tc : Handle
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

inductive Cut (T : TierI) | entry | c (g : G T) | spine (g : G T)

/-- The entry's memory. -/
def ERest (a : IArgs T FkA) (R : SepProp) (ra : Int64) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ (ListCells a.a.dsRO a.a.dsA a.a.dsw ∗ ListCells a.a.csRO a.a.csA a.a.csw) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The frame of a loop head (`b` = `rsp`): the return cell, the four saved words, the pad, the six argument
slots (`d`, `us`, `ds`, `nds`, the family pointer, the families left). -/
def Frame (a : IArgs T FkA) (ra : Int64) (t : MachineData) (b : BitVec 64) (i : Nat) : SepProp :=
  ((b + 88#64) ↦₆₄ ra.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 48#64) 8 ∗
    ((b + 40#64) ↦₆₄ BitVec.ofNat 64 (a.a.csw.length - i)) ∗
    ((b + 32#64) ↦₆₄ (a.a.csA + BitVec.ofNat 64 (4 * i))) ∗
    ((b + 24#64) ↦₆₄ BitVec.ofNat 64 a.a.dsw.length) ∗ ((b + 16#64) ↦₆₄ a.a.dsA) ∗
    ((b + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.us) ∗ (b ↦₆₄ BitVec.ofNat 64 a.a.d)

/-- A loop head's memory. -/
def LRest (a : IArgs T FkA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  Frame T a ra t s.regs.rsp.toBitVec g.i ∗ KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
    IbRoom a.S a.rb g.rt a.rl ∗ (ListCells a.a.dsRO a.a.dsA a.a.dsw ∗ ListCells a.a.csRO a.a.csA a.a.csw) ∗
    memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

omit [XHost] in
/-- The frame given back: every cell a region. -/
theorem Frame.free (a : IArgs T FkA) (ra : Int64) (t : MachineData) (b : BitVec 64) (i : Nat) :
    Frame T a ra t b i ⊢ memRegion (b + 88#64) 8 ∗ memRegion (b + 80#64) 8 ∗ memRegion (b + 72#64) 8 ∗
      memRegion (b + 64#64) 8 ∗ memRegion (b + 56#64) 8 ∗ memRegion (b + 48#64) 8 ∗ memRegion (b + 40#64) 8 ∗
      memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 16#64) 8 ∗ memRegion (b + 8#64) 8 ∗
      memRegion b 8 := by
  delta Frame
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_refl _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))))))))))

/-- The facts of both loop heads. -/
def Common (nd : Nat) (a : IArgs T FkA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (fkcC T nd).args a s0 ∧ (fkcC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    KRep T.V a.fe g.x g.σ ∧ KGeom T.V a.x g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

/-- The outer head, before family `g.i`. -/
def CRegs (nd : Nat) (a : IArgs T FkA) (t s : MachineData) (g : G T) : Prop :=
  Common T nd a t s g ∧ g.i ≤ a.a.csw.length ∧ Done (whole T a) (rO T a g.i) a.σ g.σ

/-- The inner head, before family `g.i`'s argument `g.j`, the telescope `g.tc` in `r12`, `j` in `r13`. -/
def SRegs (nd : Nat) (a : IArgs T FkA) (t s : MachineData) (g : G T) : Prop :=
  Common T nd a t s g ∧ g.i < a.a.csw.length ∧ g.j ≤ a.a.dsw.length ∧ s.regs.r13.toBitVec.toNat = g.j ∧
    s.regs.r12.toBitVec.toNat = g.tc ∧ LiveE g.σ.store g.tc ∧ Done (whole T a) (rI T a g.i g.tc g.j) a.σ g.σ

def cuts (nd : Nat) (a : IArgs T FkA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_family_key_checks"
    | .c _ => "ib_family_key_checks__c"
    | .spine _ => "ib_family_key_checks__spine"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fkcC T nd).args a s ∧ (fkcC T nd).acc a s
    | .c g => fun s => CRegs T nd a t s g
    | .spine g => fun s => SRegs T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies (ERest T a R ra s)
    | .c g => fun s => SepProp.Satisfies (LRest T a R ra t s g)
    | .spine g => fun s => SepProp.Satisfies (LRest T a R ra t s g)
  meas
    | .entry => fun _ => (a.a.csw.length + 1) * 2 ^ 65
    | .c g => fun _ => (a.a.csw.length - g.i) * 2 ^ 65
    | .spine g => fun _ => (a.a.csw.length - g.i - 1) * 2 ^ 65 + (a.a.dsw.length - g.j) + 1

/-! ## The regions -/

set_option maxRecDepth 8192 in
theorem r_entry {k : Nat} (hk : XInfixAt FamKeyCode.code k) (nd : Nat) (hnd : 96 ≤ nd)
    (a : IArgs T FkA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((fkcC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, h9, hlive, hus, hnm⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs.1
  obtain ⟨hka, hra, ⟨hdacc, hcacc⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h88 : a.lo.toNat + 88 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) h88
  delta ERest
  rw [frame11r h88]
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xrun hk
  xcut (.c ⟨0, 0, 0, a.σ, a.x, a.φ, a.rt⟩)
  · refine ⟨⟨?_, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, hsp ▸ hal, hrep, KGeom.refl _,
      Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩, Nat.zero_le _,
      Done.congr (fun _ h => h) (@restO_zero RState T.I _ _ _ _ _ _)⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 88#64 + 88#64
      rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
  · rw [hbx, hbp, h12, h13, ofNat_of_toNat h9, h8, ofNat_of_toNat hcx, hdx, ofNat_of_toNat hsi,
      ofNat_of_toNat hdi] at hm
    delta LRest Frame
    dsimp only
    have e1 : s.regs.rsp.toBitVec - 88#64 + 88#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    rw [e1, show s.regs.rsp.toBitVec - 88#64 + 80#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 88#64 + 72#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 88#64 + 64#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 88#64 + 56#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 88#64 + 48#64 = s.regs.rsp.toBitVec - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 88#64 + 40#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 88#64 + 32#64 = s.regs.rsp.toBitVec - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 88#64 + 24#64 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 88#64 + 16#64 = s.regs.rsp.toBitVec - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 88#64 + 8#64 = s.regs.rsp.toBitVec - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      Nat.sub_zero, Nat.mul_zero, BitVec.add_zero, Nat.sub_self, memRegion_zero]
    xsep hm
  · lia

set_option maxRecDepth 8192 in
theorem r_c {k : Nat} (hk : XInfixAt FamKeyCode.code k) (L : EnvLink T.V) (c nd : Nat) (hnd : 96 + c ≤ nd)
    (hTy : ∀ fe st img e, T.V.envOK fe st img e → ∀ n ci, fe.findV st n = some ci →
      (st.decodeE ci.cv.type).isSome)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : ∀ mode, (famTeleXK T mode L c).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (hil : (instLPXK T L c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (a : IArgs T FkA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((fkcC T nd).Outcome 0 a R ra t) (.c g) := by
  xenter hk
  obtain ⟨⟨htsp, h14s, h15s, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, halg, hrep, hgeo, hext, hφ, hext_pk, hrt, hroom⟩,
    hile, hdone⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hsi, hdx, hcx, h8, h9, hlive, hus, hnm⟩, hrep0, hφt, hlim, hneed, hroom0⟩ := id hargs.1
  obtain ⟨hka, hra, ⟨hdacc, hcacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by lia)
  rw [hts] at hsr hsw
  have hcl : a.a.csw.length < 2 ^ 64 := h9 ▸ s0.regs.r9.toBitVec.isLt
  delta LRest Frame
  xstep 4
  rotate_left
  ·
    rename_i hnz
    have hilt : g.i < a.a.csw.length := by
      have h1 := beq_eq_false_iff_ne.1 hnz
      refine Nat.lt_of_not_le (fun hc => h1 ?_)
      rw [show a.a.csw.length - g.i = 0 by lia]
    have hrdc : RdOK (a.a.csA + BitVec.ofNat 64 (4 * g.i)) 4 := hcacc.sub _ _ (by lia)
    refine wpS_rdL (ro := a.a.csRO) (A := a.a.csA) (vs := a.a.csw) (F := ?Fc) ?hc hilt (fun hmc => ?_)
    case hc => xent
    xrun hk
    have hci : a.a.csw.getD g.i 0#32 ∈ a.a.csw := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
      exact List.getElem_mem hilt
    have hnode : ∃ v, g.σ.store.node? (a.a.csw.getD g.i 0#32).toNat = some (.n v) := by
      obtain ⟨v, hv⟩ := hnm _ hci
      refine ⟨v, ?_⟩
      simp only [Store.node?, Option.map_eq_some_iff] at hv ⊢
      obtain ⟨ent, he, hn⟩ := hv
      exact ⟨ent, hext.nodes _ _ he, hn⟩
    have hka1 := hka.of_geom hgeo
    have hφ64 : g.φ < 2 ^ 64 := by have : fuelTop = 4611686018427387904 := rfl; lia
    have hlo8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
    have e96 : (t.regs.rsp.toBitVec - BitVec.ofNat 64 96).toNat = t.regs.rsp.toBitVec.toNat - 96 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia
    have hts96 : t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 := by
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      rw [← hts96]; exact harea.below (by lia)
    rw [split8 hlo8]
    xcallHe hef with (⟨g.σ.store, a.fe, g.x.img, L.img g.x.env, (a.a.csw.getD g.i 0#32).toNat, 0, g.φ⟩ :
      ConLecheX86.F2.Prove.Env.FindArgs) (frame := F1)
    case hd => decide
    case hmem =>
      rw [find_pre, get64_rsp, memRegion_zero, emp_sepConj]
      rw [h14s, h15s, hS, hB, show (8 : BitVec 64) = 8#64 from rfl]
      simp only [KCells, KnotWords, L.cells, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs =>
      refine ⟨⟨hrep.1, L.ok _ _ _ _ hrep.2.2.1, hnode, ?_⟩, hφ64⟩
      show (BitVec.setWidth 64 (a.a.csw.getD g.i 0#32)).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    case hacc =>
      show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec g.x.img ∧
        ConLecheX86.Prove.Env.EnvAcc (L.img g.x.env)
      rw [h14s, h15s, hS, hB]
      exact ⟨hka1.1, L.acc _ _ _ hka1.2.2.1⟩
    case hstk =>
      have h1 := harea8.guard (slack := 0) (by rw [← hts96, e96]; lia)
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      exact h1
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ibKW.out_end_of T hends (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14s)
        (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15s) hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 hres
      obtain ⟨hfind, hdi1, -, -, -⟩ := hres
      rw [find_post]
      refine wpS_open1 (fun f' hf' => ?_)
      refine wpS_conseq (M' := SepProp.Satisfies (LRest T a R ra t s ⟨g.i, g.j, g.tc, g.σ, g.x, f', g.rt⟩))
        (fun m hm => ?_) ?_
      · delta LRest Frame
        dsimp only
        rw [split8 hlo8]
        simp only [get64_rsp, memRegion_zero, emp_sepConj] at hm
        try dsimp only at hm
        rw [h14s, h15s, hS, hB, show (8 : BitVec 64) = 8#64 from rfl] at hm
        simp only [KCells, KnotWords, L.cells, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell] at hm ⊢
        xsep hm
      delta LRest Frame
      dsimp only
      xstep 2
      ·
        xend
        exact ibKW.out_end T GiveUp.reject h14s h15s rfl hkept (end_any hm (by xent))
      rename_i _ hnz1
      have hne : s1.regs.rax.toBitVec ≠ 0#64 := beq_eq_false_iff_ne.1 hnz1
      have hrepE := L.ok _ _ _ _ hrep.2.2.1
      obtain ⟨ci, hci1, hcrec⟩ : ∃ ci, a.fe.findV g.σ.store (a.a.csw.getD g.i 0#32).toNat = some ci ∧
          CRecAt (L.img g.x.env) ci s1.regs.rax.toBitVec s1.regs.rdx.toBitVec := by
        revert hfind
        dsimp only
        cases a.fe.findV g.σ.store (a.a.csw.getD g.i 0#32).toNat with
        | none => intro h; exact absurd h.1 hne
        | some ci => intro h; exact ⟨ci, rfl, h⟩
      obtain ⟨ws, lim, o, hrax, hcok, hlim1, hgeoE, hrdE, hEw, hEL⟩ :=
        crec_uni hrepE (L.acc _ _ _ hka1.2.2.1) hcrec a.S
      have ho6 : o + 6 ≤ ws.length := by have := hcok.1; lia
      refine wpS_haveE (X := EnvCells a.S (L.img g.x.env)) (G := ?GE)
        (by simp only [KCells, L.cells]; xent) (fun hPE => ?_)
      have hPW := SepProp.entails_trans hPE
        (SepProp.entails_trans (sepConj_mono_left hEw) (Entails.of_eq (sepConj_assoc _ _ _)))
      have rk := rd_word_low hPW o .W8 (by lia) (addr := s1.regs.rax.toBitVec) hrax
      have ak : RdOK s1.regs.rax.toBitVec 1 := rdok_at hrdE (j := o) (off := 0) (by lia)
        (by rw [hrax]; simp)
      xstep 4
      ·
        xend
        exact ibKW.out_end T GiveUp.reject h14s h15s rfl hkept (end_any hm (by xent))
      rename_i _ hk4
      have hk4' : fld (ws.getD o 0#64) 0 8 = 4 := by rw [fld_lo8, hk4]; rfl
      obtain ⟨cv, caps, rfl⟩ := ind_of_kind hcok hk4'
      have hlp := hcok.2.2.1
      have hlpw : fld (ws.getD (o + 1) 0#64) 32 32 < ws.length := by
        have h1 : fld (ws.getD (o + 1) 0#64) 32 32 + ConLecheX86.Prove.Env.listWords cv.lps.length ≤ lim := hlp.1
        simp only [ConLecheX86.Prove.Env.listWords] at h1; lia
      obtain ⟨vs0, hvs0⟩ := Option.isSome_iff_exists.1 hus
      have hvs := viewLs_ext hext hvs0
      obtain ⟨hus2, hus1, hvs32⟩ := ls_facts hrep.1 hvs
      have hB15 : s.regs.r15.toBitVec = a.B := by rw [h15s]; exact hB
      refine wpS_haveE (X := X86WP.Heap.pointsToWords32 a.B g.x.img.us) (G := ?GS)
        (by simp only [KCells, StoreCells2]; xent) (fun hPS => ?_)
      have r12r := rd_word_at hPW (o + 1) 4 .W32 (by lia) (by decide)
        (addr := s1.regs.rax.toBitVec + 12#64) (by
          rw [hrax, BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
      have a12 : RdOK (s1.regs.rax.toBitVec + 12#64) 4 := rdok_at hrdE (j := o + 1) (off := 4) (by lia)
        (by rw [hrax, BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
      have hus64 : a.a.us < 2 ^ 64 := hsi ▸ s0.regs.rsi.toBitVec.isLt
      have eus : s.regs.r15.toBitVec + BitVec.ofNat 64 a.a.us * 4#64 + 8#64 =
          a.B + BitVec.ofNat 64 (4 * (a.a.us + 2)) := by
        rw [hB15, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
      have rus := X86WP.Heap.MemRd.of_words32_ix (ea := s.regs.r15.toBitVec + BitVec.ofNat 64 a.a.us * 4#64 + 8#64)
        (a := a.B) (idx := BitVec.ofNat 64 a.a.us) (c := 8) (j := a.a.us + 2) (by rw [hB15]) rfl
        (by rw [BitVec.toNat_ofNat]; lia) (by decide) hPS (by lia)
      have aus : RdOK (s.regs.r15.toBitVec + BitVec.ofNat 64 a.a.us * 4#64 + 8#64) 4 := by
        rw [eus]; exact (hka1.1.2.1).sub _ _ (by lia)
      xstep 4
      have hlpo : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32))).toNat =
          fld (ws.getD (o + 1) 0#64) 32 32 := zx_hi32 _
      have ead : s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32)) * 8#64
          = s1.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * fld (ws.getD (o + 1) 0#64) 32 32) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hlpo]; lia
      have rlp := rd_word_low hPW (fld (ws.getD (o + 1) 0#64) 32 32) .W32 hlpw
        (addr := s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32)) *
          8#64) ead
      have alp : RdOK (s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32)) *
          8#64) 4 := rdok_at hrdE (j := fld (ws.getD (o + 1) 0#64) 32 32) (off := 0) (by lia)
        (by rw [ead]; simp)
      xrun hk
      ·
        xend
        exact ibKW.out_end T GiveUp.reject h14s h15s rfl hkept (end_any hm (by xent))
      rename_i _ hcnt
      have hlc : fld (ws.getD (fld (ws.getD (o + 1) 0#64) 32 32) 0#64) 0 32 = cv.lps.length := hlp.2.1
      have hus1' : g.x.img.us.getD (a.a.us + 2) 0 = BitVec.ofNat 32 vs0.length := hus1
      have hu := ConLecheX86.F2.Prove.F5.HLB.unit_val hus1' hvs32
      have hlen : vs0.length = cv.lps.length := by
        have h1 := congrArg BitVec.toNat hcnt
        rw [zx_lo32, hlc, hu] at h1
        lia
      xcallX (hft a.a.mode) with (⟨a.S, a.B, a.fe, g.x, g.σ, f', false, a.lo, a.lim,
          ⟨cv, caps, a.S, a.rb, a.rl, g.rt⟩⟩ : KArgs T.V FTA) (frame := F2)
      case hmem =>
        delta KAt
        dsimp only [ftSig]
        refine SepProp.entails_trans (Q := IbRoom a.S a.rb g.rt a.rl ∗ ?Rt) (by xent) ?_
        refine SepProp.entails_trans (sepConj_mono_left (ibfrom_of_room hroom)) ?_
        xent
      case h14 => show s.regs.r14.toBitVec = a.S; rw [h14s]; exact hS
      case h15 => exact hB15
      case hregs => exact viewE_of_decodeE (hTy _ _ _ _ hrep.2.2.1 _ _ hci1)
      case hxa => exact ⟨rfl, rfl, hcrec⟩
      case hrep => exact hrep
      case hn => exact Nat.le_trans (show f' ≤ g.φ from hf') (Nat.le_trans hφ hφt)
      case htop => exact Nat.le_trans (show f' ≤ g.φ from hf') (Nat.le_trans hφ hφt)
      case hlo => exact hlim
      case hneed => show a.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hka1
      case hxacc => exact hra.mono hrt hroom.le2
      case harea => exact harea8
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ibKW.out_end_of T hg' (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14s)
          (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15s) hkept (end_any hm' (by xent))))
      case hret =>
        intro s2 v σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        delta KAt
        dsimp only [ftSig]
        unfold IbFrom
        refine wpS_open1 (fun top htop => ?_)
        obtain ⟨hroomT, hrtT⟩ := htop
        refine wpS_conseq (M' := SepProp.Satisfies (LRest T a R ra t s ⟨g.i, g.j, g.tc, σ2, x2, φ2, top⟩))
          (fun m hm => ?_) ?_
        · delta LRest Frame
          dsimp only
          rw [← junk_join hrt hrtT]
          xsep hm
        delta LRest Frame
        dsimp only
        have hx2e : x2.env = g.x.env := hgeo2.2.2.1
        refine wpS_haveE (X := EnvCells a.S (L.img g.x.env)) (G := ?GE2)
          (by simp only [KCells, L.cells, hx2e]; xent) (fun hPE2 => ?_)
        have hPW2 := SepProp.entails_trans hPE2
          (SepProp.entails_trans (sepConj_mono_left hEw) (Entails.of_eq (sepConj_assoc _ _ _)))
        have rlp2 := rd_word_low hPW2 (fld (ws.getD (o + 1) 0#64) 32 32) .W32 hlpw
          (addr := s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32)) *
            8#64) ead
        xrun hk
        have hf'' : f' ≤ g.φ := hf'
        have hφ2' : φ2 ≤ f' := hφ2
        have hv32 : (v : Nat) < 2 ^ 32 := LiveE.lt32 hrep2.1.wf hres2.2
        have hka2 : KAcc T.V a.S a.B x2 := hka1.of_geom hgeo2
        xcallX hil with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim,
            ⟨cv.lps, a.a.us, vs0, v, .env (s1.regs.rdx.toBitVec +
              BitVec.ofNat 64 (8 * fld (ws.getD (o + 1) 0#64) 32 32))⟩⟩ : KArgs T.V ILA) (frame := F3)
        case hmem =>
          delta KAt
          dsimp only [ilpSig]
          xent
        case h14 => show s.regs.r14.toBitVec = a.S; rw [h14s]; exact hS
        case h15 => exact hB15
        case hregs =>
          refine ⟨?_, ?_, viewLs_ext hext2 hvs, ?_, ?_, hres2.2⟩
          · show s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32)) * 8#64 +
              4#64 = _
            rw [ead]; rfl
          · show s.regs.r15.toBitVec + BitVec.ofNat 64 a.a.us * 4#64 + 16#64 =
              s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * a.a.us + 16)
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (fld (ws.getD (o + 1) 0#64) 32 32) 0#64))).toNat =
              min cv.lps.length vs0.length
            rw [zx_lo32, hlc, hlen, Nat.min_self]
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = v
            have hv : s2.regs.rax.toBitVec.toNat = (v : Nat) := hres2.1
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hv, Nat.mod_eq_of_lt hv32,
              Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide))]
        case hxa =>
          show EnvListAt (L.img x2.env) _ cv.lps
          rw [hx2e]; exact hEL _ _ hlp
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hφ2' (Nat.le_trans hf'' (Nat.le_trans hφ hφt))
        case htop => exact Nat.le_trans hφ2' (Nat.le_trans hf'' (Nat.le_trans hφ hφt))
        case hlo => exact hlim
        case hneed => show a.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact hka2
        case hxacc => trivial
        case harea => exact harea8
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ibKW.out_end_of T hg' (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14s)
            (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15s) hkept (end_any hm' (by xent))))
        case hret =>
          intro s3 v3 σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          delta KAt
          dsimp only [ilpSig]
          xrun hk
          have hv3 : (v3 : Nat) < 2 ^ 32 := LiveE.lt32 hrep3.1.wf hres3.2
          have hdl : a.a.dsw.length < 2 ^ 64 := hcx ▸ s0.regs.rcx.toBitVec.isLt
          have hc : (csH a.a).drop g.i = (a.a.csw.getD g.i 0#32).toNat :: (csH a.a).drop (g.i + 1) := by
            have hl : g.i < (csH a.a).length := by simp only [csH, List.length_map]; exact hilt
            rw [List.drop_eq_getElem_cons hl]
            simp only [csH, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt,
              Option.getD_some]
          have hkey := @restO_key RState T.I a.a.mode a.fe a.a.d a.a.us (dsH a.a) (csH a.a) g.i _ hc _ _ _ _ _ _ _ _
            (by rw [T.store_eq]; exact hci1) (by rw [T.store_eq]; exact hvs) hlen hM2
            (by rw [T.store_eq]; exact viewLs_ext hext2 hvs) hM3
          xcut (.spine ⟨g.i, 0, v3, σ3, x3, φ3, top⟩)
          · refine ⟨⟨?_, h14s, h15s, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, halg, hrep3,
              KGeom.trans hgeo (KGeom.trans hgeo2 hgeo3), ConLecheX86.Model.Store.Ext.trans hext (ConLecheX86.Model.Store.Ext.trans hext2 hext3),
              Nat.le_trans (show φ3 ≤ φ2 from hφ3) (Nat.le_trans hφ2' (Nat.le_trans hf'' hφ)), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (ConLecheX86.Model.Store.Ext.trans hext2 hext3) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)),
              Nat.le_trans hrt hrtT, hroomT⟩, hilt, Nat.zero_le _, rfl, ?_, hres3.2, Done.step hdone hkey⟩
            · exact htsp
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = v3
              have hv : s3.regs.rax.toBitVec.toNat = (v3 : Nat) := hres3.1
              rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hv, Nat.mod_eq_of_lt hv3,
                Nat.mod_eq_of_lt (Nat.lt_trans hv3 (by decide))]
          · delta LRest Frame
            dsimp only
            xsep hm
          · show (a.a.csw.length - g.i - 1) * 2 ^ 65 + (a.a.dsw.length - 0) + 1 < (a.a.csw.length - g.i) * 2 ^ 65
            lia
  ·
    rename_i hz
    have hieq : g.i = a.a.csw.length := by
      have h1 : (BitVec.ofNat 64 (a.a.csw.length - g.i)).toNat = 0 := by rw [hz]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at h1
      lia
    xrun hk
    xend
    have hr : rO T a g.i = pure () :=
      @restO_end RState T.I _ _ _ _ _ _ _ (by simp only [csH, List.length_map]; lia)
    have hw : whole T a a.σ = .ok ((), g.σ) := hdone g.σ (by rw [hr]; rfl)
    refine ibKW.out_ret T () g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ hkept
      ⟨⟨hw, trivial, hrep, IGeom.of_kgeom T hgeo, hka.of_geom hgeo, hext, hφ, hext_pk, hrt, hroom⟩, hgeo.2.2.1⟩ ?_
    · show s.regs.rsp.toBitVec + 96#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · have hm' := Satisfies.mono (sepConj_mono_left (Frame.free T a ra t s.regs.rsp.toBitVec g.i))
        (show _ ⊨ Frame T a ra t s.regs.rsp.toBitVec g.i ∗ _ from hm)
      have hb : s.regs.rsp.toBitVec.toNat + 88 < 2 ^ 64 := by have := t.regs.rsp.toBitVec.isLt; lia
      rw [htsp, frame11 (lo := a.lo) (b := s.regs.rsp.toBitVec) (by lia) hb]
      dsimp only [fkcSig]
      xsep hm'

set_option maxRecDepth 8192 in
theorem r_spine {k : Nat} (hk : XInfixAt FamKeyCode.code k) (c nd : Nat) (hnd : 96 + c ≤ nd)
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hdq : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hi1 : (inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (a : IArgs T FkA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((fkcC T nd).Outcome 0 a R ra t) (.spine g) := by
  xenter hk
  obtain ⟨⟨hrsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs0, hacc0⟩, hal, hrep, hgeo, hext, hφ, hext_pk, hrt, hroom⟩,
    hi, hj, h13, h12, hlive, hdone⟩ := hpre
  obtain ⟨-, -, ⟨hdi, -, -, hcx, -, h9, hdlive, -, -⟩, -, hφa, hlim, hneed, -⟩ := id hargs0.1
  obtain ⟨hka, -, ⟨hdacc, -⟩, harea⟩ := id hacc0
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have harea' : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact harea
  have htr := t.regs.rsp.toBitVec.isLt
  have hsr : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 := by
    rw [hrsp]; exact (BitVec.add_sub_cancel _ _).symm
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    rw [hsr]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea'.below (n := 96) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hS' : a.S = s.regs.r14.toBitVec := by rw [h14, hS]
  have hB' : a.B = s.regs.r15.toBitVec := by rw [h15, hB]
  have hacc : KAcc T.V a.S a.B g.x := hka.of_geom hgeo
  have hφt : g.φ ≤ fuelTop := Nat.le_trans hφ hφa
  have hnds : a.a.dsw.length < 2 ^ 64 := by have := s0.regs.rcx.toBitVec.isLt; lia
  have hncs : a.a.csw.length < 2 ^ 64 := by have := s0.regs.r9.toBitVec.isLt; lia
  have hd64 : a.a.d < 2 ^ 64 := by have := s0.regs.rdi.toBitVec.isLt; lia
  obtain ⟨hfr, hfw⟩ : StackAt 88 t.regs.rsp.toBitVec := harea'.guard (by lia)
  rw [← hsr] at hfr hfw
  have hBw : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := hB' ▸ hacc.1.2.1
  delta LRest Frame
  rw [KCells_eqF, hB']
  rcases Nat.lt_or_ge g.j a.a.dsw.length with hjn | hjn
  ·
    have hj64 : s.regs.r13.toBitVec.toNat < a.a.dsw.length := by lia
    obtain ⟨htc0, htc3, hwsl, htcl, htc32⟩ := live_factsF hrep.1 hlive
    have hdm : a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32 ∈ a.a.dsw := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj64, Option.getD_some]
      exact List.getElem_mem _
    have hdl : LiveE g.σ.store (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat := LiveE.ext hext (hdlive _ hdm)
    have hdrop : (dsH a.a).drop g.j =
        (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat :: (dsH a.a).drop (g.j + 1) := by
      have hl : g.j < (dsH a.a).length := by simp only [dsH, List.length_map]; lia
      rw [List.drop_eq_getElem_cons hl, h13]
      simp [dsH, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjn]
    rw [listCells_splitB a.a.dsRO a.a.dsA s.regs.r13.toBitVec a.a.dsw hj64]
    rcases Bool.eq_false_or_eq_true a.a.dsRO with hro | hro
    ·
      simp only [Cell32, hro, ↓reduceIte]
      xrun hk
      all_goals try (
        exfalso
        have heq : s.regs.r13.toBitVec = BitVec.ofNat 64 a.a.dsw.length := by assumption
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnds] at this
        lia)
      all_goals try (
        xend
        exact ibKW.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
          (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent)))
      have ht7 : BitVec.setWidth 8 (g.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32) = 7#8 := by assumption
      obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hlive
      have htag := tag_valF hrep.1 hv
      rw [h12] at ht7
      rw [ht7] at htag
      obtain ⟨dom, body, rfl⟩ : ∃ dom body, ev = .forallE dom body := by
        cases ev <;> simp [ConLecheX86.Prove.Store.tagOf] at htag ⊢
      obtain ⟨hdomL, hbodyL, hd3, hb3⟩ := echild2 hrep.1.wf hv (Or.inr (Or.inr rfl))
      have hd32 := natLt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right dom 3) hd3) htc32)
      have hb32 := natLt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right body 3) hb3) htc32)
      have hcell32 := (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).isLt
      xcallK hin with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
        ⟨(a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat, false, a.a.d⟩⟩ : KArgs T.V HFD) (frame := F1)
      case hmem =>
        simp only [KAt]
        rw [KCells_eqF, hB']
        xent
      case h14 => exact hS'.symm
      case h15 => exact hB'.symm
      case hregs =>
        refine ⟨?_, rfl, ?_, hdl⟩
        · show (BitVec.setWidth 64 (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32)).toNat =
            (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat
          rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by lia)
        · show (BitVec.ofNat 64 a.a.d).toNat = a.a.d
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
      case hrep => exact hrep
      case hn => show g.φ ≤ knotFuel; rw [← fuelTop_eq]; exact hφt
      case htop => exact hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg hm'
        exact Runs.done (Or.inl (ibKW.out_end_of T hg h14 h15 hkept
          (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
      case hret =>
        intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        simp only [KAt]
        have hr1 : s1.regs.rax.toBitVec.toNat = v1 := hres1.1
        have hl1 : LiveE σ1.store v1 := hres1.2
        have hφ1' : φ1 ≤ g.φ := hφ1
        have hX1 : g.σ.store.Ext σ1.store := hext1
        have hX1_pk := hext1_pk
        obtain ⟨-, -, -, -, hv132⟩ := live_factsF hrep1.1 hl1
        have hv1 := hX1.viewE? hv
        obtain ⟨-, htc3', -, htcl', -⟩ := live_factsF hrep1.1 (LiveE.ext hX1 hlive)
        have hG1 : KGeom T.V g.x x1 := hgeo1
        have hacc1 : KAcc T.V a.S a.B x1 := hacc.of_geom hG1
        have hBw1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB' ▸ hacc1.1.2.1
        have hfo1 : FieldsOK2 x1.img.us g.tc (.e (.forallE dom body)) :=
          ConLecheX86.F2.Prove.F11.viewE_fields hrep1.1.arena hv1
        have hdomv : x1.img.us.getD (s.regs.r12.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 dom := by
          rw [h12]; exact hfo1.1
        have hm1' : (T.K a.fe fuelTop false).infer a.a.d (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat g.σ =
            .ok (v1, σ1) := hm1
        rw [KCells_eqF, hB']
        xrun hk
        xcallK hdq with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨v1, dom, a.a.d⟩⟩ : KArgs T.V HHD)
          (frame := F2)
        case hmem =>
          simp only [KAt]
          rw [KCells_eqF, hB']
          xent
        case h14 => exact hS'.symm
        case h15 => exact hB'.symm
        case hregs =>
          refine ⟨?_, ?_, ?_, hl1, LiveE.ext hX1 hdomL⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1
            exact ConLecheX86.Prove.F7.Whnf.zext32 hr1 hv132
          · exact ConLecheX86.F2.Prove.F5.HLB.unit_val hdomv hd32
          · show (BitVec.ofNat 64 a.a.d).toNat = a.a.d
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
        case hrep => exact hrep1
        case hn => show φ1 ≤ knotFuel; rw [← fuelTop_eq]; lia
        case htop => show φ1 ≤ fuelTop; lia
        case hlo => exact hlim
        case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact hacc1
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg hm'
          exact Runs.done (Or.inl (ibKW.out_end_of T hg h14 h15 hkept
            (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
        case hret =>
          intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [KAt]
          have hr2 : s2.regs.rax.toBitVec.toNat = v2.toNat := hres2
          have hφ2' : φ2 ≤ φ1 := hφ2
          have hX2 : σ1.store.Ext σ2.store := hext2
          have hX2_pk := hext2_pk
          have hm2' : (T.K a.fe fuelTop false).defeq a.a.d v1 dom σ1 = .ok (v2, σ2) := hm2
          have hv2 := hX2.viewE? hv1
          obtain ⟨-, htc3'', -, htcl'', -⟩ :=
            live_factsF hrep2.1 (LiveE.ext (ConLecheX86.Model.Store.Ext.trans hX1 hX2) hlive)
          have hG2 : KGeom T.V g.x x2 := hG1.trans hgeo2
          have hacc2 : KAcc T.V a.S a.B x2 := hacc.of_geom hG2
          have hBw2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hB' ▸ hacc2.1.2.1
          have hfo2 : FieldsOK2 x2.img.us g.tc (.e (.forallE dom body)) :=
            ConLecheX86.F2.Prove.F11.viewE_fields hrep2.1.arena hv2
          have hbodyv : x2.img.us.getD (s.regs.r12.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 body := by
            rw [h12]; exact hfo2.2
          rw [KCells_eqF, hB']
          xrun hk
          all_goals try (
            xend
            exact ibKW.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
              (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent)))
          have hnz : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
          have hv2t : v2 = true := by
            cases v2 with
            | true => rfl
            | false =>
              exfalso
              have h0 : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr2]; rfl)
              rw [h0] at hnz
              simp at hnz
          subst hv2t
          have hσ2 : g.σ.store.Ext σ2.store := ConLecheX86.Model.Store.Ext.trans hX1 hX2
          have hσ2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX2 hX1_pk hX2_pk)
          xcallK hi1 with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim,
            ⟨body, (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat, 0⟩⟩ : KArgs T.V HHN) (frame := F3)
          case hmem =>
            simp only [KAt]
            rw [KCells_eqF, hB']
            xent
          case h14 => exact hS'.symm
          case h15 => exact hB'.symm
          case hregs =>
            refine ⟨?_, ?_, rfl, LiveE.ext hσ2 hbodyL, LiveE.ext hσ2 hdl⟩
            · exact ConLecheX86.F2.Prove.F5.HLB.unit_val hbodyv hb32
            · show (BitVec.setWidth 64 (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32)).toNat =
                (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat
              rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by lia)
          case hrep => exact hrep2
          case hn => show φ2 ≤ fuelTop; lia
          case htop => show φ2 ≤ fuelTop; lia
          case hlo => exact hlim
          case hneed => show a.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hacc => exact hacc2
          case hxacc => trivial
          case harea => exact harea8
          case hal => exact hal0
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg hm'
            exact Runs.done (Or.inl (ibKW.out_end_of T hg h14 h15 hkept
              (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
          case hret =>
            intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            simp only [KAt]
            have hr3 : s3.regs.rax.toBitVec.toNat = v3 := hres3.1
            have hl3 : LiveE σ3.store v3 := hres3.2
            obtain ⟨-, -, -, -, hv332⟩ := live_factsF hrep3.1 hl3
            have hφ3' : φ3 ≤ φ2 := hφ3
            have hX3 : σ2.store.Ext σ3.store := hext3
            have hX3_pk := hext3_pk
            have hm3' : @instantiate1FastF2 RState T.I coreWalkFuel body
                (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat 0 σ2 = .ok (v3, σ3) := hm3
            have hvI : (T.I.store g.σ).viewE? g.tc = some (.forallE dom body) := by rw [T.store_eq]; exact hv
            have hI : T.I.infer a.fe a.a.d (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat g.σ =
                .ok (v1, σ1) := by rw [T.infer_eq]; exact hm1'
            have hD : T.I.defeq a.fe a.a.d v1 dom σ1 = .ok (true, σ2) := by rw [T.defeq_eq]; exact hm2'
            have hstep := @restI_step RState T.I a.a.mode a.fe a.a.d a.a.us (dsH a.a) (csH a.a) g.i g.tc g.j _
              hdrop dom body v1 v3 g.σ σ1 σ2 σ3 hvI hI hD hm3'
            rw [KCells_eqF, hB']
            xrun hk
            xcut (.spine ⟨g.i, g.j + 1, v3, σ3, x3, φ3, g.rt⟩)
            · refine ⟨⟨hrsp, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs0, hacc0⟩, hal,
                hrep3, hgeo.trans (hG2.trans hgeo3), ConLecheX86.Model.Store.Ext.trans hext (ConLecheX86.Model.Store.Ext.trans hσ2 hX3), show φ3 ≤ a.φ by lia, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (ConLecheX86.Model.Store.Ext.trans hσ2 hX3) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hσ2 hX3 hσ2_pk hX3_pk)),
                hrt, hroom⟩, hi, show g.j + 1 ≤ _ by lia, ?_, ?_, hl3, Done.step hdone hstep⟩
              · show (s.regs.r13.toBitVec + 1#64).toNat = g.j + 1
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = v3
                exact ConLecheX86.Prove.F7.Whnf.zext32 hr3 hv332
            · delta LRest Frame
              dsimp only
              rw [KCells_eqF, hB',
                listCells_splitB a.a.dsRO a.a.dsA s.regs.r13.toBitVec a.a.dsw hj64]
              simp only [Cell32, hro, ↓reduceIte]
              xsep hm
            · lia
    ·
      simp only [Cell32, hro, ↓reduceIte, Bool.false_eq_true]
      xrun hk
      all_goals try (
        exfalso
        have heq : s.regs.r13.toBitVec = BitVec.ofNat 64 a.a.dsw.length := by assumption
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnds] at this
        lia)
      all_goals try (
        xend
        exact ibKW.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
          (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent)))
      have ht7 : BitVec.setWidth 8 (g.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32) = 7#8 := by assumption
      obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hlive
      have htag := tag_valF hrep.1 hv
      rw [h12] at ht7
      rw [ht7] at htag
      obtain ⟨dom, body, rfl⟩ : ∃ dom body, ev = .forallE dom body := by
        cases ev <;> simp [ConLecheX86.Prove.Store.tagOf] at htag ⊢
      obtain ⟨hdomL, hbodyL, hd3, hb3⟩ := echild2 hrep.1.wf hv (Or.inr (Or.inr rfl))
      have hd32 := natLt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right dom 3) hd3) htc32)
      have hb32 := natLt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right body 3) hb3) htc32)
      have hcell32 := (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).isLt
      xcallK hin with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
        ⟨(a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat, false, a.a.d⟩⟩ : KArgs T.V HFD) (frame := G1)
      case hmem =>
        simp only [KAt]
        rw [KCells_eqF, hB']
        xent
      case h14 => exact hS'.symm
      case h15 => exact hB'.symm
      case hregs =>
        refine ⟨?_, rfl, ?_, hdl⟩
        · show (BitVec.setWidth 64 (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32)).toNat =
            (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat
          rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by lia)
        · show (BitVec.ofNat 64 a.a.d).toNat = a.a.d
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
      case hrep => exact hrep
      case hn => show g.φ ≤ knotFuel; rw [← fuelTop_eq]; exact hφt
      case htop => exact hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg hm'
        exact Runs.done (Or.inl (ibKW.out_end_of T hg h14 h15 hkept
          (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
      case hret =>
        intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        simp only [KAt]
        have hr1 : s1.regs.rax.toBitVec.toNat = v1 := hres1.1
        have hl1 : LiveE σ1.store v1 := hres1.2
        have hφ1' : φ1 ≤ g.φ := hφ1
        have hX1 : g.σ.store.Ext σ1.store := hext1
        have hX1_pk := hext1_pk
        obtain ⟨-, -, -, -, hv132⟩ := live_factsF hrep1.1 hl1
        have hv1 := hX1.viewE? hv
        obtain ⟨-, htc3', -, htcl', -⟩ := live_factsF hrep1.1 (LiveE.ext hX1 hlive)
        have hG1 : KGeom T.V g.x x1 := hgeo1
        have hacc1 : KAcc T.V a.S a.B x1 := hacc.of_geom hG1
        have hBw1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB' ▸ hacc1.1.2.1
        have hfo1 : FieldsOK2 x1.img.us g.tc (.e (.forallE dom body)) :=
          ConLecheX86.F2.Prove.F11.viewE_fields hrep1.1.arena hv1
        have hdomv : x1.img.us.getD (s.regs.r12.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 dom := by
          rw [h12]; exact hfo1.1
        have hm1' : (T.K a.fe fuelTop false).infer a.a.d (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat g.σ =
            .ok (v1, σ1) := hm1
        rw [KCells_eqF, hB']
        xrun hk
        xcallK hdq with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨v1, dom, a.a.d⟩⟩ : KArgs T.V HHD)
          (frame := G2)
        case hmem =>
          simp only [KAt]
          rw [KCells_eqF, hB']
          xent
        case h14 => exact hS'.symm
        case h15 => exact hB'.symm
        case hregs =>
          refine ⟨?_, ?_, ?_, hl1, LiveE.ext hX1 hdomL⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1
            exact ConLecheX86.Prove.F7.Whnf.zext32 hr1 hv132
          · exact ConLecheX86.F2.Prove.F5.HLB.unit_val hdomv hd32
          · show (BitVec.ofNat 64 a.a.d).toNat = a.a.d
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
        case hrep => exact hrep1
        case hn => show φ1 ≤ knotFuel; rw [← fuelTop_eq]; lia
        case htop => show φ1 ≤ fuelTop; lia
        case hlo => exact hlim
        case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact hacc1
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg hm'
          exact Runs.done (Or.inl (ibKW.out_end_of T hg h14 h15 hkept
            (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
        case hret =>
          intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [KAt]
          have hr2 : s2.regs.rax.toBitVec.toNat = v2.toNat := hres2
          have hφ2' : φ2 ≤ φ1 := hφ2
          have hX2 : σ1.store.Ext σ2.store := hext2
          have hX2_pk := hext2_pk
          have hm2' : (T.K a.fe fuelTop false).defeq a.a.d v1 dom σ1 = .ok (v2, σ2) := hm2
          have hv2 := hX2.viewE? hv1
          obtain ⟨-, htc3'', -, htcl'', -⟩ :=
            live_factsF hrep2.1 (LiveE.ext (ConLecheX86.Model.Store.Ext.trans hX1 hX2) hlive)
          have hG2 : KGeom T.V g.x x2 := hG1.trans hgeo2
          have hacc2 : KAcc T.V a.S a.B x2 := hacc.of_geom hG2
          have hBw2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hB' ▸ hacc2.1.2.1
          have hfo2 : FieldsOK2 x2.img.us g.tc (.e (.forallE dom body)) :=
            ConLecheX86.F2.Prove.F11.viewE_fields hrep2.1.arena hv2
          have hbodyv : x2.img.us.getD (s.regs.r12.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 body := by
            rw [h12]; exact hfo2.2
          rw [KCells_eqF, hB']
          xrun hk
          all_goals try (
            xend
            exact ibKW.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
              (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent)))
          have hnz : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
          have hv2t : v2 = true := by
            cases v2 with
            | true => rfl
            | false =>
              exfalso
              have h0 : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr2]; rfl)
              rw [h0] at hnz
              simp at hnz
          subst hv2t
          have hσ2 : g.σ.store.Ext σ2.store := ConLecheX86.Model.Store.Ext.trans hX1 hX2
          have hσ2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX2 hX1_pk hX2_pk)
          xcallK hi1 with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim,
            ⟨body, (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat, 0⟩⟩ : KArgs T.V HHN) (frame := G3)
          case hmem =>
            simp only [KAt]
            rw [KCells_eqF, hB']
            xent
          case h14 => exact hS'.symm
          case h15 => exact hB'.symm
          case hregs =>
            refine ⟨?_, ?_, rfl, LiveE.ext hσ2 hbodyL, LiveE.ext hσ2 hdl⟩
            · exact ConLecheX86.F2.Prove.F5.HLB.unit_val hbodyv hb32
            · show (BitVec.setWidth 64 (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32)).toNat =
                (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat
              rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by lia)
          case hrep => exact hrep2
          case hn => show φ2 ≤ fuelTop; lia
          case htop => show φ2 ≤ fuelTop; lia
          case hlo => exact hlim
          case hneed => show a.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hacc => exact hacc2
          case hxacc => trivial
          case harea => exact harea8
          case hal => exact hal0
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg hm'
            exact Runs.done (Or.inl (ibKW.out_end_of T hg h14 h15 hkept
              (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
          case hret =>
            intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            simp only [KAt]
            have hr3 : s3.regs.rax.toBitVec.toNat = v3 := hres3.1
            have hl3 : LiveE σ3.store v3 := hres3.2
            obtain ⟨-, -, -, -, hv332⟩ := live_factsF hrep3.1 hl3
            have hφ3' : φ3 ≤ φ2 := hφ3
            have hX3 : σ2.store.Ext σ3.store := hext3
            have hX3_pk := hext3_pk
            have hm3' : @instantiate1FastF2 RState T.I coreWalkFuel body
                (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat 0 σ2 = .ok (v3, σ3) := hm3
            have hvI : (T.I.store g.σ).viewE? g.tc = some (.forallE dom body) := by rw [T.store_eq]; exact hv
            have hI : T.I.infer a.fe a.a.d (a.a.dsw.getD s.regs.r13.toBitVec.toNat 0#32).toNat g.σ =
                .ok (v1, σ1) := by rw [T.infer_eq]; exact hm1'
            have hD : T.I.defeq a.fe a.a.d v1 dom σ1 = .ok (true, σ2) := by rw [T.defeq_eq]; exact hm2'
            have hstep := @restI_step RState T.I a.a.mode a.fe a.a.d a.a.us (dsH a.a) (csH a.a) g.i g.tc g.j _
              hdrop dom body v1 v3 g.σ σ1 σ2 σ3 hvI hI hD hm3'
            rw [KCells_eqF, hB']
            xrun hk
            xcut (.spine ⟨g.i, g.j + 1, v3, σ3, x3, φ3, g.rt⟩)
            · refine ⟨⟨hrsp, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs0, hacc0⟩, hal,
                hrep3, hgeo.trans (hG2.trans hgeo3), ConLecheX86.Model.Store.Ext.trans hext (ConLecheX86.Model.Store.Ext.trans hσ2 hX3), show φ3 ≤ a.φ by lia, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (ConLecheX86.Model.Store.Ext.trans hσ2 hX3) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hσ2 hX3 hσ2_pk hX3_pk)),
                hrt, hroom⟩, hi, show g.j + 1 ≤ _ by lia, ?_, ?_, hl3, Done.step hdone hstep⟩
              · show (s.regs.r13.toBitVec + 1#64).toNat = g.j + 1
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = v3
                exact ConLecheX86.Prove.F7.Whnf.zext32 hr3 hv332
            · delta LRest Frame
              dsimp only
              rw [KCells_eqF, hB',
                listCells_splitB a.a.dsRO a.a.dsA s.regs.r13.toBitVec a.a.dsw hj64]
              simp only [Cell32, hro, ↓reduceIte, Bool.false_eq_true]
              xsep hm
            · lia
  ·
    have hje : g.j = a.a.dsw.length := by lia
    xstep 3
    all_goals try (
      exfalso
      have hne : (s.regs.r13.toBitVec == BitVec.ofNat 64 a.a.dsw.length) = false := by assumption
      have h1 : s.regs.r13.toBitVec ≠ BitVec.ofNat 64 a.a.dsw.length := by simpa using hne
      exact h1 (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnds]; lia)))
    xrun hk
    have e40 : BitVec.ofNat 64 (a.a.csw.length - g.i) - 1#64 = BitVec.ofNat 64 (a.a.csw.length - (g.i + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    have e32 : a.a.csA + BitVec.ofNat 64 (4 * g.i) + 4#64 = a.a.csA + BitVec.ofNat 64 (4 * (g.i + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    xcut (.c ⟨g.i + 1, g.j, g.tc, g.σ, g.x, g.φ, g.rt⟩)
    · refine ⟨⟨hrsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs0, hacc0⟩, hal, hrep, hgeo, hext, hφ, hext_pk, hrt, hroom⟩,
        show g.i + 1 ≤ _ by lia, Done.congr hdone ?_⟩
      exact (@restI_end RState T.I a.a.mode a.fe a.a.d a.a.us (dsH a.a) (csH a.a) g.i g.tc g.j
        (by simp only [dsH, List.length_map]; lia)).symm
    · rw [e40, e32] at hm
      delta LRest Frame
      dsimp only
      rw [KCells_eqF, hB']
      xsep hm
    · lia

/-- **`ib_family_key_checks` meets its contract** on every host that holds the file's code, at every placement
`k`, whenever its callees meet theirs. -/
theorem fam_key_meets_code {k : Nat} (hk : XInfixAt FamKeyCode.code k)
    (L : EnvLink T.V) (c nd : Nat) (hnd : 96 + c ≤ nd)
    (hTy : ∀ fe st img e, T.V.envOK fe st img e → ∀ n ci, fe.findV st n = some ci →
      (st.decodeE ci.cv.type).isSome)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : ∀ mode, (famTeleXK T mode L c).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (hil : (instLPXK T L c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hdq : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hi1 : (inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (fkcC T nd).Meets 0 (Kraken.Labels.label! "ib_family_key_checks") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  refine (cuts T nd x R ra t).runs_label
    (fun | .entry => r_entry T hk nd (by lia) x R ra t
         | .c g => r_c T hk L c nd hnd hTy hef hft hil x R ra t g
         | .spine g => r_spine T hk c nd hnd hin hdq hi1 x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ ?_
  show t.dmem ⊨ ERest T x R ra t
  have hm : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 0#64) 0 ∗
      ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb x.rt x.rl ∗
        ((ListCells x.a.dsRO x.a.dsA x.a.dsw ∗ ListCells x.a.csRO x.a.csA x.a.csw) ∗ emp) ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := hmem
  simp only [memRegion_zero, emp_sepConj, sepConj_emp] at hm
  delta ERest
  xnormt
  xsep hm

end Proof

end ConLecheX86.F2.Prove.F11.Leaf.FamKey
