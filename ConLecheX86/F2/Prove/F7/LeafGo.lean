import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F7.LeafWay
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.Kept.Ret
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

/-! ## Pure facts of the entry -/

/-- The fv bit of a header word: bit 8 of the low half. -/
theorem bit8_set {w : BitVec 64} :
    (BitVec.setWidth 32 w &&& 256#32 = 0#32) ↔ w.toNat.testBit 8 = false := by
  constructor
  · intro h
    have := congrArg (fun b : BitVec 32 => b.getLsbD 8) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero] at this
    have h256 : (256#32).getLsbD 8 = true := by decide
    rw [h256, Bool.and_true] at this
    simpa [BitVec.getLsbD] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    by_cases hi8 : i = 8
    · subst hi8; simp [BitVec.getLsbD, h]
    · have : (256#32).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat]
        rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_two_pow]
        simp [Ne.symm hi8]
      rw [this, Bool.and_false]

theorem fld1_iff' {w : BitVec 64} {k : Nat} : (ConLecheX86.Prove.Store.fld w k 1 = 1) ↔ w.toNat.testBit k = true := by
  unfold ConLecheX86.Prove.Store.fld
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  constructor
  · intro h; simp [Nat.one_and_eq_mod_two, h]
  · intro h
    have := Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ k)
    rcases this with h0 | h1
    · simp [Nat.one_and_eq_mod_two, h0] at h
    · exact h1

/-- **The fv test at a live node's header**: the bit is clear iff the model's `hasFV` is false. -/
theorem fv_clear {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {ent : Entry}
    (hent : st.nodes[h]? = some ent) :
    (BitVec.setWidth 32 (hdrAt us h) &&& 256#32 = 0#32) ↔ st.hasFV h = false := by
  rw [bit8_set]
  have hfv := (har.node h ent hent).1.fv
  rw [fld1_iff'] at hfv
  have hh : st.hasFV h = ent.hdr.fv := by
    simp [Store.hasFV, Store.hdrD, Store.hdr?, hent]
  rw [hh]
  cases hb : (hdrAt us h).toNat.testBit 8 <;> cases hf : ent.hdr.fv <;> simp_all

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK IsPlace Place keyP keyP_le)
open ConLecheX86.F2.Prove.Walk.Wn.Key (SeenLE KeepA ParS Same putK numOK_putK)

structure PSt (x : GoArgs) (b : Blk) (c : NumSt) : Prop where
  ok : NumOK c
  same : Same x.c c
  par : ParS (DoneAt x.st x.A x.m b) x.c.num x.c x.e c

theorem PSt.put {x : GoArgs} {c1 : NumSt} (hok : NumOK c1) (hs : Same x.c c1) (hm : SeenLE (DoneAt x.st x.A x.m x.b) x.c.num c1 x.e) (hk : KeepA x.c.num x.c c1 x.e) (hN1 : 1 ≤ x.c.num)
    (he : x.e < 2 ^ 32) {i : Place} (hi : IsPlace i) (r : BitVec 32) : PSt x x.b (putK c1 i (keyP x.e 0 x.c.num) r) := by
  have hN : x.c.num < 2 ^ 16 := by rw [← hs.num]; exact hok.num
  have hp := ParS.put hm hok hN1 hN he hi r
  exact ⟨numOK_putK hok hi (by rw [hs.num]; exact keyP_le he (by decide) hN1 (Nat.le_refl _) hN) r, hs.trans (.put ..), hp.below, hk.trans hp.above⟩

theorem PSt.step {x : GoArgs} {b b' : Blk} {c c' : NumSt} (h : PSt x b c) {q : Handle} (hq : q < x.e) (hp : GoPost { x with e := q, c := c, b := b } b' c') : PSt x b' c' := by
  obtain ⟨-, hg, -, hok, hs, hm, hk⟩ := hp
  dsimp only at hs hm hk
  rw [h.same.num] at hm hk
  exact ⟨hok, h.same.trans hs, h.par.step hq (fun _ hd => Done.mono hg hd) hm hk⟩

theorem PSt.grow {x : GoArgs} {b b' : Blk} {c : NumSt} (h : PSt x b c) {L : List Handle} (hg : Grows x.m b b' L) : PSt x b' c := ⟨h.ok, h.same, h.par.grow fun _ hd => Done.mono hg hd⟩

theorem PSt.pre {x : GoArgs} {b : Blk} {c : NumSt} (h : PSt x b c) (hx : GoPre x) (hb : BlkOK x.m b) {q : Handle} (hq : q < x.e) (hd : (x.st.decodeE q).isSome) :
    GoPre { x with e := q, c := c, b := b } := by
  obtain ⟨himg, -, -, -, hN1, -, hlim⟩ := hx
  refine ⟨himg, hd, hb, h.ok, by show 1 ≤ c.num; rw [h.same.num]; exact hN1, ?_, hlim⟩
  show SeenLE (DoneAt x.st x.A x.m b) c.num c q
  rw [h.same.num]; exact h.par.pre hq

theorem PSt.post {x : GoArgs} {b' : Blk} {c' : NumSt} (h : PSt x b' c') (hbok : BlkOK x.m b') (hg : Grows x.m x.b b' (Lf x.st x.e)) (hd : Done x.A x.m b' (Lf x.st x.e)) : GoPost x b' c' :=
  ⟨hbok, hg, hd, h.ok, h.same, (h.par.post hd).1, (h.par.post hd).2⟩

/-! ## The facts and the memory at the cuts -/

variable [XHost]

open ConLecheX86.F2.Prove.Walk.Wn (oWn wnWords)
open ConLecheX86.Hand.Kept.WkTab (WkAcc)

theorem wpS_mark {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {i : Place}
    (h14 : s.regs.r14.toBitVec = S) (hok : NumOK c) (hi : IsPlace i) (hcx : s.regs.rcx.toBitVec = i.off)
    (hw : WrOK (S + oWn) (8 * wnWords)) (hwk : WkAcc S) (hP : P ⊢ ConLecheX86.F2.Prove.Walk.Wn.NumCells S c ∗ F)
    (h : wpS rest Q E s (Satisfies (ConLecheX86.F2.Prove.Walk.Wn.NumCells S (putK c i s.regs.rdx.toBitVec 1#32) ∗ F))) :
    wpS (⸨prog|
      movq %rdx, 278921216(%r14,%rcx,8)
      movl $1, 278921224(%r14,%rcx,8)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  obtain ⟨h0, h1, k, a, Z, e1, e2⟩ := ConLecheX86.F2.Prove.Walk.Wn.Key.place_cellsK hok hw hwk hi
  rw [e2] at h
  rw [e1] at hP
  rw [← hcx] at h0 h1 h hP
  have h1' : WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921224#64) 4 := by
    have h := h1.sub 0 4 (by lia)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  simp only [List.cons_append, List.nil_append]
  refine ConLecheX86.F2.Prove.Kept.TagByte.wpS_front (A := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921216#64) ↦₆₄ k))
    (F := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921224#64) ↦₆₄ a) ∗ Z ∗ F) (entails_trans hP (Entails.of_eq (by rw [sepConj_assoc, sepConj_assoc]))) ?_
  xstep 2
  refine wpS_conseq (fun m hm => ?_) h
  xsep hm

/-- The registers at an arm (after the push of `rbx` and `movq %rdi, %rbx`; the state pointer `rbp` as at the
entry). -/
abbrev ArmRegs (x : GoArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.rbx.toBitVec.toNat = x.e ∧
    s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The facts of the call that every cut after the entry keeps. -/
abbrev Static (N : Nat) (x : GoArgs) (t : MachineData) : Prop :=
  (leafGoC N).args x t.noMem ∧ (leafGoC N).acc x t.noMem ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ x.st.hasFV x.e = true

def ArmMem (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (b : Blk) (c : ConLecheX86.F2.Prove.Walk.Wn.NumSt) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
    (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec (t.regs.rsp.toBitVec - 16#64) c b ∗ R)

/-- The facts of an fvar node `e = fvar i ty`. -/
abbrev FvarFacts (x : GoArgs) (i ty : Nat) : Prop :=
  x.st.viewE? x.e = some (.fvar i ty) ∧ ty < x.e ∧ (x.st.decodeE ty).isSome ∧
    u64At x.img.us (x.e + 2) = pack i ty ∧ i < 2 ^ 32

def FrQ (x : GoArgs) (t : MachineData) (R : SepProp) : SepProp := QArea t.regs.r14.toBitVec x.wb x.ws ∗ R

abbrev GoWay (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := LeafWay x (FrQ x t R) ra t st

abbrev GoFin (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  ConLecheX86.F2.Prove.Walk.Whole.OutcomeW (leafGoC N) GoWay 0 x R ra t st

abbrev GoMet (N : Nat) : Prop := ConLecheX86.F2.Prove.Walk.Whole.MeetsW (leafGoC N) GoWay 0 (Kraken.Labels.label! "leaf_go")

/-- A give-up of the walk: its end. -/
theorem go_end {N : Nat} {x : GoArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (ha : GiveUp a)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) : GoFin N x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩)

theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

theorem frq_end {x : GoArgs} {t : MachineData} {R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ FrQ x t R) : m ⊨ anyHeap ∗ R := any_absorb hm

theorem go_ret {N : Nat} {x : GoArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (b' : Blk)
    (c' : ConLecheX86.F2.Prove.Walk.Wn.NumSt)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hφ : GoPost x b' c')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec c' b' ∗ FrQ x t R)) :
    GoFin N x R ra t ⟨st, ra⟩ := by
  refine Or.inl ?_
  refine ConLecheX86.Prove.Kept.leaf_ret (P := (leafGoC N).post x t.noMem st.noMem) rfl hrsp hdf hsaved hkept
    trivial ?_
  rw [memRegion_zero, SepProp.emp_sepConj]
  unfold FrQ at hm
  rw [← sepConj_assoc (GoMem _ _ _ _ _ _ _)] at hm
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right (b', c') (SepProp.pure_intro hφ)

end ConLecheX86.F2.Prove.F7.IotaB.Leaf
