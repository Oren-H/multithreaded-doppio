-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
import ConLecheX86.F2.Prove.F7.StructEtaCertM
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F5.Spine2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.GivenWords
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Store.Given (wpS_rd rd_tag rd_unit wd_acc wd_b wd_lo wd_hi)
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt BitIs TableAt tableWords)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC envFindTableC FindArgs FindPre)

namespace ConLecheX86.F2.Prove.F7.StructEtaCert
open_if_ns ConLecheX86.Prove

theorem any_dropC {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

section Callees
variable [XHost]

def envFindTableXC : Contract FindArgs where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec x.e
  args x t := FindPre x t
  post x t _ := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec x.e
  res x t s := match x.V.findTableV x.st x.n with
    | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64 ∧ s.regs.rcx.toBitVec = 0#64
    | some tb => TableAt x.e tb s.regs.rax.toBitVec s.regs.rdx.toBitVec s.regs.rcx.toBitVec ∧
        ∃ o c, s.regs.rdx.toBitVec = x.e.eb + BitVec.ofNat 64 (8 * o) ∧ CRecOK x.e.ews x.e.et o c ∧
          x.V.findV x.st x.n = some c
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ EnvAcc x.e

end Callees

/-- What `env_find_table` answers at the strengthened contract. -/
def TableAnsX (fe : EnvV) (st : Store) (e : EnvImg) (nm : Handle) (s : MachineData) : Prop :=
  match fe.findTableV st nm with
  | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64 ∧ s.regs.rcx.toBitVec = 0#64
  | some tb => TableAt e tb s.regs.rax.toBitVec s.regs.rdx.toBitVec s.regs.rcx.toBitVec ∧
      ∃ o c, s.regs.rdx.toBitVec = e.eb + BitVec.ofNat 64 (8 * o) ∧ CRecOK e.ews e.et o c ∧ fe.findV st nm = some c

/-- The store's and the view's cells besides the arena. -/
def KRestS (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ V.keptCells S B x.kept

theorem KCells_eqS (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRestS V S B x := by
  simp only [KCells, StoreCells2, KRestS, sepConj_assoc]

section CallRules
variable [XHost]

theorem wpS_callEnvFindTableX (W : KView) {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : envFindTableXC.Meets 0 f)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) β) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ : RState) (φ : Nat) (xc : SepProp)
    (nm : Handle)
    (hmem : P ⊢ KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x φ xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = nm) (hnm : ∃ v, σ.store.node? nm = some (.n v))
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x σ)
    (hacc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData), TableAnsX y.fe σ.store x.env nm (afterCall s s') →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x φ xc s.regs.rsp.toBitVec F))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := rsp_sub8_toNat s.regs.rsp.toBitVec (by lia)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  let fa : FindArgs := { st := σ.store, V := y.fe, img := x.img, e := x.env, n := nm }
  have e14 : (callEntry s 0).noMem.regs.r14.toBitVec = y.S := by rw [callEntry_r14]; exact h14
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e14' : (callEntry s 0).regs.r14.toBitVec = y.S := e14
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := fa)
    (F := (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells y.S x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗
      (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells y.S y.B x.kept ∗ LimitCell y.S y.lim ∗
      FuelCell y.S φ ∗ TowerCell y.S y.e ∗ xc ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (envFindTableXC.pre fa (callEntry s 0).noMem ∗ _)
    simp only [envFindTableXC, e14, e15, e14', e15', fa, KAt, KCells, KnotWords, FuelCell, Env.FuelCell,
      ConLecheX86.F2.Prove.F7.KView.withEnv_envCells]
    rw [hsplit, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl]
    xent
  ·
    refine ⟨hrep.1, hrep.2.2.1.1, hnm, ?_⟩
    show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = nm
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact hrdi
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    refine hret s' hres mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [envFindTableXC, fa, e14, e15, e14', e15', KAt, KCells, KnotWords, Reg64s.get64]
    rw [hsplit, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl]
    xent
  ·
    intro ra a' s' hg _
    exact hg.elim
  ·
    refine ⟨?_, ?_⟩
    · rw [e14, e15]; exact hacc.1
    · exact hacc.2.2.1
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

theorem wpS_callSpineLenL (V : KView) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : F2.Prove.F5.Spine.spineLenC2.Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp) (e : Handle)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec F)
    (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = e) (hlive : LiveE σ.store e)
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (k h : Nat), Red.numArgsS σ.store e 0 = some k → Red.appFnS σ.store e = some h →
      (afterCall s s').regs.rax.toBitVec.toNat = k → (afterCall s s').regs.rdx.toBitVec.toNat = h →
      LiveE σ.store h →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec F))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := rsp_sub8_toNat s.regs.rsp.toBitVec (by lia)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  let sa : F2.Prove.F5.Spine.SpArgs := { st := σ.store, img := x.img, e := e }
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := sa)
    (F := KRestS V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ xc ∗
      memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (F2.Prove.F5.Spine.spineLenC2.pre sa (callEntry s 0).noMem ∗ _)
    simp only [F2.Prove.F5.Spine.spineLenC2, e15, e15', sa, KAt, KCells_eqS]
    rw [hsplit]
    xent
  ·
    refine ⟨hrep.1, hlive, ?_⟩
    show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = e
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact hrdi
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    obtain ⟨k, h, hk, hh', hax, hdx, hl⟩ := hres
    refine hret s' k h hk hh' hax hdx hl mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [F2.Prove.F5.Spine.spineLenC2, sa, e15, e15', KAt, KCells_eqS, Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg _
    exact hg.elim
  ·
    show RdOK (callEntry s 0).noMem.regs.r15.toBitVec (4 * x.img.us.length)
    rw [e15]; exact hacc.1.2.1
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

end CallRules

/-! ## Facts of the store and of the CREC -/

/-- A constant node's name is a NAME node. -/
theorem const_name {st : Store} (hwf : st.WF) {h c us : Nat} (hv : st.viewE? h = some (.const c us)) :
    ∃ v, st.node? c = some (.n v) := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨N, Us, hN, -, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  rw [Store.decodeN.eq_def] at hN
  split at hN
  · rename_i hvn; exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
  · rename_i hvn; exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
  · rename_i hvn; exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
  · cases hN

/-- The kind byte 5 is a constructor's. -/
theorem kind5 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 5) : ∃ cv np nf T, c = .ctorInfo cv np nf T := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | ctorInfo cv np nf T => exact ⟨cv, np, nf, T, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; lia
  | defnInfo _ _ _ => simp only [KindAt] at hK; lia
  | thmInfo _ => simp only [KindAt] at hK; lia
  | indInfo _ _ => simp only [KindAt] at hK; lia
  | recInfo _ _ _ _ _ => simp only [KindAt] at hK; lia

/-- A kind byte other than 5 is not a constructor's. -/
theorem kind_ne5 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 ≠ 5) : ∀ cv np nf T, c ≠ .ctorInfo cv np nf T := by
  rintro cv np nf T rfl
  exact hk hc.2.2.2.2.1

/-- The kind byte 4 is an inductive's. -/
theorem kind4 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 4) : ∃ cv capsF2, c = .indInfo cv capsF2 := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | indInfo cv capsF2 => exact ⟨cv, capsF2, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; lia
  | defnInfo _ _ _ => simp only [KindAt] at hK; lia
  | thmInfo _ => simp only [KindAt] at hK; lia
  | ctorInfo _ _ _ _ => simp only [KindAt] at hK; lia
  | recInfo _ _ _ _ _ => simp only [KindAt] at hK; lia

theorem tag_byteW (w : BitVec 64) : (BitVec.setWidth 8 w).toNat = ConLecheX86.Prove.Store.fld w 0 8 := by
  simp [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth]

/-- The kind byte 5 read by the text: a constructor's record, with its three fields. -/
theorem ctor_of {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hb : BitVec.setWidth 8 (ws.getD o 0#64) = 5#8) :
    ∃ cv np nf T, c = .ctorInfo cv np nf T ∧ fld (ws.getD (o + 3) 0) 0 32 = np ∧
      fld (ws.getD (o + 3) 0) 32 32 = nf ∧ fld (ws.getD (o + 2) 0) 32 32 = T := by
  have hk : fld (ws.getD o 0) 0 8 = 5 := by
    have := congrArg BitVec.toNat hb
    rw [tag_byteW] at this
    exact this
  obtain ⟨cv, np, nf, T, rfl⟩ := kind5 hc hk
  obtain ⟨-, -, -, -, -, hT, hnp, hnf⟩ := hc
  exact ⟨cv, np, nf, T, rfl, hnp, hnf, hT⟩

theorem lo_val {w : BitVec 64} {v : Nat} (h : fld w 0 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = v := by
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at h
  simp only [BitVec.toNat_setWidth]; lia

theorem hi_val {w : BitVec 64} {k v : Nat} (hk : k = 32) (h : fld w 32 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> k))).toNat = v := by
  subst hk
  simp only [ConLecheX86.Prove.Store.fld] at h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia

theorem fld32_lt (w : BitVec 64) (lo : Nat) : fld w lo 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem sum_val {w : BitVec 64} {k np nf : Nat} (hk : k = 32) (hnp : fld w 0 32 = np) (hnf : fld w 32 32 = nf) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> k)) + BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat =
      nf + np := by
  have h1 := fld32_lt w 0
  have h2 := fld32_lt w 32
  rw [BitVec.toNat_add, hi_val hk hnf, lo_val hnp]
  lia

theorem ne_of_beq {w : Nat} {a b : BitVec w} (h : (a == b) = false) : a.toNat ≠ b.toNat := by
  intro h'
  have := BitVec.eq_of_toNat_eq h'
  subst this
  simp at h

theorem and_pow16 (v : Nat) : v &&& 2 ^ 16 = v / 2 ^ 16 % 2 * 2 ^ 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ 16) with h | h
  · rw [h, Nat.zero_mul, Nat.zero_testBit]
    by_cases hi : 16 = i
    · subst hi; simp [Nat.testBit_eq_decide_div_mod_eq, h]
    · simp [hi]
  · rw [h, Nat.one_mul, Nat.testBit_two_pow]
    by_cases hi : 16 = i
    · subst hi; simp [Nat.testBit_eq_decide_div_mod_eq, h]
    · simp [hi]

theorem bit16_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 65536#32).toNat = w.toNat / 2 ^ 16 % 2 * 2 ^ 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (65536#32).toNat = 2 ^ 16 from rfl, and_pow16]
  lia

/-- The text's eta test (`testl $65536` of the IND CREC's c0) reads `caps.eta`. -/
theorem eta_toNat {w : BitVec 64} {b : Bool} (hb : BitIs w 16 b) :
    (BitVec.setWidth 32 w &&& 65536#32).toNat = b.toNat * 2 ^ 16 := by
  have h : w.toNat / 2 ^ 16 % 2 = b.toNat := by
    have := hb; simp only [BitIs, ConLecheX86.Prove.Store.fld, Nat.pow_one] at this; exact this
  rw [bit16_toNat, h]

theorem eta_false {w : BitVec 64} {b : Bool} (hb : BitIs w 16 b)
    (hz : BitVec.setWidth 32 w &&& 65536#32 = 0#32) : b = false := by
  have := eta_toNat hb
  rw [hz] at this
  cases b <;> simp_all

theorem eta_true {w : BitVec 64} {b : Bool} (hb : BitIs w 16 b)
    (hz : (BitVec.setWidth 32 w &&& 65536#32 == 0#32) = false) : b = true := by
  have h1 := ne_of_beq hz
  rw [eta_toNat hb] at h1
  cases b <;> simp_all

theorem lo32_fld (v : BitVec 64) : (BitVec.setWidth 32 v).toNat = fld v 0 32 := by
  simp only [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]

/-- **A found record, either area**: the CREC at `rax` is word `o` of an area `base ↦₆₄* ws` of ENV's cells (the
prefix or the overlay record area), with its bounds and access. -/
theorem crec_gen [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {S : BitVec 64} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hc : CRecAt e c rax rdx) (hR : EnvRep st V img e) (hA : EnvAcc e) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (Oth : SepProp),
      rax.toNat = base.toNat + 8 * o ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ 0 < base.toNat ∧ WrOK base (8 * ws.length) ∧
      EnvCells S e = (base ↦₆₄* ws) ∗ Oth := by
  obtain ⟨o, ⟨hax, -, hcr⟩ | ⟨hax, -, hcr⟩⟩ := hc
  · have hg := hR.eb_geom
    have hl := hR.et_le
    have h6 := hcr.1
    refine ⟨e.eb, e.ews, e.et, o, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_, hcr, hl, hg.2, hg.1, hA.1, ?_⟩
    · rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    · simp only [EnvCells]; ac_rfl
  · have hg := hR.rb_geom
    have hl := hR.rt_le
    have h6 := hcr.1
    refine ⟨e.rb, e.rws, e.rt, o, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), ?_, hcr, hl, (Nat.le_of_lt hg.2), hg.1, hA.2.2.2, ?_⟩
    · rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    · simp only [EnvCells]; ac_rfl

/-- **The missing fact** (a hypothesis of the theorem, on the view): the inductive a constructor record names is a
NAME node, wherever the image stands for the model state. -/
def IndNameOK [XHost] (W : KView) : Prop :=
  ∀ (fe : EnvV) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ : RState), KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ →
    ∀ (c : Handle) (cv : CValH) (np nf T : Nat), fe.findV σ.store c = some (.ctorInfo cv np nf T) →
      ∃ v, σ.store.node? T = some (.n v)

theorem wpS_entS [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- The stack area at the frame of four pushed words and the slot (`[r - 40, r)`, `r` the entry's `rsp`). -/
theorem frame5S {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- The frame at the head walk: the return cell, the caller's four saved registers, the slot `mw`. -/
def FrameH (ra : Int64) (t : MachineData) (mw : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ mw)

/-- The same frame, `b`-relative (`b` = the `rsp` of the walk, `t`'s minus 40). -/
def FrameB (ra : Int64) (t : MachineData) (mw b : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (b ↦₆₄ mw)

theorem frameH_rel {ra : Int64} {t : MachineData} {mw b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 40#64) :
    FrameH ra t mw = FrameB ra t mw b := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 40#64 - 40#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameH, FrameB, hb, e1, e2, e3, e4, e5]

theorem t_of_sS {s t : BitVec 64} (h : s = t - 40#64) : t = s + 40#64 := by
  rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem sub40S {r : BitVec 64} (h : 40 ≤ r.toNat) : (r - 40#64).toNat = r.toNat - 40 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- The zero-extended low byte of a live expression node's header word is its tag. -/
theorem tag_valS {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  have ht' : (BitVec.setWidth 8 (us.getD h 0#32)).toNat = tagOf (.e e) := by
    rw [F2.Prove.F5.Spine.tag_byte]; exact ht
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, ht', BitVec.toNat_ofNat]

/-! ## The cut table -/

inductive Cut where
  | entry
  /-- the head walk of `b`: `S_FUEL`, the slot (the count `m` still to open) -/
  | hd (φc : Nat) (mw : BitVec 64)

section Cuts
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- What holds at the head walk besides the memory: `rdx` the current handle on `b`'s spine. -/
def HdPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (t : MachineData) (φc : Nat) (mw : BitVec 64)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = x.a.a ∧ s.regs.rbp.toBitVec.toNat = x.a.b ∧ s.regs.r12.toBitVec.toNat = x.a.d ∧
  LiveE x.σ.store s.regs.rdx.toBitVec.toNat ∧
  Red.appFnS x.σ.store s.regs.rdx.toBitVec.toNat = Red.appFnS x.σ.store x.a.b ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ φc ≤ n ∧ φc ≤ fuelTop ∧ φc ≤ x.φ ∧
  structEtaCertHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ =
    tail x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b mw.toNat x.σ ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∧
  LiveE x.σ.store x.a.a ∧ LiveE x.σ.store x.a.b

def cuts (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "struct_eta_cert" | .hd .. => "struct_eta_cert__hd"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (structEtaCertC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).args x s ∧
        (structEtaCertC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).acc x s
    | .hd φc mw => HdPre W K n x t φc mw
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗
          ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .hd φc mw => fun _ => SepProp.Satisfies (FrameH ra t mw ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim φc x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .hd .. => fun s => s.regs.rdx.toBitVec.toNat

/-- **The return** of `struct_eta_cert` (the frame of four pushed words and the slot given back to the stack area;
the slot `Sl` is a region or a written cell). -/
theorem sc_ret {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) {w1 w2 w3 w4 : BitVec 64} {Sl : SepProp}
    (hSl : Sl ⊢ memRegion (s.regs.rsp.toBitVec - 40#64) 8)
    (hsp : s.regs.rsp = t.regs.rsp) (h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : structEtaCertHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ') (hgeo : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x')
    (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗
        (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗ (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗ Sl ∗
      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ w1) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ w2) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ w3) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w4) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (structEtaCertC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [← hsp, frame5S h40]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono hSl (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, sigHHDB, emp_sepConj]
  xsep hm'

omit [XHost] in
/-- the name unit of a constant node: the low half of its word 1 (units `h+2`, `h+3`). -/
theorem unit_of_pack {us : List (BitVec 32)} {j c a : Nat} (h : u64At us j = pack c a) :
    us.getD j 0#32 = BitVec.ofNat 32 c := by
  rw [← WordsU.u64At_lo, h, pack_loU]

set_option maxHeartbeats 16000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaCert.code k) (n : Nat) (hInd : IndNameOK W)
    (hSL : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hET : envFindTableXC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hfull : (structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "struct_eta_full"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((structEtaCertC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  rw [← h14]
  xstep 3
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; lia
    have h48 : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; lia
    rw [frame5S h40]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
    have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := sub40S (by lia)
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
      have := harea.below (n := 48) h48
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hal' : (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 := by lia
    have hsA := hacc.1
    have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hsA.2.1
    xrun hk
    refine wpS_callSpineLenL (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?fr1) (by xtgt) hSL x x.x x.σ x.φ emp x.a.a ?mem1 h15 hdi
      hla hrep hacc harea' (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; lia) hal' hdf ?ret1
    case mem1 =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14]
      xent
    case ret1 =>
    intro s1 na h1 hna hfn hax1 hdx1 hl1
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
    rw [← h14, ← h15]
    obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hl1
    obtain ⟨htag1, hfl1, hh1, hw2, hh32⟩ := F2.Prove.F5.Spine.live_facts hrep.1 hv1
    have hax1' : s1.regs.rax.toBitVec.toNat = na := hax1
    have hdx1' : s1.regs.rdx.toBitVec.toNat = h1 := hdx1
    have hhl : h1 < x.x.img.us.length := by lia
    have htv := tag_valS hrep.1.arena hv1
    xnorm
    refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := s1.regs.rdx.toBitVec) (us := x.x.img.us) (by xent) (by lia)) (fun g1 => ?_)
    refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := s1.regs.rdx.toBitVec) (us := x.x.img.us) 8 2 (by xent) rfl (by lia)) (fun g2 => ?_)
    xrun hk
    rotate_left
    ·
      rename_i hb _
      rw [hdx1', htv] at hb
      have hnc : ∀ c us, v1 ≠ .const c us := by
        rintro c us rfl; simp [tagOf] at hb
      xend
      refine sc_ret W K false x.σ x.x x.φ (Sl := memRegion (s.regs.rsp.toBitVec - 40#64) 8) (w1 := s.regs.r13.toBitVec) (w2 := s.regs.r12.toBitVec)
        (w3 := s.regs.rbp.toBitVec) (w4 := s.regs.rbx.toBitVec) (fun _ h => h) hsp
        h40 rfl rfl hsaved hkept (m_notconst hfn hv1 hnc) rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) ?_
      rw [h14, h15] at hm
      simp only [KCells, StoreCells2]
      xsep hm
    rename_i hb
    rw [hdx1', htv] at hb
    obtain ⟨c, us, rfl⟩ : ∃ c us, v1 = .const c us := by
      cases v1 <;> simp [tagOf] at hb ⊢
    obtain ⟨vc, hvc⟩ := const_name hrep.1.wf hv1
    have hc32 := (handle_bounds hrep.1.wf hvc).2
    have hpk : x.x.img.us.getD (h1 + 2) 0#32 = BitVec.ofNat 32 c := unit_of_pack hfl1
    have hrc : (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = c := by
      rw [hdx1', hpk]; exact F2.Prove.F5.Spine.unit_zext hc32
    have hφ64 : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; lia
    refine wpS_callEnvFind W (F := ?fr2) (by xtgt) hEF x x.x x.σ x.φ emp c ?mem2 h14 h15 hrc ⟨vc, hvc⟩ hrep hφ64
      hacc harea' (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; lia) hal' rfl ?ret2 ?end2
    case mem2 =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14, ← h15]
      xent
    case end2 =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (any_dropC hm' (by xent))))
    case ret2 =>
    intro s2 φ2 hφ2 hfa2 _ _ _ _
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
    rw [← h14, ← h15]
    unfold FindAns at hfa2
    have hEA : EnvAcc x.x.env := hacc.2.2.1
    have hER : EnvRep x.σ.store x.fe x.x.img x.x.env := hrep.2.2.1.1
    cases hfv : x.fe.findV x.σ.store c with
    | none =>
      simp only [hfv] at hfa2
      have hax2 : s2.regs.rax.toBitVec = 0#64 := hfa2.1
      xstep 2
      all_goals bv_pruneK
      xrun hk
      xend
      refine sc_ret W K false x.σ x.x φ2 (Sl := (s.regs.rsp.toBitVec - 40#64) ↦₆₄ s1.regs.rax.toBitVec)
        (w1 := s.regs.r13.toBitVec) (w2 := s.regs.r12.toBitVec) (w3 := s.regs.rbp.toBitVec)
        (w4 := s.regs.rbx.toBitVec) (pointsTo64_memRegion _ _) hsp h40 rfl rfl hsaved hkept
        (m_notctor hfn hv1 (fun cv np nf T h => by rw [hfv] at h; cases h)) rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _)
        (Store.Ext.refl _) hφ2 (fun _ _ _ => rfl) ?_
      rw [h14, h15] at hm
      simp only [KCells, StoreCells2]
      xsep hm
    | some ciF2 =>
      simp only [hfv] at hfa2
      obtain ⟨base, ws, lim, o, Oth, hraxN, hcr, hlim', hbg, hb0, hwb, hEC⟩ :=
        crec_gen (S := s.regs.r14.toBitVec) hfa2 hER hEA
      have hraxN' : s2.regs.rax.toBitVec.toNat = base.toNat + 8 * o := hraxN
      have hrb : RdOK base (8 * ws.length) := RdOK.of_wr hwb
      have ho6 := hcr.1
      have hEnv : W.withEnv.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env = (base ↦₆₄* ws) ∗ Oth := hEC
      rw [hEnv]
      have ho3 : o + 3 < ws.length := by lia
      have o0 : (s2.regs.rax.toBitVec - base).toNat = 8 * o := by rw [BitVec.toNat_sub, hraxN']; lia
      have o20 : (s2.regs.rax.toBitVec + 20#64 - base).toNat = 8 * (o + 2) + 4 := by
        rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
      have o24 : (s2.regs.rax.toBitVec + 24#64 - base).toNat = 8 * (o + 3) := by
        rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
      have o28 : (s2.regs.rax.toBitVec + 28#64 - base).toNat = 8 * (o + 3) + 4 := by
        rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
      have a0 : RdOK s2.regs.rax.toBitVec 1 := wd_acc hrb o0 (by lia)
      have a24 : RdOK (s2.regs.rax.toBitVec + 24#64) 4 := wd_acc hrb o24 (by lia)
      have a28 : RdOK (s2.regs.rax.toBitVec + 28#64) 4 := wd_acc hrb o28 (by lia)
      have a20 : RdOK (s2.regs.rax.toBitVec + 20#64) 4 := wd_acc hrb o20 (by lia)
      xnorm
      refine wpS_rd (wd_b (a := base) (ws := ws) (ea := s2.regs.rax.toBitVec) (by xent) o0 (by lia)) (fun g3 => ?_)
      refine wpS_rd (wd_lo (a := base) (ws := ws) (ea := s2.regs.rax.toBitVec + 24#64) (by xent) o24 ho3) (fun g4 => ?_)
      refine wpS_rd (wd_hi (a := base) (ws := ws) (ea := s2.regs.rax.toBitVec + 28#64) (by xent) o28 ho3) (fun g5 => ?_)
      xstep 13
      rotate_left 4
      refine wpS_rd (wd_hi (a := base) (ws := ws) (ea := s2.regs.rax.toBitVec + 20#64) (by xent) o20 (by lia)) (fun g6 => ?_)
      xrun hk
      rotate_left
      ·
        rename_i h0 _
        exfalso
        have := congrArg BitVec.toNat h0
        rw [hraxN', BitVec.toNat_ofNat] at this
        lia
      ·
        rename_i hb _
        have hk5 : fld (ws.getD o 0) 0 8 ≠ 5 := by
          intro h5
          have e : BitVec.setWidth 8 (ws.getD o 0#64) = 5#8 :=
            BitVec.eq_of_toNat_eq (by rw [tag_byteW]; exact h5)
          rw [e] at hb; exact absurd hb (by decide)
        xend
        refine sc_ret W K false x.σ x.x φ2 (Sl := (s.regs.rsp.toBitVec - 40#64) ↦₆₄ s1.regs.rax.toBitVec)
          (w1 := s.regs.r13.toBitVec) (w2 := s.regs.r12.toBitVec) (w3 := s.regs.rbp.toBitVec)
          (w4 := s.regs.rbx.toBitVec) (pointsTo64_memRegion _ _) hsp h40 rfl rfl hsaved hkept
          (m_notctor hfn hv1 (fun cv np nf T h => kind_ne5 hcr hk5 cv np nf T (Option.some.inj (hfv.symm.trans h))))
          rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ2 (fun _ _ _ => rfl) ?_
        simp only [KCells, StoreCells2]
        rw [← h14, ← h15, hEnv]
        xsep hm
      ·
        rename_i hb5 heq
        obtain ⟨cv, np, nf, T, rfl, hnp, hnf, hT⟩ := ctor_of hcr hb5
        have hna' : na = np + nf := by
          have := congrArg BitVec.toNat heq
          rw [hax1', sum_val (w := ws.getD (o + 3) 0#64) (k := 32) rfl hnp hnf] at this
          lia
        have hMf := m_full (e := x.e) (k := K x.fe n x.e) (d := x.a.d) (b := x.a.b) hfn hv1 hfv hna hna'
        xcallK hfull with { x with φ := φ2 } (frame := F3)
        case hmem =>
          simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell, sigHHDB]
          rw [← h14, ← h15, hEnv]
          xent
        case h14 => exact h14
        case h15 => exact h15
        case hregs => exact ⟨zx32 hdi ha32, zx32 hsi hb32, hdx, hla, hlb⟩
        case hrep => exact hrep
        case hn => exact Nat.le_trans hφ2 hφn
        case htop => exact Nat.le_trans hφ2 hφt
        case hlo => exact hlim
        case hneed => show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; lia
        case hacc => exact hacc
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact hal'
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
            (any_dropC hm' (by xent))))
        case hret =>
          intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, sigHHDB]
          xrun hk
          xend
          refine sc_ret W K v3 σ3 x3 φ3 (Sl := (s.regs.rsp.toBitVec - 40#64) ↦₆₄ s1.regs.rax.toBitVec)
            (w1 := s.regs.r13.toBitVec) (w2 := s.regs.r12.toBitVec) (w3 := s.regs.rbp.toBitVec)
            (w4 := s.regs.rbx.toBitVec) (pointsTo64_memRegion _ _) hsp h40 rfl rfl hsaved hkept
            (hMf.trans hm3) hres3 hrep3 hgeo3 hext3 (Nat.le_trans hφ3 hφ2) hext3_pk ?_
          xsep hm
      ·
        rename_i hb5 _ hgt _
        obtain ⟨cv, np, nf, T, rfl, hnp, hnf, hT⟩ := ctor_of hcr hb5
        have hgt' : np + nf < na := by
          simp only [BitVec.ult, decide_eq_true_eq] at hgt
          rw [hax1', sum_val (w := ws.getD (o + 3) 0#64) (k := 32) rfl hnp hnf] at hgt
          lia
        xend
        refine sc_ret W K false x.σ x.x φ2 (Sl := (s.regs.rsp.toBitVec - 40#64) ↦₆₄ s1.regs.rax.toBitVec)
          (w1 := s.regs.r13.toBitVec) (w2 := s.regs.r12.toBitVec) (w3 := s.regs.rbp.toBitVec)
          (w4 := s.regs.rbx.toBitVec) (pointsTo64_memRegion _ _) hsp h40 rfl rfl hsaved hkept
          (m_gt hfn hv1 hfv hna hgt') rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ2 (fun _ _ _ => rfl) ?_
        simp only [KCells, StoreCells2]
        rw [← h14, ← h15, hEnv]
        xsep hm
      rename_i hb5 hne hle
      obtain ⟨cv, np, nf, T, rfl, hnp, hnf, hT⟩ := ctor_of hcr hb5
      have hlt : na < np + nf := by
        have h1 := ne_of_beq hne
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hle
        rw [hax1', sum_val (w := ws.getD (o + 3) 0#64) (k := 32) rfl hnp hnf] at h1 hle
        lia
      have hrdiT : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 2) 0#64 >>> 32))).toNat = T :=
        hi_val rfl hT
      have hnmT := hInd x.fe x.x x.σ hrep c cv np nf T hfv
      refine wpS_callEnvFindTableX W (F := ?fr3) (by xtgt) hET x x.x x.σ φ2 emp T ?mem3 h14 h15 hrdiT hnmT hrep
        hacc harea' (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; lia) hal' rfl ?ret3
      case mem3 =>
        simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h14, ← h15, hEnv]
        xent
      case ret3 =>
      intro s3 hta3
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← h14, ← h15]
      unfold TableAnsX at hta3
      cases hft : x.fe.findTableV x.σ.store T with
      | none =>
        simp only [hft] at hta3
        have hax3 : s3.regs.rax.toBitVec = 0#64 := hta3.1
        xstep 2
        all_goals bv_pruneK
        xrun hk
        xend
        refine sc_ret W K false x.σ x.x φ2 (Sl := (s.regs.rsp.toBitVec - 40#64) ↦₆₄
            (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64 >>> 32)) +
              BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64)) - s1.regs.rax.toBitVec))
          (w1 := s.regs.r13.toBitVec) (w2 := s.regs.r12.toBitVec) (w3 := s.regs.rbp.toBitVec)
          (w4 := s.regs.rbx.toBitVec) (pointsTo64_memRegion _ _) hsp h40 rfl rfl hsaved hkept
          (m_lt_notable hfn hv1 hfv hna hlt hft) rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ2 (fun _ _ _ => rfl) ?_
        rw [h14, h15] at hm
        simp only [KCells, StoreCells2]
        xsep hm
      | some tbl =>
        simp only [hft] at hta3
        obtain ⟨⟨oT, p, cT, hrcx, hrdx, hrax3, hcrT, hname, hkind, hc5, hp0, hpt, htab⟩, oT', cT', hrdx', hcrT',
          hfT⟩ := hta3
        have heg := hER.eb_geom
        have hetl := hER.et_le
        have ho6T := hcrT.1
        have ho6T' := hcrT'.1
        have hoo : oT' = oT := by
          have := congrArg BitVec.toNat (hrdx'.symm.trans hrdx)
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
          lia
        subst hoo
        obtain ⟨cvT, capsF2, rfl⟩ := kind4 hcrT' hkind
        have hbit : BitIs (x.x.env.ews.getD oT' 0) 16 capsF2.eta := hcrT'.2.2.2.2.2.1
        have hrdxN : s3.regs.rdx.toBitVec.toNat = x.x.env.eb.toNat + 8 * oT' := by
          have : s3.regs.rdx.toBitVec = x.x.env.eb + BitVec.ofNat 64 (8 * oT') := hrdx
          rw [this, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        have htw : p + 2 ≤ x.x.env.et := by unfold tableWords at hpt; lia
        have hraxN3 : s3.regs.rax.toBitVec.toNat = x.x.env.eb.toNat + 8 * p := by
          have : s3.regs.rax.toBitVec = x.x.env.eb + BitVec.ofNat 64 (8 * p) := hrax3
          rw [this, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        have hre : RdOK x.x.env.eb (8 * x.x.env.ews.length) := RdOK.of_wr hEA.1
        rw [show W.withEnv.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
          EnvCells s.regs.r14.toBitVec x.x.env from rfl]
        simp only [EnvCells]
        have oD : (s3.regs.rdx.toBitVec - x.x.env.eb).toNat = 8 * oT' := by rw [BitVec.toNat_sub, hrdxN]; lia
        have oA : (s3.regs.rax.toBitVec - x.x.env.eb).toNat = 8 * p := by rw [BitVec.toNat_sub, hraxN3]; lia
        have aD : RdOK s3.regs.rdx.toBitVec 4 := wd_acc hre oD (by lia)
        have aA : RdOK s3.regs.rax.toBitVec 4 := wd_acc hre oA (by lia)
        xnorm
        refine wpS_rd (wd_lo (a := x.x.env.eb) (ws := x.x.env.ews) (ea := s3.regs.rdx.toBitVec) (by xent) oD (by lia)) (fun g7 => ?_)
        refine wpS_rd (wd_lo (a := x.x.env.eb) (ws := x.x.env.ews) (ea := s3.regs.rax.toBitVec) (by xent) oA (by lia)) (fun g8 => ?_)
        have hctor : tbl.ctor = fld (x.x.env.ews.getD p 0) 0 32 := by rw [← htab]; rfl
        have hnp32 : np < 2 ^ 32 := by rw [← hnp]; exact fld32_lt _ _
        have hnf32 : nf < 2 ^ 32 := by rw [← hnf]; exact fld32_lt _ _
        have hmwN : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64 >>> 32)) +
              BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64)) - s1.regs.rax.toBitVec).toNat = np + nf - na := by
          rw [BitVec.toNat_sub, sum_val (w := ws.getD (o + 3) 0#64) (k := 32) rfl hnp hnf, hax1']; lia
        have hrdxB : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.a.b := zx32 hsi hb32
        xrun hk
        rotate_left
        ·
          rename_i h0 _
          exfalso
          have := congrArg BitVec.toNat h0
          rw [hraxN3, BitVec.toNat_ofNat] at this
          lia
        ·
          rename_i hz _
          have he := eta_false hbit hz
          xend
          refine sc_ret W K false x.σ x.x φ2 (Sl := (s.regs.rsp.toBitVec - 40#64) ↦₆₄
            (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64 >>> 32)) +
              BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64)) - s1.regs.rax.toBitVec))
            (w1 := s.regs.r13.toBitVec) (w2 := s.regs.r12.toBitVec) (w3 := s.regs.rbp.toBitVec)
            (w4 := s.regs.rbx.toBitVec) (pointsTo64_memRegion _ _) hsp h40 rfl rfl hsaved hkept
            (m_lt_gate hfn hv1 hfv hna hlt hfT hft (by rw [he]; simp)) rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ2 (fun _ _ _ => rfl) ?_
          simp only [KCells, StoreCells2]
          rw [← h14, ← h15, show W.withEnv.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
            EnvCells s.regs.r14.toBitVec x.x.env from rfl]
          simp only [EnvCells]
          xsep hm
        ·
          rename_i _ hne3 _
          rw [hdx1', hpk] at hne3
          have hcne : tbl.ctor ≠ c := by
            intro hce
            have h1 := ne_of_beq hne3
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32, lo32_fld] at h1
            exact h1 (hce.symm.trans hctor)
          xend
          refine sc_ret W K false x.σ x.x φ2 (Sl := (s.regs.rsp.toBitVec - 40#64) ↦₆₄
            (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64 >>> 32)) +
              BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64)) - s1.regs.rax.toBitVec))
            (w1 := s.regs.r13.toBitVec) (w2 := s.regs.r12.toBitVec) (w3 := s.regs.rbp.toBitVec)
            (w4 := s.regs.rbx.toBitVec) (pointsTo64_memRegion _ _) hsp h40 rfl rfl hsaved hkept
            (m_lt_gate hfn hv1 hfv hna hlt hfT hft (fun h => hcne h.2)) rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ2 (fun _ _ _ => rfl) ?_
          simp only [KCells, StoreCells2]
          rw [← h14, ← h15, show W.withEnv.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
            EnvCells s.regs.r14.toBitVec x.x.env from rfl]
          simp only [EnvCells]
          xsep hm
        rename_i hnz heq3
        rw [hdx1', hpk] at heq3
        have he := eta_true hbit hnz
        have hce : tbl.ctor = c := by
          have h1 := congrArg BitVec.toNat heq3
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32, lo32_fld] at h1
          exact hctor.trans h1.symm
        have hMg := m_lt_go (e := x.e) (k := K x.fe n x.e) (d := x.a.d) (b := x.a.b) hfn hv1 hfv hna hlt hfT hft
          ⟨he, hce⟩
        xcut (.hd φ2 (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64 >>> 32)) +
              BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64)) - s1.regs.rax.toBitVec))
        · refine ⟨by rw [hsp], by first | rfl | exact hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, zx32 hdi ha32,
            zx32 hsi hb32, hdx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlim, Nat.le_trans hφ2 hφn, Nat.le_trans hφ2 hφt, hφ2, ?_,
            hrep, hacc, hla, hlb⟩
          · dsimp only; rw [hrdxB]; exact hlb
          · dsimp only; rw [hrdxB]
          · rw [← hsaved.2.2.2.2.1]; exact h14
          · rw [← hsaved.2.2.2.2.2]; exact h15
          · rw [← hsp]; exact hal
          · rw [← hsp]; lia
          · rw [← hsp]; exact harea
          · rw [hmwN]; exact hMg
        · simp only [FrameH, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
          rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14, ← h15,
            show W.withEnv.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
              EnvCells s.regs.r14.toBitVec x.x.env from rfl]
          simp only [EnvCells]
          xsep hm
        · exact BitVec.isLt _

end Cuts

end ConLecheX86.F2.Prove.F7.StructEtaCert
