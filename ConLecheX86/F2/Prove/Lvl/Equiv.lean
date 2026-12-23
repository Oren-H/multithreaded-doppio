import ConLecheX86Text.F2
import ConLecheX86Text.Version14
import ConLecheX86.Prove.Lvl.EquivModel
import ConLecheX86.F2.Prove.Lvl.EquivRun
import ConLecheX86.Prove.Lvl.LvlLemmas
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.M1.LinkBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.LvlLemmas
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC hiding LsRel lput LGrow LKeep LArgs LCells LPost lvC simpC combLH combC leqCoreC leqC
open ConLecheX86.Prove.Lvl.EquivN hiding TArgs LPostT lvTC equivNC equivListNC
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.EquivN ConLecheX86.F2.Prove.Lvl.EquivRun

set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.Lvl.Equiv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

/-! ## The code of `lvl_equiv` (the reader's reading of the pinned text, by `rfl`) -/

def e0 : Program := ⸨prog|
lvl_equiv:
  cmpl %esi, %edi
  jz lvl_equiv__same
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  call leqv_get
  subl $1, %eax
  jae lvl_equiv__out
  movl %ebx, %edi
  call lvl_simplify
  movl %eax, %r12d
  movl %ebp, %edi
  call lvl_simplify
  movl %eax, %r13d
  movl $1, %edx
  cmpl %r12d, %r13d
  jz lvl_equiv__put
  movl %r12d, %edi
  movl %r13d, %esi
  xorl %edx, %edx
  movl $10000, %ecx
  call lvl_leq_split
  cmpl $1, %eax
  ja lvl_equiv__out
  movl %eax, %edx
  jnz lvl_equiv__put
  movl %r13d, %edi
  movl %r12d, %esi
  xorl %edx, %edx
  movl $10000, %ecx
  call lvl_leq_split
  cmpl $1, %eax
  ja lvl_equiv__out
  movl %eax, %edx⸩

def e1 : Program := ⸨prog|
lvl_equiv__put:
  movl %edx, %r12d
  movl %ebx, %edi
  movl %ebp, %esi
  call leqv_put
  movl %r12d, %eax⸩

def e2 : Program := ⸨prog|
lvl_equiv__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  ret⸩

def e3 : Program := ⸨prog|
lvl_equiv__same:
  movl $1, %eax
  ret⸩

def eqvCode : Program := e0 ++ e1 ++ e2 ++ e3

theorem eqv_code_eq_text : eqvCode = ConLecheX86.Text.Version14.fn.lvl_equiv := by rfl

/-! ## Stack and frame -/

theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]

/-- The five frame words and the callees' return cell at the top of the stack area. -/
theorem split48 {lo T : BitVec 64} (h : lo.toNat + 48 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗ memRegion (T - 48#64) 8 ∗
      memRegion lo ((T - 48#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e : ∀ n : Nat, n ≤ 48 → (T - BitVec.ofNat 64 n).toNat = T.toNat - n := by
    intro n hn; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [split8 (by omega), split8 (r := T - 8#64) (by rw [e 8 (by omega)]; omega),
    show T - 8#64 - 8#64 = T - 16#64 by bv_omega,
    split8 (r := T - 16#64) (by rw [e 16 (by omega)]; omega), show T - 16#64 - 8#64 = T - 24#64 by bv_omega,
    split8 (r := T - 24#64) (by rw [e 24 (by omega)]; omega), show T - 24#64 - 8#64 = T - 32#64 by bv_omega,
    split8 (r := T - 32#64) (by rw [e 32 (by omega)]; omega), show T - 32#64 - 8#64 = T - 40#64 by bv_omega,
    split8 (r := T - 40#64) (by rw [e 40 (by omega)]; omega), show T - 40#64 - 8#64 = T - 48#64 by bv_omega]

/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-! ## Opening a level call's post and closing ours -/

theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

variable [XHost] in
theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

/-! ## The model side: `LPost` into `LPostT` -/

theorem LsRel.of_eq {σ σ' : RState} {us : List (BitVec 32)} (h : LsRel σ us) (hs : σ'.store = σ.store)
    (hl : σ'.lsimp = σ.lsimp) : LsRel σ' us := by
  obtain ⟨c, d, b⟩ := h
  exact ⟨by rw [hs, hl]; exact c, by rw [hs, hl]; exact d, by rw [hs, hl]; exact b⟩

theorem lpost_leqv {V : Tables2} {S : BitVec 64} {σ σ' : RState} {img img' : StoreImg2} {vi' : V.Img}
    (h : LPost V S σ σ' img img' vi') : σ'.leqvC = σ.leqvC ∧ σ'.sideLog = σ.sideLog := by
  have e := h.only
  constructor
  · have := congrArg RState.leqvC e; exact this
  · have := congrArg RState.sideLog e; exact this

/-- A run that leaves T12 alone. -/
theorem LPostT.of_lpost {V : Tables2} {S : BitVec 64} {σ σ' : RState} {img img' : StoreImg2} {vi' : V.Img} {t : DImg}
    (h : LPost V S σ σ' img img' vi') (hr : LeqvRel σ t) (hok : DOK t) : LPostT V S σ σ' img img' vi' t t := by
  obtain ⟨hc, hl⟩ := lpost_leqv h
  refine ⟨h.imgOK, h.tabs, h.tacc, h.ls, h.grow, h.ext, ?_, hok, hr.of_eq hc hl, ⟨rfl, rfl⟩,
    h.fresh, h.decl, h.natRes, h.strRes, h.rbits⟩
  rw [hc]; exact h.only

/-- A run whose last step is T12's put. -/
theorem LPostT.of_put {V : Tables2} {S : BitVec 64} {σ σ' : RState} {img img' : StoreImg2} {vi' : V.Img} {t : DImg}
    (h : LPost V S σ σ' img img' vi') (hr : LeqvRel σ t) (hok : DOK t) {u v : Nat} (hu1 : 1 ≤ u)
    (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) (b : Bool) :
    LPostT V S σ (σ'.putEqv (u, v) b) img img' vi' t (tput t u v b) := by
  obtain ⟨hc, hl⟩ := lpost_leqv h
  have hr' : LeqvRel σ' t := hr.of_eq hc hl
  obtain ⟨hrel, hdok⟩ := put_rel hr' hok hu1 hu hv b
  refine ⟨h.imgOK, h.tabs, h.tacc, LsRel.of_eq h.ls rfl rfl, h.grow, h.ext, ?_, hdok, hrel, ⟨rfl, rfl⟩,
    h.fresh, h.decl, h.natRes, h.strRes, h.rbits⟩
  have e := h.only
  unfold RState.putEqv
  rw [e]

/-! ## The cut table of `lvl_equiv` -/

variable [XHost]

inductive ECut (V : Tables2) where
  | entry
  | put (σ' : RState) (img' : StoreImg2) (vi' : V.Img) (b : Bool)

/-- What holds at `lvl_equiv__put` whatever the path: the arguments, T12 and the stack. -/
def PutFix (V : Tables2) (x : TArgs V) (t : MachineData) : Prop :=
  DOK x.tab ∧ LeqvRel x.σ x.tab ∧ 1 ≤ t.regs.rdi.toBitVec.toNat ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
  t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧ RdOK t.regs.r14.toBitVec 4096 ∧ WrOK x.tab.base (16 * x.tab.cap) ∧
  x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  StackAt 48 t.regs.rsp.toBitVec

def PutRegs (V : Tables2) (x : TArgs V) (t s : MachineData) (σ' : RState) (img' : StoreImg2) (vi' : V.Img)
    (b : Bool) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbx = t.regs.rdi ∧ s.regs.rbp = t.regs.rsi ∧ s.regs.rdx.toBitVec.toNat = b.toNat ∧
  isEquivLHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ =
    .ok (some b, σ'.putEqv (t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat) b) ∧
  LPost V t.regs.r14.toBitVec x.σ σ' x.img img' vi' ∧ PutFix V x t

def ecuts (V : Tables2) (x : TArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (ECut V) where
  lab | .entry => "lvl_equiv" | .put .. => "lvl_equiv__put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (equivNC V).args x s ∧ (equivNC V).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi
    | .put σ' img' vi' b => fun s => PutRegs V x t s σ' img' vi' b
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((equivNC V).pre x t.noMem ∗ R))
    | .put _ img' vi' _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        ((LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗ TCells t.regs.r14.toBitVec x.tab ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 1
    | .put .. => fun _ => 0

omit [XHost] in
/-- A handle of a level node of a well-formed store: not 0, below `2^32`. -/
theorem hdl_lt {st : Store} (hwf : st.WF) {h : Nat} {l : Level} (hd : st.decodeL h = some l) :
    1 ≤ h ∧ h < 2 ^ 32 := by
  have := (isL_of_decodeL hd).span hwf
  have := hwf.top_le; have := hwf.cap_le
  omega

omit [XHost] in
theorem larg_some {σ : RState} {r : BitVec 64} (h : LArg σ r) : ∃ l, σ.store.decodeL r.toNat = some l := by
  obtain ⟨-, h2⟩ := h
  exact Option.isSome_iff_exists.mp h2

omit [XHost] in
/-- Our post from its witnesses (an entailment). -/
theorem close4 {α β γ δ : Type} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    (a : α) (b : β) (c : γ) (d : δ) (hφ : φ a b c d) :
    C a b c d ⊢ ∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d := by
  refine entails_trans (pure_intro hφ) ?_
  refine entails_trans (sepExists_intro (P := fun d => ⌜φ a b c d⌝ ∗ C a b c d) d) ?_
  refine entails_trans (sepExists_intro (P := fun c => ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) c) ?_
  refine entails_trans (sepExists_intro (P := fun b => ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) b) ?_
  exact sepExists_intro (P := fun a => ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) a

theorem eqv_out {V : Tables2} {x : TArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {o : Option Bool}
    {σ' : RState} {img' : StoreImg2} {vi' : V.Img} {tab' : DImg}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : isEquivLHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ = .ok (o, σ'))
    (hres : st.regs.rax.toBitVec.toNat = ocode o)
    (hpost : LPostT V t.regs.r14.toBitVec x.σ σ' x.img img' vi' x.tab tab')
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗ TCells t.regs.r14.toBitVec tab' ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (equivNC V).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp]; rfl, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero, emp_sepConj]
  simp only [equivNC, lvTC, MachineData.noMem]
  exact Satisfies.mono (sepConj_mono_right (sepConj_mono_left
    (close4 (C := fun σ' img' vi' tab' => LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗
      TCells t.regs.r14.toBitVec tab' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) σ' img' vi' tab'
      ⟨o, hrun, hres, hpost⟩))) hm

omit [XHost] in
theorem zext_eq {r : BitVec 64} (h : r.toNat < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 r) = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

omit [XHost] in
theorem hit_code {r : BitVec 64} {b : Bool} (h : r.toNat = 1 + b.toNat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r - 1#32)).toNat = ocode (some b) := by
  cases b
  · have : r = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst this; decide
  · have : r = 2#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst this; decide

omit [XHost] in
theorem miss_of {r : BitVec 64} {o : Option Bool}
    (h : r.toNat = match o with | none => 0 | some b => 1 + b.toNat)
    (hf : (BitVec.setWidth 32 r).ult 1#32 = true) : o = none := by
  cases o with
  | none => rfl
  | some b =>
    exfalso
    simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq] at hf
    cases b <;> simp at h <;> omega

omit [XHost] in
theorem hit_of {r : BitVec 64} {o : Option Bool}
    (h : r.toNat = match o with | none => 0 | some b => 1 + b.toNat)
    (hf : (BitVec.setWidth 32 r).ult 1#32 = false) : ∃ b, o = some b := by
  cases o with
  | none =>
    exfalso
    simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hf
    simp at h; omega
  | some b => exact ⟨b, rfl⟩

omit [XHost] in
theorem code_r {r : BitVec 64} {o : Option Bool} (h : r.toNat = ocode o) :
    r = BitVec.ofNat 64 (ocode o) := by
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.toNat_ofNat]
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

omit [XHost] in
/-- `cmpl $1, %eax; ja`: taken on code 2. -/
theorem code_none {r : BitVec 64} {o : Option Bool} (h : r.toNat = ocode o)
    (hf : (1#32).ult (BitVec.setWidth 32 r) = true) : o = none := by
  have e := code_r h; subst e
  cases o with
  | none => rfl
  | some b => cases b <;> simp [ocode] at hf

omit [XHost] in
/-- Not taken, and `jnz` taken: code 0. -/
theorem code_false {r : BitVec 64} {o : Option Bool} (h : r.toNat = ocode o)
    (hf : (1#32).ult (BitVec.setWidth 32 r) = false) (he : (BitVec.setWidth 32 r == 1#32) = false) :
    o = some false ∧ (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = (false : Bool).toNat := by
  have e := code_r h; subst e
  cases o with
  | none => simp [ocode] at hf
  | some b => cases b <;> simp [ocode] at hf he ⊢

omit [XHost] in
/-- Not taken, and `jnz` not taken: code 1. -/
theorem code_true {r : BitVec 64} {o : Option Bool} (h : r.toNat = ocode o)
    (he : BitVec.setWidth 32 r = 1#32) : o = some true := by
  have e := code_r h; subst e
  cases o with
  | none => simp [ocode] at he
  | some b => cases b <;> simp [ocode] at he ⊢

omit [XHost] in
/-- `ja` not taken: a verdict, its code in `edx`. -/
theorem code_le1 {r : BitVec 64} {o : Option Bool} (h : r.toNat = ocode o)
    (hf : (1#32).ult (BitVec.setWidth 32 r) = false) :
    ∃ b, o = some b ∧ (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = b.toNat := by
  have e := code_r h; subst e
  cases o with
  | none => simp [ocode] at hf
  | some b => exact ⟨b, rfl, by cases b <;> rfl⟩

omit [XHost] in
theorem fuel_lit : (10000#64).toNat % 2 ^ 32 = Level.splitFuel := rfl

set_option maxHeartbeats 4000000 in
theorem eqv_entry {k : Nat} (hk : XInfixAt eqvCode k) {V : Tables2}
    (hget : leqvGetC.Meets 0 (Kraken.Labels.label! "leqv_get"))
    (hsimp : (ConLecheX86.F2.Prove.Lvl.LvlC.simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hsplit : (ConLecheX86.F2.Prove.Lvl.LvlC.splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split"))
    (x : TArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ecuts V x R ra t).Region ((equivNC V).Outcome 0 x R ra t) .entry := by
  xenter hk
  generalize hO : (equivNC V).Outcome 0 x R ra t = O
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hvok, hls, hdok, hrel, hslack, hneed, hau, hav⟩,
    ⟨hsacc, hvacc, htw, hsa⟩, hstk, hdi, hsi⟩ := hpre
  obtain ⟨lu, hlu⟩ := larg_some hau
  obtain ⟨lv, hlv⟩ := larg_some hav
  have hu32 := hau.1
  have hv32 := hav.1
  have hu1 := (hdl_lt hok.wf hlu).1
  have ⟨hr48, hw48⟩ := StackArea.guard (slack := 48) hsa (by omega)
  have hS4 : RdOK s.regs.rsp.toBitVec 0 := RdOK.zero _
  simp only [equivNC, lvTC, LCells, TCells]
  rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
  rw [← hsp, split48 (by omega)]
  xrun hk
  rotate_left
  ·
    xend
    rw [← hO]
    have huv : s.regs.rdi.toBitVec.toNat = s.regs.rsi.toBitVec.toNat := by
      have h1 := congrArg BitVec.toNat ‹BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.setWidth 32 s.regs.rsi.toBitVec›
      simp only [BitVec.toNat_setWidth] at h1
      rwa [Nat.mod_eq_of_lt hu32, Nat.mod_eq_of_lt hv32] at h1
    refine eqv_out (o := some true) (σ' := x.σ) (img' := x.img) (vi' := x.vi) (tab' := x.tab) ?_ hdf ?_ hkept
      ?_ rfl (LPostT.of_lpost (LPost.refl hok hvok (hsaved.2.2.2.2.1 ▸ hvacc) hls) hrel hdok) ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
      exact ⟨hbx, hbp, h12, h13, h14, h15⟩
    · rw [← hdi, ← hsi, ← huv]; exact eqv_same _ _
    · show m ⊨ _
      simp only [LCells, TCells]
      rw [← hsp, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2, split48 (by omega)]
      xsep hm
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hfix : PutFix V x t := by
    refine ⟨hdok, hrel, hdi ▸ hu1, hdi ▸ hu32, hsi ▸ hv32, h14 ▸ RdOK.of_wr hsacc.1, htw, hsp ▸ hneed,
      hsp ▸ hal, ?_⟩
    rw [← hsp]
    exact ⟨hr48, hw48⟩
  have hne : s.regs.rdi.toBitVec.toNat ≠ s.regs.rsi.toBitVec.toNat := by
    intro he
    have h1 := ‹(BitVec.setWidth 32 s.regs.rdi.toBitVec == BitVec.setWidth 32 s.regs.rsi.toBitVec) = false›
    rw [show s.regs.rdi.toBitVec = s.regs.rsi.toBitVec from BitVec.eq_of_toNat_eq he] at h1
    simp at h1
  have hrd4 : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hsacc.1
  xcallHe hget with (⟨x.tab, s.regs.rdi.toBitVec.toNat, s.regs.rsi.toBitVec.toNat⟩ : ConLecheX86.Prove.Kept.LArgs)
    (frame := Fg)
  case hd => decide
  case hmem =>
    simp only [leqvGetC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [leqvGetC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨trivial, trivial, hu32, hv32, hdok⟩
  case hacc =>
    simp only [leqvGetC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hrd4, RdOK.of_wr htw⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
    rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
    exact ⟨hr48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
      hw48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
  case hend =>
    intro ra' a' s' hends
    exact hends.elim
  case hret =>
    intro s' hres
    simp only [leqvGetC, afterCall, MachineData.noMem] at hres
    rw [read_rel hrel hdok hu1 hu32 hv32] at hres
    simp only [leqvGetC, sepConj_assoc]
    xrun hk
    ·
      have hmiss := miss_of hres ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec).ult 1#32 = true›
      simp only [zext_eq hu32, zext_eq hv32]
      have hst48 : StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8) := by
        rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
        exact ⟨hr48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
          hw48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
      have hsa48 : StackArea x.lo (s.regs.rsp.toBitVec - 40#64 - 8) := by
        have h48 := StackArea.below (n := 48) hsa hneed
        rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega] at h48
        exact h48
      have hlo48 : x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 40#64 - 8).toNat := by
        rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      xcallHe hsimp with (⟨x.σ, x.img, x.vi, x.lo, x.lim⟩ : ConLecheX86.F2.Prove.Lvl.LvlC.LArgs V) (frame := Fs1)
      case hd => decide
      case hmem =>
        simp only [simpC, lvC, LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
        xent
      case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; bv_omega
      case hdf => rfl
      case hargs =>
        simp only [simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hok, hvok, hls, hslack, hlo48, hu32, by rw [hlu]; rfl⟩
      case hacc =>
        simp only [simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hsacc, hvacc, hsa48⟩
      case hstk => exact hst48
      case hend =>
        intro ra' a' s'' hends hm'
        rw [← hO]
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          any_of (by xent) hm'⟩))
      case hret =>
        intro s₁ _
        refine wpS_open3 (fun σ₁ img₁ vi₁ hφ => ?_)
        obtain ⟨u', hrun1, ⟨hrax1, l12, hdl1, hdu'⟩, hlp1⟩ := hφ
        simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun1 hrax1 hdl1 hlp1
        simp only [LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
          sepConj_assoc]
        rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
        xrun hk
        have hwf1 := hlp1.imgOK.wf
        have ⟨hu'1, hu'32⟩ := hdl_lt hwf1 hdu'
        have hz1 : BitVec.setWidth 64 (BitVec.setWidth 32 s₁.regs.rax.toBitVec) = s₁.regs.rax.toBitVec :=
          zext_eq (by omega)
        simp only [hz1, zext_eq hv32]
        have hsacc1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img₁ :=
          StoreAcc2.of_geom hsacc hlp1.grow.len hlp1.grow.tabs
        have hlv1 : σ₁.store.decodeL s.regs.rsi.toBitVec.toNat = some lv := decodeL_ext hlp1.ext hlv
        xcallHe hsimp with (⟨σ₁, img₁, vi₁, x.lo, x.lim⟩ : ConLecheX86.F2.Prove.Lvl.LvlC.LArgs V) (frame := Fs2)
        case hd => decide
        case hmem =>
          simp only [simpC, lvC, LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero, show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
          xent
        case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; bv_omega
        case hdf => rfl
        case hargs =>
          simp only [simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hlp1.imgOK, hlp1.tabs, hlp1.ls, hslack, hlo48, hv32, by rw [hlv1]; rfl⟩
        case hacc =>
          simp only [simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hsacc1, hlp1.tacc, hsa48⟩
        case hstk => exact hst48
        case hend =>
          intro ra' a' s'' hends hm'
          rw [← hO]
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            any_of (by xent) hm'⟩))
        case hret =>
          intro s₂ _
          refine wpS_open3 (fun σ₂ img₂ vi₂ hφ => ?_)
          obtain ⟨v', hrun2, ⟨hrax2, l2, hdl2, hdv'⟩, hlp2⟩ := hφ
          simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun2 hrax2 hdl2 hlp2
          simp only [LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
            sepConj_assoc]
          rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
          have hwf2 := hlp2.imgOK.wf
          have ⟨hv'1, hv'32⟩ := hdl_lt hwf2 hdv'
          xrun hk
          ·
            have huv' : v' = u' := by
              have h1 := congrArg BitVec.toNat ‹BitVec.setWidth 32 s₂.regs.rax.toBitVec = BitVec.setWidth 32 s₁.regs.rax.toBitVec›
              simp only [BitVec.toNat_setWidth] at h1
              show @Eq Nat v' u'
              omega
            subst huv'
            xcut (ECut.put σ₂ img₂ vi₂ true)
            · refine ⟨?_, h14, h15, rfl, hkept, hdi, hsi, rfl, ?_, h14 ▸ hlp1.trans hlp2, hfix⟩
              · rw [← hsp]; bv_omega
              · rw [← hdi, ← hsi]; exact eqv_miss_eq hne hmiss hrun1 hrun2
            · simp only [LCells, TCells]
              rw [← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15]
              xsep hm
          ·
            have hneq' : u' ≠ v' := by
              intro he
              have h1 := ‹(BitVec.setWidth 32 s₂.regs.rax.toBitVec == BitVec.setWidth 32 s₁.regs.rax.toBitVec) = false›
              rw [show s₂.regs.rax.toBitVec = s₁.regs.rax.toBitVec from
                BitVec.eq_of_toNat_eq (by rw [hrax1, hrax2]; exact he.symm)] at h1
              simp at h1
            have hz2 : BitVec.setWidth 64 (BitVec.setWidth 32 s₂.regs.rax.toBitVec) = s₂.regs.rax.toBitVec :=
              zext_eq (by omega)
            simp only [hz1, hz2]
            have hsacc2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img₂ :=
              StoreAcc2.of_geom hsacc1 hlp2.grow.len hlp2.grow.tabs
            have hdu2 : σ₂.store.decodeL u' = some (Level.simplify l12) := decodeL_ext hlp2.ext hdu'
            xcallHe hsplit with (⟨σ₂, img₂, vi₂, x.lo, x.lim⟩ : ConLecheX86.F2.Prove.Lvl.LvlC.LArgs V) (frame := Fc1)
            case hd => decide
            case hmem =>
              simp only [splitC, lvC, LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              rw [memRegion_zero, show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
              xent
            case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; bv_omega
            case hdf => rfl
            case hargs =>
              simp only [splitC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              refine ⟨hlp2.imgOK, hlp2.tabs, hlp2.ls, hslack, hlo48, ⟨by omega, by rw [hrax1, hdu2]; rfl⟩,
                ⟨by omega, by rw [hrax2, hdv']; rfl⟩⟩
            case hacc =>
              simp only [splitC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              exact ⟨hsacc2, hlp2.tacc, hsa48⟩
            case hstk => exact hst48
            case hend =>
              intro ra' a' s'' hends hm'
              rw [← hO]
              exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                any_of (by xent) hm'⟩))
            case hret =>
              intro s₃ _
              refine wpS_open3 (fun σ₃ img₃ vi₃ hφ => ?_)
              obtain ⟨o₁, hrun3, hrax3, hlp3⟩ := hφ
              simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun3 hrax3 hlp3
              simp only [LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
                sepConj_assoc]
              rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
              rw [fuel_lit, hrax1, hrax2] at hrun3
              have hlp13 := (hlp1.trans hlp2).trans hlp3
              xrun hk
              ·
                obtain ⟨ho, hdx⟩ := code_false hrax3 ‹(1#32).ult (BitVec.setWidth 32 s₃.regs.rax.toBitVec) = false›
                  ‹(BitVec.setWidth 32 s₃.regs.rax.toBitVec == 1#32) = false›
                subst ho
                xcut (ECut.put σ₃ img₃ vi₃ false)
                · refine ⟨?_, h14, h15, rfl, hkept, hdi, hsi, hdx, ?_, h14 ▸ hlp13, hfix⟩
                  · rw [← hsp]; bv_omega
                  · rw [← hdi, ← hsi]
                    exact (eqv_miss_one hne hmiss hrun1 hrun2 hneq' hrun3 (by simp)).trans rfl
                · simp only [LCells, TCells]
                  rw [← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15]
                  xsep hm
              ·
                have ho := code_true hrax3 ‹BitVec.setWidth 32 s₃.regs.rax.toBitVec = 1#32›
                subst ho
                simp only [hz1, hz2]
                have hsacc3 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img₃ :=
                  StoreAcc2.of_geom hsacc2 hlp3.grow.len hlp3.grow.tabs
                have hdu3 : σ₃.store.decodeL u' = some (Level.simplify l12) := decodeL_ext hlp3.ext hdu2
                have hdv3 : σ₃.store.decodeL v' = some (Level.simplify l2) := decodeL_ext hlp3.ext hdv'
                xcallHe hsplit with (⟨σ₃, img₃, vi₃, x.lo, x.lim⟩ : ConLecheX86.F2.Prove.Lvl.LvlC.LArgs V) (frame := Fc2)
                case hd => decide
                case hmem =>
                  simp only [splitC, lvC, LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
                  rw [memRegion_zero,
                    show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
                  xent
                case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; bv_omega
                case hdf => rfl
                case hargs =>
                  simp only [splitC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
                  refine ⟨hlp3.imgOK, hlp3.tabs, hlp3.ls, hslack, hlo48, ⟨by omega, by rw [hrax2, hdv3]; rfl⟩,
                    ⟨by omega, by rw [hrax1, hdu3]; rfl⟩⟩
                case hacc =>
                  simp only [splitC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
                  exact ⟨hsacc3, hlp3.tacc, hsa48⟩
                case hstk => exact hst48
                case hend =>
                  intro ra' a' s'' hends hm'
                  rw [← hO]
                  exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                    any_of (by xent) hm'⟩))
                case hret =>
                  intro s₄ _
                  refine wpS_open3 (fun σ₄ img₄ vi₄ hφ => ?_)
                  obtain ⟨o₂, hrun4, hrax4, hlp4⟩ := hφ
                  simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun4 hrax4 hlp4
                  simp only [LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
                    sepConj_assoc]
                  rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
                  rw [fuel_lit, hrax1, hrax2] at hrun4
                  have hlp14 := hlp13.trans hlp4
                  xrun hk
                  ·
                    obtain ⟨b, hob, hdx⟩ :=
                      code_le1 hrax4 ‹(1#32).ult (BitVec.setWidth 32 s₄.regs.rax.toBitVec) = false›
                    subst hob
                    xcut (ECut.put σ₄ img₄ vi₄ b)
                    · refine ⟨?_, h14, h15, rfl, hkept, hdi, hsi, hdx, ?_, h14 ▸ hlp14, hfix⟩
                      · rw [← hsp]; bv_omega
                      · rw [← hdi, ← hsi]
                        exact (eqv_miss_two hne hmiss hrun1 hrun2 hneq' hrun3 hrun4).trans rfl
                    · simp only [LCells, TCells]
                      rw [← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15]
                      xsep hm
                  ·
                    have ho := code_none hrax4 ‹(1#32).ult (BitVec.setWidth 32 s₄.regs.rax.toBitVec) = true›
                    subst ho
                    xend
                    rw [← hO]
                    refine eqv_out (o := none) (σ' := σ₄) (img' := img₄) (vi' := vi₄) (tab' := x.tab) ?_ ?_ ?_ ?_
                      ?_ ?_ (LPostT.of_lpost (h14 ▸ hlp14) hrel hdok) ?_
                    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
                    · rfl
                    · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
                    · exact hkept
                    · rw [← hdi, ← hsi]
                      exact (eqv_miss_two hne hmiss hrun1 hrun2 hneq' hrun3 hrun4).trans rfl
                    · exact hrax4
                    · show m ⊨ _
                      simp only [LCells, TCells]
                      rw [← hsp, ← h14, ← h15, split48 (by omega)]
                      xsep hm
              ·
                have ho := code_none hrax3 ‹(1#32).ult (BitVec.setWidth 32 s₃.regs.rax.toBitVec) = true›
                subst ho
                xend
                rw [← hO]
                refine eqv_out (o := none) (σ' := σ₃) (img' := img₃) (vi' := vi₃) (tab' := x.tab) ?_ ?_ ?_ ?_ ?_ ?_
                  (LPostT.of_lpost (h14 ▸ hlp13) hrel hdok) ?_
                · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
                · rfl
                · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
                · exact hkept
                · rw [← hdi, ← hsi]
                  exact (eqv_miss_one hne hmiss hrun1 hrun2 hneq' hrun3 (by simp)).trans rfl
                · exact hrax3
                · show m ⊨ _
                  simp only [LCells, TCells]
                  rw [← hsp, ← h14, ← h15, split48 (by omega)]
                  xsep hm
    ·
      xend
      rw [← hO]
      obtain ⟨b, hb⟩ := hit_of hres ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec).ult 1#32 = false›
      rw [hb] at hres
      refine eqv_out (o := some b) (σ' := x.σ) (img' := x.img) (vi' := x.vi) (tab' := x.tab) ?_ ?_ ?_ ?_ ?_ ?_
        (LPostT.of_lpost (LPost.refl hok hvok (h14 ▸ hvacc) hls) hrel hdok) ?_
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
      · rfl
      · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
      · exact hkept
      · rw [← hdi, ← hsi]; exact eqv_hit hne hb
      · exact hit_code hres
      · show m ⊨ _
        simp only [LCells, TCells]
        rw [← hsp, ← h14, ← h15, split48 (by omega)]
        xsep hm

end ConLecheX86.F2.Prove.Lvl.Equiv
