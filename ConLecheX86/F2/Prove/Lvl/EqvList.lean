import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Lvl.EquivRun
import ConLecheX86.F2.Prove.Lvl.Equiv
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL hi32 cSlack LArg ocode)
open ConLecheX86.Prove.Lvl.EquivN (SlotRel LeqvRel TCells)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.EquivN ConLecheX86.F2.Prove.Lvl.EquivRun
open ConLecheX86.F2.Prove.Lvl.Equiv (any_of close4 split48 split8 zext_eq)

set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.Lvl.EqvList

/-! ## The code -/

/-- `lvl_equiv_list:` (17 instructions). -/
def c0 : Program := ⸨prog|
lvl_equiv_list:
  cmpl %esi, %edi
  je lvl_equiv_list__same
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq 8(%r15,%rdi,4), %r13
  movq 8(%r15,%rsi,4), %rax
  xorl %ecx, %ecx
  cmpq %r13, %rax
  sete %cl
  movl %ecx, (%rsp)
  cmovbq %rax, %r13
  leaq 16(%r15,%rdi,4), %rbx
  leaq 16(%r15,%rsi,4), %rbp
  xorl %r12d, %r12d⸩

/-- `lvl_equiv_list__loop:` (9 instructions). -/
def c1 : Program := ⸨prog|
lvl_equiv_list__loop:
  cmpq %r13, %r12
  je lvl_equiv_list__end
  movl (%rbx,%r12,4), %edi
  movl (%rbp,%r12,4), %esi
  cmpl %esi, %edi
  je lvl_equiv_list__next
  callq lvl_equiv
  cmpl $1, %eax
  jne lvl_equiv_list__out⸩

/-- `lvl_equiv_list__next:` (2 instructions). -/
def c2 : Program := ⸨prog|
lvl_equiv_list__next:
  addq $1, %r12
  jmp lvl_equiv_list__loop⸩

/-- `lvl_equiv_list__end:` (1 instructions). -/
def c3 : Program := ⸨prog|
lvl_equiv_list__end:
  movl (%rsp), %eax⸩

/-- `lvl_equiv_list__out:` (6 instructions). -/
def c4 : Program := ⸨prog|
lvl_equiv_list__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `lvl_equiv_list__same:` (2 instructions). -/
def c5 : Program := ⸨prog|
lvl_equiv_list__same:
  movl $1, %eax
  retq⸩

def code : Program := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5

/-! ## The u32 units of a level-list node -/

/-- A 32-bit load at `4 * m` bytes from the base of a unit list, in the rule library's form
(`MemRd.of_words32_in`: unit `(ea - B).toNat / 4`). -/
theorem rd32U {us : List (BitVec 32)} {B ea : BitVec 64} {m : Nat} (h : (ea - B).toNat = 4 * m) :
    us.getD ((ea - B).toNat / 4) 0#32 = us.getD m 0#32 := by
  rw [h, Nat.mul_div_cancel_left _ (by decide)]

/-- A LEVEL LIST node of a well-formed store, in the arena units: its span, its count
word and its elements. -/
theorem lsnode2 {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat}
    {l : List Handle} (hv : st.viewLs? h = some l) :
    h + 4 + l.length ≤ us.length ∧ u64At us (h + 2) = BitVec.ofNat 64 l.length ∧
      l.length < 2 ^ 32 ∧ ∀ i, (hi : i < l.length) → us.getD (h + 4 + i) 0#32 = BitVec.ofNat 32 l[i] := by
  unfold Store.viewLs? Store.node? at hv
  rcases he : st.nodes[h]? with _ | ent
  · rw [he] at hv; simp at hv
  · rw [he] at hv
    have hn : ent.node = .ls l := by
      simp only [Option.map_some] at hv
      split at hv <;> simp_all
    have hsp := hwf.span h ent he
    obtain ⟨-, hfo⟩ := har.node h ent he
    rw [hn] at hsp hfo
    simp only [FieldsOK2] at hfo
    have hfit := hwf.fits h ent he
    rw [hn] at hfit
    simp only [Node.fits, decide_eq_true_eq] at hfit
    refine ⟨?_, hfo.1, hfit, ?_⟩
    · have := hwf.top_le
      have h3 : Node.units (.ls l) = 2 * (2 + (l.length + 1) / 2) := rfl
      have h2 : h + Node.units (.ls l) ≤ st.top := hsp.2
      rw [har.len]; lia
    · intro i hi
      have e : (us.getD (h + 4 + i) 0#32).toNat = l[i] := hfo.2 i hi
      apply BitVec.eq_of_toNat_eq
      have hlt := (us.getD (h + 4 + i) 0#32).isLt
      rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]

/-! ## The ghost of the loop and the cut table -/

variable [XHost]

inductive LCut (V : Tables2) where
  | entry
  | loop (σ' : RState) (img' : StoreImg2) (vi' : V.Img) (tab' : DImg) (l₁ l₂ : List Handle) (i : Nat)

structure LoopPre (V : Tables2) (x : TArgs V) (t s : MachineData) (σ' : RState) (img' : StoreImg2) (vi' : V.Img)
    (tab' : DImg) (l₁ l₂ : List Handle) (i : Nat) : Prop where
  v₁ : x.σ.store.viewLs? t.regs.rdi.toBitVec.toNat = some l₁
  v₂ : x.σ.store.viewLs? t.regs.rsi.toBitVec.toNat = some l₂
  lt₁ : ∀ u ∈ l₁, u < t.regs.rdi.toBitVec.toNat
  lt₂ : ∀ u ∈ l₂, u < t.regs.rsi.toBitVec.toNat
  d₁ : ∀ u ∈ l₁, (x.σ.store.decodeL u).isSome
  d₂ : ∀ u ∈ l₂, (x.σ.store.decodeL u).isSome
  u32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32
  v32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32
  rsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s
  rbx : s.regs.rbx.toBitVec = t.regs.r15.toBitVec + t.regs.rdi.toBitVec * 4#64 + 16#64
  rbp : s.regs.rbp.toBitVec = t.regs.r15.toBitVec + t.regs.rsi.toBitVec * 4#64 + 16#64
  r13 : s.regs.r13.toBitVec.toNat = min l₁.length l₂.length
  r12 : s.regs.r12.toBitVec.toNat = i
  ile : i ≤ min l₁.length l₂.length
  run : M3c.isEquivLsHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ =
    isEquivListLHF2 (l₁.drop i) (l₂.drop i) σ'
  post : LPostT V t.regs.r14.toBitVec x.σ σ' x.img img' vi' x.tab tab'
  slack : x.lo.toNat + cSlack ≤ x.lim.toNat
  need : x.lo.toNat + 96 ≤ t.regs.rsp.toBitVec.toNat
  al : s.regs.rsp.toBitVec.toNat % 16 = 0
  sacc : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  tw : WrOK x.tab.base (16 * x.tab.cap)
  sa : StackArea x.lo t.regs.rsp.toBitVec

/-- The memory at the loop head: the local u32 (the equal-length byte) and its pad, the four saved registers and
the return cell above it, the state's cells, the callee's return cell and the stack area below. -/
def LoopMem (V : Tables2) (x : TArgs V) (t : MachineData) (R : SepProp) (ra : Int64)
    (img' : StoreImg2) (vi' : V.Img) (tab' : DImg) (l₁ l₂ : List Handle) (r : BitVec 64) : SepProp :=
  (r ↦₃₂ BitVec.ofNat 32 (l₁.length == l₂.length).toNat) ∗ memRegion (r + 4#64) 4 ∗
    ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 40#64) ↦₆₄ ra.toBitVec) ∗
    ((LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗ TCells t.regs.r14.toBitVec tab' ∗
      memRegion (r - 8#64) 8 ∗ memRegion x.lo ((r - 8#64).toNat - x.lo.toNat)) ∗ R)

/-- The cut table: the entry (measure above every loop measure) and the loop head (measure `r13 - r12`, read
from the machine's own registers, so the jump back at `i + 1` decreases it). -/
def lcuts (V : Tables2) (x : TArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (LCut V) where
  lab | .entry => "lvl_equiv_list" | .loop .. => "lvl_equiv_list__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (equivListNC V).args x s ∧ (equivListNC V).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi
    | .loop σ' img' vi' tab' l₁ l₂ i => fun s => LoopPre V x t s σ' img' vi' tab' l₁ l₂ i
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((equivListNC V).pre x t.noMem ∗ R))
    | .loop _ img' vi' tab' l₁ l₂ _ => fun s =>
        SepProp.Satisfies (LoopMem V x t R ra img' vi' tab' l₁ l₂ s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .loop .. => fun s => s.regs.r13.toBitVec.toNat - s.regs.r12.toBitVec.toNat

omit [XHost] in
theorem LPostT.trans_l {V : Tables2} {S : BitVec 64} {σ σ₁ σ₂ : RState} {img img₁ img₂ : StoreImg2}
    {vi₁ vi₂ : V.Img} {tab tab₁ tab₂ : DImg} (h₁ : LPostT V S σ σ₁ img img₁ vi₁ tab tab₁)
    (h₂ : LPostT V S σ₁ σ₂ img₁ img₂ vi₂ tab₁ tab₂) : LPostT V S σ σ₂ img img₂ vi₂ tab tab₂ := by
  refine ⟨h₂.imgOK, h₂.tabs, h₂.tacc, h₂.ls, h₁.grow.trans h₂.grow h₂.ext, h₁.ext.trans h₂.ext, ?_, h₂.tok,
    h₂.trel, ⟨h₂.tgeom.1.trans h₁.tgeom.1, h₂.tgeom.2.trans h₁.tgeom.2⟩, ?_,
    h₂.decl.trans h₁.decl, h₂.natRes.trans h₁.natRes, h₂.strRes.trans h₁.strRes,
    ConLecheX86.Prove.View.StoreStepR.trans h₁.ext h₁.decl h₁.natRes h₁.strRes h₁.rbits h₂.rbits⟩
  · have e1 := h₁.only
    have e2 := h₂.only
    calc σ₂ = { σ₁ with store := σ₂.store, lsimp := σ₂.lsimp, leqvC := σ₂.leqvC } := e2
      _ = { σ with store := σ₂.store, lsimp := σ₂.lsimp, leqvC := σ₂.leqvC } := by rw [e1]
  ·
    intro g ent hc ha w hw
    obtain ⟨g, rfl⟩ : ∃ n : Nat, n = g := ⟨_, rfl⟩
    cases hb : σ₁.store.nodes[g]? with
    | none => exact h₂.fresh g ent hc hb w hw
    | some ent' =>
      have e : ent' = ent := Option.some.inj ((h₂.ext.nodes g ent' hb).symm.trans hc)
      subst e
      have hok := h₁.imgOK
      have hspan : @LE.le Nat instLENat (g + ent'.node.units) σ₁.store.top := (hok.wf2.span g ent' hb).2
      have hwl : 2 * w + 2 ≤ ent'.node.units := cacheWords2_lt ent'.node w hw
      have hlt0 : g + 2 * w < img₁.top := by rw [hok.top]; lia
      have hlt1 : g + 2 * w + 1 < img₁.top := by rw [hok.top]; lia
      have hi : img₂.us.getD (g + 2 * w + 1) 0 = img₁.us.getD (g + 2 * w + 1) 0 := by
        rcases h₂.grow.old _ hlt1 with e2 | ⟨h', hh', hl'⟩
        · exact e2
        · have hh2 : @Eq Nat (g + 2 * w + 1) (h' + 4) := hh'
          have := apart_cell2 h₂.imgOK.wf2 hc (j := 2 * w + 1) (by lia) hl' (by lia)
          lia
      rcases h₂.grow.old _ hlt0 with e2 | ⟨h', hh', hl'⟩
      · have hu : u64At img₂.us (g + 2 * w) = u64At img₁.us (g + 2 * w) := by
          unfold u64At; rw [e2, hi]
        rcases h₁.fresh g ent' hb ha w hw with z | ⟨hw2, hl1, hi1⟩
        · exact Or.inl (hu.trans z)
        · subst hw2
          refine Or.inr ⟨rfl, hl1.ext h₂.ext, ?_⟩
          have e5 : g + 2 * 2 + 1 = g + 5 := by lia
          rw [e5] at hi
          exact hi.trans hi1
      · have hh2 : @Eq Nat (g + 2 * w) (h' + 4) := hh'
        have hg' : h' = g := apart_cell2 h₂.imgOK.wf2 hc (j := 2 * w) (by lia) hl' hh'
        have hw2 : w = 2 := by lia
        subst hw2
        rw [hg'] at hl'
        refine Or.inr ⟨rfl, hl', ?_⟩
        have e5 : g + 2 * 2 + 1 = g + 5 := by lia
        rw [e5] at hi
        refine hi.trans ?_
        rcases h₁.fresh g ent' hb ha 2 hw with z | ⟨_, _, hi1⟩
        · have hh := WordsU.u64At_hi img₁.us (g + 2 * 2)
          rw [z, e5] at hh
          exact hh.symm.trans (by decide)
        · exact hi1

omit [XHost] in
/-- A `LPostT` that changed nothing. -/
theorem LPostT.refl_l {V : Tables2} {S : BitVec 64} {σ : RState} {img : StoreImg2} {vi : V.Img} {tab : DImg}
    (hok : StoreImgOK2 σ.store img) (hv : V.ok σ.store img vi) (ha : V.acc S vi) (hl : LsRel σ img.us)
    (hd : DOK tab) (hr : LeqvRel σ tab) : LPostT V S σ σ img img vi tab tab :=
  ⟨hok, hv, ha, hl, ⟨rfl, Nat.le_refl _, fun _ _ => Or.inl rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    Store.Ext.refl _, rfl, hd, hr, ⟨rfl, rfl⟩,
    fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (Option.some_ne_none _), rfl, rfl, rfl,
    ConLecheX86.Prove.View.StoreStepR.refl _⟩

/-! ## A return of `lvl_equiv_list` -/

/-- The run's answer in `rax`, the cells of the state it left, the return cell: the contract's `Outcome` at the
`ret`. -/
theorem eqvl_out {V : Tables2} {x : TArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {o : Option Bool}
    {σ' : RState} {img' : StoreImg2} {vi' : V.Img} {tab' : DImg}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : M3c.isEquivLsHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ = .ok (o, σ'))
    (hres : st.regs.rax.toBitVec.toNat = ocode o)
    (hpost : LPostT V t.regs.r14.toBitVec x.σ σ' x.img img' vi' x.tab tab')
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗ TCells t.regs.r14.toBitVec tab' ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (equivListNC V).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp]; rfl, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero, emp_sepConj]
  simp only [equivListNC, lvTC, MachineData.noMem]
  exact Satisfies.mono (sepConj_mono_right (sepConj_mono_left
    (close4 (C := fun σ' img' vi' tab' => LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗
      TCells t.regs.r14.toBitVec tab' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) σ' img' vi' tab'
      ⟨o, hrun, hres, hpost⟩))) hm

/-! ## Helpers for the two list arguments -/

omit [XHost] in
/-- Every handle of a decoded level list decodes. -/
theorem decLL_isSome {st : Store} : ∀ {l : List Handle} {Us : List Level},
    st.decodeLList l = some Us → ∀ u ∈ l, (st.decodeL u).isSome
  | [], _, _, u, hu => absurd hu (List.not_mem_nil)
  | a :: l, Us, h, u, hu => by
    unfold Store.decodeLList at h
    rcases ha : st.decodeL a with _ | la
    · rw [ha] at h; simp [opt2] at h
    · rcases hr : st.decodeLList l with _ | Ls
      · rw [ha, hr] at h; simp [opt2] at h
      · rcases List.mem_cons.mp hu with rfl | hu'
        · rw [ha]; rfl
        · exact decLL_isSome hr u hu'

omit [XHost] in
/-- The two lists of a `decodeLs` argument: the handles, their bound, and that each decodes. -/
theorem lists_of {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome) :
    ∃ l, st.viewLs? h = some l ∧ (∀ u ∈ l, u < h) ∧ (∀ u ∈ l, (st.decodeL u).isSome) := by
  obtain ⟨Us, hUs⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨l, hv, hlt, hdl⟩ := ConLecheX86.Link.decodeLs_inv hUs
  exact ⟨l, hv, hlt, decLL_isSome hdl⟩

/-! ## Small arithmetic of the entry's three reads -/

omit [XHost] in
theorem ofNat64_eq_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  lia

omit [XHost] in
/-- `setz` on the two lengths: the byte is `1` exactly when the lists are as long. -/
theorem beq64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = (a == b) := by
  by_cases h : a = b
  · subst h; rw [beq_self_eq_true, beq_self_eq_true]
  · have h2 : ¬ (BitVec.ofNat 64 a = BitVec.ofNat 64 b) := fun he => h ((ofNat64_eq_iff ha hb).mp he)
    rw [beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h]

omit [XHost] in
/-- The byte offset of the `j`-th element of a level-list node at `d`, from the arena base `B`
(`(%rbx,%r12,4)` with `rbx = B + 4d + 16`): unit `d + 4 + j`. -/
theorem elt_off (B d : BitVec 64) (j : Nat) (hd : d.toNat < 2 ^ 32) (hj : j < 2 ^ 32) :
    (B + d * 4#64 + 16#64 + BitVec.ofNat 64 j * 4#64 - B).toNat = 4 * (d.toNat + 4 + j) := by
  have e : B + d * 4#64 + 16#64 + BitVec.ofNat 64 j * 4#64 - B
      = d * 4#64 + 16#64 + BitVec.ofNat 64 j * 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- `==` on two lengths is symmetric (the text compares `len v` with `len u`). -/
theorem beq_comm_nat (a b : Nat) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

omit [XHost] in
/-- The byte `setz` writes, as a `BitVec 32`. -/
theorem setz_byte (b : Bool) :
    BitVec.setWidth 32 ((0#64).replaceLow (BitVec.ofNat 8 b.toNat)) = BitVec.ofNat 32 b.toNat := by
  cases b <;> rfl

omit [XHost] in
theorem min64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (if (BitVec.ofNat 64 b).ult (BitVec.ofNat 64 a) = true then BitVec.ofNat 64 b
      else BitVec.ofNat 64 a).toNat = min a b := by
  have ea : (BitVec.ofNat 64 a).toNat = a := by simp only [BitVec.toNat_ofNat]; lia
  have eb : (BitVec.ofNat 64 b).toNat = b := by simp only [BitVec.toNat_ofNat]; lia
  split
  · rename_i h
    have hlt : b < a := by simpa [BitVec.ult, ea, eb] using h
    rw [eb]; lia
  · rename_i h
    have hlt : ¬ (b < a) := by simpa [BitVec.ult, ea, eb] using h
    rw [ea]; lia

/-! ## Opening the callee's post (four existentials: the state, the image, the table image, T12) -/

omit [XHost] in
theorem zext32 {a : Nat} (h : a < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat = a := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem ofNat32_eq_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a = BitVec.ofNat 32 b) ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  lia

omit [XHost] in
/-- The same with two leading factors. -/
theorem sat_open4' {α β γ δ : Type} {A B F : SepProp} {φ : α → β → γ → δ → Prop}
    {C : α → β → γ → δ → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F)) :
    ∃ a b c d, φ a b c d ∧ m ⊨ A ∗ B ∗ (C a b c d ∗ F) := by
  rw [show A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F)
      = ∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ (A ∗ B ∗ (C a b c d ∗ F)) from by
    simp only [sepExists_sepConj, sepConj_sepExists, sepConj_assoc, sepConj_pure_left_comm]] at hm
  obtain ⟨hp, ⟨a, b, c, d, hq⟩, hag⟩ := hm
  simp only [] at hq
  rw [pure_sepConj] at hq
  exact ⟨a, b, c, d, hq.1, hp, hq.2, hag⟩

theorem wpS_open4' {α β γ δ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c d ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, hφ, hm'⟩ := sat_open4' hm; h a b c d hφ m hm'

omit [XHost] in
/-- `addq $1, %r12` on an index below `2 ^ 32`. -/
theorem inc64 {i : Nat} (h : i < 2 ^ 32) : (BitVec.ofNat 64 i + 1#64).toNat = i + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- Dropping as many from both lists leaves the length test unchanged. -/
theorem beq_sub {a b i : Nat} (h1 : i ≤ a) (h2 : i ≤ b) : (a - i == b - i) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (by lia : a - i ≠ b - i)]

omit [XHost] in
theorem bool_toNat_lt (b : Bool) : b.toNat < 2 ^ 32 := by cases b <;> simp

omit [XHost] in
/-- The code of a decided answer. -/
theorem ocode_some (b : Bool) : ocode (some b) = b.toNat := by cases b <;> rfl

omit [XHost] in
/-- A handle that decodes still decodes after a call. -/
theorem decL_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hd : (st.decodeL h).isSome) :
    (st'.decodeL h).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeL_ext hx hu]
  rfl

/-! ## The entry region -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {V : Tables2}
    (x : TArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (lcuts V x R ra t).Region ((equivListNC V).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hvok, hls, hdok, hrel, hslack, hneed, hu32, hv32, hdsu, hdsv⟩,
    ⟨hsacc, hvacc, htw, hsa⟩, hstk, hdi, hsi⟩ := hpre
  obtain ⟨l₁, hv₁, hlt₁, hdec₁⟩ := lists_of hdsu
  obtain ⟨l₂, hv₂, hlt₂, hdec₂⟩ := lists_of hdsv
  have hls₁ := lsnode2 hok.wf2 hok.arena hv₁
  have hls₂ := lsnode2 hok.wf2 hok.arena hv₂
  obtain ⟨hlen₁, hw₁, hw₁len, he₁⟩ := id hls₁
  obtain ⟨hlen₂, hw₂, hw₂len, he₂⟩ := id hls₂
  have hdil : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.img.us.length := by lia
  have hsil : s.regs.rsi.toBitVec.toNat + 2 + 1 < x.img.us.length := by lia
  have ⟨hr48, hw48⟩ := StackArea.guard (slack := 48) hsa (by lia)
  have hS4 : RdOK s.regs.rsp.toBitVec 0 := RdOK.zero _
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsacc.2.1
  have hrS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hsacc.1
  simp only [equivListNC, lvTC, LCells, TCells, StoreCells2]
  rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
  rw [← hsp, split48 (by lia)]
  xrun hk
  ·
    rw [hw₁, hw₂, setz_byte, beq64 hw₂len hw₁len]
    obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
    xcut (LCut.loop x.σ x.img x.vi x.tab l₁ l₂ 0)
    · refine ⟨hdi ▸ hv₁, hsi ▸ hv₂, by rw [← hdi]; exact hlt₁, by rw [← hsi]; exact hlt₂, hdec₁, hdec₂,
        hdi ▸ hu32,
        hsi ▸ hv32, ?_, h14, h15, hdf, hkept, ?_, ?_, ?_, rfl, Nat.zero_le _, ?_, ?_, hslack, ?_, ?_, ?_,
        htw, ?_⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
        rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 16#64 = _
        rw [← h15, ← hdi]
      · show s.regs.r15.toBitVec + s.regs.rsi.toBitVec * 4#64 + 16#64 = _
        rw [← h15, ← hsi]
      · exact min64 hw₁len hw₂len
      · rw [List.drop_zero, List.drop_zero, ← hdi, ← hsi]; exact eqvLs_eq hv₁ hv₂
      · rw [← h14]; exact LPostT.refl_l hok hvok hvacc hls hdok hrel
      · rw [← hsp]; exact hneed
      · show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [← h14, ← h15]; exact hsacc
      · rw [← hsp]; exact hsa
    · simp only [LoopMem, LCells, TCells, StoreCells2]
      rw [← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15,
        show s.regs.rsp.toBitVec - 40#64 + 4#64 = s.regs.rsp.toBitVec - 36#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        beq_comm_nat l₁.length l₂.length]
      xsep hm
    · rw [min64 hw₁len hw₂len]
      have h1 : min l₁.length l₂.length ≤ l₁.length := Nat.min_le_left _ _
      lia
  ·
    xend
    have huv : s.regs.rdi.toBitVec.toNat = s.regs.rsi.toBitVec.toNat := by
      have h1 := congrArg BitVec.toNat
        ‹BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.setWidth 32 s.regs.rsi.toBitVec›
      simp only [BitVec.toNat_setWidth] at h1
      rwa [Nat.mod_eq_of_lt hu32, Nat.mod_eq_of_lt hv32] at h1
    refine eqvl_out (o := some true) (σ' := x.σ) (img' := x.img) (vi' := x.vi) (tab' := x.tab) ?_ hdf ?_ hkept
      ?_ rfl (LPostT.refl_l hok hvok (hsaved.2.2.2.2.1 ▸ hvacc) hls hdok hrel) ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
      exact ⟨hbx, hbp, h12, h13, h14, h15⟩
    · rw [← hdi, ← hsi, ← huv]; exact eqvLs_self hv₁
    · show m ⊨ _
      simp only [LCells, TCells, StoreCells2]
      rw [← hsp, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2, split48 (by lia)]
      xsep hm

/-! ## The loop region -/

private theorem rsp_sub8 (r : BitVec 64) : r + 40#64 - 8#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

private theorem rsp_sub16 (r : BitVec 64) : r + 40#64 - 16#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

private theorem rsp_sub24 (r : BitVec 64) : r + 40#64 - 24#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

private theorem rsp_sub32 (r : BitVec 64) : r + 40#64 - 32#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

private theorem rsp_sub40 (r : BitVec 64) : r + 40#64 - 40#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The stack pointer at the return: past the five saved words, the pad and the return address. -/
private theorem rsp_ret (a : BitVec 64) : a + 48#64 = a + 40#64 + 8#64 := by rw [BitVec.add_assoc]; rfl

private theorem rsp_sub48 (r : BitVec 64) : r + 40#64 - 48#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

private theorem rsp_ofNat48 (r : BitVec 64) : r - 8#64 = r + 40#64 - BitVec.ofNat 64 48 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) {V : Tables2}
    (heqv : (equivNC V).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (x : TArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ' : RState) (img' : StoreImg2) (vi' : V.Img) (tab' : DImg) (l₁ l₂ : List Handle) (i : Nat) :
    (lcuts V x R ra t).Region ((equivListNC V).Outcome 0 x R ra t)
      (.loop σ' img' vi' tab' l₁ l₂ i) := by
  xenter hk
  obtain ⟨hv₁, hv₂, hlt₁, hlt₂, hd₁, hd₂, hu32, hv32, hrsp, h14, h15, hdf, hkept, hbx, hbp, h13, h12, hile,
    hrun, hlp, hslack, hneed, hal, hsacc, htw, hsa⟩ := hpre
  have hok' := hlp.imgOK
  have hv₁' : σ'.store.viewLs? t.regs.rdi.toBitVec.toNat = some l₁ := hlp.ext.viewLs? hv₁
  have hv₂' : σ'.store.viewLs? t.regs.rsi.toBitVec.toNat = some l₂ := hlp.ext.viewLs? hv₂
  obtain ⟨hlen₁, hw₁, hw₁len, he₁⟩ := lsnode2 hok'.wf2 hok'.arena hv₁'
  obtain ⟨hlen₂, hw₂, hw₂len, he₂⟩ := lsnode2 hok'.wf2 hok'.arena hv₂'
  have hsacc' : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' :=
    StoreAcc2.of_geom hsacc hlp.grow.len hlp.grow.tabs hlp.grow.keep
  have hrB : RdOK s.regs.r15.toBitVec (4 * img'.us.length) := by
    rw [h15]; exact hsacc'.2.1
  have hrS : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hsacc'.1
  have ⟨hr96, hw96⟩ := StackArea.guard (slack := 96) hsa (by lia)
  have e12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  simp only [LoopMem, LCells, TCells, StoreCells2]
  rw [← h14, ← h15]
  xstep 3
  focus xrun hk
  rotate_left 1
  ·
    have hne : i ≠ min l₁.length l₂.length := by
      intro he
      have h1 : s.regs.r12.toBitVec = s.regs.r13.toBitVec :=
        BitVec.eq_of_toNat_eq (by rw [h12, h13, he])
      have h2 := ‹(s.regs.r12.toBitVec == s.regs.r13.toBitVec) = false›
      rw [h1, beq_self_eq_true] at h2
      exact absurd h2 (by decide)
    have hilt : i < min l₁.length l₂.length := Nat.lt_of_le_of_ne hile hne
    have hi₁ : i < l₁.length := Nat.lt_of_lt_of_le hilt (Nat.min_le_left _ _)
    have hi₂ : i < l₂.length := Nat.lt_of_lt_of_le hilt (Nat.min_le_right _ _)
    have hbxI : s.regs.rbx = ⟨s.regs.r15.toBitVec + t.regs.rdi.toBitVec * 4#64 + 16#64⟩ := by rw [h15, ← hbx]
    have hbpI : s.regs.rbp = ⟨s.regs.r15.toBitVec + t.regs.rsi.toBitVec * 4#64 + 16#64⟩ := by rw [h15, ← hbp]
    have hr12I : s.regs.r12 = ⟨BitVec.ofNat 64 i⟩ := by rw [← e12]
    rw [show s.regs = { s.regs with
        rbx := ⟨s.regs.r15.toBitVec + t.regs.rdi.toBitVec * 4#64 + 16#64⟩,
        rbp := ⟨s.regs.r15.toBitVec + t.regs.rsi.toBitVec * 4#64 + 16#64⟩,
        r12 := ⟨BitVec.ofNat 64 i⟩ } from by rw [← hbxI, ← hbpI, ← hr12I]]
    have hi32 : i < 2 ^ 32 := by lia
    have hoff₁ : (s.regs.r15.toBitVec + t.regs.rdi.toBitVec * 4#64 + 16#64 + BitVec.ofNat 64 i * 4#64
        - s.regs.r15.toBitVec).toNat = 4 * (t.regs.rdi.toBitVec.toNat + 4 + i) :=
      elt_off _ _ i hu32 hi32
    have hoff₂ : (s.regs.r15.toBitVec + t.regs.rsi.toBitVec * 4#64 + 16#64 + BitVec.ofNat 64 i * 4#64
        - s.regs.r15.toBitVec).toNat = 4 * (t.regs.rsi.toBitVec.toNat + 4 + i) :=
      elt_off _ _ i hv32 hi32
    xstep 2
    rw [rd32U hoff₁, rd32U hoff₂, he₁ i hi₁, he₂ i hi₂]
    have hm₁ : l₁[i] ∈ l₁ := List.getElem_mem hi₁
    have hm₂ : l₂[i] ∈ l₂ := List.getElem_mem hi₂
    have hb₁ : l₁[i] < 2 ^ 32 := Nat.lt_trans (hlt₁ _ hm₁) hu32
    have hb₂ : l₂[i] < 2 ^ 32 := Nat.lt_trans (hlt₂ _ hm₂) hv32
    have hdrop₁ : l₁.drop i = l₁[i] :: l₁.drop (i + 1) := List.drop_eq_getElem_cons hi₁
    have hdrop₂ : l₂.drop i = l₂[i] :: l₂.drop (i + 1) := List.drop_eq_getElem_cons hi₂
    have hrspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 40 := by
      have h1 := hneed
      rw [hrsp] at h1 ⊢
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 ⊢
      have := s.regs.rsp.toBitVec.isLt
      lia
    xrun hk
    ·
      have hdc₁ : (σ'.store.decodeL l₁[i]).isSome := decL_ext hlp.ext (hd₁ _ hm₁)
      have hdc₂ : (σ'.store.decodeL l₂[i]).isSome := decL_ext hlp.ext (hd₂ _ hm₂)
      have hlo48 : x.lo.toNat + 48 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := s.regs.rsp.toBitVec.isLt
        lia
      have htw' : WrOK tab'.base (16 * tab'.cap) := by
        rw [hlp.tgeom.1, show tab'.cap = x.tab.cap from by
          simp only [ConLecheX86.Prove.Kept.DImg.cap, hlp.tgeom.2]]
        exact htw
      have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
        rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 from by
          rw [hrsp]; exact rsp_ofNat48 _]
        exact hsa.below (by lia)
      have hst8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) :=
        ⟨hr96.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
          hw96.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
      xcallHe heqv with (⟨⟨σ', img', vi', x.lo, x.lim⟩, tab'⟩ : TArgs V) (frame := F1)
      case hd => decide
      case hmem =>
        simp only [equivNC, lvTC, LCells, TCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [memRegion_zero]
        xent
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; exact hal
      case hdf => exact hdf
      case hargs =>
        simp only [equivNC, lvTC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hlp.imgOK, hlp.tabs, hlp.ls, hlp.tok, hlp.trel, hslack, hlo48,
          ⟨by rw [zext32 hb₁]; exact hb₁, by rw [zext32 hb₁]; exact hdc₁⟩,
          ⟨by rw [zext32 hb₂]; exact hb₂, by rw [zext32 hb₂]; exact hdc₂⟩⟩
      case hacc =>
        simp only [equivNC, lvTC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨by rw [h14, h15]; exact hsacc', by rw [h14]; exact hlp.tacc, htw', hsa8⟩
      case hstk => exact hst8
      case hend =>
        intro ra' a' s'' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          any_of (by xent) hm'⟩))
      case hret =>
        intro s₁ _
        refine wpS_open4' (fun σ₁ img₁ vi₁ tab₁ hφ => ?_)
        obtain ⟨o, hrun1, hrax1, hlp1⟩ := hφ
        simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun1 hrax1 hlp1
        simp only [LCells, TCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          memRegion_zero, sepConj_assoc]
        have hlpc : LPostT V t.regs.r14.toBitVec x.σ σ₁ x.img img₁ vi₁ x.tab tab₁ :=
          LPostT.trans_l hlp (by rw [h14] at hlp1; exact hlp1)
        have hrax : s₁.regs.rax.toBitVec.toNat = ocode o := hrax1
        have hrun1' : isEquivLHF2 l₁[i] l₂[i] σ' = .ok (o, σ₁) := by
          rw [zext32 hb₁, zext32 hb₂] at hrun1
          exact hrun1
        xrun hk
        ·
          have hne' : o ≠ some true := by
            intro ho
            have h1 := ‹(BitVec.setWidth 32 s₁.regs.rax.toBitVec == 1#32) = false›
            rw [ho] at hrax
            simp only [ocode] at hrax
            rw [show BitVec.setWidth 32 s₁.regs.rax.toBitVec = 1#32 from by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]] at h1
            simp at h1
          have hrun' : M3c.isEquivLsHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ
              = .ok (o, σ₁) := by
            rw [hrun, hdrop₁, hdrop₂, eqvL_cons_stop hrun1' hne']
          xrun hk
          xend
          refine eqvl_out (o := o) (σ' := σ₁) (img' := img₁) (vi' := vi₁) (tab' := tab₁) ?_ ?_ ?_ hkept
            hrun' ?_ hlpc ?_
          · show _ = t.regs.rsp.toBitVec + 8#64
            rw [hrsp]; exact rsp_ret _
          · first | exact hdf | rfl
          · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
          · exact hrax
          · show m ⊨ _
            simp only [LCells, TCells, StoreCells2]
            rw [← h14, ← h15, split48 (show x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat by lia),
              show t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 from by rw [hrsp]; exact rsp_sub8 _,
              show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 from by rw [hrsp]; exact rsp_sub16 _,
              show t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 from by rw [hrsp]; exact rsp_sub24 _,
              show t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 from by rw [hrsp]; exact rsp_sub32 _,
              show t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec from by rw [hrsp]; exact rsp_sub40 _,
              show t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 from by rw [hrsp]; exact rsp_sub48 _,
              hrsp, show memRegion s.regs.rsp.toBitVec 8
                = memRegion s.regs.rsp.toBitVec 4 ∗ memRegion (s.regs.rsp.toBitVec + 4#64) 4
                from memRegion_split _ 4 4 (by lia)]
            xsep hm
        ·
          have hone : o = some true := by
            have h1 : s₁.regs.rax.toBitVec.toNat % 2 ^ 32 = 1 % 2 ^ 32 := by
              have h2 : BitVec.setWidth 32 s₁.regs.rax.toBitVec = 1#32 := by
                first
                  | assumption
                  | simpa using ‹BitVec.setWidth 32 s₁.regs.rax.toBitVec = BitVec.setWidth 32 1#32›
                  | simpa only [beq_iff_eq] using
                      ‹(BitVec.setWidth 32 s₁.regs.rax.toBitVec == 1#32) = true›
              simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using congrArg BitVec.toNat h2
            rcases o with _ | b
            · rw [hrax] at h1; simp only [ocode] at h1; lia
            · cases b
              · rw [hrax] at h1; simp only [ocode] at h1; lia
              · rfl
          have hrun' : M3c.isEquivLsHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ =
              isEquivListLHF2 (l₁.drop (i + 1)) (l₂.drop (i + 1)) σ₁ := by
            rw [hrun, hdrop₁, hdrop₂, eqvL_cons_true (by rw [hrun1', hone])]
          xcut (LCut.loop σ₁ img₁ vi₁ tab₁ l₁ l₂ (i + 1))
          · refine ⟨hv₁, hv₂, hlt₁, hlt₂, hd₁, hd₂, hu32, hv32, ?_, h14, h15, ?_, hkept, ?_, ?_, h13,
              ?_, by lia, hrun', hlpc, hslack, hneed, ?_, hsacc, htw, hsa⟩
            · simp only [BitVec.sub_add_cancel]; exact hrsp
            · first | exact hdf | rfl
            · show s.regs.r15.toBitVec + t.regs.rdi.toBitVec * 4#64 + 16#64 = _
              rw [h15]
            · show s.regs.r15.toBitVec + t.regs.rsi.toBitVec * 4#64 + 16#64 = _
              rw [h15]
            · show (BitVec.ofNat 64 i + 1#64).toNat = i + 1
              exact inc64 hi32
            · simp only [BitVec.sub_add_cancel]; exact hal
          · simp only [LoopMem, LCells, TCells, StoreCells2, BitVec.sub_add_cancel]
            rw [← h14, ← h15]
            xsep hm
          · rw [inc64 hi32, show (BitVec.ofNat 64 i).toNat = i from by
              simp only [BitVec.toNat_ofNat]; lia, h13]
            lia
    ·
      have heq : l₁[i] = l₂[i] :=
        (ofNat32_eq_iff hb₁ hb₂).mp ‹BitVec.ofNat 32 l₁[i] = BitVec.ofNat 32 l₂[i]›
      have hrun' : M3c.isEquivLsHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ =
          isEquivListLHF2 (l₁.drop (i + 1)) (l₂.drop (i + 1)) σ' := by
        rw [hrun, hdrop₁, hdrop₂, heq, eqvL_cons_true (eqv_same _ _)]
      xrun hk
      xcut (LCut.loop σ' img' vi' tab' l₁ l₂ (i + 1))
      · refine ⟨hv₁, hv₂, hlt₁, hlt₂, hd₁, hd₂, hu32, hv32, hrsp, h14, h15, hdf, hkept, ?_, ?_, h13, ?_,
          by lia, hrun', hlp, hslack, hneed, hal, hsacc, htw, hsa⟩
        · show s.regs.r15.toBitVec + t.regs.rdi.toBitVec * 4#64 + 16#64 = _
          rw [h15]
        · show s.regs.r15.toBitVec + t.regs.rsi.toBitVec * 4#64 + 16#64 = _
          rw [h15]
        · show (BitVec.ofNat 64 i + 1#64).toNat = i + 1
          exact inc64 hi32
      · simp only [LoopMem, LCells, TCells, StoreCells2]
        rw [← h14, ← h15]
        xsep hm
      · rw [inc64 hi32, show (BitVec.ofNat 64 i).toNat = i from by
          simp only [BitVec.toNat_ofNat]; lia, h13]
        lia
  ·
    have hie : i = min l₁.length l₂.length := by
      rw [← h12, ‹s.regs.r12.toBitVec = s.regs.r13.toBitVec›, h13]
    have hend : l₁.drop i = [] ∨ l₂.drop i = [] := by
      rcases Nat.le_total l₁.length l₂.length with h | h
      · exact Or.inl (List.drop_eq_nil_of_le (by lia))
      · exact Or.inr (List.drop_eq_nil_of_le (by lia))
    have hrspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 40 := by
      have h1 := hneed
      rw [hrsp] at h1 ⊢
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 ⊢
      have := s.regs.rsp.toBitVec.isLt
      lia
    have hrF : RdOK s.regs.rsp.toBitVec 48 :=
      hr96.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    have hwF : WrOK s.regs.rsp.toBitVec 48 :=
      hw96.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    have hrun' : M3c.isEquivLsHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ =
        .ok (some (l₁.length == l₂.length), σ') := by
      rw [hrun, eqvL_end hend σ', List.length_drop, List.length_drop,
        beq_sub (by lia) (by lia)]
    xrun hk
    xend
    refine eqvl_out (o := some (l₁.length == l₂.length)) (σ' := σ') (img' := img') (vi' := vi')
      (tab' := tab') ?_ ?_ ?_ hkept hrun' ?_ hlp ?_
    · show _ = t.regs.rsp.toBitVec + 8#64
      rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · first | exact hdf | rfl
    · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    · rw [zext32 (bool_toNat_lt _), ocode_some]
    · show m ⊨ _
      simp only [LCells, TCells, StoreCells2]
      rw [← h14, ← h15, split48 (show x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat by lia),
        show t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 from by rw [hrsp]; exact rsp_sub8 _,
        show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 from by rw [hrsp]; exact rsp_sub16 _,
        show t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 from by rw [hrsp]; exact rsp_sub24 _,
        show t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 from by rw [hrsp]; exact rsp_sub32 _,
        show t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec from by rw [hrsp]; exact rsp_sub40 _,
        show t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 from by rw [hrsp]; exact rsp_sub48 _,
        hrsp, show memRegion s.regs.rsp.toBitVec 8
          = memRegion s.regs.rsp.toBitVec 4 ∗ memRegion (s.regs.rsp.toBitVec + 4#64) 4
          from memRegion_split _ 4 4 (by lia)]
      xsep hm

/-! ## The whole function -/

/-- Both regions run to the contract: the entry and the loop head are the only cuts. -/
theorem meets_code {k : Nat} (hk : XInfixAt code k) {V : Tables2}
    (heqv : (equivNC V).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (equivListNC V).Meets 0 (Kraken.Labels.label! "lvl_equiv_list") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (lcuts V x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .loop σ' img' vi' tab' l₁ l₂ i => r_loop hk heqv x R ra t σ' img' vi' tab' l₁ l₂ i)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, rfl, rfl⟩ hmem

end ConLecheX86.F2.Prove.Lvl.EqvList

/-! Axiom print of the routine theorem, guarded. -/