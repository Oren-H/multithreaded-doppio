import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.F2.Prove.F9.PinsC.QStepAll
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllLetProjBase
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86Text.Version14
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Heap.Vec
import X86WP.Heap.Extra
import X86WP.Attr
import X86WP.Rules.Gap.Stack
import X86WP.Rules.Gap.Norm
import X86WP.Heap.Words
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsC.SC0
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC
open ConLecheX86.Prove.F9.PinsC.SCA (lp_proj_facts lp_wpS_open3 lp_mk_give)

def b0 : Program := ⸨prog|
subst_const0:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movzbl (%r15,%rdx,4), %eax
  cmpl $4, %eax
  je subst_const0__const
  cmpl $5, %eax
  je subst_const0__app
  cmpl $11, %eax
  je subst_const0__proj
  movl %edx, %eax
  retq⸩

def b1 : Program := ⸨prog|
subst_const0__const:
  cmpl 8(%r15,%rdx,4), %edi
  jne subst_const0__keep
  movl 12(%r15,%rdx,4), %ecx
  movzbl (%r15,%rcx,4), %eax
  cmpl $21, %eax
  jne subst_const0__keep
  cmpq $0, 8(%r15,%rcx,4)
  jne subst_const0__keep
  movl %esi, %eax
  retq⸩

def b2 : Program := ⸨prog|
subst_const0__keep:
  movl %edx, %eax
  retq⸩

def b3 : Program := ⸨prog|
subst_const0__app:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movl %edx, %r12d
  movl 4(%r15,%r12,4), %eax
  movl %eax, (%rsp)
  movl 8(%r15,%r12,4), %eax
  movl %eax, 4(%rsp)
  cmpl %r12d, (%rsp)
  jae cl_exhausted
  cmpl %r12d, 4(%rsp)
  jae cl_exhausted
  movl (%rsp), %edx
  callq subst_const0
  movl %eax, %r13d
  movl %ebx, %edi
  movl %ebp, %esi
  movl 4(%rsp), %edx
  callq subst_const0
  cmpl (%rsp), %r13d
  jne subst_const0__mk
  cmpl 4(%rsp), %eax
  jne subst_const0__mk
  movl %r12d, %eax
  jmp subst_const0__out⸩

def b4 : Program := ⸨prog|
subst_const0__mk:
  movl %r13d, %edi
  movl %eax, %esi
  callq st_mk_app⸩

def b5 : Program := ⸨prog|
subst_const0__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b6 : Program := ⸨prog|
subst_const0__proj:
  pushq %rbx
  pushq %r12
  subq $8, %rsp
  movl %edx, %ebx
  movl 12(%r15,%rbx,4), %r12d
  cmpl %ebx, %r12d
  jae cl_exhausted
  movl %r12d, %edx
  callq subst_const0
  cmpl %r12d, %eax
  je subst_const0__pkeep
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  movl %eax, %edx
  callq st_mk_proj
  jmp subst_const0__pout⸩

def b7 : Program := ⸨prog|
subst_const0__pkeep:
  movl %ebx, %eax⸩

def b8 : Program := ⸨prog|
subst_const0__pout:
  addq $8, %rsp
  popq %r12
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.subst_const0 := by rfl

/-! ## The contract, for handles below `N` (the induction on `e`) -/

variable [XHost]

/-- `substConst0C` for handles below `N`. -/
def scB (T : Tables2) (N : Nat) : Contract (QArgs T SC0Args) :=
  { substConst0C T with args := fun c t => (substConst0C T).args c t ∧ c.a.e < N }

/-- The cuts: the entry, and `subst_const0__proj` at a projection node (the guard passed, nothing pushed). -/
inductive Cut
  | entry
  | proj (sn i y : Nat)

def cuts (T : Tables2) (N : Nat) (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "subst_const0" | .proj .. => "subst_const0__proj"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (scB T N).args x s ∧ (scB T N).acc x s
    | .proj sn i y => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (scB T N).args x s ∧ (scB T N).acc x s ∧
        x.x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ x.x.st.viewE? x.a.e = some (.proj sn i y)
  mem
    | .entry | .proj .. => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((scB T N).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 1
    | .proj .. => fun _ => 0

/-! ## The model: one unfolding per case -/

open ConLecheX86.Model.NatPins in
theorem H_other {n r : Handle} {st : Store} {e : Handle} {v : Node} (hv : st.node? e = some v)
    (h4 : tagOf v ≠ 4) (h5 : tagOf v ≠ 5) (h11 : tagOf v ≠ 11) : substConst0HF2 n r st e = some (e, st) := by
  rw [substConst0HF2]
  unfold Store.viewE?
  rw [hv]
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [tagOf]

open ConLecheX86.Model.NatPins in
theorem H_const {n r : Handle} {st : Store} {e c us : Handle} (hv : st.node? e = some (.e (.const c us))) :
    substConst0HF2 n r st e = some (if c == n && isNilLs st us then r else e, st) := by
  rw [substConst0HF2]
  unfold Store.viewE?
  rw [hv]

open ConLecheX86.Model.NatPins in
theorem H_app {n r : Handle} {st : Store} {e f a : Handle} (hv : st.node? e = some (.e (.app f a)))
    (hf : f < e) (ha : a < e) :
    substConst0HF2 n r st e =
      match substConst0HF2 n r st f with
      | some (f', st₁) =>
        match substConst0HF2 n r st₁ a with
        | some (a', st₂) => if f' == f && a' == a then some (e, st₂) else st₂.mkApp2 f' a'
        | none => none
      | none => none := by
  rw [substConst0HF2]
  unfold Store.viewE?
  rw [hv]
  simp only [hf, ha, dif_pos]
  rfl

open ConLecheX86.Model.NatPins in
theorem H_proj {n r : Handle} {st : Store} {e s : Handle} {i : Nat} {y : Handle}
    (hv : st.node? e = some (.e (.proj s i y))) (hy : y < e) :
    substConst0HF2 n r st e =
      match substConst0HF2 n r st y with
      | some (y', st₁) => if y' == y then some (e, st₁) else st₁.mkProj2 s i y'
      | none => none := by
  rw [substConst0HF2]
  unfold Store.viewE?
  rw [hv]
  simp only [hy, dif_pos]
  rfl

/-! ## Reading the arena -/

omit [XHost] in
theorem node_of_ent {st : Store} {e : Handle} {ent : Entry} (h : st.nodes[e]? = some ent) :
    st.node? e = some ent.node := by
  simp [Store.node?, h]

omit [XHost] in
theorem tagOf_lt (v : Node) : tagOf v < 256 := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf]

omit [XHost] in
theorem tag_rd {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf v) := by
  have ht : fld (hdrAt us h) 0 8 = tagOf v := by
    obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
    exact (har.node h ent hent).1.tag
  have hu := (us.getD h 0#32).isLt
  unfold fld hdrAt at ht
  change (BitVec.setWidth 64 (us.getD h 0#32)).toNat / 2 ^ 0 % 2 ^ 8 = tagOf v at ht
  have hm : (us.getD h 0#32).toNat % 2 ^ 64 = (us.getD h 0#32).toNat := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_setWidth, hm, Nat.pow_zero, Nat.div_one] at ht
  apply BitVec.eq_of_toNat_eq
  have := tagOf_lt v
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [Nat.reducePow] at ht ⊢
  omega

omit [XHost] in
theorem tag_ne' {v : Node} {c : Nat} (h : (BitVec.ofNat 32 (tagOf v) == BitVec.ofNat 32 c) = false) :
    tagOf v ≠ c := by
  intro he; rw [he] at h; simp at h

omit [XHost] in
theorem tag_eq {w : BitVec 64} {v : Node} {c : Nat} (hw : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 (tagOf v))
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 c) (hc : c < 256) : tagOf v = c := by
  rw [hw] at h
  have := congrArg BitVec.toNat h
  have h1 := tagOf_lt v
  simp only [BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
theorem tag_of_eq {v : Node} {c : Nat} (h : BitVec.ofNat 32 (tagOf v) = BitVec.ofNat 32 c) (hc : c < 256) :
    tagOf v = c := by
  have := congrArg BitVec.toNat h
  have h1 := tagOf_lt v
  simp only [BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
theorem viewE_of_node {st : Store} {e : Handle} {v : NodeE} (hv : st.node? e = some (.e v)) :
    st.viewE? e = some v := by
  unfold Store.viewE?; rw [hv]

omit [XHost] in
theorem viewLs_of_node {st : Store} {e : Handle} {l : List Handle} (hv : st.node? e = some (.ls l)) :
    st.viewLs? e = some l := by
  unfold Store.viewLs?; rw [hv]

omit [XHost] in
/-- A constant node's children: the name below it, the level list below it and a level-list node. -/
theorem const_facts {st : Store} (hwf : st.WF) {e c us : Nat} (hv : st.node? e = some (.e (.const c us))) :
    c < e ∧ us < e ∧ ∃ l, st.node? us = some (.ls l) := by
  have hd := decodeE_isSome_of_view hwf (viewE_of_node hv)
  rw [Store.decodeE.eq_def, viewE_of_node hv] at hd
  simp only at hd
  cases h1 : below e c (st.decodeN c) with
  | none => rw [h1] at hd; simp [opt2] at hd
  | some N =>
    cases h2 : below e us (st.decodeLs us) with
    | none => rw [h1, h2] at hd; simp [opt2] at hd
    | some L =>
      have hc := (below_of_isSome (by rw [h1]; rfl : (below e c (st.decodeN c)).isSome)).1
      obtain ⟨hu, hu'⟩ := below_of_isSome (by rw [h2]; rfl : (below e us (st.decodeLs us)).isSome)
      rw [hu'] at h2
      obtain ⟨l, hl, -, -⟩ := decodeLs_inv h2
      exact ⟨hc, hu, l, node?_of_viewLs hl⟩

omit [XHost] in
/-- An application node's children: below it, and expressions. -/
theorem app_facts {st : Store} (hwf : st.WF) {e f a : Nat} (hv : st.node? e = some (.e (.app f a))) :
    f < e ∧ a < e ∧ (st.decodeE f).isSome ∧ (st.decodeE a).isSome := by
  have hd := decodeE_isSome_of_view hwf (viewE_of_node hv)
  rw [Store.decodeE.eq_def, viewE_of_node hv] at hd
  simp only at hd
  by_cases hf : f < e
  · by_cases ha : a < e
    · rw [dif_pos hf, dif_pos ha] at hd
      cases h1 : st.decodeE f with
      | none => rw [h1] at hd; simp [opt2] at hd
      | some F =>
        cases h2 : st.decodeE a with
        | none => rw [h1, h2] at hd; simp [opt2] at hd
        | some A => exact ⟨hf, ha, rfl, rfl⟩
    · rw [dif_pos hf, dif_neg ha] at hd; simp at hd
  · rw [dif_neg hf] at hd; simp at hd

omit [XHost] in
theorem sw32_of {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hr, BitVec.toNat_ofNat]

omit [XHost] in
theorem ofNat32_eq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : BitVec.ofNat 32 a = BitVec.ofNat 32 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
theorem ofNat32_ne {a b : Nat} (h : (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = false) : a ≠ b := by
  intro he; rw [he] at h; simp at h

omit [XHost] in
theorem isNil_of {st : Store} {us : Nat} {l : List Handle} (hl : st.node? us = some (.ls l)) :
    NatPins.isNilLs st us = l.isEmpty := by
  unfold NatPins.isNilLs
  rw [viewLs_of_node hl]
  cases l <;> rfl

omit [XHost] in
/-- The count word of a level-list node, and its length below `2^32`. -/
theorem ls_count {st : Store} {ws : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st ws) {us : Nat}
    {l : List Handle} (hl : st.node? us = some (.ls l)) :
    u64At ws (us + 2) = BitVec.ofNat 64 l.length ∧ l.length < 2 ^ 32 := by
  obtain ⟨ent, hent, he⟩ := node?_eq_some hl
  have hf := (har.node _ ent hent).2
  have hfit := hwf.fits _ ent hent
  rw [he] at hf hfit
  exact ⟨hf.1, by simpa [Node.fits] using hfit⟩

omit [XHost] in
theorem ofNat64_toNat {u : Nat} (hu : u < 2 ^ 32) : (BitVec.ofNat 64 u).toNat = u := by
  rw [BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem zext32_toNat {r : BitVec 64} {e : Nat} (hr : r.toNat = e) (he : e < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = e := by
  simp only [BitVec.toNat_setWidth]; omega

omit [XHost] in
theorem MakeStep.refl {T : Tables2} (x : QX T) : MakeStep x x :=
  ⟨rfl, rfl, ⟨Store.Ext.refl _, Grow2.refl _, (fun _ _ h1 h2 => by rw [h1] at h2; cases h2), rfl, rfl, rfl,
    ConLecheX86.Prove.View.StoreStepR.refl _, id⟩, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, id, rfl⟩

/-! ## The model's results: a store that grew, an expression -/

open ConLecheX86.Model.NatPins in
/-- `substConst0H` on an expression with `r` an expression: the store stays well formed and grows, the result is
an expression of it. -/
theorem sc_spec {n r : Nat} : ∀ (N e : Nat), e < N → ∀ {st st' : Store} {h : Nat}, st.WF →
    (st.decodeE r).isSome → (st.decodeE e).isSome → substConst0HF2 n r st e = some (h, st') →
    st'.WF ∧ Store.Ext st st' ∧ (st'.decodeE h).isSome
  | 0, _, he, _, _, _, _, _, _, _ => absurd he (Nat.not_lt_zero _)
  | N + 1, e, he, st, st', h, hwf, hr, hd, hs => by
    obtain ⟨v, hv⟩ := live_of_decodeE hd
    rcases v with _ | _ | _ | ⟨c, us⟩ | ⟨f, a⟩ | _ | _ | _ | _ | _ | ⟨sn, i, y⟩
    case const =>
      rw [H_const hv] at hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine ⟨hwf, Store.Ext.refl _, ?_⟩
      split
      · exact hr
      · exact hd
    case app =>
      obtain ⟨hf, ha, hdf, hda⟩ := app_facts hwf hv
      rw [H_app hv hf ha] at hs
      cases h1 : substConst0HF2 n r st f with
      | none => rw [h1] at hs; cases hs
      | some p =>
        obtain ⟨f', st1⟩ := p
        rw [h1] at hs
        simp only at hs
        obtain ⟨w1, x1, d1⟩ := sc_spec N f (by omega) hwf hr hdf h1
        cases h2 : substConst0HF2 n r st1 a with
        | none => rw [h2] at hs; cases hs
        | some q =>
          obtain ⟨a', st2⟩ := q
          rw [h2] at hs
          obtain ⟨w2, x2, d2⟩ := sc_spec N a (by omega) w1 (isSome_decodeE_ext x1 hr)
            (isSome_decodeE_ext x1 hda) h2
          simp only at hs
          split at hs
          · simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact ⟨w2, x1.trans x2, isSome_decodeE_ext (x1.trans x2) hd⟩
          · obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 (isSome_decodeE_ext x2 d1)
            obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 d2
            obtain ⟨w3, x3, d3⟩ := mkApp2_spec w2 hef hea hs
            exact ⟨w3, x1.trans (x2.trans x3), by rw [d3]; rfl⟩
    case proj =>
      obtain ⟨hy, -, hdsn, hdy⟩ := lp_proj_facts hwf (viewE_of_node hv)
      rw [H_proj hv hy] at hs
      cases h1 : substConst0HF2 n r st y with
      | none => rw [h1] at hs; cases hs
      | some p =>
        obtain ⟨y', st1⟩ := p
        rw [h1] at hs
        simp only at hs
        obtain ⟨w1, x1, d1⟩ := sc_spec N y (by omega) hwf hr hdy h1
        split at hs
        · simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          exact ⟨w1, x1, isSome_decodeE_ext x1 hd⟩
        · obtain ⟨en, hen⟩ := Option.isSome_iff_exists.1 (isSome_decodeN_ext x1 hdsn)
          obtain ⟨ey, hey⟩ := Option.isSome_iff_exists.1 d1
          obtain ⟨w2, x2, d2⟩ := mkProj2_spec w1 hen hey hs
          exact ⟨w2, x1.trans x2, by rw [d2]; rfl⟩
    all_goals
      rw [H_other hv (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf])] at hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨hwf, Store.Ext.refl _, hd⟩

/-! ## The frame of the application case: five words and the return cell below the entry `rsp` -/

omit [XHost] in
theorem below8 {lo T : BitVec 64} (h : lo.toNat + 8 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion lo ((T - 8#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e : (T - 8#64).toNat = T.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 8) h, e]

omit [XHost] in
theorem sub_sub8 {T : BitVec 64} {a b : Nat} (hab : a + 8 = b) (_hb : b < 2 ^ 64) (_h : b ≤ T.toNat) :
    T - BitVec.ofNat 64 a - 8#64 = T - BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  have hT := T.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem toNat_subk {T : BitVec 64} {a : Nat} (h : a ≤ T.toNat) : (T - BitVec.ofNat 64 a).toNat = T.toNat - a := by
  have hT := T.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem frame6 {lo T : BitVec 64} (h : lo.toNat + 48 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗ memRegion (T - 48#64) 8 ∗
      memRegion lo ((T - 48#64).toNat - lo.toNat) := by
  rw [below8 (by omega), below8 (T := T - 8#64) (by rw [toNat_subk (a := 8) (by omega)]; omega),
    sub_sub8 (a := 8) (b := 16) rfl (by decide) (by omega),
    below8 (T := T - 16#64) (by rw [toNat_subk (a := 16) (by omega)]; omega),
    sub_sub8 (a := 16) (b := 24) rfl (by decide) (by omega),
    below8 (T := T - 24#64) (by rw [toNat_subk (a := 24) (by omega)]; omega),
    sub_sub8 (a := 24) (b := 32) rfl (by decide) (by omega),
    below8 (T := T - 32#64) (by rw [toNat_subk (a := 32) (by omega)]; omega),
    sub_sub8 (a := 32) (b := 40) rfl (by decide) (by omega),
    below8 (T := T - 40#64) (by rw [toNat_subk (a := 40) (by omega)]; omega),
    sub_sub8 (a := 40) (b := 48) rfl (by decide) (by omega)]

omit [XHost] in
/-- The frame of the projection case: two saved words, the pad and the return cell below the entry `rsp`. -/
theorem frame4 {lo T : BitVec 64} (h : lo.toNat + 32 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion lo ((T - 32#64).toNat - lo.toNat) := by
  rw [below8 (by omega), below8 (T := T - 8#64) (by rw [toNat_subk (a := 8) (by omega)]; omega),
    sub_sub8 (a := 8) (b := 16) rfl (by decide) (by omega),
    below8 (T := T - 16#64) (by rw [toNat_subk (a := 16) (by omega)]; omega),
    sub_sub8 (a := 16) (b := 24) rfl (by decide) (by omega),
    below8 (T := T - 24#64) (by rw [toNat_subk (a := 24) (by omega)]; omega),
    sub_sub8 (a := 24) (b := 32) rfl (by decide) (by omega)]

omit [XHost] in
/-- The frame of the projection case given back. -/
theorem join4 {lo T v1 v2 : BitVec 64} (h : lo.toNat + 32 ≤ T.toNat) :
    ((T - 8#64) ↦₆₄ v1) ∗ ((T - 16#64) ↦₆₄ v2) ∗ memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗
      memRegion lo ((T - 32#64).toNat - lo.toNat) ⊢ memRegion lo (T.toNat - lo.toNat) := by
  rw [frame4 h]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _))

omit [XHost] in
theorem sub_24_8 {T : BitVec 64} (h : 32 ≤ T.toNat) : T - 24#64 - 8 = T - 32#64 := by
  apply BitVec.eq_of_toNat_eq
  have hT := T.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  show (2 ^ 64 - 8 + ((2 ^ 64 - 24 % 2 ^ 64 + T.toNat) % 2 ^ 64)) % 2 ^ 64 = _
  omega

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

omit [XHost] in
theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

omit [XHost] in
theorem sub_40_8 {T : BitVec 64} (h : 48 ≤ T.toNat) : T - 40#64 - 8 = T - 48#64 := by
  apply BitVec.eq_of_toNat_eq
  have hT := T.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  show (2 ^ 64 - 8 + ((2 ^ 64 - 40 % 2 ^ 64 + T.toNat) % 2 ^ 64)) % 2 ^ 64 = _
  omega

omit [XHost] in
theorem any_first {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem nodes_of_dec {st : Store} {h : Nat} (hd : (st.decodeE h).isSome) : ∃ ent, st.nodes[h]? = some ent := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  obtain ⟨ent, he, -⟩ := node?_eq_some hv
  exact ⟨ent, he⟩

omit [XHost] in
theorem sw32_eq_of {r : BitVec 64} {v : Nat} (hr : r.toNat < 2 ^ 32) (h : r.toNat = v) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem toNat_of_sw32 {r : BitVec 64} {v : Nat} (hr : r.toNat < 2 ^ 32) (hv : v < 2 ^ 32)
    (h : BitVec.setWidth 32 r = BitVec.ofNat 32 v) : r.toNat = v := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
theorem and_false1 {x f y a : Nat} (h : x ≠ f) : (x == f && y == a) = false := by simp [h]

omit [XHost] in
theorem and_false2 {x f y a : Nat} (h : y ≠ a) : (x == f && y == a) = false := by simp [h]

theorem xc_emp (T : Tables2) (a : SC0Args) : (sigSC0 T).xcells a = emp := rfl

/-! ## The ends of a region -/

theorem pre_eq (T : Tables2) (N : Nat) (x : QArgs T SC0Args) (t : MachineData) :
    (scB T N).pre x t = (QCells x.x ∗ emp ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) := rfl

theorem any2 {A B R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ (B ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A give-up of `subst_const0`. -/
theorem sc_give {T : Tables2} {N : Nat} {x : QArgs T SC0Args} {R : SepProp} {ra a : Int64} {t st : MachineData}
    (ha : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hk : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) : (scB T N).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hk⟩, hm⟩

/-- A return of `subst_const0` with the state `x'`. -/
theorem sc_ret {T : Tables2} {N : Nat} {x : QArgs T SC0Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (x' : QX T) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hms : MakeStep x.x x') (hq' : QRep x')
    (hmod : NatPins.substConst0HF2 x.a.n x.a.r x.x.st x.a.e = some (st.regs.rax.toBitVec.toNat, x'.st))
    (hmem : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((QCells x' ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R)) :
    (scB T N).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono ?_ hmem
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj]
  refine sepConj_mono_left ?_
  show _ ⊢ ∃∗ x'' : QX T, ⌜MakeStep x.x x'' ∧ QRep x'' ∧
      NatPins.substConst0HF2 x.a.n x.a.r x.x.st x.a.e = some (st.regs.rax.toBitVec.toNat, x''.st)⌝ ∗
    (QCells x'' ∗ emp ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat))
  refine entails_trans ?_ (sepExists_intro x')
  rw [emp_sepConj]
  exact pure_intro ⟨hms, hq', hmod⟩

end ConLecheX86.F2.Prove.F9.PinsC.SC0
