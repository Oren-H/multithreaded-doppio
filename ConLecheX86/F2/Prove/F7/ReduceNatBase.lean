import ConLecheX86.F2.Prove.F7.ByteLitC
import ConLecheX86.Hand.Prove.F7.KTailNext
import ConLecheX86.F2.Prove.F7.ReduceNatM
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.ReduceNatBase
import X86WP.Loop.Tactic
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceNat
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.ReduceNat

/-! ## Store facts the text's reads need -/

/-- A name node takes at least six units: the flag byte (unit `c + 5`) is inside the arena. -/
theorem name_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Nat} {v : NodeN}
    (hv : st.node? c = some (.n v)) : 2 ≤ c ∧ c + 6 ≤ img.us.length ∧ c < 2 ^ 32 := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hv
  have h1 := hok.wf2.span c ent hent
  rw [hev] at h1
  have hu : Node.units (.n v) = 2 * Node.words (.n v) := rfl
  have h3 : 3 ≤ Node.words (.n v) := by cases v <;> simp [Node.words]
  have h4 := hok.wf2.top_le
  have h5 := hok.wf2.cap_le
  have h6 := hok.arena.len
  rw [hu] at h1
  (try simp only [Handle] at h1 ⊢)
  omega

/-- A level-list node: its count is the 64-bit word at unit `u + 2`, and the list is short. -/
theorem ls_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {u : Nat} {l : List Handle}
    (hv : st.viewLs? u = some l) :
    2 ≤ u ∧ u + 4 ≤ img.us.length ∧ u < 2 ^ 32 ∧ u64At img.us (u + 2) = BitVec.ofNat 64 l.length ∧
      l.length < 2 ^ 32 := by
  have hn := node_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have h1 := hok.wf2.span u ent hent
  have h4 := hok.wf2.top_le
  have h5 := hok.wf2.cap_le
  have h6 := hok.arena.len
  have hF := (hok.arena.node u ent hent).2
  have hfits := hok.wf2.fits u ent hent
  rw [hev] at hF hfits h1
  have hu : Node.units (.ls l) = 2 * Node.words (.ls l) := rfl
  have h2 : 2 ≤ Node.words (.ls l) := by simp only [Node.words]; omega
  rw [hu] at h1
  refine ⟨h1.1, ?_, ?_, hF.1, ?_⟩
  · (try simp only [Handle] at h1 ⊢); omega
  · (try simp only [Handle] at h1 ⊢); omega
  · simpa [Node.fits] using hfits

/-! ## Tag bytes (unit `h`, byte 0) -/

/-- The zero-extended tag byte of a live expression node, in the form `cmpb` leaves. -/
theorem tag8 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) : (BitVec.setWidth 8 (us.getD h 0#32)).toNat = tagOf (.e e) := by
  have hn := ConLecheX86.Prove.F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨hH, -⟩ := har.node h ent hent
  rw [hev] at hH
  rw [ConLecheX86.F2.Prove.F5.Spine.tag_byte]
  exact hH.tag

/-- `cmpb $c, (%r15,<h>,4)`: the branch taken. -/
theorem tag8_eq {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : BitVec 8} (hh : BitVec.setWidth 8 (us.getD h 0#32) = c) :
    tagOf (.e e) = c.toNat := by
  rw [← tag8 har hv, hh]

/-- `cmpb $c, (%r15,<h>,4)`: the branch not taken. -/
theorem tag8_ne {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : BitVec 8}
    (hh : (BitVec.setWidth 8 (us.getD h 0#32) == c) = false) : tagOf (.e e) ≠ c.toNat := by
  intro he
  have h2 : BitVec.setWidth 8 (us.getD h 0#32) = c := BitVec.eq_of_toNat_eq (by rw [tag8 har hv, he])
  rw [h2] at hh
  exact absurd hh (by simp)

/-- `movzbl (%r15,<h>,4), %ecx; cmpl $c, %ecx`: the branch taken. -/
theorem tag32_eq {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : BitVec 32}
    (hh : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = c) : tagOf (.e e) = c.toNat := by
  have ht := tag8 har hv
  have h2 := congrArg BitVec.toNat hh
  simp only [BitVec.toNat_setWidth, Nat.reducePow] at h2 ht
  have := tag_lt e
  omega

/-- `movzbl (%r15,<h>,4), %ecx; cmpl $c, %ecx`: the branch not taken. -/
theorem tag32_ne {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : BitVec 32}
    (hh : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == c) = false) :
    tagOf (.e e) ≠ c.toNat := by
  intro he
  have h2 : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = c := by
    apply BitVec.eq_of_toNat_eq
    have ht := tag8 har hv
    simp only [BitVec.toNat_setWidth, Nat.reducePow] at ht ⊢
    have := c.isLt
    omega
  rw [h2] at hh
  exact absurd hh (by simp)

/-! ## The level list's count word -/

/-- `cmpq $0, 8(%r15,<us>,4)`: a zero count word (`u64At us (us + 2)`) means the empty level list. The index
`i` is the one the stepper leaves (the zero-extended register). -/
theorem ls_nil_of_zero {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {u : Nat} {l : List Handle}
    (hv : st.viewLs? u = some l) {i : Nat} (hi : i = u) (h : u64At img.us (i + 2) = 0#64) : l = [] := by
  subst hi
  obtain ⟨-, -, -, hw, hlen⟩ := ls_facts hok hv
  rw [hw] at h
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h2
  have h3 : l.length = 0 := by omega
  cases l with
  | nil => rfl
  | cons a t => simp only [List.length_cons] at h3; omega

/-- `cmpq $0, 8(%r15,<us>,4)`: a nonzero count word means a nonempty level list. -/
theorem ls_ne_nil_of_nz {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {u : Nat} {l : List Handle}
    (hv : st.viewLs? u = some l) {i : Nat} (hi : i = u) (h : (u64At img.us (i + 2) == 0#64) = false) :
    l ≠ [] := by
  subst hi
  intro hnil
  obtain ⟨-, -, -, hw, -⟩ := ls_facts hok hv
  rw [hw, hnil] at h
  simp at h

/-! ## The flag byte -/

/-- `movzbl 20(%r15,%rdx,4), %eax; andl $31, %eax`: byte 0 of unit `c + 5`, its low five bits, in `RnFacts`'s form
(bits 32..36 of `u64At us (c + 4)`). -/
theorem flag_val (us : List (BitVec 32)) (c : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD (c + 5) 0#32)) &&& 31#32) =
      BitVec.ofNat 32 ((u64At us (c + 4) >>> 32).toNat % 32) := by
  have hu : (u64At us (c + 4)).toNat = (us.getD (c + 4) 0#32).toNat + (us.getD (c + 5) 0#32).toNat * 2 ^ 32 :=
    toNat_u64AtU us (c + 4)
  have h0 := (us.getD (c + 4) 0#32).isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod]
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.reducePow] at hu h0 ⊢
  omega

/-- The flag number in `[9, 22]` names the operation of `natBinOpOfH?`. -/
theorem op_of_flag {fe : EnvV} {st : Store} {us : List (BitVec 32)} {hs : List (BitVec 32)}
    (hF : RnFacts fe st us hs) {c : Handle} {v : NodeN} (hc : st.node? c = some (.n v))
    {j : Nat} (hj : (u64At us (c + 4) >>> 32).toNat % 32 = j + 9) (hj13 : j ≤ 13) :
    ∃ op : NatBinOp, natBinOpOfH? fe c = some op ∧ op.ctorIdx = j := by
  obtain ⟨-, -, hflag, -⟩ := hF
  obtain ⟨op, hop⟩ := op_of_idx j hj13
  exact ⟨op, (hflag c v hc op).mpr (by rw [hj, hop]), hop⟩

/-- A flag number outside `[9, 22]`: no operation. -/
theorem no_op_of_flag {fe : EnvV} {st : Store} {us : List (BitVec 32)} {hs : List (BitVec 32)}
    (hF : RnFacts fe st us hs) {c : Handle} {v : NodeN} (hc : st.node? c = some (.n v))
    (hj : ¬ (9 ≤ (u64At us (c + 4) >>> 32).toNat % 32 ∧ (u64At us (c + 4) >>> 32).toNat % 32 ≤ 22)) :
    natBinOpOfH? fe c = none := by
  obtain ⟨-, -, hflag, -⟩ := hF
  cases hn : natBinOpOfH? fe c with
  | none => rfl
  | some op =>
    exfalso
    have h1 := (hflag c v hc op).mp hn
    have h2 := ctorIdx_le op
    omega

theorem ne_get_of_flag {fe : EnvV} {st : Store} {us : List (BitVec 32)} {hs : List (BitVec 32)}
    (hF : RnFacts fe st us hs) {c : Handle} {v : NodeN} (hc : st.node? c = some (.n v))
    (hj : (u64At us (c + 4) >>> 32).toNat % 32 ≠ 24) : c ≠ fe.wk.get .byteArrayGetAsNatName :=
  fun h => hj ((hF.2.2.2.1 c v hc).2.mpr h)

/-! ## The inlined `raw(w)` of the text -/

theorem raw_zero_of_eq {fe : EnvV} {σ σ1 : RState} {us : List (BitVec 32)} {hs : List (BitVec 32)}
    (hF : RnFacts fe σ.store us hs) {w z : Handle} (hw : w = (hs.getD 70 0).toNat)
    (hm : mkNatLitHF2 0 σ = .ok (z, σ1)) : rawNatLitH?F2 fe w σ = .ok (some 0, σ1) := by
  obtain ⟨-, ⟨us0, hz, hl0⟩, -⟩ := hF
  subst hw
  exact raw_zero (ConLecheX86.Prove.F5.Spine.viewE_of_node hz) (viewLs_of_node hl0)
    (wkIs_iff.mpr rfl) hm

/-- The operand's `whnf` answer is neither a literal node nor the node of `BI_NAT_ZERO`: the model answers
`none` and takes no step (the store is interned, so there is only one node `const Nat.zero []`). -/
theorem raw_none_of_ne {fe : EnvV} {σ : RState} {us : List (BitVec 32)} {hs : List (BitVec 32)}
    (hF : RnFacts fe σ.store us hs) (hwf : σ.store.WF) {w : Handle} {v : NodeE}
    (hv : σ.store.viewE? w = some v) (hnl : ∀ n, v ≠ .natLit n)
    (hne : w ≠ (hs.getD 70 0).toNat) : rawNatLitH?F2 fe w σ = .ok (none, σ) := by
  have hF' := hF
  obtain ⟨-, ⟨us0, hz, hl0⟩, -⟩ := hF'
  cases v with
  | const c u =>
    refine raw_const_none hv ?_
    rintro ⟨hu, hc⟩
    refine hne ?_
    have hcz : c = fe.wk.get .natZeroName := wkIs_iff.mp hc
    have hun : σ.store.node? u = some (.ls []) := node_of_viewLs hu
    have heu : u = us0 := node_inj hwf hun hl0
    subst heu
    subst hcz
    exact node_inj hwf (ConLecheX86.Prove.F5.Spine.node_of_viewE hv) hz
  | natLit n => exact absurd rfl (hnl n)
  | _ => exact raw_other hv hnl nofun

/-! ## The model's runs at the join labels of the text -/

variable {k : KnotH} {fe : EnvV}

/-- The binary arm after its first literal `n₁` (`reduce_nat__a_lit`). -/
def aRest (k : KnotH) (fe : EnvV) (d b : Nat) (op : NatBinOp) (n₁ : Nat) : RM (Option H) := do
  let w₂ ← k.whnf d b
  match ← rawNatLitH?F2 fe w₂ with
  | some n₂ => do
    let r ← binM ⟨op, 0, n₁, 0, n₂⟩ fe false
    pure (some r)
  | none => pure none

/-- The binary arm's tail (`reduce_nat__b_lit`). -/
def bRest (fe : EnvV) (op : NatBinOp) (n₁ n₂ : Nat) : RM (Option H) := do
  let r ← binM ⟨op, 0, n₁, 0, n₂⟩ fe false
  pure (some r)

/-- The `succ` arm's tail (`reduce_nat__s_lit`). -/
def sRest (fe : EnvV) (n : Nat) : RM (Option H) := do
  let r ← succM ⟨0, n⟩ fe false
  pure (some r)

theorem b_mid {d a b w₁ n₁ : Nat} {op : NatBinOp} {σ σ1 σ2 : RState} (hw : k.whnf d a σ = .ok (w₁, σ1))
    (hr : rawNatLitH?F2 fe w₁ σ1 = .ok (some n₁, σ2)) :
    bTail k fe d a b op σ = aRest k fe d b op n₁ σ2 := by
  unfold bTail aRest
  rm_simp [hw, hr]
  rfl

theorem a_mid {d b w₂ n₁ n₂ : Nat} {op : NatBinOp} {σ σ1 σ2 : RState} (hw : k.whnf d b σ = .ok (w₂, σ1))
    (hr : rawNatLitH?F2 fe w₂ σ1 = .ok (some n₂, σ2)) :
    aRest k fe d b op n₁ σ = bRest fe op n₁ n₂ σ2 := by
  unfold aRest bRest
  rm_simp [hw, hr]

theorem a_none {d b w₂ n₁ : Nat} {op : NatBinOp} {σ σ1 σ2 : RState} (hw : k.whnf d b σ = .ok (w₂, σ1))
    (hr : rawNatLitH?F2 fe w₂ σ1 = .ok (none, σ2)) : aRest k fe d b op n₁ σ = .ok (none, σ2) := by
  unfold aRest
  rm_simp [hw, hr]

theorem s_mid {d b w n : Nat} {σ σ1 σ2 : RState} (hw : k.whnf d b σ = .ok (w, σ1))
    (hr : rawNatLitH?F2 fe w σ1 = .ok (some n, σ2)) : sTail k fe d b σ = sRest fe n σ2 := by
  unfold sTail sRest
  rm_simp [hw, hr]

theorem b_rest_ok {op : NatBinOp} {h₁ n₁ h₂ n₂ r : Nat} {σ σ' : RState}
    (hb : binM ⟨op, h₁, n₁, h₂, n₂⟩ fe false σ = .ok (r, σ')) :
    bRest fe op n₁ n₂ σ = .ok (some r, σ') := by
  unfold bRest
  have hb' : binM ⟨op, 0, n₁, 0, n₂⟩ fe false σ = .ok (r, σ') := hb
  rm_simp [hb']

theorem s_rest_ok {h n r : Nat} {σ σ' : RState}
    (hb : succM ⟨h, n⟩ fe false σ = .ok (r, σ')) : sRest fe n σ = .ok (some r, σ') := by
  unfold sRest
  have hb' : succM ⟨0, n⟩ fe false σ = .ok (r, σ') := hb
  rm_simp [hb']

/-- The literal `st_mk_natlit` makes is a `natLit n` node. -/
theorem mkNatLit_view {n h : Nat} {σ σ' : RState} (hwf : σ.store.WF)
    (hm : mkNatLitHF2 n σ = .ok (h, σ')) : σ'.store.viewE? h = some (.natLit n) := by
  unfold mkNatLitHF2 mkEF2 at hm
  obtain ⟨st', hi, rfl⟩ := ConLecheX86.Link.liftW_ok.mp hm
  have hn := (ConLecheX86.Link.intern2_spec (v := .e (.natLit n)) hwf trivial hi).2.2.1
  simp only [Store.viewE?, hn]

/-! ## The region proof -/

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- The arguments of a callee: the caller's `S`, `B`, `fe`, tower, stack area; a new image, state, fuel, own
part. -/
def re {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

abbrev rnc (f : Nat) : Contract (KArgs V HD) := Whnf.rnC V K 0 f

/-- The model's run of the whole function, at a cut. -/
abbrev rnM (f : Nat) (x : KArgs V HD) : RM (Option Handle) :=
  M3c.reduceNatHMkF2 (K x.fe f x.e) x.fe x.a.d x.a.i

inductive Cut (V : KView) where
  | entry
  /-- `reduce_nat__full`: the entry's state, past the guard, at an application -/
  | full
  /-- `reduce_nat__a_lit`: the state, the image, `S_FUEL`, the operation, the second argument, the first
  literal's handle and value -/
  | aLit (σc : RState) (xc : KImg V) (φc : Nat) (op : NatBinOp) (b h1 n1 : Nat)
  /-- `reduce_nat__b_lit`: both literals -/
  | bLit (σc : RState) (xc : KImg V) (φc : Nat) (op : NatBinOp) (h1 n1 h2 n2 : Nat)
  /-- `reduce_nat__s_lit`: the `succ` argument's literal -/
  | sLit (σc : RState) (xc : KImg V) (φc : Nat) (h n : Nat)

/-- What holds at every cut but the entry, besides the memory. -/
def CPre (f : Nat) (x : KArgs V HD) (t : MachineData) (σc : RState) (xc : KImg V) (φc : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.r12.toBitVec.toNat = x.a.d ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ f ∧ x.φ ≤ fuelTop ∧
  KRep V x.fe xc σc ∧ KGeom V x.x xc ∧ x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧ KAcc V x.S x.B xc

def cuts (f : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "reduce_nat" | .full => "reduce_nat__full" | .aLit .. => "reduce_nat__a_lit" | .bLit .. => "reduce_nat__b_lit"
    | .sLit .. => "reduce_nat__s_lit"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (rnc V K f).args x s ∧ (rnc V K f).acc x s
    | .full => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (rnc V K f).args x s ∧ (rnc V K f).acc x s ∧
        x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ ∃ f1 b, x.σ.store.viewE? x.a.i = some (.app f1 b)
    | .aLit σc xc φc op b h1 n1 => fun s => CPre V f x t σc xc φc s ∧
        s.regs.rax.toBitVec.toNat = h1 ∧ σc.store.viewE? h1 = some (.natLit n1) ∧
        s.regs.rbx.toBitVec.toNat = op.ctorIdx ∧ s.regs.rbp.toBitVec.toNat = b ∧ LiveE σc.store b ∧
        rnM V K f x x.σ = aRest (K x.fe f x.e) x.fe x.a.d b op n1 σc
    | .bLit σc xc φc op h1 n1 h2 n2 => fun s => CPre V f x t σc xc φc s ∧
        s.regs.rax.toBitVec.toNat = h2 ∧ σc.store.viewE? h2 = some (.natLit n2) ∧
        s.regs.rbx.toBitVec.toNat = op.ctorIdx + h1 * 2 ^ 32 ∧ σc.store.viewE? h1 = some (.natLit n1) ∧
        rnM V K f x x.σ = bRest x.fe op n1 n2 σc
    | .sLit σc xc φc h n => fun s => CPre V f x t σc xc φc s ∧
        s.regs.rax.toBitVec.toNat = h ∧ σc.store.viewE? h = some (.natLit n) ∧
        rnM V K f x x.σ = sRest x.fe n σc
  mem
    | .entry | .full => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells V x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .aLit _ xc φc .. | .bLit _ xc φc .. | .sLit _ xc φc .. => fun _ => SepProp.Satisfies (FrameC ra t ∗
        ((KCells V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 4
    | .full => fun _ => 3
    | .aLit .. => fun _ => 2
    | .bLit .. | .sLit .. => fun _ => 1

/-- A return: the saved words and the return cell back into the stack area. -/
theorem ret_out {f : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Option Handle) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hsp : s.regs.rsp = t.regs.rsp) (h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : rnM V K f x x.σ = .ok (v, σ') ∧
      resOH v σ' st.noMem ∧ KRep V x.fe x' σ' ∧ KGeom V x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ memRegion s.regs.rsp.toBitVec 8 ∗ ((KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗
      (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
        (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat))))) ∗ R)) :
    (rnc V K f).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept hres ?_
  rw [← hsp, frame3 h24]
  exact Satisfies.mono hP hm

/-- **The jump to `reduce_byte`**: the frame given back, `rdi` and `rsi` the call's arguments, and the model's run is
the byte array arms' from the entry's state. Every outcome of `reduce_byte` is an outcome of `reduce_nat`. -/
theorem jmp_byte {f : Nat} (hrb : (reduceByteC V K f).Meets 0 (Kraken.Labels.label! "reduce_byte"))
    {x : KArgs V HD} {R : SepProp} {ra : Int64} {t st : MachineData} {N : Nat}
    (h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (h14 : t.regs.r14.toBitVec = x.S) (h15 : t.regs.r15.toBitVec = x.B)
    (hdi : st.regs.rdi.toBitVec.toNat = x.a.i) (hsi : st.regs.rsi.toBitVec.toNat = x.a.d)
    (hlive : LiveE x.σ.store x.a.i) (hhead : ConstHead x.σ.store x.a.i)
    (hrep : KRep V x.fe x.x x.σ) (hφn : x.φ ≤ f) (hφt : x.φ ≤ fuelTop)
    (hlo : x.lo.toNat + cStackSlack ≤ x.lim.toNat) (hacc : KAcc V x.S x.B x.x)
    (harea : StackArea x.lo t.regs.rsp.toBitVec)
    (hm : rnM V K f x x.σ = M3c.reduceByteHF2 (K x.fe f x.e) x.fe x.a.d x.a.i x.σ)
    {P : SepProp}
    (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗
      (memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
        (memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat))))) ∗ R)) :
    ExitS (fun a s' => Runs a s' ((cuts V K f x R ra t).Tgt ((rnc V K f).Outcome 0 x R ra t) N))
      (Kraken.Labels.label! "reduce_byte") st (SepProp.Satisfies P) := by
  have hrsp' : st.regs.rsp = t.regs.rsp := by
    cases h1 : st.regs.rsp; cases h2 : t.regs.rsp; rw [h1, h2] at hrsp; exact congrArg _ hrsp
  refine ConLecheX86.Hand.Prove.F7.KTailNext.tail_exit_next V hrb x x.x x.σ x.φ x.a (fun st h => Or.inl h) ?_
    hrsp' hsaved hdf (by rw [hrsp]; exact hal) ?_ ?_ hm (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _)
    (fun _ _ _ => rfl) rfl rfl rfl
  · intro mm hmm
    rw [hrsp, frame3 h24]
    exact Satisfies.mono hP hmm
  · refine ⟨?_, ?_, ⟨⟨hdi, hsi, hlive⟩, hhead⟩, hrep, hφn, hφt, hlo, ?_⟩
    · show st.regs.r14.toBitVec = x.S; rw [hsaved.2.2.2.2.1]; exact h14
    · show st.regs.r15.toBitVec = x.B; rw [hsaved.2.2.2.2.2]; exact h15
    · show x.lo.toNat + 0 ≤ st.regs.rsp.toBitVec.toNat; rw [hrsp]; omega
  · refine ⟨hacc, trivial, ?_⟩
    show StackArea x.lo st.regs.rsp.toBitVec; rw [hrsp]; exact harea

end
end ConLecheX86.F2.Prove.F7.ReduceNat
