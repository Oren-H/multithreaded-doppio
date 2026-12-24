import ConLecheX86.F2.Again.Unresolve.Code
import ConLecheX86.F2.Again.Unresolve.Inv
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.F2.Flush.Rehash.Llist2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Again.Unresolve

/-- The units after a 64-bit zero at unit `j`. -/
def z2 (us : List (BitVec 32)) (j : Nat) : List (BitVec 32) := (us.set j 0#32).set (j + 1) 0#32

theorem z2_len (us : List (BitVec 32)) (j : Nat) : (z2 us j).length = us.length := by simp [z2]
theorem z2_ne (us : List (BitVec 32)) {j k : Nat} (h0 : k ≠ j) (h1 : k ≠ j + 1) : (z2 us j).getD k 0 = us.getD k 0 := getD_pair_neU us j k _ _ h0 h1
theorem z2_lo (us : List (BitVec 32)) {j : Nat} (h : j + 1 < us.length) : (z2 us j).getD j 0 = 0 := getD_pair_loU us j _ _ h
theorem z2_hi (us : List (BitVec 32)) {j : Nat} (h : j + 1 < us.length) : (z2 us j).getD (j + 1) 0 = 0 := getD_pair_hiU us j _ _ h

/-- The units after the first store of a node of more than three units: the halves at `a + 4`, `a + 5` are zero. -/
def z45 (us : List (BitVec 32)) (a : Nat) : List (BitVec 32) := z2 us (a + 4)

theorem z45_len (us : List (BitVec 32)) (a : Nat) : (z45 us a).length = us.length := z2_len _ _
/-- A unit that is no kept half is read as before. -/
theorem z45_ne (us : List (BitVec 32)) {a j : Nat} (h0 : j ≠ a + 4) (h1 : j ≠ a + 5) : (z45 us a).getD j 0#32 = us.getD j 0 := z2_ne us h0 (by omega)

/-- **The two kept halves are zero**: what is left of an expression that is no constant is its header. -/
theorem z45_mid {x : UrArgs} (hx : Args x) {a : Nat} {us bv bv' : List (BitVec 32)} (hi : Inv x a us bv) (hlt : a < x.P) {n : NodeE} (hv : x.st.node? a = some (.e n))
    (hs : (Node.e n).small = false) (hc : ∀ c ls, n ≠ .const c ls) (htab : TabTo x.st (a + (Node.e n).units) bv') : Mid x a (Node.e n).units (z45 us a) bv' := by
  have hsp := (hi.span hx hlt hv).1
  have h6 := ConLecheX86.F2.Flush.Rehash.units_ge_six_e hs
  have hl : a + 5 < us.length := by rw [hi.len]; have := hx.top; have := hx.fits; omega
  refine hi.mid hx hlt hv (z45_len us a) (fun j hj => z45_ne us (fun h => hj (Or.inl ⟨hs, Or.inl h⟩)) (fun h => hj (Or.inl ⟨hs, Or.inr h⟩))) (fun j hj => ?_) htab
  rcases hj with ⟨-, rfl | rfl⟩ | ⟨⟨c, ls, h⟩, -⟩
  · exact z2_lo us (by omega)
  · exact z2_hi us (by omega)
  · exact absurd h (hc c ls)

/-- **The four kept halves of a constant are zero.** -/
theorem z67_mid {x : UrArgs} (hx : Args x) {a : Nat} {us bv : List (BitVec 32)} (hi : Inv x a us bv) (hlt : a < x.P) {c ls : Handle} (hv : x.st.node? a = some (.e (.const c ls))) :
    Mid x a 8 (z2 (z45 us a) (a + 6)) bv := by
  have hsp := (hi.span hx hlt hv).1
  have h8 : (Node.e (.const c ls)).units = 8 := rfl
  have hl : a + 7 < us.length := by rw [hi.len]; have := hx.top; have := hx.fits; omega
  have hl' : a + 6 + 1 < (z45 us a).length := by rw [z45_len]; exact hl
  refine hi.mid hx hlt hv ((z2_len _ _).trans (z45_len us a)) (fun j hj => ?_) (fun j hj => ?_) (hi.tab_to hx hlt hv fun i h => by cases h)
  · rw [z2_ne _ (fun h => hj (Or.inr ⟨⟨c, ls, rfl⟩, Or.inl h⟩)) (fun h => hj (Or.inr ⟨⟨c, ls, rfl⟩, Or.inr h⟩))]
    exact z45_ne us (fun h => hj (Or.inl ⟨rfl, Or.inl h⟩)) (fun h => hj (Or.inl ⟨rfl, Or.inr h⟩))
  · rcases hj with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩
    · rw [z2_ne _ (by omega) (by omega)]; exact z2_lo us (by omega)
    · rw [z2_ne _ (by omega) (by omega)]; exact z2_hi us (by omega)
    · exact z2_lo _ hl'
    · exact z2_hi _ hl'

variable [XHost]

/-- What holds at every cut inside the walk, at the unit `a`. -/
structure Regs (x : UrArgs) (t : MachineData) (a : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp = t.regs.rsp
  saved : Kraken.X64.SysV.SavedRegs t s
  df : s.df = false
  kept : Kept t s
  acc : capUnresolveC.acc x s
  ret : RdOK s.regs.rsp.toBitVec 8
  rdi : s.regs.rdi.toBitVec.toNat = a
  r8 : s.regs.r8.toBitVec.toNat = x.P
  lt : a < x.P

/-- The memory at a cut inside the walk. -/
def cells (x : UrArgs) (R : SepProp) (ra : Int64) (us bv : List (BitVec 32)) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec us) ∗ ((s.regs.r14.toBitVec + 2104#64) ↦₆₄ BitVec.ofNat 64 x.P) ∗
      ((s.regs.r14.toBitVec + 384#64) ↦₆₄ x.tb) ∗ (ConLecheX86.Prove.Store.pointsToWords32 x.tb bv)) ∗ R)

inductive Cut
  | entry
  | test (us bv : List (BitVec 32)) (a : Nat)
  | node (us bv : List (BitVec 32)) (a : Nat)
  | bin (us bv : List (BitVec 32)) (a f b : Nat)
  | const (us bv : List (BitVec 32)) (a c ls : Nat)
  | bvar (us bv : List (BitVec 32)) (a i : Nat)
  | fvar (us bv : List (BitVec 32)) (a i ty : Nat)
  | lit (us bv : List (BitVec 32)) (a : Nat) (n : NodeE)
  | letk (us bv : List (BitVec 32)) (a ty w b : Nat)
  | proj (us bv : List (BitVec 32)) (a sn i e : Nat)
  | two (us bv : List (BitVec 32)) (a u : Nat)
  | put (us bv : List (BitVec 32)) (a u : Nat)
  | other (us bv : List (BitVec 32)) (a : Nat) (v : Node)
  | next (us bv : List (BitVec 32)) (a u : Nat)

/-- The size and the class part that the dispatch has set before it knows the kind. -/
def Set6 (s : MachineData) : Prop := s.regs.rsi.toBitVec.toNat = 6 ∧ s.regs.rax.toBitVec = 16#64

/-- What `cap_unresolve__two` starts from: two headers and the classes to be added give the byte. -/
def TwoRegs (x : UrArgs) (a : Nat) (s : MachineData) : Prop :=
  ∃ k, k ≤ 2 ∧ (s.regs.r9.toBitVec.setWidth 32).toNat = 4096 * k ∧
    b1 (x.us0.getD a 0) = 16 * min 15 (max (cl (s.regs.rax.toBitVec.setWidth 32)) (cl (s.regs.rdx.toBitVec.setWidth 32)) + k) +
      (fl (s.regs.rax.toBitVec.setWidth 32) ||| fl (s.regs.rdx.toBitVec.setWidth 32))

def cuts (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "cap_unresolve"
    | .test .. => "cap_unresolve__test"
    | .node .. => "cap_unresolve__node"
    | .bin .. => "cap_unresolve__bin"
    | .const .. => "cap_unresolve__const"
    | .bvar .. => "cap_unresolve__bvar"
    | .fvar .. => "cap_unresolve__fvar"
    | .lit .. => "cap_unresolve__lit"
    | .letk .. => "cap_unresolve__let"
    | .proj .. => "cap_unresolve__proj"
    | .two .. => "cap_unresolve__two"
    | .put .. => "cap_unresolve__put"
    | .other .. => "cap_unresolve__other"
    | .next .. => "cap_unresolve__next"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Args x ∧ capUnresolveC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .test us bv a => fun s => Args x ∧ s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ capUnresolveC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
        s.regs.rdi.toBitVec.toNat = a ∧ s.regs.r8.toBitVec.toNat = x.P ∧ Inv x a us bv
    | .node us bv a => fun s => Args x ∧ Regs x t a s ∧ Inv x a us bv
    | .bin us bv a f b => fun s => Args x ∧ Regs x t a s ∧ Inv x a us bv ∧ ∃ v, x.st.node? a = some v ∧ (v = .e (.app f b) ∨ v = .e (.lam f b) ∨ v = .e (.forallE f b))
    | .const us bv a c ls => fun s => Args x ∧ Regs x t a s ∧ Inv x a us bv ∧ x.st.node? a = some (.e (.const c ls)) ∧ Set6 s
    | .bvar us bv a i => fun s => Args x ∧ Regs x t a s ∧ Inv x a us bv ∧ x.st.node? a = some (.e (.bvar i)) ∧ Set6 s
    | .fvar us bv a i ty => fun s => Args x ∧ Regs x t a s ∧ Inv x a us bv ∧ x.st.node? a = some (.e (.fvar i ty)) ∧ Set6 s
    | .lit us bv a n => fun s => Args x ∧ Regs x t a s ∧ Inv x a us bv ∧ x.st.node? a = some (.e n) ∧ Set6 s ∧ s.regs.rcx.toBitVec.toNat = tagOf (.e n) ∧ 8 ≤ tagOf (.e n)
    | .letk us bv a ty w b => fun s => Args x ∧ Regs x t a s ∧ Inv x a us bv ∧ x.st.node? a = some (.e (.letE ty w b))
    | .proj us bv a sn i e => fun s => Args x ∧ Regs x t a s ∧ Inv x a us bv ∧ x.st.node? a = some (.e (.proj sn i e))
    | .two us bv a u => fun s => Args x ∧ Regs x t a s ∧ Mid x a u us bv ∧ s.regs.rsi.toBitVec.toNat = u ∧ TwoRegs x a s
    | .put us bv a u => fun s => Args x ∧ Regs x t a s ∧ Mid x a u us bv ∧ s.regs.rsi.toBitVec.toNat = u ∧ (s.regs.rax.toBitVec.setWidth 8).toNat = b1 (x.us0.getD a 0)
    | .other us bv a v => fun s => Args x ∧ Regs x t a s ∧ Inv x a us bv ∧ x.st.node? a = some v ∧ (∀ n, v ≠ .e n) ∧ s.regs.rcx.toBitVec.toNat = tagOf v
    | .next us bv a u => fun s => Args x ∧ Regs x t a s ∧ Inv x (a + u) us bv ∧ s.regs.rsi.toBitVec.toNat = u ∧ 1 ≤ u
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (capUnresolveC.pre x t.noMem ∗ R))
    | .test us bv _ => fun s => SepProp.Satisfies (cells x R ra us bv s)
    | .node us bv _ => fun s => SepProp.Satisfies (cells x R ra us bv s)
    | .bin us bv .. => fun s => SepProp.Satisfies (cells x R ra us bv s)
    | .const us bv a .. => fun s => SepProp.Satisfies (cells x R ra (z45 us a) bv s)
    | .bvar us bv a .. => fun s => SepProp.Satisfies (cells x R ra (z45 us a) bv s)
    | .fvar us bv a .. => fun s => SepProp.Satisfies (cells x R ra (z45 us a) bv s)
    | .lit us bv a .. => fun s => SepProp.Satisfies (cells x R ra (z45 us a) bv s)
    | .letk us bv a .. => fun s => SepProp.Satisfies (cells x R ra (z45 us a) bv s)
    | .proj us bv a .. => fun s => SepProp.Satisfies (cells x R ra (z45 us a) bv s)
    | .two us bv .. => fun s => SepProp.Satisfies (cells x R ra us bv s)
    | .put us bv .. => fun s => SepProp.Satisfies (cells x R ra us bv s)
    | .other us bv .. => fun s => SepProp.Satisfies (cells x R ra us bv s)
    | .next us bv .. => fun s => SepProp.Satisfies (cells x R ra us bv s)
  meas
    | .entry => fun _ => 8 * x.P + 8
    | .test _ _ a => fun _ => 8 * (x.P - a)
    | .node _ _ a => fun _ => 8 * (x.P - a - 1) + 7
    | .bin _ _ a .. => fun _ => 8 * (x.P - a - 1) + 6
    | .const _ _ a .. => fun _ => 8 * (x.P - a - 1) + 6
    | .bvar _ _ a .. => fun _ => 8 * (x.P - a - 1) + 6
    | .fvar _ _ a .. => fun _ => 8 * (x.P - a - 1) + 6
    | .lit _ _ a .. => fun _ => 8 * (x.P - a - 1) + 6
    | .other _ _ a .. => fun _ => 8 * (x.P - a - 1) + 6
    | .letk _ _ a .. => fun _ => 8 * (x.P - a - 1) + 5
    | .proj _ _ a .. => fun _ => 8 * (x.P - a - 1) + 5
    | .two _ _ a _ => fun _ => 8 * (x.P - a - 1) + 4
    | .put _ _ a _ => fun _ => 8 * (x.P - a - 1) + 3
    | .next _ _ a u => fun _ => 8 * (x.P - (a + u)) + 1

/-- A return of the routine. -/
theorem ur_ret {x : UrArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {us bv : List (BitVec 32)}
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : s.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hf : us.length = x.us0.length ∧ (∀ j, j < x.P → us.getD j 0 = x.us0.getD j 0) ∧ (∀ j, x.P ≤ j → us.getD j 0 = x.us.getD j 0) ∧ BvarOK x.st ⟨x.tb, bv⟩)
    (hm : s.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec us) ∗ ((t.regs.r14.toBitVec + 2104#64) ↦₆₄ BitVec.ofNat 64 x.P) ∗
        ((t.regs.r14.toBitVec + 384#64) ↦₆₄ x.tb) ∗ (ConLecheX86.Prove.Store.pointsToWords32 x.tb bv)) ∗ R)) :
    capUnresolveC.Outcome 0 x R ra t ⟨s, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) ?_
  refine SepProp.sepConj_mono_left ?_
  show _ ⊢ capUnresolveC.post x t.noMem s.noMem
  refine SepProp.entails_trans (SepProp.pure_intro hf) ?_
  intro hh hp
  exact ⟨us, bv, hp⟩

end ConLecheX86.F2.Again.Unresolve
