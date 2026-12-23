-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Env.Base
import ConLecheX86.Prove.F9.PinView
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.M4a.PinnedLink
import ConLecheX86.M4a.NamesLink

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.Prove.F9.PinsB

/-! ## The cells -/

/-- The stack limit word `S_STACK_LIMIT` (`S + 56`, R0). -/
def LimitCell (S lim : BitVec 64) : SepProp := (S + 56#64) ↦₆₄ lim

/-- R0 `C_STACK_SLACK`. -/
def cSlack : Nat := 1048576

/-- The H area: 4096 u32 slots at `S + 8192` (R0 `S_BIH`). -/
def HCells (S : BitVec 64) (hs : List (BitVec 32)) : SepProp := X86WP.Heap.pointsToWords32 (S + 8192#64) hs

/-- The ghost values every check is handed: `S` (`r14`), `B` (`r15`), the store and its image, the environment view,
its decode and its image, the H area's cells, the fuel word at the entry, the stack limit word, the stack area's
lowest byte. -/
structure PArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  img : StoreImg
  V : EnvV
  env : Env
  e : EnvImg
  hs : List (BitVec 32)
  f : Nat
  lim : BitVec 64
  lo : BitVec 64

/-- The cells of the checks' state, with the fuel word `f`. -/
def PCells (x : PArgs) (f : Nat) : SepProp :=
  StoreCells x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LimitCell x.S x.lim ∗ HCells x.S x.hs

/-- What the images stand for. -/
structure PRep (x : PArgs) : Prop where
  img : StoreImgOK x.st x.img
  env : EnvRep x.st x.V x.img x.e
  okv : EnvOKV x.st x.V x.env
  pins : PinsOK x.st x.hs
  fuel : x.f < 2 ^ 64
  slack : x.lo.toNat + cSlack ≤ x.lim.toNat

/-- The access facts of the checks' bytes. -/
def PAcc [XHost] (x : PArgs) : Prop :=
  StoreAcc x.B x.S x.img ∧ EnvAcc x.e ∧ RdOK (x.S + 8192#64) (4 * x.hs.length)

structure LList where
  lb : BitVec 64
  lw : List (BitVec 64)
  o : Nat

/-- Its address (the `lps` register). -/
def LList.addr (L : LList) : BitVec 64 := L.lb + BitVec.ofNat 64 (8 * L.o)

/-- Its cells. -/
def LList.cells (L : LList) : SepProp := L.lb ↦₆₄* L.lw

/-- It holds the handles `l`. -/
def LList.holds (L : LList) (l : List Handle) : Prop :=
  ConLecheX86.Prove.F1.Decl.LpsAt L.lw L.lw.length L.o l ∧ L.lb.toNat + 8 * L.lw.length < 2 ^ 64 ∧
    L.lw.length < 2 ^ 58

/-- Its access fact. -/
def LList.acc [XHost] (L : LList) : Prop := RdOK L.lb (8 * L.lw.length)

/-! ## The contract form -/

structure CvA where
  L : LList
  cv : CValH

def CvA.ok (x_st : Store) (a : CvA) : Prop :=
  a.L.holds a.cv.lps ∧ a.cv.name < 2 ^ 32 ∧ a.cv.type < 2 ^ 32 ∧ ∃ v, x_st.decCV a.cv = some v

/-- A check's signature: its argument registers (and what they mean in the state), its extra cells and their access
facts, the stack bytes it needs below `rsp`. -/
structure PSig (α : Type) where
  regs : PArgs → α → MachineData → Prop
  xcells : α → SepProp := fun _ => emp
  xacc : α → Prop := fun _ => True
  need : Nat

/-- The ghost of a call: the state's, the check's own. -/
structure CArgs (α : Type) where
  x : PArgs
  a : α

/-- **The signature of the value checks** `(rdi = name, rsi = lps, rdx = type)`: `lit_shape_ok`, `std_axiom_ok`,
`trust_compiler_ok`, `of_reduce_ax_ok`; the list's cells are the extra cells. -/
def cvSig [XHost] (need : Nat) : PSig CvA where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.cv.name ∧ t.regs.rsi.toBitVec = a.L.addr ∧
    t.regs.rdx.toBitVec.toNat = a.cv.type ∧ a.ok x.st
  xcells a := a.L.cells
  xacc a := a.L.acc
  need := need

/-- `rax` is the Bool `b`: 1 or 0. -/
def resB (b : Bool) (s : MachineData) : Prop := s.regs.rax.toBitVec = if b then 1#64 else 0#64

/-- **THE CONTRACT FORM of a check** (`m`: the model's answer; `none` never happens under the args). -/
def pC [XHost] {α : Type} (sig : PSig α) (m : PArgs → α → Option Bool) : Contract (CArgs α) where
  pre c t := PCells c.x c.x.f ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat)
  args c t := t.regs.r14.toBitVec = c.x.S ∧ t.regs.r15.toBitVec = c.x.B ∧ sig.regs c.x c.a t ∧ PRep c.x ∧
    c.x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post c t _ := ∃∗ f' : Nat, ⌜f' ≤ c.x.f⌝ ∗
    (PCells c.x f' ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat))
  res c _ s := ∃ b, m c.x c.a = some b ∧ resB b s
  ends _ t a s := GiveUpAt t a s
  acc c t := PAcc c.x ∧ sig.xacc c.a ∧ StackArea c.x.lo t.regs.rsp.toBitVec

/-! ## The stack frame -/

open X86WP.Heap.SepProp in
/-- The stack area `[lo, r)` split at `r - n`. -/
theorem stack_split (lo r : BitVec 64) (n : Nat) (h : lo.toNat + n ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - BitVec.ofNat 64 n).toNat - lo.toNat) ∗ memRegion (r - BitVec.ofNat 64 n) n := by
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : lo + BitVec.ofNat 64 ((r - BitVec.ofNat 64 n).toNat - lo.toNat) = r - BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [e1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hk : r.toNat - lo.toNat = ((r - BitVec.ofNat 64 n).toNat - lo.toNat) + n := by rw [e1]; omega
  rw [hk, memRegion_split _ _ _ (by omega), e2]

/-- Four 8-byte cells below `r` as one 32-byte region (three pushes and a call's return cell). -/
theorem region32 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 32) 32 = memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
      (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8)) := by
  rw [show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + 24) = r - 32#64 := by bv_omega
  have e2 : r - BitVec.ofNat 64 (8 + 24) + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have e3 : r - BitVec.ofNat 64 (8 + 24) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e4 : r - BitVec.ofNat 64 (8 + 24) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 =
      r - 8#64 := by bv_omega
  rw [e4, e3, e2, e1]

/-! ## Lean-level bridges -/

/-- `mapM` into `Option` keeps the positions. -/
theorem mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ i : Nat, (l[i]?).bind f = r[i]?
  | [], r, h, i => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | a :: l, r, h, i => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    cases i with
    | zero => simp [hb]
    | succ i => simpa using mapM_getElem? hbs i

/-- A well-known name's H slot decodes to the name. -/
theorem pins_wk {st : Store} {hs : List (BitVec 32)} (h : PinsOK st hs) (k : WkN) :
    st.decodeN (hs.getD k.idx 0#32).toNat = some k.name :=
  h.name (gN_wk k)

/-- A name handle that decodes is a name node (what `env_find`'s `FindPre` asks). -/
theorem node_of_decodeN {st : Store} {h : Handle} {x : Name} (hd : st.decodeN h = some x) :
    ∃ v, st.node? h = some (.n v) := by
  cases hv : st.viewN? h with
  | none => rw [Store.decodeN.eq_def, hv] at hd; cases hd
  | some v => exact ⟨v, node?_of_viewN hv⟩

/-- **`env_find`'s presence answer is the model's `findN` presence** (the view's lookup by handle and the scan by
name agree: `EnvOKV` and `V.decode`). -/
theorem findV_isSome_findN {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {n : Handle} {N : Name}
    (hd : st.decodeN n = some N) : (V.findV st n).isSome = (findN st V N).isSome := by
  rw [findV_isSome_iff hV hd, findN_isSome hV.decode N]

/-- `env_find`'s answer register: nonzero exactly when the view's lookup finds a record. -/
theorem find_rax {st : Store} {V : EnvV} {img : StoreImg} {e : EnvImg} {n : Handle} {rax rdx : BitVec 64}
    (hr : EnvRep st V img e)
    (h : match V.findV st n with
      | none => rax = 0#64 ∧ rdx = 0#64
      | some c => CRecAt e c rax rdx) : (rax = 0#64) ↔ (V.findV st n).isSome = false := by
  revert h
  cases V.findV st n with
  | none => intro h; simp [h.1]
  | some c => intro h; simp [CRecAt.rax_ne_zero hr h]

/-- `testq %rax, %rax; setne`: the bit is the lookup's presence. -/
theorem setnz_of {r : BitVec 64} {b : Bool} (h : r = 0#64 ↔ b = false) : (!(r == 0#64)) = b := by
  cases b <;> by_cases hr : r = 0#64 <;> simp_all

/-- The bit `b` set into a zeroed register, read as `eax` and zero-extended (`setne; movl`). -/
theorem bit_reg (b : Bool) :
    BitVec.setWidth 64 (BitVec.setWidth 32 ((0#64).replaceLow (BitVec.ofNat 8 b.toNat))) =
      if b then 1#64 else 0#64 := by
  cases b <;> decide

end ConLecheX86.Prove.F9.PinsB
