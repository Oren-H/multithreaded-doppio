module

public import X86WP.Heap.FieldBytes
public meta import Lean.Elab.Tactic
public meta import Lean.Meta.Tactic.Simp

open Kraken.X64

@[expose] public section

namespace X86WP.Heap

/-! ## The lemmas the simprocs instantiate -/

theorem land_shifted_mask' (N : Nat) {m : Nat} (k s : Nat) (hm : m = (2 ^ k - 1) * 2 ^ s) :
    m &&& N = fld N s k * 2 ^ s := by
  rw [Nat.and_comm]; exact land_shifted_mask N k s hm

/-- `and` with a mask that keeps bits `[0, s)` and `[s+k, s+k+j)`: the two fields, in place. -/
theorem land_clear (N : Nat) {m : Nat} (s k j : Nat) (hm : m = (2 ^ s - 1) + (2 ^ j - 1) * 2 ^ (s + k)) :
    N &&& m = fld N 0 s + fld N (s + k) j * 2 ^ (s + k) := by
  have hs : 2 ^ s - 1 < 2 ^ (s + k) := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_right s k)
    have := Nat.two_pow_pos s
    omega
  rw [hm, ← lor_mul_two_pow _ hs, Nat.and_or_distrib_left, land_mask N s rfl,
    land_shifted_mask N j (s + k) rfl]
  apply lor_mul_two_pow
  exact Nat.lt_of_lt_of_le (fld_lt N 0 s) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right s k))

theorem land_clear' (N : Nat) {m : Nat} (s k j : Nat) (hm : m = (2 ^ s - 1) + (2 ^ j - 1) * 2 ^ (s + k)) :
    m &&& N = fld N 0 s + fld N (s + k) j * 2 ^ (s + k) := by
  rw [Nat.and_comm]; exact land_clear N s k j hm

/-- An `or` of a value below `2^t` and a multiple of `2^t` is their sum. -/
theorem lor_eq_add {a b : Nat} (t : Nat) (ha : a < 2 ^ t) (hb : b % 2 ^ t = 0) : a ||| b = a + b := by
  have e : b = b / 2 ^ t * 2 ^ t := by
    have := Nat.div_add_mod b (2 ^ t)
    rw [hb, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  rw [e, lor_mul_two_pow _ ha]

theorem lor_eq_add' {a b : Nat} (t : Nat) (ha : a % 2 ^ t = 0) (hb : b < 2 ^ t) : a ||| b = a + b := by
  rw [Nat.or_comm, lor_eq_add t hb ha, Nat.add_comm]

/-! ## The lemmas of the normaliser -/

theorem fld_zero_of_lt {N k : Nat} (h : N < 2 ^ k) : fld N 0 k = N := by
  rw [fld_zero_lo, Nat.mod_eq_of_lt h]

/-- The low `k` bits of a sum below `2^k` (an `or` of fields made a sum, kept whole). -/
theorem fld_zero_of_lt_add {A B k : Nat} (h : A + B < 2 ^ k) : fld (A + B) 0 k = A + B := fld_zero_of_lt h

theorem fld_zero_of_lt_max {a b k : Nat} (h : max a b < 2 ^ k) : fld (max a b) 0 k = max a b := fld_zero_of_lt h

theorem fld_zero_of_lt_min {a b k : Nat} (h : min a b < 2 ^ k) : fld (min a b) 0 k = min a b := fld_zero_of_lt h

/-- The low `w` bits of `a * 2^s` (`shl` in a `w`-bit register). -/
theorem fld_mul_pow_low (a : Nat) {s w : Nat} (h : s ≤ w) : fld (a * 2 ^ s) 0 w = fld a 0 (w - s) * 2 ^ s := by
  rw [fld_zero_lo, fld_zero_lo]
  have e : 2 ^ w = 2 ^ (w - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mul_mod_mul_right]

/-- A field at or above bit `s` of `a * 2^s`. -/
theorem fld_mul_pow_high (a : Nat) {s lo n : Nat} (h : s ≤ lo) : fld (a * 2 ^ s) lo n = fld a (lo - s) n := by
  have := fld_add_mul_high (A := 0) a (j := s) (lo := lo) (n := n) (Nat.two_pow_pos s) h
  rw [Nat.zero_add] at this
  exact this

/-- `shr` of a field: the field above. -/
theorem fld_div_pow (N lo n s : Nat) : fld N lo n / 2 ^ s = fld N (lo + s) (n - s) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, testBit_fld, testBit_fld,
    show s + i + lo = i + (lo + s) by omega]
  congr 1
  apply decide_eq_decide.mpr
  omega

/-- A field of an `or` / `and` / `xor` is the `or` / `and` / `xor` of the fields. -/
theorem fld_lor (A B lo n : Nat) : fld (A ||| B) lo n = fld A lo n ||| fld B lo n := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_fld, Nat.testBit_or, Nat.testBit_or, testBit_fld, testBit_fld]
  cases decide (i < n) <;> simp

theorem fld_land (A B lo n : Nat) : fld (A &&& B) lo n = fld A lo n &&& fld B lo n := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_fld, Nat.testBit_and, Nat.testBit_and, testBit_fld, testBit_fld]
  cases decide (i < n) <;> simp

theorem fld_xor (A B lo n : Nat) : fld (A ^^^ B) lo n = fld A lo n ^^^ fld B lo n := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_fld, Nat.testBit_xor, Nat.testBit_xor, testBit_fld, testBit_fld]
  cases decide (i < n) <;> simp

/-- `cmp; cmovb` of the larger: `max`. -/
theorem toNat_cmov_max {w : Nat} (a b : BitVec w) : (if a.ult b = true then b else a).toNat = max a.toNat b.toNat := by
  rw [BitVec.ult_eq_decide, Nat.max_def]
  split <;> split <;> (rename_i h1 h2; simp only [decide_eq_true_eq] at h1; omega)

/-- `cmp; cmovb` of the smaller: `min`. -/
theorem toNat_cmov_min {w : Nat} (a b : BitVec w) : (if a.ult b = true then a else b).toNat = min a.toNat b.toNat := by
  rw [BitVec.ult_eq_decide, Nat.min_def]
  split <;> split <;> (rename_i h1 h2; simp only [decide_eq_true_eq] at h1; omega)

/-- A default written `0` is the stepper's `0#n`. -/
theorem getD_zero_bv {n : Nat} (l : List (BitVec n)) (j : Nat) : l.getD j (0 : BitVec n) = l.getD j 0#n := rfl

/-- A load from a byte buffer as a field of the buffer's value. -/
theorem toNat_wordOfBytes_take (bs : List (BitVec 8)) (k n : Nat) {w : Width} (hn : n ≤ w.bytes) :
    (wordOfBytes w ((bs.drop k).take n)).toNat = fld (leNat bs) (8 * k) (8 * n) := by
  rw [toNat_wordOfBytes (by rw [List.length_take]; omega), leNat_take_drop]

theorem toNat_wordOfBytes_take0 (bs : List (BitVec 8)) (n : Nat) {w : Width} (hn : n ≤ w.bytes) :
    (wordOfBytes w (bs.take n)).toNat = fld (leNat bs) 0 (8 * n) := by
  have := toNat_wordOfBytes_take bs 0 n hn
  rw [List.drop_zero, Nat.mul_zero] at this
  exact this

end X86WP.Heap

end

/-! ## The simprocs and the discharger -/

public meta section

open Lean Meta Elab Tactic

namespace X86WP.Heap.FldTac

/-- The runs of ones of `m`, lowest first, as `(start, length)`. -/
partial def runs (m : Nat) (pos : Nat := 0) (acc : Array (Nat × Nat) := #[]) : Array (Nat × Nat) :=
  if m == 0 then acc
  else if m % 2 == 0 then runs (m / 2) (pos + 1) acc
  else
    let rec ones (m k : Nat) : Nat × Nat := if m % 2 == 1 then ones (m / 2) (k + 1) else (m, k)
    let (m', k) := ones m 0
    runs m' (pos + k) (acc.push (pos, k))

/-- The lemma instance for `N &&& m` (or `m &&& N` when `swap`), `m` a literal. -/
def landLitProof (N m : Expr) (mv : Nat) (swap : Bool) : MetaM (Option Expr) := do
  let rs := runs mv
  if rs.size == 1 then
    let (s, k) := rs[0]!
    let c := if swap then ``land_shifted_mask' else ``land_shifted_mask
    return some (mkApp5 (mkConst c) N m (mkNatLit k) (mkNatLit s) (← mkEqRefl m))
  else if rs.size == 2 && rs[0]!.1 == 0 then
    let (_, s) := rs[0]!
    let (s2, j) := rs[1]!
    let c := if swap then ``land_clear' else ``land_clear
    return some (mkApp6 (mkConst c) N m (mkNatLit s) (mkNatLit (s2 - s)) (mkNatLit j) (← mkEqRefl m))
  else return none

def fldLandLitProc : Simp.Simproc := fun e => do
  let_expr HAnd.hAnd α _ _ _ a b ← e | return .continue
  unless (← whnfR α).isConstOf ``Nat do return .continue
  let pf? ← match ← getNatValue? b with
    | some mv => landLitProof a b mv false
    | none => match ← getNatValue? a with
      | some mv => landLitProof b a mv true
      | none => pure none
  let some pf := pf? | return .continue
  let some (_, _, rhs) := (← inferType pf).eq? | return .continue
  return .visit { expr := rhs, proof? := some pf }

/-- The exponent of the power of two that `e` visibly carries (`x * 2^k + y * 2^j`: `min k j`). -/
partial def lowPow (e : Expr) : MetaM Nat := do
  if let some v ← getNatValue? e then
    if v == 0 then return 1024
    let rec tz (v n : Nat) : Nat := if v % 2 == 0 && n < 1024 then tz (v / 2) (n + 1) else n
    return tz v 0
  match_expr e with
  | HMul.hMul _ _ _ _ x y => return (← lowPow x) + (← lowPow y)
  | HAdd.hAdd _ _ _ _ x y => return min (← lowPow x) (← lowPow y)
  | Max.max _ _ x y => return min (← lowPow x) (← lowPow y)
  | Min.min _ _ x y => return min (← lowPow x) (← lowPow y)
  | HPow.hPow _ _ _ _ b k =>
    if (← getNatValue? b) == some 2 then
      if let some kv ← getNatValue? k then return kv
    return 0
  | _ => return 0

def fldLorProc : Simp.Simproc := fun e => do
  let_expr HOr.hOr α _ _ _ a b ← e | return .continue
  unless (← whnfR α).isConstOf ``Nat do return .continue
  let disch := (← Simp.getMethods).discharge?
  let pow (t : Nat) : MetaM Expr := mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit t]
  let try1 (lo hi : Expr) (swap : Bool) : SimpM (Option Expr) := do
    let t ← lowPow hi
    if t == 0 || t ≥ 1024 then return none
    let p ← pow t
    let lt ← mkAppM ``LT.lt #[lo, p]
    let some hlt ← disch lt | return none
    let md ← mkEq (← mkAppM ``HMod.hMod #[hi, p]) (mkNatLit 0)
    let some hmd ← disch md | return none
    if swap then return some (← mkAppM ``lor_eq_add' #[mkNatLit t, hmd, hlt])
    else return some (← mkAppM ``lor_eq_add #[mkNatLit t, hlt, hmd])
  let pf? ← match ← try1 a b false with
    | some pf => pure (some pf)
    | none => try1 b a true
  let some pf := pf? | return .continue
  let some (_, _, rhs) := (← inferType pf).eq? | return .continue
  return .visit { expr := rhs, proof? := some pf }

/-- `fld` of three literals: its value (checked by the kernel's literal arithmetic). -/
def fldLitProc : Simp.Simproc := fun e => do
  unless e.isAppOfArity ``fld 3 do return .continue
  let some n ← getNatValue? (e.getArg! 0) | return .continue
  let some lo ← getNatValue? (e.getArg! 1) | return .continue
  let some k ← getNatValue? (e.getArg! 2) | return .continue
  if lo > 4096 || k > 4096 then return .continue
  let r := mkNatLit (n / 2 ^ lo % 2 ^ k)
  return .done { expr := r, proof? := some (← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r)) }

/-- Every `fld N lo n` (without loose bound variables) in `e`. -/
partial def collectFld (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if e.isAppOfArity ``fld 3 && !e.hasLooseBVars && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => collectFld a (collectFld f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectFld b (collectFld t acc)
  | .letE _ t v b _ => collectFld b (collectFld v (collectFld t acc))
  | .mdata _ b | .proj _ _ b => collectFld b acc
  | _ => acc

/-- Every `a ||| b` and `a &&& b` on `Nat` (without loose bound variables) in `e`. -/
partial def collectBitOps (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if (e.isAppOfArity ``HOr.hOr 6 || e.isAppOfArity ``HAnd.hAnd 6) && (e.getArg! 0).isConstOf ``Nat &&
      !e.hasLooseBVars && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => collectBitOps a (collectBitOps f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectBitOps b (collectBitOps t acc)
  | .letE _ t v b _ => collectBitOps b (collectBitOps v (collectBitOps t acc))
  | .mdata _ b | .proj _ _ b => collectBitOps b acc
  | _ => acc

/-- Add `fld_lt` for every field of the goal and the context. -/
def addFldBounds (g : MVarId) : MetaM MVarId := g.withContext do
  let mut es := #[← instantiateMVars (← g.getType)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isProp d.type then es := es.push (← instantiateMVars d.type)
  let fs := es.foldl (fun acc e => collectFld e acc) #[]
  let mut g := g
  for f in fs do
    let pf := mkApp3 (mkConst ``fld_lt) (f.getArg! 0) (f.getArg! 1) (f.getArg! 2)
    let (_, g') ← (← g.assert `hfld (← inferType pf) pf).intro1P
    g := g'
  let ops := es.foldl (fun acc e => collectBitOps e acc) #[]
  for o in ops do
    let a := o.getArg! 4
    let b := o.getArg! 5
    unless a.isAppOfArity ``fld 3 && b.isAppOfArity ``fld 3 do continue
    unless a.getArg! 2 == b.getArg! 2 do continue
    let ha := mkApp3 (mkConst ``fld_lt) (a.getArg! 0) (a.getArg! 1) (a.getArg! 2)
    let hb := mkApp3 (mkConst ``fld_lt) (b.getArg! 0) (b.getArg! 1) (b.getArg! 2)
    let pf? ← try
        if o.isAppOf ``HOr.hOr then pure (some (← mkAppM ``Nat.or_lt_two_pow #[ha, hb]))
        else pure (some (← mkAppM ``Nat.and_lt_two_pow #[a, hb]))
      catch _ => pure none
    let some pf := pf? | continue
    let (_, g') ← (← g.assert `hfldop (← inferType pf) pf).intro1P
    g := g'
  return g

end X86WP.Heap.FldTac

end

open Lean Elab Tactic in
/-- `omega` with the bounds of every field (`fld N lo n < 2^n`). -/
elab "fld_omega" : tactic => do
  liftMetaTactic1 fun g => some <$> X86WP.Heap.FldTac.addFldBounds g
  evalTactic (← `(tactic| first
    | omega
    | (simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul,
        BitVec.toNat_setWidth] at *; omega)))

public meta section

open Lean Meta Elab Tactic

namespace X86WP.Heap.FldTac

/-- Every `List.getD l i d` (without loose bound variables) in `e`. -/
partial def collectGetD (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if e.isAppOfArity ``List.getD 4 && !e.hasLooseBVars && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => collectGetD a (collectGetD f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectGetD b (collectGetD t acc)
  | .letE _ t v b _ => collectGetD b (collectGetD v (collectGetD t acc))
  | .mdata _ b | .proj _ _ b => collectGetD b acc
  | _ => acc

/-- One step of `fld_idx`: two reads `l.getD i d`, `l.getD i' d` of one list whose indices `fld_omega` proves
equal; the first index rewritten to the second. -/
def idxStep : TacticM Bool := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let gs := collectGetD t #[]
  for i in [0:gs.size] do
    for j in [i+1:gs.size] do
      let a := gs[i]!
      let b := gs[j]!
      if a.getArg! 2 == b.getArg! 2 then continue
      unless ← withReducible (isDefEq (a.getArg! 1) (b.getArg! 1)) do continue
      unless ← withReducible (isDefEq (a.getArg! 3) (b.getArg! 3)) do continue
      let eq ← mkEq (a.getArg! 2) (b.getArg! 2)
      let mv ← mkFreshExprSyntheticOpaqueMVar eq
      let saved ← saveState
      let ok ← try
          let rest ← Lean.Elab.Tactic.run mv.mvarId! (evalTactic (← `(tactic| fld_omega)))
          pure rest.isEmpty
        catch _ => pure false
      unless ok do saved.restore; continue
      let g ← getMainGoal
      let r ← g.rewrite (← g.getType) (← instantiateMVars mv)
      let g' ← g.replaceTargetEq r.eNew r.eqProof
      replaceMainGoal (g' :: r.mvarIds)
      return true
  return false

end X86WP.Heap.FldTac

end

open Lean Elab Tactic in
/-- `fld_idx`: make the indices of reads of one list syntactically equal where `fld_omega` proves them equal
(`ws.getD (rax.toNat / 8) 0#64` against the contract's `ws.getD k 0#64` with `rax.toNat = 8 * k`). -/
elab "fld_idx" : tactic => do
  for _ in [0:16] do
    unless ← X86WP.Heap.FldTac.idxStep do return

/-- The side-goal discharger of `fld_simp` (no `all_goals`/`<;>`: their error recovery would close a failed
side goal by an admitted proof). -/
macro "fld_disch" : tactic => `(tactic| first
  | (simp only [Width.bits, Width.bytes, X86WP.Heap.bytesW_length]; done)
  | (simp only [Width.bits, Width.bytes, X86WP.Heap.bytesW_length]; fld_omega)
  | fld_omega)

simproc_decl fldLandLit (@HAnd.hAnd Nat Nat Nat _ _ _) := X86WP.Heap.FldTac.fldLandLitProc
simproc_decl fldLor (@HOr.hOr Nat Nat Nat _ _ _) := X86WP.Heap.FldTac.fldLorProc
simproc_decl fldLit (X86WP.Heap.fld _ _ _) := X86WP.Heap.FldTac.fldLitProc

/-- The field normaliser (see the module doc). -/
macro "fld_simp" : tactic => `(tactic| simp (disch := fld_disch) only
  [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_or,
  BitVec.toNat_xor, BitVec.toNat_add, BitVec.reduceToNat, fldLit, Nat.mul_max_mul_right, Nat.mul_min_mul_right,
  X86WP.Heap.fld_zero_of_lt_max, X86WP.Heap.fld_zero_of_lt_min, X86WP.Heap.toNat_cmov_max, X86WP.Heap.toNat_cmov_min,
  X86WP.Heap.fld_lor, X86WP.Heap.fld_land, X86WP.Heap.fld_xor,
  Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, X86WP.Heap.fld_div_pow,
  X86WP.Heap.fld_intro, X86WP.Heap.fld_intro0, X86WP.Heap.fld_div', X86WP.Heap.fld_fld_min,
  X86WP.Heap.fld_width_zero, X86WP.Heap.fld_zero_of_lt_add, X86WP.Heap.fld_mul_pow_low,
  X86WP.Heap.fld_mul_pow_high, X86WP.Heap.fld_add_mul_low, X86WP.Heap.fld_add_mul_high,
  fldLandLit, fldLor, Nat.and_zero, Nat.zero_and, Nat.or_zero, Nat.zero_or,
  Width.bytes, Width.bits, Nat.add_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub,
  Nat.reduceMul, Nat.reduceDiv, Nat.min_def, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte,
  Nat.mul_add_div, Nat.mul_div_cancel_left,
  X86WP.Heap.fld_putW_in', X86WP.Heap.fld_putW_below, X86WP.Heap.fld_putW_above, X86WP.Heap.fld_toNat_top,
  X86WP.Heap.fld_toNat_full, X86WP.Heap.getD_set_ne, X86WP.Heap.getD_zero_bv,
  X86WP.Heap.toNat_wordOfBytes_take0, X86WP.Heap.leNat_drop, X86WP.Heap.fld_leNat_byte,
  X86WP.Heap.fld_leNat_byte', X86WP.Heap.leNat_take, X86WP.Heap.getD_replaceWindow_in,
  X86WP.Heap.getD_replaceWindow_out, X86WP.Heap.getD_bytesW_W8, X86WP.Heap.toNat_replaceLow,
  X86WP.Heap.toNat_bv_beq, X86WP.Heap.toNat_ofNat_bool, X86WP.Heap.fld_ite01, X86WP.Heap.toNat_ofNat_ite01, X86WP.Heap.ite01_mod,
  X86WP.Heap.add_mul_pow_mod, true_and, and_true] at *)

/-- `fld_cases`: case split on the first `if` of the goal (a saturating `cmov`, a `min` the normaliser
unfolded), `fld_simp` and `fld_omega` in each case, at most 8 levels deep. Each case is closed or the tactic
fails (no `all_goals`/`<;>`, whose error recovery would admit a failed case). -/
syntax "fld_cases" : tactic
syntax "fld_cases_n" num : tactic
macro_rules
  | `(tactic| fld_cases) => `(tactic| fld_cases_n 8)
macro_rules
  | `(tactic| fld_cases_n 0) => `(tactic| first | fld_omega | (fld_simp; done) | (fld_simp; fld_omega))
macro_rules
  | `(tactic| fld_cases_n $n) => do
    let k := n.getNat
    if k == 0 then Lean.Macro.throwUnsupported
    let m := Lean.Syntax.mkNumLit (toString (k - 1))
    `(tactic| first
      | fld_omega
      | (fld_simp; done)
      | (fld_simp; fld_omega)
      | (split
         · fld_cases_n $m
         · fld_cases_n $m))

/-- `fld_simp`, then `fld_omega` on what is left; reads of one list at indices `fld_omega` proves equal are
made one read first (`fld_idx`); an `if` left by a saturating `cmov` is split (`fld_cases`). -/
macro "fld_auto" : tactic => `(tactic| first
  | (fld_simp; done)
  | (fld_simp; fld_omega)
  | (fld_simp; fld_idx; first | rfl | fld_omega | (fld_simp; done) | (fld_simp; fld_omega))
  | (fld_idx; first | rfl | fld_omega | (fld_simp; done) | (fld_simp; fld_omega))
  | (fld_simp; fld_cases)
  | fld_omega)
