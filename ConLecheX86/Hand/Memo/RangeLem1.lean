import ConLecheX86.Hand.Memo.RangeCuts
import ConLecheX86.Prove.Env.Halves

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

/-! ## Two adjacent 32-bit cells read as one 64-bit word -/

theorem drop_cons32 {ws : List (BitVec 32)} {i : Nat} (hi : i < ws.length) :
    ws.drop i = ws.getD i 0#32 :: ws.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Two adjacent cells of a 32-bit list are one 64-bit cell**, the higher cell in the high half (little-endian). -/
theorem words32_pair (a : BitVec 64) (vs : List (BitVec 32)) (j : Nat) (hj : j + 1 < vs.length) :
    (ConLecheX86.Prove.Store.pointsToWords32 a vs) =
      ((a + BitVec.ofNat 64 (4 * j)) ↦₆₄ (vs.getD (j + 1) 0#32 ++ vs.getD j 0#32)) ∗
        ((X86WP.Heap.pointsToWords32 a (vs.take j)) ∗
          (X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * j) + 8#64) (vs.drop (j + 2)))) := by
  rw [← words32_eq]
  conv => lhs; rw [← List.take_append_drop j vs]
  rw [WordList.words32_append, List.length_take, Nat.min_eq_left (by omega)]
  rw [drop_cons32 (by omega : j < vs.length), drop_cons32 (by omega : j + 1 < vs.length)]
  rw [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, pointsTo64_halves,
    ConLecheX86.Prove.Env.Halves.extract_lo, ConLecheX86.Prove.Env.Halves.extract_hi]
  rw [show a + BitVec.ofNat 64 (4 * j) + 4#64 + 4#64 = a + BitVec.ofNat 64 (4 * j) + 8#64 by
    rw [BitVec.add_assoc]; rfl]
  rw [show j + 1 + 1 = j + 2 from rfl]
  ac_rfl

/-- **A 64-bit load of two adjacent cells of a 32-bit list**: the higher cell in the high half. -/
theorem MemRd.of_words32_w64 {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {off : Nat}
    (h : P ⊢ (ConLecheX86.Prove.Store.pointsToWords32 a vs) ∗ F) (hk : (ea - a).toNat = off)
    (hal : off % 4 = 0) (hoff : off / 4 + 1 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (vs.getD (off / 4 + 1) 0#32 ++ vs.getD (off / 4) 0#32) := by
  rw [WordList.addr_idx4 hk hal]
  rw [words32_pair a vs _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts64 h

/-- The value of such a load as a number. -/
theorem append32_toNat (a b : BitVec 32) : (b ++ a).toNat = b.toNat * 2 ^ 32 + a.toNat := by
  rw [ConLecheX86.Prove.Env.Halves.append_toNat]; omega

/-! ## Branch facts as numbers -/

theorem bne_toNat {a b : BitVec 64} (h : (a == b) = false) : a.toNat ≠ b.toNat := fun h' => by
  rw [BitVec.eq_of_toNat_eq h'] at h; simp at h

theorem eq_toNat {a b : BitVec 64} (h : a = b) : a.toNat = b.toNat := h ▸ rfl

open Lean Elab Tactic Meta in
/-- `xult` adds, for every branch fact of the context (`a.ult b = v`, `(a == b) = false`, `a = n#64`), the same
fact over the numbers `a.toNat`, `b.toNat`, literals read as numbers. -/
elab "xult" : tactic => do
  let g0 ← getMainGoal
  let (g, names) ← g0.withContext do
    let mut g := g0
    let mut names : Array Lean.Name := #[]
    let mut i := 0
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.isAppOfArity ``Eq 3 do continue
      let l := (ty.getArg! 1).consumeMData
      let r := (ty.getArg! 2).consumeMData
      let pf? : Option Lean.Expr ←
        if l.isAppOfArity ``BitVec.ult 3 then
          pure (some (← mkAppM ``ConLecheX86.F2.Prove.Walk.Range.ult_eq #[d.toExpr]))
        else if l.isAppOfArity ``BEq.beq 4 && r.isConstOf ``Bool.false then
          (try pure (some (← mkAppM ``ConLecheX86.F2.Prove.Kept.RangeMF3.bne_toNat #[d.toExpr])) catch _ => pure none)
        else if (← whnfR (← inferType l)).isAppOfArity ``BitVec 1 && r.isAppOf ``BitVec.ofNat then
          (try pure (some (← mkAppM ``ConLecheX86.F2.Prove.Kept.RangeMF3.eq_toNat #[d.toExpr])) catch _ => pure none)
        else pure none
      if let some pf := pf? then
        let nm := Name.mkSimple s!"hu{i}"
        i := i + 1
        g ← g.assert nm (← inferType pf) pf
        let (_, g') ← g.intro1P
        g := g'
        names := names.push nm
    return (g, names)
  replaceMainGoal [g]
  if names.size > 0 then
    let locs : Array (TSyntax `term) := names.map fun n => ⟨(mkIdent n).raw⟩
    evalTactic (← `(tactic| simp only [decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod] at $locs*))

/-! ## The first table's key -/

theorem map_len1 {vs : List (BitVec 32)} (h : vs.length = 1) :
    vs.map BitVec.toNat = [(vs.getD 0 0#32).toNat] := by
  rcases vs with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp at h ⊢

theorem map_len2 {vs : List (BitVec 32)} (h : vs.length = 2) :
    vs.map BitVec.toNat = [(vs.getD 0 0#32).toNat, (vs.getD 1 0#32).toNat] := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at h ⊢

theorem map_len3 {vs : List (BitVec 32)} (h : vs.length = 3) :
    vs.map BitVec.toNat = [(vs.getD 0 0#32).toNat, (vs.getD 1 0#32).toNat, (vs.getD 2 0#32).toNat] := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp at h ⊢

theorem map_len4 {vs : List (BitVec 32)} (h : vs.length = 4) :
    vs.map BitVec.toNat = [(vs.getD 0 0#32).toNat, (vs.getD 1 0#32).toNat, (vs.getD 2 0#32).toNat,
      (vs.getD 3 0#32).toNat] := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at h ⊢

/-- The key's first word as the code computes it: `((k + 8 d) << 32) | e`. -/
theorem key0_toNat' {dx cx di : BitVec 64} (hdx : dx.toNat ≤ 12) (hcx : cx.toNat < 65535)
    (hdi : di.toNat < 2 ^ 32) :
    ((dx + cx * 8#64) <<< 32 ||| di).toNat = (dx.toNat + 8 * cx.toNat) * 2 ^ 32 + di.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  have h1 : (dx.toNat + cx.toNat * (8 % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 = dx.toNat + 8 * cx.toNat := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega : (dx.toNat + 8 * cx.toNat) * 2 ^ 32 < 2 ^ 64),
    Nat.mul_comm (dx.toNat + 8 * cx.toNat) (2 ^ 32), ← Nat.two_pow_add_eq_or_of_lt hdi]

/-- The index the code's load at `top - m` reads: entry `n - m / 4` of the `n` cells below `top`. -/
theorem idx_sub {n m : Nat} (hm : m % 4 = 0) (hmn : m ≤ 4 * n) (hn : 4 * n < 2 ^ 64) :
    (BitVec.ofNat 64 (4 * n) - BitVec.ofNat 64 m).toNat / 4 = n - m / 4 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem zext32_toNat (a : BitVec 32) : (BitVec.setWidth 64 a).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth]; have := a.isLt; omega

theorem key_ok1 {V : Tables2} (x : Args V) (t : MachineData) {r10 r11 : BitVec 64} (hl : x.vs.length = 1)
    (h10 : r10.toNat = (1 + 8 * t.regs.rcx.toBitVec.toNat) * 2 ^ 32 + t.regs.rdi.toBitVec.toNat)
    (h11 : r11.toNat = (x.vs.getD 0 0#32).toNat) : KeyOK x t r10 r11 0#64 := by
  unfold KeyOK vsN; rw [map_len1 hl, h10, h11]; rfl

theorem key_ok2 {V : Tables2} (x : Args V) (t : MachineData) {r10 r11 : BitVec 64} (hl : x.vs.length = 2)
    (h10 : r10.toNat = (2 + 8 * t.regs.rcx.toBitVec.toNat) * 2 ^ 32 + t.regs.rdi.toBitVec.toNat)
    (h11 : r11.toNat = (x.vs.getD 1 0#32).toNat * 2 ^ 32 + (x.vs.getD 0 0#32).toNat) : KeyOK x t r10 r11 0#64 := by
  unfold KeyOK vsN; rw [map_len2 hl, h10, h11]; rfl

theorem key_ok3 {V : Tables2} (x : Args V) (t : MachineData) {r10 r11 rax : BitVec 64} (hl : x.vs.length = 3)
    (h10 : r10.toNat = (3 + 8 * t.regs.rcx.toBitVec.toNat) * 2 ^ 32 + t.regs.rdi.toBitVec.toNat)
    (h11 : r11.toNat = (x.vs.getD 2 0#32).toNat * 2 ^ 32 + (x.vs.getD 1 0#32).toNat)
    (hax : rax.toNat = (x.vs.getD 0 0#32).toNat) : KeyOK x t r10 r11 rax := by
  unfold KeyOK vsN; rw [map_len3 hl, h10, h11, hax]; rfl

theorem key_ok4 {V : Tables2} (x : Args V) (t : MachineData) {r10 r11 rax : BitVec 64} (hl : x.vs.length = 4)
    (h10 : r10.toNat = (4 + 8 * t.regs.rcx.toBitVec.toNat) * 2 ^ 32 + t.regs.rdi.toBitVec.toNat)
    (h11 : r11.toNat = (x.vs.getD 3 0#32).toNat * 2 ^ 32 + (x.vs.getD 2 0#32).toNat)
    (hax : rax.toNat = (x.vs.getD 1 0#32).toNat * 2 ^ 32 + (x.vs.getD 0 0#32).toNat) : KeyOK x t r10 r11 rax := by
  unfold KeyOK vsN; rw [map_len4 hl, h10, h11, hax]; rfl

variable [XHost]

/-- The cells of the call's image at the view `imT0 V G`. -/
theorem cells_vi {V : Tables2} {G : TblImg} (S : BitVec 64) (x : Args (imT0 V G)) :
    (imT0 V G).cells S x.vi = (V.cells S x.vi.1 ∗ tblCells0 S x.vi.2) := rfl

end ConLecheX86.F2.Prove.Kept.RangeMF3
