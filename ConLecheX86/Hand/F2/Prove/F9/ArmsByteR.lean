import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

namespace ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost] (A : ArmsIR)

def byteOpSigR : ASigR A (RecK × Nat) Unit :=
  { regs := fun x t => t.regs.rdi.toBitVec = BitVec.ofNat 64 x.a.1.k ∧ x.a.1.k < 2 ^ 32 ∧
      RecOKR A x.d x.σ x.a.1 ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.2 ∧ x.a.2 < 3 ∧
      ∃ cv v h, x.a.1.r = .defnDecl cv v h ∧ cv.name = (fvxR A x).wk.get (WkN.byteOpNames.getD x.a.2 default)
    res := resU, need := calleeNeed }

/-- Its model, for a check `F` of a record: `F` at the view before the insertion. -/
def byteOpMR (F : Wk → EnvV → CInfoH → WM A.C.CS Unit) (x : AArgsR A (RecK × Nat)) : Except Exit (Unit × DS A.C) :=
  match defnCI x.a.1.r with
  | some ci => ConLecheX86.Model.Arms.liftC A.C (F (fvxR A x).wk (fvxR A x) ci) x.σ
  | none => .error .exhausted

/-- **The contract of `byte_op_certify`** for a check `F` (the declaration arm takes `F` = `A.K.byteOpArmH`). -/
def byteOpCR (F : Wk → EnvV → CInfoH → WM A.C.CS Unit) : Contract (AArgsR A (RecK × Nat)) :=
  amCR A (byteOpSigR A) (byteOpMR A F)

def ofListSigR : ASigR A RecK Unit :=
  { regs := fun x t => regsKR A x t ∧
      ∃ cv v h, x.a.r = .defnDecl cv v h ∧ ofListGateNamesH (fvxR A x).wk cv.name = true
    res := resU, need := calleeNeed }

def ofListMR (x : AArgsR A RecK) : Except Exit (Unit × DS A.C) :=
  match defnCI x.a.r with
  | some ci => ConLecheX86.Model.Arms.pinC A.C
      (A.K.ofListGateH x.σ.pins x.σ.pst x.σ.inl (fvxR A x).wk (fvxR A x) ci) x.σ
  | none => .error .exhausted

/-- **The contract of `of_list_gate`.** -/
def ofListCR : Contract (AArgsR A RecK) := amCR A (ofListSigR A) (ofListMR A)

/-! ## The flag number of a certified byte array operation -/

omit [XHost] in
/-- The name of a flag number from 23 to 25 is the byte array operation of that number. -/
theorem byte_name {wk : Wk} {n : Handle} {w : BitVec 64} (h : NFlagOK wk n w) (h1 : 23 ≤ flagNum w)
    (h2 : flagNum w < 26) : n = wk.get (WkN.byteOpNames.getD (flagNum w - 23) default) := by
  obtain ⟨-, -, hb, -, h23, h24⟩ := h
  have hc : flagNum w = 23 ∨ flagNum w = 24 ∨ flagNum w = 25 := by omega
  rcases hc with e | e | e
  · rw [e]; exact beq_iff_eq.1 (h23.2 e)
  · rw [e]; exact beq_iff_eq.1 (h24.2 e)
  · have hm := hb.2 ⟨h1, h2⟩
    have n1 : n ≠ wk.get .byteArraySizeName := fun h' => by have := h23.1 (beq_iff_eq.2 h'); omega
    have n2 : n ≠ wk.get .byteArrayGetAsNatName := fun h' => by have := h24.1 (beq_iff_eq.2 h'); omega
    rw [e]
    simp only [byteOpNamesH, nameIn, nameIs, WkN.byteOpNames, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq, n1, n2, false_or] at hm
    exact hm

end ConLecheX86.F2.Prove.F9.Arms
