import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsC.NatOpGuardIface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

/-! ## The table `nat_op_tbl` -/

/-! ## The arguments and the signature -/

def sigNOG [XHost] (T : Tables2) : QSig T NOGArgs where
  regs x a t := a.S = x.S ∧ t.regs.rdi.toBitVec = BitVec.ofNat 64 a.k ∧ a.k < 2 ^ 32 ∧ a.k < a.d.n ∧
    ConLecheX86.Prove.F9.Decl.DeclShape a.d ∧ RecAt a.d.dw a.d.bw a.d.top a.k a.r ∧
    (∃ ent, x.st.nodes[a.cv.name]? = some ent) ∧ (∃ ent, x.st.nodes[a.cv.type]? = some ent) ∧
    a.d.top ≤ a.d.bw.length
  xcells a := DeclCells a.S a.d ∗ NatOpTblCells
  xacc a := DeclAcc a.S a.d ∧ RdOK tblAddr (4 * natOpWords.length)
  need := nogNeed

/-! ## The model -/

/-- (1) `natLitSupportedH` as the code asks it: `nat_shape(Nat, 4, Sort 1, 1)`, `nat_shape(Nat.zero, 5, const Nat [],
1)`, `nat_shape(Nat.succ, 5, Nat → Nat, 1)` (H slots 8204, 8208, 8212; 8484, 8468, 8488). -/
def nogLit {T : Tables2} (x : QX T) : Bool :=
  natShapeM x (hof x.hs 8204) 4 (hof x.hs 8484) 1 && natShapeM x (hof x.hs 8208) 5 (hof x.hs 8468) 1 &&
    natShapeM x (hof x.hs 8212) 5 (hof x.hs 8488) 1

/-- (2) `allFoundH V2 (natOpDeps N)` as the code asks it: each dep's name is `c` (the overlay entry) or `env_find`
finds it at the view. -/
def nogDeps {T : Tables2} (x : QX T) (c : Nat) (e : OpEntry) : Bool :=
  e.deps.all (fun o => hof x.hs o == c || (x.V.findV x.st (hof x.hs o)).isSome)

/-- (3) With flag bit 0: `nat_shape(Bool.true, 0, const Bool [], 1)` and `nat_shape(Bool.false, 0, const Bool [], 1)`
(H slots 8364, 8368; 8516). -/
def nogBool {T : Tables2} (x : QX T) (e : OpEntry) : Bool :=
  e.flags % 2 == 0 ||
    (natShapeM x (hof x.hs 8364) 0 (hof x.hs 8516) 1 && natShapeM x (hof x.hs 8368) 0 (hof x.hs 8516) 1)

def nogStored {T : Tables2} (x : QX T) (a : NOGArgs) (e : OpEntry) : Bool :=
  a.cv.lps.isEmpty && hof x.hs e.ty == a.cv.type &&
    (e.flags / 2 % 2 == 0 || natShapeM x (hof x.hs 8360) 0 (hof x.hs 8484) 1)

def natOpGuardM {T : Tables2} (x : QX T) (a : NOGArgs) : Option Bool :=
  match nogIdx x.hs a.cv.name with
  | none => none
  | some j =>
    let e := natOpTbl.getD j ⟨0, 0, 0, 0, []⟩
    some (nogLit x && nogDeps x a.cv.name e && nogBool x e && nogStored x a e)

/-! ## The contract -/

variable [XHost]

/-- **`nat_op_guard`**: the check form `qC` with its model, and `rdx` = the address of the entry `j` holding `c`
(both answers; the caller reads the entry's data at `[rdx + 12]`, `[rdx + 16]`, ...). -/
def natOpGuardC (T : Tables2) : Contract (QArgs T NOGArgs) :=
  { qC (sigNOG T) natOpGuardM with
    res := fun c t s => (qC (sigNOG T) natOpGuardM).res c t s ∧
      ∃ j, nogIdx c.x.hs c.a.cv.name = some j ∧ s.regs.rdx.toBitVec = tblAddr + BitVec.ofNat 64 (48 * j) }

end ConLecheX86.F2.Prove.F9.PinsC
