import ConLecheX86.F2.Prove.F9.Sg.Iface
import ConLecheX86.M4a.StrGate

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclAcc DeclCells)
open ConLecheX86.Prove.F9.Pin (gH)
open ConLecheX86.Link (gN gE gR)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] (A : ArmsIR)

/-! ## `sg_str_env` -/

/-- **`sg_str_env() -> eax`**: the stored value of `List.utf8Encode` where the certificates' environment is there,
else 0. The model is the two first steps of `strCertPinH`. -/
def strEnvM (V : EnvV) : WM A.C.CS (Option Handle) := do
  if ← envTestH A.C V strCertEnvGuard then utf8StoredHF2 A.C V else pure none

/-- The answer: 0 for none, else a live term's handle. -/
def resOH (v : Option Handle) (σ' : DS A.C) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec = 0#64
  | some u => s.regs.rax.toBitVec.toNat = u ∧ u ≠ 0 ∧ LiveER A σ' u

/-- **`sg_str_env`**. -/
def strEnvA : Contract (AArgsR A Unit) :=
  amCR A { regs := fun _ _ => True, res := resOH A, need := 320 } (fun x => coreM A (strEnvM A (fvxR A x)) x.σ)

/-! ## The two gates -/

/-- **`str_cert_pin()`**: `strCertPinH`; it returns exactly when the model does. -/
def strCertPinA : Contract (AArgsR A Unit) :=
  amCR A { regs := fun _ _ => True, res := resU, need := 1792 }
    (fun x => pinC A.C (strCertPinHF2 A.C x.σ.pins x.σ.pst x.σ.inl (fvxR A x)) x.σ)

/-- The model of `of_list_gate` on a declaration record: `ofListGateH` at the definition it holds. -/
def ofListM (x : AArgsR A RecK) : Except Exit (Unit × DS A.C) :=
  match defnCI x.a.r with
  | some ci => pinC A.C (ofListGateHF2 A.C x.σ.pins x.σ.pst x.σ.inl (fvxR A x) ci ci.cv.name) x.σ
  | none => .error .exhausted

/-- **`of_list_gate(rdi = k)`**, the DECL record `k` a definition named `String.ofList` or `Char.ofNat`. -/
def ofListGateA : Contract (AArgsR A RecK) :=
  amCR A
    { regs := fun x t => regsKR A x t ∧
        ∃ cv v h, x.a.r = .defnDecl cv v h ∧ ofListGateNamesH (fvxR A x).wk cv.name = true
      res := resU, need := calleeNeed }
    (ofListM A)

end

end ConLecheX86.F2.Prove.F9.Sg
