import ConLecheX86.F2.Prove.F9.PinCrecSpec
import ConLecheX86.Prove.F9.PinsB.Forms

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.PinCrec (CK CrecA crecModel)
open ConLecheX86.Prove.F9.PinsB (CvA LList)
open ConLecheX86.F2.Prove.F9.PinsB (PSig CArgs cvSig pC)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## `pin_crec_ok` over a pin record of any kind -/

namespace ConLecheX86.F2.Prove.F9.PinsB.CrecV

open ConLecheX86.Prove.F9.PinsB.CrecV (cvG cvG_of_recG CrecVA crecModelV)

variable [XHost]

/-- The signature: `PinCrec.sig` with `cvG gH b = some pin` in place of `recG gH b = some ci`. -/
def sigV : PSig CrecVA where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.n ∧ x.st.decodeN a.n = some a.N ∧
    t.regs.rsi.toBitVec = x.S + BitVec.ofNat 64 (8192 + 4 * a.b) ∧ (cvG gH a.b = some a.pin ∧ a.pin.type.hasFvar = false) ∧
    t.regs.rdx.toBitVec = BitVec.ofNat 64 a.k.code ∧
    t.regs.rcx.toBitVec = BitVec.ofNat 64 (a.nP + 2 ^ 32 * a.nF) ∧ a.nP < 2 ^ 32 ∧ a.nF < 2 ^ 32
  need := 32

/-- **The contract of `pin_crec_ok` over a pin record of any kind**: `rax` = `crecModelV st V a`. -/
def pinCrecVC : Contract (CArgs CrecVA) := pC sigV (fun x a => some (crecModelV x.st x.V a))

theorem meets_pinCrecC {e : Int64} (h : pinCrecVC.Meets 0 e) : ConLecheX86.F2.Prove.F9.PinCrec.pinCrecC.Meets 0 e := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, ⟨hdi, hdN, hsi, hrec, hdx, hcx, hP, hF⟩, hrep, hneed⟩ := hargs
  let a' : CrecVA := ⟨x.a.n, x.a.N, x.a.b, x.a.ci.toConstantVal, x.a.k, x.a.nP, x.a.nF⟩
  have hm : crecModelV x.x.st x.x.V a' = crecModel x.x.st x.x.V x.a := rfl
  refine eventually_weaken _ _ _ _ ?_ (h ⟨x.x, a'⟩ R ra t hcall
    ⟨h14, h15, ⟨hdi, hdN, hsi, ⟨cvG_of_recG hrec.1, hrec.2⟩, hdx, hcx, hP, hF⟩, hrep, hneed⟩ hacc hstk)
  rintro st (⟨hpc, hret, hk, ⟨b, hb, hres⟩⟩ | hend)
  · refine Or.inl ⟨hpc, hret, hk, ⟨b, ?_, hres⟩⟩
    show some (crecModel x.x.st x.x.V x.a) = some b
    rw [← hm]; exact hb
  · exact Or.inr hend

end ConLecheX86.F2.Prove.F9.PinsB.CrecV

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShape

variable [XHost]

/-- **The contract of `lit_shape_ok`**: `rax` = M4a's `litShapeOkH st cv` (1 or 0); 32 bytes of stack below the
entry's `rsp` (the 24-byte map block handed to `pin_eqe` and `pin_eqe`'s return cell). -/
def litShapeC : Contract (CArgs CvA) := pC (cvSig 32) (fun x a => litShapeOkH x.st a.cv)

end ConLecheX86.F2.Prove.F9.PinsB.LitShape

namespace ConLecheX86.F2.Prove.F9.PinsB.StdAxiom

variable [XHost]

/-- **The contract of `std_axiom_ok`**: `rax` = `stdAxiomOkH st V cv` (1 or 0). `need` = 64: three pushes and a
call's return cell (32), and `pin_crec_ok`'s own 32 below its entry (`env_find` needs none; `pin_cv_ok` is a tail
jump at the entry's `rsp`). -/
def stdAxiomC : Contract (CArgs CvA) := pC (cvSig 64) (fun x a => some (stdAxiomOkH x.st x.V a.cv))

end ConLecheX86.F2.Prove.F9.PinsB.StdAxiom

namespace ConLecheX86.F2.Prove.F9.PinsB.TrustCompiler

variable [XHost]

/-- **The contract of `trust_compiler_ok`**: `rax` = `trustCompilerOkH st V cv` (1 or 0). `need` = 64: the three
pushes (24 bytes), `pin_crec_ok`'s return cell (8) and its own `need` (32); the tail jump to `pin_cv_ok` is made at
the entry's `rsp` and needs no stack. -/
def trustCompilerC : Contract (CArgs CvA) := pC (cvSig 64) (fun x a => some (trustCompilerOkH x.st x.V a.cv))

end ConLecheX86.F2.Prove.F9.PinsB.TrustCompiler

namespace ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx

variable [XHost]

/-- **The contract of `of_reduce_ax_ok`**: `rax` = `ofReduceAxOkH st V cv` (1 or 0). `need` = 80: the four pushes
and the pad (40 bytes), a callee's return cell (8) and `pin_crec_ok`'s own `need` (32; `env_find`'s is 0); the tail
jump to `pin_cv_ok` is made at the entry's `rsp` and needs no stack. -/
def ofReduceAxC : Contract (CArgs CvA) := pC (cvSig 80) (fun x a => some (ofReduceAxOkH x.st x.V a.cv))

end ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx

namespace ConLecheX86.F2.Prove.F9.PinsB.QuotPin

open ConLecheX86.Prove.F9.PinsB.QuotPin (QK)

/-- **The signature of the quotient checks** `(rdi = k, rsi = name, rdx = lps, rcx = type)`: `quot_lifted`,
`quot_pin_hit`, `quot_form_ok` (`k` = `QuotKind.slot`: type 0, ctor 1, lift 2, ind 3, sound 4; the code exits to
`cl_exhausted` on `k > 4`, which no `QuotKind` is). -/
def qkSig [XHost] (need : Nat) : PSig QK where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.k.slot ∧ t.regs.rsi.toBitVec.toNat = a.cv.name ∧
    t.regs.rdx.toBitVec = a.L.addr ∧ t.regs.rcx.toBitVec.toNat = a.cv.type ∧ CvA.ok x.st ⟨a.L, a.cv⟩
  xcells a := a.L.cells
  xacc a := a.L.acc
  need := need

variable [XHost]

/-- **The contract of `quot_lifted`**: `rax` = `quotLiftedH st k cv`. `need` = 64: the tail jumps to `quot_hit_at`
are made at the entry's `rsp` (`hitC`'s `need`). -/
def liftedC : Contract (CArgs QK) := pC (qkSig 64) (fun x a => quotLiftedH x.st a.k a.cv)

/-- **The contract of `quot_pin_hit`**: `rax` = `quotPinHitH st k cv`. `need` = 112: its frame (four pushes and a
pad, 40 bytes), the call's return cell (8) and `quot_lifted`'s 64; the tail jump to `quot_hit_at` is made at the
entry's `rsp`. -/
def pinHitC : Contract (CArgs QK) := pC (qkSig 112) (fun x a => quotPinHitH x.st a.k a.cv)

/-- **The contract of `quot_form_ok`**: `rax` = `quotFormOkH st V k cv`. `need` = 128: its frame (four pushes and
the 24-byte map block, 56 bytes), a call's return cell (8) and `quot_lifted`'s 64 (`env_find`'s is 0; `pin_eqe`'s
frames are in the stack area, guarded at its entry). -/
def formC : Contract (CArgs QK) := pC (qkSig 128) (fun x a => quotFormOkH x.st x.V a.k a.cv)

end ConLecheX86.F2.Prove.F9.PinsB.QuotPin
