import ConLecheX86.F2.Prove.F7.ByteLitC
import ConLecheX86.F2.Prove.F7.ByteLit.Terms
import ConLecheX86.F2.Prove.F7.ByteLit.TailAt
import ConLecheX86.F2.Prove.F7.LitK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable [XHost] (V : KView)

/-- The flag of the literal of word 1 `w`: may it be read. -/
def litStoredM (w : Nat) (fe : EnvV) : RM Bool := if w < byteMark then Red.strLitH fe else Red.byteLitH fe

/-- **`lit_stored(rdi h)`**: `eax` = the flag of the literal's kind. -/
def litStoredK (nd : Nat) : Contract (KArgs V LTA) :=
  rmC V { regs := LTA.regs, res := resB, need := nd } (fun x fe _ => litStoredM x.w fe) fuelTop

/-- `rdi` = the handle of a STRING node of bytes. -/
def bytesRegs (σ : RState) (x : ConLecheX86.Prove.F7.N1) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.v ∧ (σ.store.viewB? x.v).isSome

/-- **`st_mk_bytelit(rdi t)`**: `rax` = the byte array literal over the bytes of `t`. -/
def mkByteLitK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.N1) :=
  rmC V { regs := bytesRegs, res := resH, need := nd } (fun x _ _ => mkEF2 (.strLit (x.v + byteMark))) fuelTop

/-- **`byte_lit_data(rdi t)`**: `rax` = `byteLitData` of the bytes of `t`. -/
def byteDataK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.N1) :=
  rmC V { regs := bytesRegs, res := resH, need := nd } (fun x _ _ => do Red.byteLitDataHF2 (← Red.bytesOf x.v)) fuelTop

/-! ## What the code reads in the H area -/

structure LitSlots (fe : EnvV) (st : Store) (hs : List (BitVec 32)) : Prop where
  len : 108 ≤ hs.length
  strN : (hs.getD 16 0#32).toNat = fe.wk.get .stringName
  byteN : (hs.getD 94 0#32).toNat = fe.wk.get .byteArrayName
  sizeN : (hs.getD 101 0#32).toNat = fe.wk.get .byteArraySizeName
  getN : (hs.getD 102 0#32).toNat = fe.wk.get .byteArrayGetAsNatName
  zero : ∃ us, st.node? (hs.getD 70 0#32).toNat = some (.e (.const (fe.wk.get .natZeroName) us)) ∧
    st.node? us = some (.ls [])
  string : ∀ σ : RState, σ.store = st →
    (do let si ← nameString fe; let nil ← lsNilF2; mkEF2 (.const si nil)) σ = .ok ((hs.getD 82 0#32).toNat, σ)
  byteArray : ∀ σ : RState, σ.store = st →
    (do let bi ← nameByteArray fe; let nil ← lsNilF2; mkEF2 (.const bi nil)) σ = .ok ((hs.getD 103 0#32).toNat, σ)
  terms : ∀ σ : RState, σ.store = st → ByteLit.byteTermsHF2 σ =
    .ok (((hs.getD 107 0#32).toNat, (hs.getD 106 0#32).toNat, (hs.getD 104 0#32).toNat, (hs.getD 105 0#32).toNat), σ)
  live82 : LiveE st (hs.getD 82 0#32).toNat
  live103 : LiveE st (hs.getD 103 0#32).toNat
  live104 : LiveE st (hs.getD 104 0#32).toNat
  live105 : LiveE st (hs.getD 105 0#32).toNat
  live106 : LiveE st (hs.getD 106 0#32).toNat
  live107 : LiveE st (hs.getD 107 0#32).toNat

/-- **The view gives them** at every image that stands for a model state. -/
def LitView : Prop := ∀ (fe : EnvV) (x : KImg V) (σ : RState), KRep V fe x σ → LitSlots fe σ.store x.hs

end
end ConLecheX86.F2.Prove.F7
