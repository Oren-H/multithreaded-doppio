import ConLecheX86.Prove.F1.PaNatVal
import ConLecheX86.F2.Prove.F1.ApplyB
import ConLecheX86.Prove.F1.ApplyB
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Prove.F1.Apply
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc)

namespace ConLecheX86.F2.Prove.F1.PaNatVal
open_if_ns ConLecheX86.Prove.F1.PaNatVal

/-- **M5's step on a `natVal` line whose decoded digit text is `ds`**, over models' `exprEntryF2`. -/
noncomputable def natEntry (p : PState) (i : Nat) (ds : List UInt8) : Except Exit PState :=
  if ConLecheX86.Prove.F1.PaNatVal.DigitsOK ds then exprEntryF2 p i (.natVal (ConLecheX86.Prove.F1.PaNatVal.dv ds))
  else .error .exhausted

variable [XHost]

open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdImg any_absorb drop3)

def fromDecVC (V : Tables2) (lr : BitVec 64) (ds : List UInt8) : Contract (MkArgs2 V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    (LitCell t.regs.r14.toBitVec lr ∗ (t.regs.rdi.toBitVec ↦ᵣ ConLecheX86.Prove.F1.PaNatVal.Bs ds))
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ LitResOK x.st lr ∧
    ConLecheX86.Prove.F1.PaNatVal.DigitsOK ds ∧ t.regs.rsi.toBitVec.toNat = ds.length
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜x.st.mkNatLitC2 (ConLecheX86.Prove.F1.PaNatVal.dv ds) = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      Fresh02 x.img img' s.regs.rax.toBitVec.toNat 2 ∧
      (ConLecheX86.Model.Store.PadsOK2 x.st x.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us)⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      (LitCell t.regs.r14.toBitVec lr ∗ (t.regs.rdi.toBitVec ↦ᵣ ConLecheX86.Prove.F1.PaNatVal.Bs ds)))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    RdOK t.regs.rdi.toBitVec ds.length

omit [XHost] in
/-- `mkNatLitC2` keeps the store's two literal flags. -/
theorem litResOK_mkNatLitC2 {st st' : Store} {n h : Nat} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.mkNatLitC2 n = some (h, st')) : LitResOK st' lr := by
  have hf : st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
    rcases ConLecheX86.Model.Store.internC2_cases (v := .e (.natLit n)) hi with
      ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
  unfold LitResOK; rw [hf.1, hf.2]; exact hl

end ConLecheX86.F2.Prove.F1.PaNatVal
