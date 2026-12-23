import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.AppKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store

variable [XHost]

/-- `mkVC2` with T_APP's limit and count kept. -/
def mkVRC2 (V : Tables2) (need : Store → StoreImg2 → MachineData → Prop)
    (model : Store → MachineData → Option (Handle × Store)) (fw : List Nat := [])
    (E : MachineData → SepProp := fun _ => emp) (eacc : MachineData → Prop := fun _ => True) :
    Contract (MkArgs2 V) :=
  { mkVC2 V need model fw E eacc with
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
      ⌜model x.st t = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
        V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
        (∀ w ∈ fw, Fresh02 x.img img' s.regs.rax.toBitVec.toNat w) ∧
        (Store.PadsOK2 x.st x.img.us → Store.PadsOK2 st' img'.us) ∧ AppKeep x.img img'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ E t) }

/-- `st_mk_nstr(p, s)`. -/
def mkNStrVRC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVRC2 V (fun st _ t => (st.decodeN t.regs.rdi.toBitVec.toNat).isSome ∧ (st.decodeS t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkNStr2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]

/-- `st_mk_nnum(p, k)`. -/
def mkNNumVRC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVRC2 V (fun st _ t => (st.decodeN t.regs.rdi.toBitVec.toNat).isSome)
    (fun st t => st.mkNNum2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]

/-- `st_mk_const(n, us)`. -/
def mkConstVRC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVRC2 V (fun st img t => DeclWordOK2 st img.us ∧ (st.decodeN t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeLs t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkConst2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2, 3]

/-- `st_intern_str(bytes, len)` for the string `x`. -/
def internStrVRC (V : Tables2) (x : String) : Contract (MkArgs2 V) :=
  mkVRC2 V (fun _ _ t => t.regs.rsi.toBitVec.toNat = ((utf8Bytes x).map UInt8.toBitVec).length)
    (fun st _ => st.internSC2 x) []
    (fun t => t.regs.rdi.toBitVec ↦ᵣ ((utf8Bytes x).map UInt8.toBitVec))
    (fun t => RdOK t.regs.rdi.toBitVec ((utf8Bytes x).map UInt8.toBitVec).length)

end ConLecheX86.F2.Prove.Store
