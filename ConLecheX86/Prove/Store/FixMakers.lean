import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.GenAcc
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.F1.ValBase
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

variable [XHost]

def GenMadePost (m : Option (Handle × Store)) (img : StoreImg) (g : GenImg) (fw : List Nat)
    (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ g' : GenImg,
    ⌜m = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK st' img' ∧ GenOK st' g' ∧ PayloadOK st' img'.ws ∧
      Grow img img' ∧ g'.base = g.base ∧ g'.lg = g.lg ∧
      (∀ w ∈ fw, Fresh0 img img' s.regs.rax.toBitVec.toNat w)⌝ ∗
    (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g')

/-- The end of every store maker: the checker's one give-up form, at `cl_exhausted`, with the caller's
`rsp`. -/
def MakerEnds (t : MachineData) (a : Int64) (s : MachineData) : Prop :=
  ConLecheX86.Prove.F1.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.rsp = t.regs.rsp

/-- A maker's end from the facts the region proofs hold at the jump to `cl_exhausted`. -/
theorem MakerEnds.of_exh {t s : MachineData} (hsp : s.regs.rsp = t.regs.rsp) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hkept : Kept t s) :
    MakerEnds t (Kraken.Labels.label! "cl_exhausted") s :=
  ⟨⟨Or.inr (Or.inr rfl), h14, h15, hdf, hkept⟩, rfl, hsp⟩

/-- The images every T_GEN maker needs: the store, T_GEN, the payload words. -/
def GenImgsOK (st : Store) (img : StoreImg) (g : GenImg) : Prop :=
  StoreImgOK st img ∧ GenOK st g ∧ PayloadOK st img.ws

/-- The declaration word of every live name node (word 2's low half: `0` = not installed), as M1's `declOf`
says: `st_mk_proj` (and `st_mk_const`) test it with `cmpl $0, 16(%r15,%rdi,8)`. An environment fact. -/
def DeclWordOK (st : Store) (ws : List (BitVec 64)) : Prop :=
  ∀ h : Handle, (st.decodeN h).isSome → ((ws.getD (h + 2) 0#64).toNat % 2 ^ 32 = 0 ↔ st.declOf h = 0)

/-! ## Makers of one level or name node, tail-jumping to `st_gen_fix` -/

namespace MkLSucc

end MkLSucc

namespace MkLMax

end MkLMax

namespace MkLIMax

end MkLIMax

namespace MkLParam

end MkLParam

namespace MkNStr

end MkNStr

namespace MkNNum

end MkNNum

/-! ## The level-list maker, tail-jumping to `st_gen_var` -/

namespace MkLList
structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  /-- The caller's `k` cells of 32-bit level handles at `rdi`. -/
  hs : List (BitVec 32)

end MkLList

/-! ## The two makers with their own probe loop -/

namespace MkLet

end MkLet

namespace MkProj

end MkProj

end ConLecheX86.Prove.Store
