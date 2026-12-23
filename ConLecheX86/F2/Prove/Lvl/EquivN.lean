import ConLecheX86.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Lvl.LvlC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.Lvl.EquivN

open ConLecheX86.Prove.Lvl.LvlC (IsL hi32 cSlack LArg ocode)
open ConLecheX86.Prove.Lvl.EquivN (SlotRel LeqvRel TCells)
open ConLecheX86.F2.Prove.Lvl.LvlC

/-- The ghost values: `LvlC`'s and T12's image. -/
structure TArgs (V : Tables2) extends LArgs V where
  tab : DImg

structure LPostT (V : Tables2) (S : BitVec 64) (σ σ' : RState) (img img' : StoreImg2) (vi' : V.Img)
    (t t' : DImg) : Prop where
  imgOK : StoreImgOK2 σ'.store img'
  tabs : V.ok σ'.store img' vi'
  tacc : V.acc S vi'
  ls : LsRel σ' img'.us
  grow : LGrow σ'.store img img'
  ext : σ.store.Ext σ'.store
  only : σ' = { σ with store := σ'.store, lsimp := σ'.lsimp, leqvC := σ'.leqvC }
  tok : DOK t'
  trel : LeqvRel σ' t'
  tgeom : t'.base = t.base ∧ t'.lg = t.lg
  fresh : ∀ (h : Handle) (ent : Entry), σ'.store.nodes[h]? = some ent → σ.store.nodes[h]? = none →
    ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 ent.node, u64At img'.us (h + 2 * w) = 0#64 ∨
      (w = 2 ∧ IsL σ'.store h ∧ img'.us.getD (h + 5) 0#32 = 0#32)
  decl : σ'.store.decl = σ.store.decl
  natRes : σ'.store.natRes = σ.store.natRes
  strRes : σ'.store.strRes = σ.store.strRes
  /-- The R clause of the step (`LvlC.LPost.rbits`). -/
  rbits : ConLecheX86.Prove.View.StoreStepR σ.store σ'.store

variable [XHost]

def lvTC (V : Tables2) (need : Nat) (ok : TArgs V → MachineData → Prop) {α : Type} (run : MachineData → RM α)
    (res : MachineData → RState → RState → α → MachineData → Prop) : Contract (TArgs V) where
  pre x t := LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi x.lim ∗ TCells t.regs.r14.toBitVec x.tab ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := StoreImgOK2 x.σ.store x.img ∧ V.ok x.σ.store x.img x.vi ∧ LsRel x.σ x.img.us ∧
    DOK x.tab ∧ LeqvRel x.σ x.tab ∧
    x.lo.toNat + cSlack ≤ x.lim.toNat ∧ x.lo.toNat + need ≤ t.regs.rsp.toBitVec.toNat ∧ ok x t
  post x t s := ∃∗ σ' : RState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ tab' : DImg,
    ⌜∃ v, run t x.σ = .ok (v, σ') ∧ res t x.σ σ' v s ∧
      LPostT V t.regs.r14.toBitVec x.σ σ' x.img img' vi' x.tab tab'⌝ ∗
    (LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗ TCells t.regs.r14.toBitVec tab' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.tab.base (16 * x.tab.cap) ∧ StackArea x.lo t.regs.rsp.toBitVec

def equivNC (V : Tables2) : Contract (TArgs V) :=
  lvTC V 48 (fun x t => LArg x.σ t.regs.rdi.toBitVec ∧ LArg x.σ t.regs.rsi.toBitVec)
    (fun t => isEquivLHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
    (fun _ _ _ o s => s.regs.rax.toBitVec.toNat = ocode o)

def equivListNC (V : Tables2) : Contract (TArgs V) :=
  lvTC V 96 (fun x t => t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧
      (x.σ.store.decodeLs t.regs.rdi.toBitVec.toNat).isSome ∧ (x.σ.store.decodeLs t.regs.rsi.toBitVec.toNat).isSome)
    (fun t => M3c.isEquivLsHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
    (fun _ _ _ o s => s.regs.rax.toBitVec.toNat = ocode o)

end ConLecheX86.F2.Prove.Lvl.EquivN
