import ConLecheX86.Prove.Lvl.LvlC
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.M3c.Iface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.Prove.Lvl.EquivN

open ConLecheX86.Prove.Lvl.LvlC

/-- One slot of T12 against the model's cell. -/
def SlotRel : Option ((Handle × Handle) × Bool) → BitVec 64 → BitVec 64 → Prop
  | none, w0, _ => w0 = 0#64
  | some ((a, b), r), w0, w1 => 1 ≤ a ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ w0 = keyW a b ∧ w1 = BitVec.ofNat 64 (1 + r.toNat)

/-- **The machine's T12 EQUALS the model's `leqvC`** (the table's size is the model's `sideLog`). -/
structure LeqvRel (σ : RState) (t : DImg) : Prop where
  lg : t.lg = σ.sideLog
  slot : ∀ i, i < t.cap → SlotRel σ.leqvC[i]? (t.w0 i) (t.w1 i)
  big : ∀ i, t.cap ≤ i → σ.leqvC[i]? = none

/-- The ghost values: `LvlC`'s and T12's image. -/
structure TArgs (V : Tables) extends LArgs V where
  tab : DImg

/-- T12's cells at `S` (R0 `S_LEQV_BASE` 912, `S_LEQV_MASK` 624, `S_LEQV_SHIFT` 632). -/
abbrev TCells (S : BitVec 64) (t : DImg) : SepProp := DCells S 912#64 624#64 632#64 t

/-- **What a call with T12 leaves besides its value** (`LPost` with `leqvC` free to change, T12's place and size
kept). -/
structure LPostT (V : Tables) (S : BitVec 64) (σ σ' : RState) (img img' : StoreImg) (vi' : V.Img)
    (t t' : DImg) : Prop where
  imgOK : StoreImgOK σ'.store img'
  tabs : V.ok σ'.store img' vi'
  tacc : V.acc S vi'
  ls : LsRel σ' img'.ws
  grow : LGrow σ'.store img img'
  ext : σ.store.Ext σ'.store
  only : σ' = { σ with store := σ'.store, lsimp := σ'.lsimp, leqvC := σ'.leqvC }
  tok : DOK t'
  trel : LeqvRel σ' t'
  tgeom : t'.base = t.base ∧ t'.lg = t.lg
  fresh : ∀ (h : Handle) (ent : Entry), σ'.store.nodes[h]? = some ent → σ.store.nodes[h]? = none →
    ∀ w ∈ ConLecheX86.Prove.F7.cacheWords ent.node, img'.ws.getD (h + w) 0#64 = 0#64 ∨
      (w = 2 ∧ IsL σ'.store h ∧ hi32 (img'.ws.getD (h + 2) 0#64) = 0)
  decl : σ'.store.decl = σ.store.decl
  natRes : σ'.store.natRes = σ.store.natRes
  strRes : σ'.store.strRes = σ.store.strRes
  /-- The R clause of the step (`LvlC.LPost.rbits`). -/
  rbits : ConLecheX86.Prove.View.StoreStepR σ.store σ'.store

variable [XHost]

/-- **The contract form with T12**: `LvlC.lvC` and the table. -/
def lvTC (V : Tables) (need : Nat) (ok : TArgs V → MachineData → Prop) {α : Type} (run : MachineData → RM α)
    (res : MachineData → RState → RState → α → MachineData → Prop) : Contract (TArgs V) where
  pre x t := LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi x.lim ∗ TCells t.regs.r14.toBitVec x.tab ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := StoreImgOK x.σ.store x.img ∧ V.ok x.σ.store x.img x.vi ∧ LsRel x.σ x.img.ws ∧
    DOK x.tab ∧ LeqvRel x.σ x.tab ∧
    x.lo.toNat + cSlack ≤ x.lim.toNat ∧ x.lo.toNat + need ≤ t.regs.rsp.toBitVec.toNat ∧ ok x t
  post x t s := ∃∗ σ' : RState, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, ∃∗ tab' : DImg,
    ⌜∃ v, run t x.σ = .ok (v, σ') ∧ res t x.σ σ' v s ∧
      LPostT V t.regs.r14.toBitVec x.σ σ' x.img img' vi' x.tab tab'⌝ ∗
    (LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗ TCells t.regs.r14.toBitVec tab' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.tab.base (16 * x.tab.cap) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- **`lvl_equiv(edi u, esi v) -> eax`** natively: `isEquivLH u v`, `rax` its code. Unguarded: 48 bytes. -/
def equivNC (V : Tables) : Contract (TArgs V) :=
  lvTC V 48 (fun x t => LArg x.σ t.regs.rdi.toBitVec ∧ LArg x.σ t.regs.rsi.toBitVec)
    (fun t => isEquivLH t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
    (fun _ _ _ o s => s.regs.rax.toBitVec.toNat = ocode o)

/-- **`lvl_equiv_list(edi us, esi vs) -> eax`** natively: `M3c.isEquivLsH us vs`, `rax` its code. Unguarded:
96 bytes. -/
def equivListNC (V : Tables) : Contract (TArgs V) :=
  lvTC V 96 (fun x t => t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧
      (x.σ.store.decodeLs t.regs.rdi.toBitVec.toNat).isSome ∧ (x.σ.store.decodeLs t.regs.rsi.toBitVec.toNat).isSome)
    (fun t => M3c.isEquivLsH t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
    (fun _ _ _ o s => s.regs.rax.toBitVec.toNat = ocode o)

end ConLecheX86.Prove.Lvl.EquivN
