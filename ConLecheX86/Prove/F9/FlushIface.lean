import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.DeclIface

open Kraken.X64

open X86WP.Heap X86WP.Mech
open X86WP (XHost)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclImg)

namespace ConLecheX86.Prove.F9.Flush

open ConLecheX86.Prove.F9.Decl (Iface Cells StackCells AccD DeclShape room)

/-! ## The boundary words -/

/-- **The eleven words of the boundary test**, in the text's read order (`drv_fold.s`, after `callq decl_step`):
S_SMALL (S+2184), S_ARENA_TOP (S+72) / S_SCR_MARK (S+2056), and the count / mark of T_APP (S+152 / S+2064),
T_LAM (S+216 / S+2072), T_PI (S+280 / S+2080), T_GEN (S+344 / S+2088). -/
structure BndW where
  small : BitVec 64
  atop : BitVec 64
  smark : BitVec 64
  capp : BitVec 64
  mapp : BitVec 64
  clam : BitVec 64
  mlam : BitVec 64
  cpi : BitVec 64
  mpi : BitVec 64
  cgen : BitVec 64
  mgen : BitVec 64

/-- The cells of the eleven words at the state block `S`. -/
def BndCells (S : BitVec 64) (w : BndW) : SepProp :=
  ((S + 2184#64) ↦₆₄ w.small) ∗ ((S + 72#64) ↦₆₄ w.atop) ∗ ((S + 2056#64) ↦₆₄ w.smark) ∗
    ((S + 152#64) ↦₆₄ w.capp) ∗ ((S + 2064#64) ↦₆₄ w.mapp) ∗ ((S + 216#64) ↦₆₄ w.clam) ∗
    ((S + 2072#64) ↦₆₄ w.mlam) ∗ ((S + 280#64) ↦₆₄ w.cpi) ∗ ((S + 2080#64) ↦₆₄ w.mpi) ∗
    ((S + 344#64) ↦₆₄ w.cgen) ∗ ((S + 2088#64) ↦₆₄ w.mgen)

/-- **The boundary test is false**: the arena top is at most the scratch mark and each table's count at most
its mark (unsigned, as the text's `ja` reads them). -/
def BndClear (w : BndW) : Prop :=
  w.atop.toNat ≤ w.smark.toNat ∧ w.capp.toNat ≤ w.mapp.toNat ∧ w.clam.toNat ≤ w.mlam.toNat ∧
    w.cpi.toNat ≤ w.mpi.toNat ∧ w.cgen.toNat ≤ w.mgen.toNat

/-! ## The flush interface and `cap_flush`'s contract -/

/-- **The flush over the declaration level's interface `I`**: the model's flush and the boundary words of the
view. -/
structure FlushI (I : Iface) where
  /-- The model's flush, on (state, layout) pairs (M2/M3k's `KOK.flush` gives it). -/
  Fl : I.P.St → I.G → I.P.St → I.G → Prop
  /-- **A record live in the persistent tier**. A flush drops the scratch nodes, so "every live record stays live" is false at the whole
  view (a record with a scratch handle is live before a flush and not after); the fold needs liveness only for
  the front's records, all of whose handles lie below the promotion top after `cap_tiers`. -/
  LiveF : I.P.St → I.G → I.P.Rec → Prop
  /-- It is liveness. -/
  liveF_live : ∀ s g r, LiveF s g r → I.Live s r
  /-- **A declaration step keeps it, for every record**, the step's own record `r0` among them. No record
  becomes `LiveF` by a step: every record of the fold's list is `LiveF` from the start (the caller pays
  `∀ r ∈ rs, LiveF σ0 g0 r` in `foldFC`'s args, from the front's `RecOk` and "every handle below the front's
  top", which the tier step makes the promotion top), so `r0` is `LiveF` before its own step and stays so
  after it, and the records it ADDS to the environment are those of `rs` already. -/
  liveF_step : ∀ s g s' g' r r0, LiveF s g r → ConLecheX86.Model.declStep I.P r0 s = .ok ((), s') →
    I.Grows s g s' g' → LiveF s' g' r
  /-- A flush keeps it (at the top: the decodes below the old promotion top are kept, and the top grows). -/
  liveF_flush : ∀ s g s' g' r, LiveF s g r → Fl s g s' g' → LiveF s' g' r
  /-- The eleven words of a laid-out state. -/
  bnd : BitVec 64 → BitVec 64 → I.P.St → I.G → BndW
  /-- The view without the eleven words. -/
  VB : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  /-- The view holds the eleven words. -/
  v_bnd : ∀ S B s g, I.V S B s g = (BndCells S (bnd S B s g) ∗ VB S B s g)
  small_step : ∀ S B s g s' g' r, ConLecheX86.Model.declStep I.P r s = .ok ((), s') → I.Grows s g s' g' →
    (bnd S B s' g').small = (bnd S B s g).small
  Tiled : I.P.St → I.G → Prop
  tiled_step : ∀ s g s' g' r, Tiled s g → I.Inv s g → LiveF s g r →
    ConLecheX86.Model.declStep I.P r s = .ok ((), s') →
    I.Grows s g s' g' → Tiled s' g'
  /-- A flush gives it at the new PT (at the top: `TiledTo.flush`). -/
  tiled_flush : ∀ s g s' g', Tiled s g → Fl s g s' g' → Tiled s' g'

/-- The ghost of a call of the flush or of one of its parts: the state block and arena base, the DECL image (the
cells `Cells I` hold it; the flush does not change it), the state and its layout, the stack area's lowest byte. -/
structure LArgs (I : Iface) where
  S : BitVec 64
  B : BitVec 64
  d : DeclImg
  s : I.P.St
  g : I.G
  lo : BitVec 64

variable (I : Iface)

/-- **The flush** (`cap_flush`'s contract): it returns with the model's flush done (`Fl`), the boundary test
false on the new words and the stack floor kept, or it ends in the give-up form (`cl_exhausted`: the
promotion zone full, or the test still true after the flush). Its own frame (the 8-byte pad and the parts'
return slot: 16 bytes) and the parts' lie in the stack area above `room`. -/
def flushC [XHost] (F : FlushI I) : Contract (LArgs I) where
  pre x t := Cells I x.S x.B x.d x.s x.g ∗ StackCells x.lo t
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ DeclShape x.d ∧ I.LoOK x.g x.lo ∧
    x.lo.toNat + (room + 32) ≤ t.regs.rsp.toBitVec.toNat ∧ F.Tiled x.s x.g
  post x t _ := ∃∗ p : I.P.St × I.G,
    ⌜F.Fl x.s x.g p.1 p.2 ∧ BndClear (F.bnd x.S x.B p.1 p.2) ∧ I.LoOK p.2 x.lo ∧ F.Tiled p.1 p.2⌝ ∗
      (Cells I x.S x.B x.d p.1 p.2 ∗ StackCells x.lo t)
  ends _ t a s := GiveUpAt t a s
  acc x t := AccD I x.S x.B x.d ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- A view of a stage of the flush: what the work region holds between two parts. -/
abbrev StageV := BitVec 64 → BitVec 64 → DeclImg → I.P.St → I.G → SepProp

/-- **One part of the flush** from the stage view `Vin` to `Vout` with the model step `Step`: it returns with
`Step s g s' g'` and the stack floor kept, the work region in `Vout`, or it ends in the give-up form. Its frame
and its callees' lie in the stack area above `room + 16` (what `cap_flush` hands on of `flushC`'s room). For
`cap_zero_side` the 16 is exact, with no slack: it writes 8 bytes of pad and one callee's 8-byte
return cell below its entry `rsp`, and its callees use nothing beyond their return cells; a push added to that
text needs this constant raised with it. -/
def partC [XHost] (Vin Vout : StageV I) (Step : I.P.St → I.G → I.P.St → I.G → Prop) : Contract (LArgs I) where
  pre x t := Vin x.S x.B x.d x.s x.g ∗ StackCells x.lo t
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ I.LoOK x.g x.lo ∧
    x.lo.toNat + (room + 16) ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := ∃∗ p : I.P.St × I.G, ⌜Step x.s x.g p.1 p.2 ∧ I.LoOK p.2 x.lo⌝ ∗
    (Vout x.S x.B x.d p.1 p.2 ∗ StackCells x.lo t)
  ends _ t a s := GiveUpAt t a s
  acc x t := AccD I x.S x.B x.d ∧ StackArea x.lo t.regs.rsp.toBitVec

def CellsT (F : FlushI I) : StageV I := fun S B d s g => ⌜F.Tiled s g⌝ ∗ Cells I S B d s g

/-- **The parts of a flush `F`**: the three views between them, their four model steps (step 0 the BVAR sweep,
step 1 the rehash, step 2 the promotion, steps 3-5 the side tables, walk stamp, pins and arena reset), and the
law that the four in order are the model's flush. -/
structure Parts (F : FlushI I) where
  M1 : StageV I
  M2 : StageV I
  M3 : StageV I
  sweep : I.P.St → I.G → I.P.St → I.G → Prop
  rehash : I.P.St → I.G → I.P.St → I.G → Prop
  promote : I.P.St → I.G → I.P.St → I.G → Prop
  zero : I.P.St → I.G → I.P.St → I.G → Prop
  comp : ∀ s g s1 g1 s2 g2 s3 g3 s' g', sweep s g s1 g1 → rehash s1 g1 s2 g2 → promote s2 g2 s3 g3 →
    zero s3 g3 s' g' → F.Fl s g s' g'

structure Callees [XHost] (F : FlushI I) (Q : Parts I F) : Prop where
  sweep : (partC I (CellsT I F) Q.M1 Q.sweep).Meets 0 (Kraken.Labels.label! "cap_bvar_sweep")
  rehash : (partC I Q.M1 Q.M2 Q.rehash).Meets 0 (Kraken.Labels.label! "cap_rehash")
  promote : (partC I Q.M2 Q.M3 Q.promote).Meets 0 (Kraken.Labels.label! "cap_promote")
  zero : (partC I Q.M3 (Cells I) Q.zero).Meets 0 (Kraken.Labels.label! "cap_zero_side")

end ConLecheX86.Prove.F9.Flush
