import ConLecheX86.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.Walk (MemoOK)

namespace ConLecheX86.F2.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

def ScaP (n r : Nat) (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop :=
  (st.decodeE key.toNat).isSome ∧
    ∃ m', ConLecheX86.Model.NatPins.substConstAllGoF2 n r st ∅ key.toNat = some (res.toNat, st, m')

/-- The empty-memo walk as a store function. -/
noncomputable def scaM (n r : Nat) (st : Store) (e : Nat) : Option (Handle × Store) :=
  (ConLecheX86.Model.NatPins.substConstAllGoF2 n r st ∅ e).map (fun p => (p.1, p.2.1))

/-- `subst_const_all(rdi = n, rsi = r, rdx = e)`: `subst_const0`'s arguments, `n` a decoding name and `r` a decoding
term (the memo lemmas' hypotheses), and the memo invariant of kind 15 at the call's generation. -/
def sigSCA (T : Tables2) : QSig T SC0Args where
  regs x a t := (sigSC0 T).regs x a t ∧ (x.st.decodeN a.n).isSome ∧ (x.st.decodeE a.r).isSome ∧
    MemoOK (ScaP a.n a.r x.st) kSall x.gen x.ws

variable [XHost]

/-- **`subst_const_all`** (the walk form: the equality with the empty-memo walk; the memo invariant kept at the new
store; the generation unchanged). -/
noncomputable def substConstAllC (T : Tables2) : Contract (QArgs T SC0Args) :=
  { sC (sigSCA T) (fun x a => scaM a.n a.r x.st a.e) with
    post := fun c t s => ∃∗ x' : QX T, ⌜MakeStep c.x x' ∧ QRep x' ∧ x'.gen = c.x.gen ∧
        MemoOK (ScaP c.a.n c.a.r x'.st) kSall x'.gen x'.ws ∧
        scaM c.a.n c.a.r c.x.st c.a.e = some (s.regs.rax.toBitVec.toNat, x'.st)⌝ ∗
      (QCells x' ∗ (sigSCA T).xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat)) }

end ConLecheX86.F2.Prove.F9.PinsC
