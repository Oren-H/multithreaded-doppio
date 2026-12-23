import ConLecheX86.F2.Prove.F7.WcR1Aux
import ConLecheX86.F2.Prove.F7.WhnfMeets2
import ConLecheX86.Prove.F7.WcR1EAux
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
namespace EntryAux

open_if_ns ConLecheX86.Prove.F7.WhnfCore.EntryAux
open_if_ns ConLecheX86.F2.Prove.F7

/-- The entry's tag tests (not `app` 5, `proj` 11, `letE` 8, `bvar` 1): the model's easy kind. -/
theorem easy_of_tags {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e)
    (h5 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 5#32) = false)
    (h11 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 11#32) = false)
    (h8 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 8#32) = false)
    (h1 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 1#32) = false) :
    easyN e = true := by
  rw [ConLecheX86.F2.Prove.F7.Whnf.tag_val har hv] at h5 h11 h8 h1
  cases e <;> simp [tagOf, easyN] at h5 h11 h8 h1 ⊢

end EntryAux
end ConLecheX86.F2.Prove.F7.WhnfCore
