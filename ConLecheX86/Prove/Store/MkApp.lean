import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import AsmRead

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.MkApp

/-- The ghost values of a call: the abstract store, its machine image, the two children. -/
structure Args where
  st : Store
  img : StoreImg
  f : Nat
  a : Nat

variable [XHost]

/-- The contract of `st_mk_app`. -/
def mkAppC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  args x t := StoreImgOK x.st x.img ∧ (x.st.decodeE x.f).isSome ∧ (x.st.decodeE x.a).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.f ∧ t.regs.rsi.toBitVec.toNat = x.a
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg,
    ⌜x.st.mkApp x.f x.a = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK st' img' ∧ Grow x.img img' ∧
      Fresh0 x.img img' s.regs.rax.toBitVec.toNat 2⌝ ∗
      StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img'
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.rsp = t.regs.rsp ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img

/-- The key of the call: word 1 of the node `app f a`. -/
abbrev Args.k (x : Args) : BitVec 64 := pack x.f x.a
/-- The slot the probe is at after `d` steps. -/
abbrev Args.slotAt (x : Args) (d : Nat) : Nat := x.img.tapp.walk (x.img.tapp.home x.k) d

/-! ## Word indices and values in the forms the stepper leaves -/

/-- A decodable child lies inside the arena and below `2^32`. -/
theorem kid_facts {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Nat}
    (hd : (st.decodeE h).isSome) : h < img.ws.length ∧ h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  have h4 := hok.arena.len
  omega

end ConLecheX86.Prove.Store.MkApp
