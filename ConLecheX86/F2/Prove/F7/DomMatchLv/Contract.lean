import ConLecheX86.Hand.Prove.F7.DomMatch.Fits
import ConLecheX86.Hand.Prove.F7.DomMatch.Go
import ConLecheX86.F2.Prove.F5c.Contracts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC Fits)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

/-! ## The model -/

/-- `u` with `us` put in for `ks` is `v`. -/
def lvlMatch (st : Store) (ks us : List Handle) (u v : Handle) : Bool :=
  if !st.hasLP u then u == v else
  match st.viewL? u with
  | some (.param n) => (lpLookupS ks us n).getD u == v
  | some (.succ a) =>
    if a < u then match st.viewL? v with
      | some (.succ a') => lvlMatch st ks us a a'
      | _ => false
    else false
  | some (.max a b) =>
    if a < u then if b < u then match st.viewL? v with
      | some (.max a' b') => lvlMatch st ks us a a' && lvlMatch st ks us b b'
      | _ => false
    else false else false
  | some (.imax a b) =>
    if a < u then if b < u then match st.viewL? v with
      | some (.imax a' b') => lvlMatch st ks us a a' && lvlMatch st ks us b b'
      | _ => false
    else false else false
  | _ => false
termination_by u

/-- Two lists of levels, one by one. -/
def lvlsMatch (st : Store) (ks us : List Handle) : List Handle → List Handle → Bool
  | [], [] => true
  | u :: l, v :: l' => lvlMatch st ks us u v && lvlsMatch st ks us l l'
  | _, _ => false

/-- **The match of a term whose levels are still to come.** -/
def domMatchLv (st : Store) (ks us : List Handle) (args : Array Handle) (n k : Nat) (h : Handle) (d : Nat) (t : Handle) : Bool :=
  if !st.hasLP h then domMatchGo st args n k h d t else
  match st.viewE? h with
  | some (.sort u) => match st.viewE? t with
    | some (.sort v) => lvlMatch st ks us u v
    | _ => false
  | some (.const c l) => match st.viewE? t with
    | some (.const c' l') => c == c' && (match st.viewLs? l, st.viewLs? l' with
        | some a, some b => lvlsMatch st ks us a b
        | _, _ => false)
    | _ => false
  | some (.app f a) =>
    if f < h then if a < h then match st.viewE? t with
      | some (.app f' a') => domMatchLv st ks us args n k a d a' && domMatchLv st ks us args n k f d f'
      | _ => false
    else false else false
  | some (.lam ty b) =>
    if ty < h then if b < h then match st.viewE? t with
      | some (.lam ty' b') => domMatchLv st ks us args n k ty d ty' && decide (d + 1 < satLbr) && domMatchLv st ks us args n k b (d + 1) b'
      | _ => false
    else false else false
  | some (.forallE ty b) =>
    if ty < h then if b < h then match st.viewE? t with
      | some (.forallE ty' b') => domMatchLv st ks us args n k ty d ty' && decide (d + 1 < satLbr) && domMatchLv st ks us args n k b (d + 1) b'
      | _ => false
    else false else false
  | _ => false
termination_by h

/-! ## The contracts -/

/-- The ghost of a call: `dom_match_go`'s, and the two lists. -/
structure LvA extends GoA where
  L : LPLists

def ListsOK (x : LvA) (t : MachineData) (n : Nat) : Prop :=
  1 ≤ n ∧ x.L.ksL.length = n ∧ x.L.vsL.length = n ∧ ConLecheX86.F2.Prove.F5c.LPLists.OK x.L x.st x.img n ∧
    (∃ q, x.L.ks = .ext (q + 1) ∧ u32Of x.L.xws q = n) ∧ (∃ q, x.L.vs = .arena q) ∧
    t.regs.rbx.toBitVec = x.L.ks.addr t.regs.r15.toBitVec x.L.xb ∧ t.regs.r12.toBitVec = x.L.vs.addr t.regs.r15.toBitVec x.L.xb

variable [XHost]

/-- **The contract of `lvl_match(rdi u, rsi v)`.** -/
def lvlC : Contract LvA where
  pre x t := GoCells x.toGoA t ∗ x.L.cells
  args x t := StoreImgOK2 x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧ (∃ n, ListsOK x t n) ∧
    (x.st.decodeL t.regs.rdi.toBitVec.toNat).isSome ∧ (x.st.decodeL t.regs.rsi.toBitVec.toNat).isSome
  post x t _ := GoCells x.toGoA t ∗ x.L.cells
  res x t s := s.regs.rax.toBitVec.toNat = (lvlMatch x.st x.L.ksL x.L.vsL t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat).toNat ∧
    s.regs.rdx = t.regs.rdx ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x t := goC.acc x.toGoA t ∧ x.L.acc

/-- **The contract of `dom_match_lv(rdi t, rsi s, rdx d)`**, the pins `r10 = top`, `r11 = n` as in `dom_match_go`'s; the term fits the range at `d`, whose
entries are closed (`Fits`). -/
def dmLvC : Contract LvA where
  pre x t := GoCells x.toGoA t ∗ x.L.cells
  args x t := goC.args x.toGoA t ∧ (∃ n, ListsOK x t n) ∧ Fits x.toGoA t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat
  post x t _ := GoCells x.toGoA t ∗ x.L.cells
  res x t s := s.regs.rax.toBitVec.toNat = (domMatchLv x.st x.L.ksL x.L.vsL x.args x.cs.length x.cs.length t.regs.rdi.toBitVec.toNat
      t.regs.rdx.toBitVec.toNat t.regs.rsi.toBitVec.toNat).toNat ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x t := goC.acc x.toGoA t ∧ x.L.acc

end ConLecheX86.F2.Prove.F7.DomMatchLv
