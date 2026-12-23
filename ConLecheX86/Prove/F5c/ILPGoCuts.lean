import ConLecheX86.Prove.F5c.CalleesC
import ConLecheX86.Prove.F5c.LPModel
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.Walk.LiftGoFacts
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)

namespace ConLecheX86.Prove.F5c.ILPGo

open ConLecheX86.Prove.F5c

variable [XHost]

/-- The ghost state after a part of the walk: the store, its image, the other tables' image, the T14 area. -/
structure LS (V : Tables) where
  st : Store
  img : StoreImg
  vi : V.Img
  ws : List (BitVec 64)

/-- The seven words below the entry's return cell (top first). -/
def Frame7 (t : MachineData) (a1 a2 a3 w3 w2 w1 w0 : BitVec 64) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ a1) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ a2) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ a3) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w3) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w2) ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ w1) ∗
    ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w0)

/-- The const arm's level buffer: its base (the loop's stack pointer) for `need` bytes. -/
def bufAt (t : MachineData) (need : Nat) : BitVec 64 := t.regs.rsp.toBitVec - 56#64 - BitVec.ofNat 64 need

inductive Cut (V : Tables)
  | entry
  | miss (a1 a2 a3 w3 w2 w1 w0 : BitVec 64)
  | app (f a : Nat) (w0 w1 w2 w3 : BitVec 64)
  | appF (f a : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | appA (f a f' : Nat) (st1 : Store) (ls : LS V) (w1 w2 w3 : BitVec 64)
  | const (n vs : Nat) (w0 w1 w2 w3 : BitVec 64)
  | constLoop (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V)
  | constMk (n vs vs' : Nat) (ls : LS V) (w2 w3 : BitVec 64)
  | sort (u : Nat) (w0 w1 w2 w3 : BitVec 64)
  | bin (ty b : Nat) (w0 w1 w2 w3 : BitVec 64)
  | binT (ty b : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | binB (ty b ty' : Nat) (st1 : Store) (ls : LS V) (w1 w2 w3 : BitVec 64)
  | fvar (idx ty : Nat) (w0 w1 w2 w3 : BitVec 64)
  | fvarT (idx ty : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | lett (ty v b : Nat) (w0 w1 w2 w3 : BitVec 64)
  | letT (ty v b : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | letV (ty v b ty' : Nat) (st1 : Store) (ls : LS V) (w1 w2 w3 : BitVec 64)
  | letB (ty v b ty' v' : Nat) (st1 st2 : Store) (ls : LS V) (w2 w3 : BitVec 64)
  | proj (sn i e : Nat) (w0 w1 w2 w3 : BitVec 64)
  | projE (sn i e : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)
  | out (r : Nat) (ls : LS V) (w0 w1 w2 w3 : BitVec 64)

/-- A binder node at `h`: `lam` or `forallE`. -/
def IsBin (st : Store) (h ty b : Nat) : Prop :=
  st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)

/-! ## The function's ends -/

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

end ConLecheX86.Prove.F5c.ILPGo
