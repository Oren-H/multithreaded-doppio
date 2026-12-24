import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.M1.Layout
import ConLecheX86.M1.LinkIntern
import X86WP.Mech.Contract
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutMap

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout
open ConLecheX86.Prove.F0.LayoutMap

namespace ConLecheX86.Prove.F0.LayoutM

/-- T_APP, T_LAM, T_PI, T_GEN at the map's largest logs; in the small map (`quarterMark`) T_PI and T_GEN have their largest size for every file. -/
def lgAppM (M : LMap) (inl : Nat) : Nat := logOf (C_TAPP_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TAPP_MINLOG M.tappMaxLog
def lgLamM (M : LMap) (inl : Nat) : Nat := logOf (C_TLAM_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TLAM_MINLOG M.tlamMaxLog
def lgPiM (M : LMap) (inl : Nat) : Nat := logOf (C_TPI_KFP * xOf inl / 2 ^ C_KFP_SHIFT) (if M.quarterMark then M.tpiMaxLog else C_TPI_MINLOG) M.tpiMaxLog
def lgGenM (M : LMap) (inl : Nat) : Nat := logOf (C_TGEN_KFP * xOf inl / 2 ^ C_KFP_SHIFT) (if M.quarterMark then M.tgenMaxLog else C_TGEN_MINLOG) M.tgenMaxLog
def lgSideM (M : LMap) (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_SIDE_DIVLOG) C_SIDE_MINLOG M.sideMaxLog

end ConLecheX86.Prove.F0.LayoutM

/-! Axiom prints: bare in this commit; guarded from its build. -/
