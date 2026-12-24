import ConLecheX86.Prove.F1.PgKeys
import ConLecheX86.Prove.F1.PgJson
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.PgView
open ConLeche ConLeche.Frontend
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

namespace ConLecheX86.Prove.F1.PgLine

/-! ## The code -/

/-! ## The ghost states -/

structure LS where
  c : Nat
  kvs : List (String × Json)
  idx : Option (IdxKey × Nat)
  pl : LinePayload
  wi : LImg
  s16 : BitVec 64
  s24 : BitVec 64

structure OS where
  k : Nat
  r : Nat
  cv : Nat
  c : Nat
  okvs : List (String × Json)
  seen : Nat
  st : (okind k).σ
  fresh : Bool

variable (V : Tables) (pre : Array DeclH) [XHost]

/-- The view `pg_line` is proved for. -/
abbrev W : RestView := lineF.view pre

/-- A position of the line before its LF, whitespace skipped there. -/
def At (L : List (BitVec 8)) (c : Nat) : Prop :=
  c < L.length ∧ 0x0A#8 ∉ L.take c ∧ skipWs (line (L.drop c)) = line (L.drop c)

/-- The word a NAT / BOOL / BINFO row's value is stored as. -/
def rvWord : RV → BitVec 64
  | .nat n => BitVec.ofNat 64 n
  | .bool b => BitVec.ofNat 64 b.toNat
  | .binfo b => BitVec.ofNat 64 (biCode b)
  | _ => 0#64

/-- The applier's label of LREC kind `kc` (`pg_line__a_*`; `pa_strval` is called from `pg_line__expr`). -/
def aLab (kc : Nat) : String :=
  if kc = 10 then "pg_line__a_app" else if kc = 12 then "pg_line__a_pi" else if kc = 11 then "pg_line__a_lam"
  else if kc = 9 then "pg_line__a_const" else if kc = 1 then "pg_line__a_nstr"
  else if kc = 2 then "pg_line__a_nnum" else if kc = 3 then "pg_line__a_lsucc"
  else if kc = 4 then "pg_line__a_lmax" else if kc = 5 then "pg_line__a_limax"
  else if kc = 6 then "pg_line__a_lparam" else if kc = 7 then "pg_line__a_bvar"
  else if kc = 8 then "pg_line__a_sort" else if kc = 13 then "pg_line__a_let"
  else if kc = 14 then "pg_line__a_proj" else "pg_line__a_natval"

/-- The value-kind cut labels of the object loop (`pg_line__o*`). -/
def oLab (vk : Nat) : String :=
  if vk = 1 then "pg_line__onat" else if vk = 2 then "pg_line__obool" else if vk = 3 then "pg_line__olist"
  else if vk = 4 then "pg_line__ostr" else if vk = 5 then "pg_line__obinfo" else "pg_line__ohints"

/-! ## The cut table -/

end ConLecheX86.Prove.F1.PgLine
