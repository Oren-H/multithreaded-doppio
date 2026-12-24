import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.Bridge.KeptLbv

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

structure KeptLbv [XHost] (L2 : Lim2) (V : ConLecheX86.F2.Prove.F7.KView) (K : KeptKRel L2 V) where
  /-- LBV's image: the base word at `S + 1488` and the table's words -/
  lbvI : V.Kept → ConLecheX86.Prove.F5.Read.LbvImg
  /-- the kept tables' rest without LBV's two cells -/
  krest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  cells : ∀ S B k, K.rest S B k = ((lbvI k).cells S ∗ krest S B k)
  /-- `lbvReadC`'s three argument facts -/
  ok : ∀ {fe img k σ}, V.keptOK fe img k σ →
    (lbvI k).ws.length = ConLecheX86.Prove.F5.Read.lbvWords ∧
      (lbvI k).base.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64 ∧ (lbvI k).OK σ.store
  /-- `lbvReadC`'s access to the table (the base word's read, the words' read and write) -/
  acc : ∀ {S B k}, V.keptAcc S B k → (lbvI k).acc S
  /-- **the write-back law** (`lbvReadC`'s post): new words at the same base and length, sound at the store -/
  back : ∀ {fe img k σ} (ws : List (BitVec 64)), V.keptOK fe img k σ →
    ws.length = ConLecheX86.Prove.F5.Read.lbvWords →
    ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨(lbvI k).base, ws⟩ σ.store →
    ∃ k', V.keptOK fe img k' σ ∧ V.keptGeom k k' ∧ K.xi k' = K.xi k ∧ K.pi k' = K.pi k ∧ K.hi k' = K.hi k ∧ K.li k' = K.li k ∧
      K.t1m k' = K.t1m k ∧ K.t2m k' = K.t2m k ∧ lbvI k' = ⟨(lbvI k).base, ws⟩ ∧ ∀ S B, krest S B k' = krest S B k

end ConLecheX86.F2.Compose.Bridge.Kept
