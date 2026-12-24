import ConLecheX86.F2.Compose.PinsF2M
import ConLecheX86.F2.Again.AtEntry
import ConLecheX86.F2.Again.AtReading
import ConLecheX86.F2.Prove.F9.ClPartsELM

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf)
open ConLecheX86.F2.Model.Layout (EL_UNIT_SHIFT)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.ValueM (mapAtOf outerAt)

namespace ConLecheX86.F2.Compose.HostT2

/-- **Where the blocks lie that the narrower host does not write**, by the call's map: DECL (base, words), BLOCK (base, words), ORDER (base, entries), the arena's units, the names' handles. -/
structure Placed (a : CallArgs) (db : BitVec 64) (ndw : Nat) (bb : BitVec 64) (nbw : Nat) (ob : BitVec 64) (nos nus nhs : Nat) : Prop where
  db : db = Wof a + BitVec.ofNat 64 (mapOf a).decl
  dlen : 8 * ndw ≤ 32 * (mapOf a).cDecl
  bb : bb = Wof a + BitVec.ofNat 64 (mapOf a).block
  blen : 8 * nbw ≤ 8 * (mapOf a).cBlock
  ob : ob = Wof a + BitVec.ofNat 64 (mapOf a).order
  olen : 4 * nos ≤ 4 * (mapOf a).cDecl
  ulen : 4 * nus ≤ 2 ^ EL_UNIT_SHIFT * (mapOf a).arenaLimit
  hlen : 8192 + 4 * nhs ≤ 2490368

end ConLecheX86.F2.Compose.HostT2

namespace ConLecheX86.F2.Compose.PinsM

open ConLecheX86.F2.Compose.HostT2 (Placed)

def PlacedQ [XHost] (a : CallArgs) (q : FrontGhost (MMi a).I) : Prop :=
  Placed a q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length
    (q.g0 : ConLecheX86.F2.Prove.F9.IfaceWhole.DG (outerAt ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw)).w.img.us.length
    (q.g0 : ConLecheX86.F2.Prove.F9.IfaceWhole.DG (outerAt ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw)).w.hs.length ∧
  ConLecheX86.F2.Again.AtEntry a q.g0 ∧ ConLecheX86.F2.Again.AtReadingQ a q

/-- **The junction's fact about the whole ghost.** -/
def ERec2Q [XHost] (a : CallArgs) (q : FrontGhost (MMi a).I) : Prop := ERec2 a q.g0 ∧ PlacedQ a q

end ConLecheX86.F2.Compose.PinsM
