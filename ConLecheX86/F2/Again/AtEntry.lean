import ConLecheX86.F2.Again.EntryView
import ConLecheX86.F2.Again.RestartC
import ConLecheX86.F2.Compose.PinsF2M

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.ValueM (mapAtOf mapAtOf_M)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf mapOf_is)

namespace ConLecheX86.F2.Again

/-- **The store's image and the tables of nodes at the map's places.** -/
structure StorePlaces (M : LMap) (S : BitVec 64) (img : StoreImg2) (tv : StoreTImg) : Prop where
  us : img.us.length = M.arenaLimit
  app : img.tapp.base = S + BitVec.ofNat 64 M.tapp
  appLg : img.tapp.lg ≤ M.tappMaxLog
  lam : img.tlam.base = S + BitVec.ofNat 64 M.tlam
  lamLg : img.tlam.lg ≤ M.tlamMaxLog
  pi : img.tpi.base = S + BitVec.ofNat 64 M.tpi
  piLg : img.tpi.lg ≤ M.tpiMaxLog
  gen : tv.gen.base = S + BitVec.ofNat 64 M.tgen
  genLg : tv.gen.lg ≤ M.tgenMaxLog
  bv : tv.bv.base = S + BitVec.ofNat 64 bvarOff

/-- **The layout is the entry's**, at the call's map. -/
def AtEntry [XHost] (a : CallArgs) (g : (MMi a).I.G) : Prop :=
  (∃ (st : ConLecheX86.Model.Store) (img : StoreImg2) (tv : StoreTImg) (lsp : List (BitVec 64)) (lw : List (BitVec 32)) (hs : List (BitVec 32)) (wi : ConLecheX86.Prove.F1.PgView.LImg)
      (cg : ConLecheX86.Compose.OuterCap.CapG),
    g = gE (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw (Wof a) a.b.size st img tv lsp lw hs wi a cg) ∧
  StorePlaces (mapAtOf a).M (Wof a) g.w.img g.w.tv

end ConLecheX86.F2.Again
