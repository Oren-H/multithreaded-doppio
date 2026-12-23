import ConLecheX86.Prove.F9.ClPartsEL
import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Compose.Bridge.Room

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.ClCheck (Wof Bof Lof BootOK GrantAcc wr_at wr_from)
open ConLecheX86.Prove.F9.ClCheck.EL (ElOK lo top)
open ConLecheX86.Prove.F10.BiInit (BiTabs)
open ConLecheX86.Prove.F10.Prep (HoistSpec OrderAcc)
open ConLecheX86.Prove.F1.Apply (IdAcc)
open ConLecheX86.Prove.F1.Decl (DeclAcc)
open ConLecheX86.Prove.F1.PgView (RestFam)
open ConLecheX86.Model.Layout (W_TAIL W_END)

namespace ConLecheX86.Compose.Values.PartFrAcc

variable [XHost]

/-- **The work region from `W'` is writable over `Lof a` bytes**: a run of `n` bytes at `W' + off` with
`off + n ≤ Lof a` (from `GrantAcc`'s `WrOK a.work a.wlen`, the pad below `W'` taken off). -/
theorem work_wr {a : CallArgs} (hb : BootOK a) (hw : WrOK a.work a.wlen) {off n : Nat} (h : off + n ≤ Lof a) :
    WrOK (Wof a + BitVec.ofNat 64 off) n :=
  wr_at (wr_from a.work hw (Nat.le_trans (Nat.le_add_right _ _) hb)) off n h rfl

/-- **A run in the text's image is readable** (`GrantAcc`'s last conjunct). -/
theorem rd_of_image {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hg : GrantAcc code ro k0 k1 a)
    {A : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → ConLecheX86.Check.V2.ImageSet code ro k0 k1 ((A.toNat + j) % 2 ^ 64)) : RdOK A n :=
  fun j hj => hg.2.2.2.2 _ (h j hj)

section Fixed

variable {T : BiTabs} {F : RestFam} {H : HoistSpec} {code ro : Program} {k0 k1 : Nat}

end Fixed

end ConLecheX86.Compose.Values.PartFrAcc
