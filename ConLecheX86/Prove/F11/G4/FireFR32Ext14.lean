import ConLecheX86.Prove.F11.G4.RecsIC32283

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.FireFR32Ext14

open ConLecheX86.Prove.F11

/-- **`fireFR32` is monotone under `Store.Ext`**, in the form `ib_stream_recs_check`'s u32 twin asks of its
predicate. -/
theorem fireFR32_ext (st st' : Store) (R : RO) (R32 : Dgen.RO32) (m : BitVec 64) (M : TargetMajor) (n : Nat)
    (hx : Store.Ext st st') : fireFR32 st R R32 m M n → fireFR32 st' R R32 m M n := by
  rintro ⟨tm, h1, h2, h3, hl, hlive⟩
  obtain ⟨us, hus⟩ := Option.isSome_iff_exists.1 hl
  exact ⟨tm, h1, h2, h3, Option.isSome_iff_exists.2 ⟨us, ConLecheX86.Link.decodeLs_ext hx hus⟩,
    fun d hd => ConLecheX86.Prove.F7.LiveE.ext hx (hlive d hd)⟩

end ConLecheX86.Prove.F11.G4.FireFR32Ext14
