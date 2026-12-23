import ConLecheX86.F2.Compose.Values.SgLitByte
import ConLecheX86.F2.Prove.F9.Sg.ByteLitFound

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F9.Sg (LitByteLaw)

namespace ConLecheX86.F2.Compose.Values.SgLitByte

/-- Bit 2 of the literal word: the twelve names of a byte array literal are found at a view without overlay. -/
theorem found_of_bit {st : Store} {fe : EnvV} {lr : BitVec 64} (h : ConLecheX86.Prove.View.LitBasisWk st fe lr)
    (ho : fe.ovl = []) (hb : lr.toNat / 4 % 2 = 1) :
    ∀ k ∈ ConLecheX86.Link.byteLitWk, (fe.findV st (fe.wk.get k)).isSome = true := by
  have h2 : lr.getLsbD 2 = ConLecheX86.Prove.View.foundBaseWk st fe
      (ConLecheX86.Prove.View.natWk ++ ConLecheX86.Prove.View.byteWk) := congrArg Prod.snd h.2
  have h1 : lr.getLsbD 2 = true := by
    show lr.toNat.testBit 2 = true
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simpa using hb
  rw [h1] at h2
  intro k hk
  rw [ConLecheX86.Link.findV_noOvl ho]
  exact List.all_eq_true.mp h2.symm k hk

/-- **`LitByteLaw` at the whole view over the map**, for any outer areas. -/
theorem litByte_whole [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2)
    {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) :
    LitByteLaw (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) := by
  intro S B σ g hH
  obtain ⟨F, hV, hb⟩ := litWord_whole M O L S B σ g hH
  exact ⟨_, F, hV, fun hbit env hE => ConLecheX86.Link.byteLitStored_of_found hE (found_of_bit hb rfl hbit)⟩

end ConLecheX86.F2.Compose.Values.SgLitByte
