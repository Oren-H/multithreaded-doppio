import ConLecheX86.Isa.OutKeep
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Bridge.FrAccBiM
import ConLecheX86.F2.Compose.Bridge.FrAccBiRo
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Bridge.FrAccBiRoText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check
open X86WP (XHost)
open ConLecheX86.Engine (xhostOf)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F10.BiInit (ArgsAcc wholeT)

namespace ConLecheX86.F2.Compose.Bridge.FrAccBiHbM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.Text.Version37 (rodata)

/-- **`hbiacc` at the top link's host**, over the map: the binder of `fr_acc_of` at
`xOf := FrPreGhostM.xg (mapOf a) wholeT FrPreViM.xvi`, for every `code' ro' k0' k1'` in its `GrantAcc`. -/
theorem hbiacc_xg [Host] {code : Program} {k0 k1 : Nat} {a₀ : CallArgs} {t₀ : MachineData}
    (hro : Code rodata k1) (hdata : ∀ d ∈ rodata, isInstrDir d = false)
    [inst : XHost] {Q : Nat → Prop} (hX : inst = (xhostOf code rodata k0 k1 a₀ t₀).narrow Q) {code' ro' : Program} {k0' k1' : Nat} :
    ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = F2.Prove.F9.ClCheck.ELM.B a →
      F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc code' ro' k0' k1' a →
      ArgsAcc (ConLecheX86.F2.Compose.Bridge.FrPreGhostM.xg (F2.Prove.F9.ClCheck.ELM.mapOf a) wholeT
        ConLecheX86.F2.Compose.Bridge.FrPreViM.xvi a).bi e := by
  subst hX
  intro a e h14 h15 hel hb _ hg
  exact @ConLecheX86.F2.Compose.Bridge.FrAccBiM.argsAcc_xg_of ((xhostOf code rodata k0 k1 a₀ t₀).narrow Q) a e h14 h15 hb hel hg.2.2.2.1
    (ConLecheX86.F2.Compose.Bridge.FrAccBiRo.steps_rdOK hro hdata (Nat.le_refl _))
    (ConLecheX86.F2.Compose.Bridge.FrAccBiRo.nsteps_rdOK hro hdata)
    (ConLecheX86.F2.Compose.Bridge.FrAccBiRo.strlen_rdOK hro hdata)
    (ConLecheX86.F2.Compose.Bridge.FrAccBiRo.strs_rdOK hro hdata (by decide))

end ConLecheX86.F2.Compose.Bridge.FrAccBiHbM
