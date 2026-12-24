import ConLecheX86Text.Version37
import ConLecheX86.F2.FlushCone.Cap16.PromoteMeets648
import ConLecheX86.F2.FlushCone.Cap16.PartCode648PlacedC16

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.Whole648C16

open X86WP ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.Top.Meets110
open ConLecheX86.F2.Prove.Cap16.Top (FromGen)

theorem fromGen_c16 (V : Tables2) {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (hP : PayloadLaw V) (hVA : ConLecheX86.F2.Prove.Cap16.Top.Units.AboveLaw V) : FromGen V := by
  obtain ⟨⟨_, hk⟩, -, -, ⟨_, hkf⟩, ⟨_, hkl⟩, ⟨_, hkr⟩, ⟨_, hkfi⟩, ⟨_, hkp⟩⟩ :=
    Code648PlacedC16.placed8 (ro := ro)
  exact fromGen_648 V hk hkl hkp hkr hkf hkfi hP hVA

end ConLecheX86.F2.Prove.Cap16.Whole648C16
