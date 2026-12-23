import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KnotRefine
import ConLecheX86.F2.Prove.Lvl.EquivC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge

theorem obCode_eq_ocode (v : Option Bool) :
    ConLecheX86.Prove.F7.obCode v = ConLecheX86.Prove.Lvl.LvlC.ocode v := by
  cases v with
  | none => rfl
  | some b => cases b <;> rfl

def uvOfHH (a : ConLecheX86.Prove.Lvl.Equiv.HH) : ConLecheX86.Prove.F7.UV := ⟨a.u, a.v⟩

theorem equivK_of_lvlEquivC [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {n : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F7.lvlEquivC V n).Meets 0 entry) :
    (ConLecheX86.F2.Prove.Lvl.Equiv.equivK V n).Meets 0 entry := by
  refine ConLecheX86.F2.Prove.F7.rmC_refine uvOfHH ?hregs (fun _ => rfl) (fun _ h => h) (Nat.le_refl _)
    (fun _ _ _ => rfl) ?hres h
  case hregs =>
    rintro σ a t ⟨hdi, hsi, ⟨hub, hdu⟩, ⟨hvb, hdv⟩⟩
    simp only [uvOfHH]
    refine ⟨hdi, hsi, ?_, ?_, ?_, ?_⟩
    · rw [← hdi]; exact hdu
    · rw [← hsi]; exact hdv
    · rw [← hdi]; exact hub
    · rw [← hsi]; exact hvb
  case hres =>
    intro v σ' s hv
    show s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.Lvl.LvlC.ocode v
    rw [← obCode_eq_ocode]
    exact hv

end ConLecheX86.F2.Compose.Bridge
