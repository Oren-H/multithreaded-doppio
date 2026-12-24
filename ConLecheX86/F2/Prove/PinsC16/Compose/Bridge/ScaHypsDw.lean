import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.F9.PinsC.QStepAll
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllDefs
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Store.MakerC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16

open ConLecheX86.F2.Compose.Bridge (dwT dwT_keep mkVC_dw dw_internE)

variable [XHost]

universe u

def LetEOfNativeF2 (GP : Tables2 → Sort u) : Prop :=
  ∀ {V : Tables2} (_G : GP V) {e : Int64}
    (_h : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 e) (dm : Nat),
    (ConLecheX86.F2.Prove.F9.PinsC.SCA.mkLetVC2 V).Meets dm e

def ProjOfNativeF2 (GP : Tables2 → Sort u) : Prop :=
  ∀ {V : Tables2} (_G : GP V) {e : Int64}
    (_h : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 e) (dm : Nat),
    (ConLecheX86.F2.Prove.F9.PinsC.SCA.mkProjVC2 V).Meets dm e

/-- **`SCA.Hyps (dwT V) dm`**: `decl` is `dwT`'s conjunct; let and proj through `mkVC_dw`. -/
theorem hyps_of_dw {GP : Tables2 → Sort u} (hLetN : LetEOfNativeF2 GP) (hProjN : ProjOfNativeF2 GP)
    {V : Tables2} (G : GP V) (hk : TablesKeep2 V)
    {dm : Nat} (hdm : dm + 128 ≤ ConLecheX86.Prove.F9.PinsC.cSlack)
    (happ : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hlet : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
    (hproj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj")) :
    ConLecheX86.F2.Prove.F9.PinsC.SCA.Hyps (dwT V) dm where
  keep := dwT_keep hk
  decl := fun _ _ _ h => h.2
  app := happ
  lam := hlam
  pi := hpi
  letE := mkVC_dw (fun _ _ _ _ hm => dw_internE hm)
    (hLetN G hlet dm)
  proj := mkVC_dw (fun _ _ _ _ hm => dw_internE hm)
    (hProjN G hproj dm)
  dm_le := hdm
  qstep := ConLecheX86.F2.Prove.F9.PinsC.SCA.qStep_all (dwT V)

end ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16
