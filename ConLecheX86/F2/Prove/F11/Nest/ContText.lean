import ConLecheX86.F2.Prove.F11.Nest.Cont
import ConLecheX86.F2.Prove.F11.Nest.PosFileCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Cont

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest
variable (T : TierI) [XHost]

/-- **`ib_nest_cont` meets `ncCf T nd f`** at the pinned text: the form `cycleN_induct`'s `hC` asks for, at
`N.nC := nd` and `N.nK := ndk`. -/
theorem ib_nest_cont_meets_fuel {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (nd ndc ndo ndh ndf nda ndi ndk f : Nat)
    (hnd : 112 + (ndc + ndo + ndh + ndf + nda + ndi + ndk) ≤ nd)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hq : QuotSlotF2 T.V) (hpq : PinQuotHitF2 T)
    (hct : (nestContainerC T L ndc).Meets 0 (Kraken.Labels.label! "ib_nest_container"))
    (hno : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T ndo).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hhl : (hasLooseBVarInK T ndh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (fvarRangeK T ndf).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hit : ∀ mode, (instTypeKC T mode ndi).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type"))
    (hck : (nckCf T ndk f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key")) :
    (ncCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_cont") := by
  have h := ConLecheX86.F2.Prove.F11.Nest.PosFileCode.code_eq_text ▸ hk
  rw [code_split] at h
  exact cont_meets_code_fuel T h.append_right.append_left nd ndc ndo ndh ndf nda ndi ndk f hnd L hq hpq hct hno
    hhl hfr ha hit hck

end ConLecheX86.F2.Prove.F11.Nest.Cont
