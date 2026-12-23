import ConLecheX86.F2.Prove.Head.RegRecrMajor
import ConLecheX86.F2.Prove.Head.RegRecrOld

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

theorem recr_region : RecrRegion L hs K C lr wm n y R ra t b M := by
  intro k hc hk hf hcal post hpost g
  exact r_rec hc hk hf hcal post hpost g fun r n₀ q₀ h hm hx c => match c with
    | .m g' x => r_m hc hk hf hcal hpost h hm hx g' x
    | .old g' => rec_old hc h hx g'
    | .l g' i vs => r_l hc hcal hpost h hx g' i vs
    | .n g' i vs => r_n hc hk hf hcal hpost (by have := h.run.al8; omega) h hm hx g' i vs
    | .full g' => r_full hc hk hf h hm hx g'

end ConLecheX86.F2.Prove.Head
