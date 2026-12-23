import ConLecheX86.F2.Prove.F11.Iota.RecOfCuts
import ConLecheX86.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11.Drv.ConsRecsBare (words_region)

namespace ConLecheX86.F2.Prove.F11.Iota.RecOfNone
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open ConLecheX86.F2.Prove.F11.Iota.RecOf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota

theorem room_give_back {S rb rt rt' rl : BitVec 64} {ws : List (BitVec 64)}
    (hlen : rt'.toNat = rt.toNat + 8 * ws.length) (hle : rt'.toNat ≤ rl.toNat) :
    (((S + 936#64) ↦₆₄ rb) ∗ ((S + 944#64) ↦₆₄ rt) ∗ ((S + 952#64) ↦₆₄ rl) ∗
        ((rt ↦₆₄* ws) ∗ memRegion rt' (rl.toNat - rt'.toNat))) ⊢ IbRoom S rb rt rl := by
  have hrl := rl.isLt
  have hrt' := rt'.isLt
  have e1 : rl.toNat - rt.toNat = 8 * ws.length + (rl.toNat - rt'.toNat) := by omega
  have e2 : rt + BitVec.ofNat 64 (8 * ws.length) = rt' := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  show _ ⊢ ((S + 936#64) ↦₆₄ rb) ∗ ((S + 944#64) ↦₆₄ rt) ∗ ((S + 952#64) ↦₆₄ rl) ∗
    memRegion rt (rl.toNat - rt.toNat)
  rw [e1, memRegion_split rt (8 * ws.length) (rl.toNat - rt'.toNat) (by omega), e2]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (words_region rt ws (by omega)))))

variable (T : TierI)

/-- **The result field at a `none` answer**: `sigIR`'s `res` is only `rax = 0 ↔ v = none`, so `xorl %eax, %eax`
settles it. -/
theorem none_res_field {nd : Nat} {a : IArgs T IR} {σ' : RState} {st : MachineData}
    (hrax : st.regs.rax.toBitVec = 0#64) :
    (sigIR nd).res (none : Option IotaRec) σ' st.noMem :=
  ⟨fun _ => rfl, fun _ => hrax⟩

end ConLecheX86.F2.Prove.F11.Iota.RecOfNone
