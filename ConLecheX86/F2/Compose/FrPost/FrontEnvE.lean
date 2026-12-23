import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.FrPost.FrameM
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.FrPost.EnvFitEntry
import ConLecheX86.F2.Compose.Supply.TwinModelAt
import ConLecheX86.F2.Store.FrontPads2

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.IfaceWhole (DG)
open ConLecheX86.F2.Compose.ValueM (mapAtOf outerAt IM)

namespace ConLecheX86.F2.Compose.FrPost.FrontEnvE

variable [XHost]

def FrontEnvAt (M : LMap) (Lw n : Nat) (g : DG (outerAt (M.lim2 n) M Lw)) : Prop :=
  g.o.2.envScan = g.w.env.eb + BitVec.ofNat 64 (8 * g.w.env.et) ∧
    8 * g.w.env.et < 2 ^ 64 ∧
    g.w.env.eb.toNat + 8 * g.w.env.ews.length < 2 ^ 64

def FrontPadsExit (a : CallArgs) (g : (IM a).G) : Prop :=
  ∀ (σ : (ConLecheX86.F2.Compose.Supply.HclImcMAt.MMi a).I.P.St) rs,
    (ConLecheX86.F2.Compose.Supply.HclImcMAt.MMi a).I.P.front a.b a.pb = .ok (σ, rs) →
      ConLecheX86.Model.Store.FrontPads2 σ.core.store g.w.img.us

def E (a : CallArgs) (g : (IM a).G) : Prop :=
  (mapAtOf a).Lw < ConLecheX86.F2.Model.Layout.W_END →
    FrontEnvAt (mapAtOf a).M (mapAtOf a).Lw a.b.size g ∧ FrontPadsExit a g

/-- `E` applied - the small arm's side: the three ENV facts. -/
theorem E_apply {a : CallArgs} {g : (IM a).G} (h : E a g)
    (hL : (mapAtOf a).Lw < ConLecheX86.F2.Model.Layout.W_END) :
    FrontEnvAt (mapAtOf a).M (mapAtOf a).Lw a.b.size g :=
  (h hL).1

/-- `E` applied - the small arm's side: the front's pads (form (Q)). -/
theorem E_pads {a : CallArgs} {g : (IM a).G} (h : E a g)
    (hL : (mapAtOf a).Lw < ConLecheX86.F2.Model.Layout.W_END) : FrontPadsExit a g :=
  (h hL).2

/-! ## The producer -/

section Producer

open ConLecheX86.Prove.Env (EnvFit)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf ElOK)
open ConLecheX86.F2.Compose.ValueM (mapAtOf_M mapAtOf_ok)
open ConLecheX86.F2.Compose.FrPost.FrameM (envEntryM)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (capGJ)
open ConLecheX86.F2.Compose.FrPost.PartEnvFit (envFit_entry_mapOf)

/-- **The three facts from the entry's two images**: the ENV image is the entry's and the cap ghost is the
entry's. The scan step is one `BitVec` associativity; `8 * 1 < 2 ^ 64` is `decide`; the third is the premise. -/
theorem frontEnvAt_of_fields {M : LMap} {Lw n : Nat} {W : BitVec 64} {inl L : Nat}
    (g : DG (outerAt (M.lim2 n) M Lw))
    (heb : g.w.env.eb = (envEntryM M W).eb) (het : g.w.env.et = 1)
    (hcap : g.o.2 = capGJ M W inl L) (hfit : EnvFit g.w.env) :
    FrontEnvAt M Lw n g := by
  refine ⟨?_, ?_, hfit⟩
  · rw [hcap, heb, het]
    show (capGJ M W inl L).envScan = (envEntryM M W).eb + BitVec.ofNat 64 (8 * 1)
    simp only [capGJ, envEntryM, ConLecheX86.Prove.F0.Layout.at', ConLecheX86.F2.Model.Layout.EL_ENV_FIRST,
      BitVec.ofNat_add]
    rw [BitVec.add_assoc]
  · rw [het]
    decide

/-- **The same from equality of the whole ENV image with the entry's.** -/
theorem frontEnvAt_of_entry {M : LMap} {Lw n : Nat} {W : BitVec 64} {inl L : Nat}
    (g : DG (outerAt (M.lim2 n) M Lw))
    (hwE : g.w.env = envEntryM M W) (hcap : g.o.2 = capGJ M W inl L)
    (hfit : EnvFit (envEntryM M W)) :
    FrontEnvAt M Lw n g :=
  frontEnvAt_of_fields g (by rw [hwE]) (by rw [hwE]; rfl) hcap (by rw [hwE]; exact hfit)

omit [XHost] in
/-- **The call's length, read off its `MapAt`.** -/
theorem mapAtOf_Lw {a : CallArgs} (h : ElOK a) : (mapAtOf a).Lw = Lof a := by
  rw [mapAtOf_ok h]

omit [XHost] in
/-- **`EnvFit` of the entry image at the call's own `MapAt`**, from the frame's no-wrap bound under `E`'s own
antecedent. -/
theorem envFit_entry_mapAt {a : CallArgs} {W : BitVec 64} (hok : ElOK a)
    (hL : (mapAtOf a).Lw < ConLecheX86.F2.Model.Layout.W_END) (hW : W.toNat + (mapOf a).endB ≤ 2 ^ 64) :
    EnvFit (envEntryM (mapAtOf a).M W) := by
  rw [mapAtOf_M hok]
  exact envFit_entry_mapOf (by rw [← mapAtOf_Lw hok]; exact hL) hW

/-- **THE PRODUCER**: `E` at the junction's ghost, from the two `rfl` equations and the frame's no-wrap
bound. -/
theorem e_of_entry {a : CallArgs} (hok : ElOK a)
    (g : DG (outerAt ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw))
    (hwE : g.w.env = envEntryM (mapAtOf a).M (Wof a))
    (hcap : g.o.2 = capGJ (mapAtOf a).M (Wof a) a.b.size (Lof a))
    (hW : (Wof a).toNat + (mapOf a).endB ≤ 2 ^ 64) (hpx : FrontPadsExit a g) :
    E a g :=
  fun hL => ⟨frontEnvAt_of_entry g hwE hcap (envFit_entry_mapAt hok hL hW), hpx⟩

/-- **The producer with the ghost at the interface's own type.** -/
theorem e_of_entry' {a : CallArgs} (hok : ElOK a) (g : (IM a).G)
    (hwE : g.w.env = envEntryM (mapAtOf a).M (Wof a))
    (hcap : g.o.2 = capGJ (mapAtOf a).M (Wof a) a.b.size (Lof a))
    (hW : (Wof a).toNat + (mapOf a).endB ≤ 2 ^ 64) (hpx : FrontPadsExit a g) :
    E a g :=
  e_of_entry hok g hwE hcap hW hpx

end Producer

end ConLecheX86.F2.Compose.FrPost.FrontEnvE
