import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeELoopExits
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1SlotVar
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtE
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeLoop
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeNodesE
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeRun
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.PiDomsEC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsAgreeERun

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI) [XHost]

theorem strip_exit_fvE (nd : Nat) : StripExitFVE T nd := by
  intro a R ra t vs g s M fv ct cn hregs hok hfix henv hi hkind hfv hbp h13 hrsi htg hM
  have hfvm : fv ∈ a.a.fvs := List.mem_of_getElem? hfv
  have hlfv : LiveE g.σ.store fv := LiveE.ext hok.2.2.2.2.1 (hfix.live.1 fv hfvm)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (g.σ.store.viewE? fv).isSome = true from hlfv)
  obtain ⟨htag, hfl, -, -, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok.2.1.1 hv
  have hwf : g.σ.store.WF := hok.2.1.1.wf2.toWF
  have htag' : ConLecheX86.Prove.Store.fld (hdrAt g.x.img.us fv) 0 8 =
      ConLecheX86.Prove.Store.tagOf (.e v) := htag
  have hbyte : (BitVec.setWidth 8 (g.x.img.us.getD fv 0#32)).toNat =
      ConLecheX86.Prove.Store.fld (hdrAt g.x.img.us fv) 0 8 :=
    ConLecheX86.F2.Prove.F5.Spine.tag_byte _ _
  have h2 : ConLecheX86.Prove.Store.tagOf (.e v) = 2 :=
    htag'.symm.trans (hbyte.symm.trans (by rw [htg]; decide))
  obtain ⟨j, ty, rfl⟩ := (ConLecheX86.Prove.F11.G4T.FieldsAgree.tag_fvar_iff v).mp h2
  obtain ⟨hlty0, -⟩ := ConLecheX86.Prove.F11.echildF hwf hv
  have hlty : LiveE g.σ.store ty := hlty0
  have hj : j < 2 ^ 32 := fvar_idx_lt' hwf hv
  have hty32 : ty < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.2.1.1.wf2 hlty
  have hfl' : u64At g.x.img.us (fv + 2) = pack j ty := hfl
  have hrsi' : s.regs.rsi.toBitVec.toNat = ty := by
    have hu := hi_unitU hfl' hj hty32
    have hlt := (g.x.img.us.getD (fv + 2 + 1) 0#32).isLt
    rw [hrsi, BitVec.toNat_setWidth, show fv + 3 = fv + 2 + 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact hu
  have hty : @fvarTypeD RState T.I fv g.σ = .ok (ty, g.σ) := fvarTypeD_fvar T hv
  have hpre : ∀ m, M m → (fcutsE T nd a R ra t).pre (FCut.strip vs g fv ty ct cn) { s with dmem := m } :=
    fun _ _ => ⟨hregs, hbp, h13, hrsi', ⟨hok, hi, hkind, hfv, hty, hlty⟩, hfix, henv⟩
  have hmem : ∀ m, M m → (fcutsE T nd a R ra t).mem (FCut.strip vs g fv ty ct cn) { s with dmem := m } m :=
    fun m hm => hM m hm
  have hμ : ∀ m, M m → (fcutsE T nd a R ra t).meas (FCut.strip vs g fv ty ct cn) { s with dmem := m } <
      (a.a.fvs.length - g.i) * 2 ^ 34 := by
    intro _ _
    show (a.a.fvs.length - g.i - 1) * 2 ^ 34 + 2 ^ 33 < (a.a.fvs.length - g.i) * 2 ^ 34
    simp only [Nat.reducePow]
    omega
  exact exit_cut' (C := fcutsE T nd a R ra t) (FCut.strip vs g fv ty ct cn) rfl hpre hmem hμ

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
