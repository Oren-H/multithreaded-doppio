import ConLecheX86.Prove.F9.PinCrecOk
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinCrecSpec
import ConLecheX86.F2.Prove.F9.PinCvOk
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env hiding FindArgs FindPre envFindC envFindTableC envFindProjC
open ConLecheX86.F2.Prove.Env (FindArgs FindPre envFindC envFindTableC envFindProjC)
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.PinsB hiding PArgs PCells PRep PAcc PSig CArgs cvSig pC find_rax
open ConLecheX86.F2.Prove.F9.PinsB (PArgs PCells PRep PAcc PSig CArgs cvSig pC find_rax)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinCrec hiding sig pinCrecC crec_where crec_ret jFrame reasm cuts crec_pre crec_jmp
  r_entry pinCrec_meets_code pin_crec_ok_meets

namespace ConLecheX86.F2.Prove.F9.PinCrec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

theorem crec_where {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    [XHost] (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hacc : EnvAcc e) (h : CRecAt e c rax rdx)
    (S : BitVec 64) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (Rest : SepProp),
      rax = base + BitVec.ofNat 64 (8 * o) ∧ rdx = base ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      EnvCells S e = (base ↦₆₄* ws) ∗ Rest ∧ WrOK base (8 * ws.length) ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 := by
  obtain ⟨o, ⟨hax, hdx, hc⟩ | ⟨hax, hdx, hc⟩⟩ := h
  · refine ⟨e.eb, e.ews, e.et, o, EnvState S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), hax, hdx, hc, hr.et_le, ?_, hacc.1, hr.eb_geom.2⟩
    unfold EnvCells EnvState; ac_rfl
  · refine ⟨e.rb, e.rws, e.rt, o, EnvState S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), hax, hdx, hc, hr.rt_le, ?_, hacc.2.2.2, (Nat.le_of_lt hr.rb_geom.2)⟩
    unfold EnvCells EnvState; ac_rfl

section Region
variable [XHost]

/-! ## The region -/

end Region

end ConLecheX86.F2.Prove.F9.PinCrec
