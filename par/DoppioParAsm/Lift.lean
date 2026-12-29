import ConLecheX86.F2.Prove.F9.Sg.DeclGateLaws
import ConLecheX86.Compose.Values.ArmsGeo
import DoppioParAsm.MoreCode
import DoppioParAsm.WorkerFold

/-!
# The arms' view beside more code

`ArmsIR`, the release's record of what `decl_kind` and the gates need of the memory, speaks of the bytes that may be read,
so it belongs to a host. Here it is carried to the host with more executable code (`moreCode`), and to another front at the
same time (the front is the part of the checker that parses; no contract of a declaration reads it, but the fold's
interface names it). Every fact that the release proves of its view, and every contract that it proves at its view, goes
along.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.ArmX (withTbl)
open ConLecheX86.F2.Cap16.DrvFoldR (CurLaws)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR MemoSplit StartStep RiseStep)
open ConLecheX86.F2.Prove.F9 ConLecheX86.F2.Prove.F9.Sg ConLecheX86.F2.Prove.F9.Sg.DeclGate
open ConLecheX86.Prove.F9.Pin (gH)
open ConLecheX86.Model.StrGate
open ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16
open ConLecheX86.Compose.Values.ArmsGeo (meets_of_map)

namespace Doppio.Par

section
variable (h : XHost) (E : Std.Rco Int64 → Prop)

/-- The view `A` at the host with more code, with the front `f`. -/
def lift (A : @ArmsIR h) (f : ByteArray → ByteArray → Except Exit (DS A.C × List DeclH)) : @ArmsIR (moreCode h E) :=
  @ArmsIR.mk (moreCode h E) (@ArmsIR.C h A) (@ArmsIR.K h A) (@ArmsIR.indArm h A) f (@ArmsIR.G h A)
    (@ArmsIR.V h A) (@ArmsIR.top h A) (@ArmsIR.VR h A) (@ArmsIR.v_top h A) (@ArmsIR.Acc h A) (@ArmsIR.LoOK h A)
    (@ArmsIR.LiveH h A) (@ArmsIR.Grows h A) (@ArmsIR.grows_refl h A) (@ArmsIR.grows_trans h A)
    (@ArmsIR.live_grows h A) (@ArmsIR.lo_grows h A) (@ArmsIR.live_lt h A) (@ArmsIR.fv h A) (@ArmsIR.hlb h A)
    (@ArmsIR.harea h A) (@ArmsIR.hdr h A) (@ArmsIR.nflag h A) (@ArmsIR.LpsL h A) (@ArmsIR.lps_cnt h A)
    (@ArmsIR.lps_rd h A) (@ArmsIR.lps_len h A) (@ArmsIR.lps_at h A) (@ArmsIR.CurOK h A) (@ArmsIR.cur_lt h A)
    (@ArmsIR.cur_grows h A) (@ArmsIR.RL h A) (@ArmsIR.rl_dec h A) (@ArmsIR.rl_rec h A) (@ArmsIR.rl_kind h A)
    (@ArmsIR.basis_stable h A) (@ArmsIR.Inv h A) (@ArmsIR.inv_of h A) (@ArmsIR.dec_grows h A)
    (@ArmsIR.lvl_grows h A) (@ArmsIR.name_grows h A) (@ArmsIR.decD_grows h A) (@ArmsIR.ns_grows h A)
    (@ArmsIR.lp_grows h A) (@ArmsIR.own_grows h A) (@ArmsIR.own_lp h A)

variable {h E} {A : @ArmsIR h} {f : ByteArray → ByteArray → Except Exit (DS A.C × List DeclH)}

/-- The arguments of a call at the wider host, as arguments at `h`. -/
def down {α : Type} (x : @AArgsR (moreCode h E) (lift h E A f) α) : @AArgsR h A α :=
  @AArgsR.mk h A α (@AArgsR.S (moreCode h E) (lift h E A f) α x) (@AArgsR.B (moreCode h E) (lift h E A f) α x)
    (@AArgsR.d (moreCode h E) (lift h E A f) α x) (@AArgsR.σ (moreCode h E) (lift h E A f) α x)
    (@AArgsR.g (moreCode h E) (lift h E A f) α x) (@AArgsR.lo (moreCode h E) (lift h E A f) α x)
    (@AArgsR.a (moreCode h E) (lift h E A f) α x)

/-- **A contract of the arms' family goes along.** -/
theorem amC_lift {α β : Type} {sig : @ASigR h A α β} {sig' : @ASigR (moreCode h E) (lift h E A f) α β}
    {m : @AArgsR h A α → Except Exit (β × DS A.C)}
    {m' : @AArgsR (moreCode h E) (lift h E A f) α → Except Exit (β × DS A.C)}
    (hregs : ∀ x t, @ASigR.regs (moreCode h E) (lift h E A f) α β sig' x t → @ASigR.regs h A α β sig (down x) t)
    (hres : ∀ v (σ : DS A.C) s, @ASigR.res h A α β sig v σ s → @ASigR.res (moreCode h E) (lift h E A f) α β sig' v σ s)
    (hneed : @ASigR.need h A α β sig = @ASigR.need (moreCode h E) (lift h E A f) α β sig')
    (hm : ∀ x, m (down x) = m' x) {d : Nat} {e : Int64}
    (H : @Contract.Meets _ h (@amCR h A α β sig m) d e) :
    @Contract.Meets _ (moreCode h E) (@amCR (moreCode h E) (lift h E A f) α β sig' m') d e := by
  letI : XHost := moreCode h E
  refine meets_of_map (c := @amCR (moreCode h E) (lift h E A f) α β sig' m') (c' := @amCR h A α β sig m) down
    (fun _ _ => rfl) ?_ ?_ (fun _ _ hx => hx) (meets_moreCode h E H)
  · intro x R ra t st ho
    rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hkp, hr⟩ | he
    · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ h => SepProp.Satisfies.mono (sepConj_mono_left ?_) h) h) hmem⟩, hkp, hr⟩
      intro hh hp
      obtain ⟨v, p, hv⟩ := hp
      refine ⟨v, p, ?_⟩
      revert hv
      refine sepConj_mono_left ?_ hh
      intro hh hp
      exact ⟨hp.1, (hm x).symm.trans hp.2.1, hres _ _ _ hp.2.2.1, hp.2.2.2⟩
    · exact Or.inr he
  · intro x t hx
    obtain ⟨a1, a2, a3, a4, a5⟩ := hx
    exact ⟨a1, a2, hregs x t a3, a4, hneed ▸ a5⟩

theorem install_lift {n d : Nat} {e : Int64} (H : @Contract.Meets _ h (@installCR h A n) d e) :
    @Contract.Meets _ (moreCode h E) (@installCR (moreCode h E) (lift h E A f) n) d e :=
  amC_lift (fun _ _ hx => hx) (fun _ _ _ hx => hx) rfl (fun _ => rfl) H

theorem stores_lift {d : Nat} {e : Int64} (H : @Contract.Meets _ h (@storesA h A) d e) :
    @Contract.Meets _ (moreCode h E) (@storesA (moreCode h E) (lift h E A f)) d e :=
  amC_lift (fun _ _ hx => hx) (fun _ _ _ hx => hx) rfl (fun _ => rfl) H

theorem strCertPin_lift {d : Nat} {e : Int64} (H : @Contract.Meets _ h (@strCertPinA h A) d e) :
    @Contract.Meets _ (moreCode h E) (@strCertPinA (moreCode h E) (lift h E A f)) d e :=
  amC_lift (fun _ _ hx => hx) (fun _ _ _ hx => hx) rfl (fun _ => rfl) H

theorem envTest_lift {t : Env → Bool} {d : Nat} {e : Int64} (H : @Contract.Meets _ h (@envTestA h A t) d e) :
    @Contract.Meets _ (moreCode h E) (@envTestA (moreCode h E) (lift h E A f) t) d e :=
  amC_lift (fun _ _ hx => hx) (fun _ _ _ hx => hx) rfl (fun _ => rfl) H

theorem find_lift {d : Nat} {e : Int64} (H : @Contract.Meets _ h (@findA h A) d e) :
    @Contract.Meets _ (moreCode h E) (@findA (moreCode h E) (lift h E A f)) d e :=
  amC_lift (fun _ _ hx => hx) (fun _ _ _ hx => hx) rfl (fun _ => rfl) H

/-! ## The facts of the view -/

theorem atDecl_lift (H : @AtDeclR h A) : @AtDeclR (moreCode h E) (lift h E A f) := H

theorem recView_lift (H : @RecView h A) : @RecView (moreCode h E) (lift h E A f) :=
  @RecView.mk (moreCode h E) (lift h E A f) H.word H.mark

theorem pins_lift {T : Tables2} (H : @PinsCIR h A T) : @PinsCIR (moreCode h E) (lift h E A f) T :=
  @PinsCIR.mk (moreCode h E) (lift h E A f) T H.split H.live_mp H.live_mpr H.res

theorem growsExt_lift (H : @DivModPin.GrowsExt h A) : @DivModPin.GrowsExt (moreCode h E) (lift h E A f) := H
theorem topKeep_lift (H : @TopKeep h A) : @TopKeep (moreCode h E) (lift h E A f) := H
theorem litByte_lift (H : @LitByteLaw h A) : @LitByteLaw (moreCode h E) (lift h E A f) := H
theorem gateModel_lift (H : @GateModel h A) : @GateModel (moreCode h E) (lift h E A f) :=
  @GateModel.mk (moreCode h E) (lift h E A f) H.before_no H.before_yes H.after_no H.after_yes

end

end Doppio.Par
