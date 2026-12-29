import DoppioParStart.Whole
import DoppioParAsm.EntrySecond
import DoppioParAsm.MoreCode
import DoppioParLink.Count
import DoppioParModel.Worker
import ConLecheX86.F2.Entries.FoldLink
import ConLecheX86.Hand.Own.TopStrong

/-!
# The hypotheses of the start code's theorem, from the theorems about the routines

`start_ends` (`DoppioParStart/Whole.lean`) takes what the start code's three calls do as hypotheses. Here they are made from the statements in which
they are proved elsewhere:

* `workerStep_of`: `WorkerStepAt`, from the statement of step 5 about `rg_cl_fold` (`FoldClaim`, word for word the conclusion of
  `Release.cl_fold_claim_closed`);
* `parseStep_of`, `foldStep_of`: the release's two calls, `cl_parse` (`Release.parse_leaves`) and `cl_fold`;
* `all_of`: the claims of all ranges together are con-leche's yes, from `accOwnB_of_ranges` and `list_count`.

The statements to start from are taken as arguments here, so that this file does not import the release's composition (`Release/`, `Closed/`).

Two forms meet: step 5 and the release's proofs speak of a call with a pin buffer (`CallArgs` with `pins` and `pb`), the start code of
one without (`Strong.CallArgs`). As in the release's `TopStrong`, `toOld` puts in the text's own pin bytes.
-/

open Kraken.X64

namespace Doppio.Par.Link

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check
open ConLecheX86.Hand.Own.Claim ConLecheX86.Hand.Own.Weak ConLecheX86.Hand.Own.PinCells ConLecheX86.Hand.Own.PinConst ConLecheX86.Hand.Own.TopStrong
open Doppio.Par.EntryR (GivenAt Ended Returned)
open Doppio.Par.Fork (WorkerStepAt WorkerBack AllMean)
open ConLecheX86.Start (Cell)

/-- An effect tree whose requests pass a host's checks makes Kraken's plain step. -/
theorem all_of_allC (h : XHost) {post : MachineState → Prop} : ∀ e : Effects, @Kraken.Effects.AllC h post e → Kraken.Effects.All post e
  | .done _, H => H
  | .unimplemented _, H => H.elim
  | .gp_unaligned .., H => H.elim
  | .divide_error, H => H.elim
  | .unaligned_sp .., H => H.elim
  | .nonmem_load .., H => H.elim
  | .nonmem_store .., H => H.elim
  | .nonmem_rmw .., H => H.elim
  | @Kraken.Effects.undefined _ _ _ cont, H => fun v => all_of_allC h (cont v) (H v)
  | .require_read_access _ cont, H => all_of_allC h (cont ()) H.2
  | .require_write_access _ cont, H => all_of_allC h (cont ()) H.2
  | .require_exec_access _ cont, H => all_of_allC h (cont ()) H.2

/-- A run of the library's checked step is a run of Kraken's plain step. -/
theorem eventually_step1_of_step1C (h : XHost) {e : Executable} {post : MachineState → Prop} {s : MachineState}
    (H : Eventually (@step1C h e) post s) : Eventually (step1 e) post s := by
  induction H with
  | done s hs => exact .done s hs
  | step s m hs _ ih => exact .step s m (all_of_allC h _ hs.2) ih

/-! ## The worker's routine -/

/-- **What step 5 proves of `rg_cl_fold`**, at one placement of the texts: a call with the memory `Inv` and the range from `lo` to `hi`
returns, and with 0 only if the worker's claim holds. `X` is the host of the call: the release's own, in which more code may be executed.
`Release.cl_fold_claim_closed` gives this with `Inv := Between (rest h64) k0 k1`. -/
def FoldClaim [Host] (preB : ByteArray) (Inv : CallArgs → List (BitVec 8) → Prop) (code extra ro : Program) (k0 k1 : Nat) : Prop :=
  ∀ (a : CallArgs) (t : MachineData) (E : Std.Rco Int64 → Prop),
    @HostWith code extra ro (moreCode (ConLecheX86.Engine.xhostOf code ro k0 k1 a t) E) →
    ∀ (lo hi : BitVec 64) (F : SepProp) (ra : Int64),
      Kraken.X64.SysV.Call 0 (Satisfies (@ConLecheX86.F2.Entries.callPreFold (moreCode (ConLecheX86.Engine.xhostOf code ro k0 k1 a t) E) code ro k0 k1 Inv a ∗ F)) ra t →
      @GivenAt (moreCode (ConLecheX86.Engine.xhostOf code ro k0 k1 a t) E) code ro k0 k1 a lo hi t →
      @Runs (moreCode (ConLecheX86.Engine.xhostOf code ro k0 k1 a t) E) (Kraken.Labels.label! "rg_cl_fold") t
        (@Ended (moreCode (ConLecheX86.Engine.xhostOf code ro k0 k1 a t) E) (RangeClaim preB a.b a.pb lo.toNat hi.toNat) F ra t)

/-- The accesses that the worker's routine asks for are granted at the release's host of the call. -/
theorem callAccFold_call [Host] {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (t : MachineData) :
    @ConLecheX86.F2.Entries.CallAccFold (ConLecheX86.Engine.xhostOf code ro k0 k1 a t) code ro k0 k1 a t := by
  have h0 : STACK_ROOM = 0 := rfl
  exact ⟨fun j hj => Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)), fun j hj => Or.inl (Or.inl ⟨j, hj, rfl⟩),
    fun j hj => Or.inl ⟨j, hj, rfl⟩,
    fun j hj => Or.inl (Or.inr ⟨j, by rw [h0]; omega, by simp [h0]⟩),
    fun j hj => Or.inr ⟨j, by rw [h0]; omega, by simp [h0]⟩,
    fun x hx => Or.inr (Or.inr (Or.inr hx))⟩

/-- The return cell is mapped after the return. -/
theorem cell_of_ret {d : Nat} {Q : Mem 64 → Prop} {ra : Int64} {t s : MachineData} (h : Kraken.X64.SysV.Ret d Q ra t s) :
    Cell s.dmem t.regs.rsp.toBitVec := by
  obtain ⟨-, -, -, x1, y1, hu1, -, ⟨bs, hl, hx⟩, -⟩ := h
  intro i hi
  rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, ← hx]
  left
  exact (ConLecheX86.Start.mem_At_iff_sub (by omega)).mpr (by rw [ConLecheX86.Start.sub_add_ofNat (by omega)]; omega)

theorem workerBack_of_returned [XHost] {v : BitVec 64} {F : SepProp} {ra : Int64} {t : MachineData} {st : MachineState} {G : Prop}
    (h : Returned v F ra t st) (hv : v.toNat < 4) (hG : v.toNat = 0 → G) : WorkerBack G ra t st := by
  obtain ⟨hpc, hret, -, hax⟩ := h
  have e : st.data.regs.rax.toNat = v.toNat := by rw [← hax]; rfl
  exact ⟨hpc, hret.1, cell_of_ret hret, by rw [e]; exact hv, fun h0 => hG (e ▸ h0)⟩

/-- **The start code's assumption about the worker's routine, from the theorem of step 5.** `Pb`: the text's own pin bytes
(`PinImage`). -/
theorem workerStep_of [Host] {preB Pb : ByteArray} {code extra ro : Program} {k0 k1 : Nat} {Inv : CallArgs → List (BitVec 8) → Prop}
    (hI : PinImage Pb code ro) (hc : Code (code ++ extra) k0) (hr : Code ro k1) (h : FoldClaim preB Inv code extra ro k0 k1) :
    WorkerStepAt (fun a w => Inv (toOld Pb a) w) (fun b lo hi => RangeClaim preB b Pb lo hi) code ro k0 k1 := by
  intro a w R ra t hP hw hcall hin hap
  have hc0 : Code code k0 := (List.IsInfixAt.append hc).1
  have hrun := h (toOld Pb a) t _ (hostWith_call (toOld Pb a) t hc hr) t.regs.rdx.toBitVec t.regs.rcx.toBitVec R ra
    (call_mono (fun hh hp => sepConj_mono_left
      (fun h2 hp2 => ConLecheX86.F2.Entries.FoldLink.preFold_holds (X := ConLecheX86.Engine.xhostOf code ro k0 k1 (toOld Pb a) t) hP hw hp2)
      _ (preFold_dup (hI.dup k0 k1 hc0 hr) a w R _ hp)) hcall)
    (@GivenAt.mk (moreCode (ConLecheX86.Engine.xhostOf code ro k0 k1 (toOld Pb a) t) _) _ _ _ _ _ _ _ _ (callInE_toOld hI.size hin) hap rfl rfl (callAccFold_call _ _))
  refine eventually_weaken _ _ _ _ ?_ (eventually_step1_of_step1C _ hrun)
  rintro st (⟨v, hv, hret⟩ | ⟨hret, hcl⟩)
  · refine @workerBack_of_returned (ConLecheX86.Engine.xhostOf code ro k0 k1 (toOld Pb a) t) _ _ _ _ _ _ hret ?_ ?_ <;>
      rcases hv with rfl | rfl | rfl <;> simp
  · exact @workerBack_of_returned (ConLecheX86.Engine.xhostOf code ro k0 k1 (toOld Pb a) t) _ _ _ _ _ _ hret (by decide) fun _ => hcl

/-! ## The release's two calls -/

/-- **`cl_parse`, without a pin buffer**, from what the release's parts give (`Release.parse_leaves`). -/
theorem parseStep_of [Host] {Pb : ByteArray} {code ro : Program} {k0 k1 : Nat} {Inv : CallArgs → List (BitVec 8) → Prop}
    (hI : PinImage Pb code ro) (hc : Code code k0) (hr : Code ro k1)
    (h : ParseStepAtW @CallInE (ParseConclIn Inv code ro) code ro k0 k1) :
    Strong.ParseStepAt (Strong.ParseConcl (fun a w => Inv (toOld Pb a) w) code ro) code ro k0 k1 := by
  intro a R ra t hcall hin hap
  have hs := h (toOld Pb a) R ra t (call_mono (pre_dup (hI.dup k0 k1 hc hr) a R) hcall) (callInE_toOld hI.size hin) hap
  exact ConLecheX86.Check.StrongBridge.eventually_trans_mono
    (fun _ _ hq => callStep_to (hI.inImg k0 k1 hc hr) hq.2)
    (V2.eventually_post_mono (fun _ hst => returnedParse_to hst) hs)

/-- **`cl_fold`, without a pin buffer**, with con-leche's own prelude and pin list in its claim. -/
theorem foldStep_of [Host] {Pb : ByteArray} {code ro : Program} {k0 k1 : Nat} {Inv : CallArgs → List (BitVec 8) → Prop}
    (hI : PinImage Pb code ro) (hpins : PinsOwn Pb) (hc : Code code k0) (hr : Code ro k1)
    (h : FoldStepAtW @CallInE Inv (FoldConclIn ClaimOwn code ro) code ro k0 k1) :
    Strong.FoldStepAt (fun a w => Inv (toOld Pb a) w) (Strong.FoldConcl (fun a c => c = ACCEPT → PureAcceptsOwn a.b) code ro) code ro k0 k1 := by
  intro a w R ra t hP hw hcall hin hap
  have hs := h (toOld Pb a) w R ra t hP hw (call_mono (preFold_dup (hI.dup k0 k1 hc hr) a w R) hcall) (callInE_toOld hI.size hin) hap
  exact ConLecheX86.Check.StrongBridge.eventually_trans_mono
    (fun _ _ hq => foldStep_to (hI.inImg k0 k1 hc hr) hq.2)
    (V2.eventually_post_mono (fun _ hst => returnedFold_to hpins hst) hs)

/-! ## All ranges together -/

/-- **The claims of ranges that follow each other from 0 to 2^64-1 are con-leche's yes**, for a file of at most 2^63 bytes. -/
theorem all_of {Pb : ByteArray} (hpins : PinsOwn Pb) (b : ByteArray) (hb : b.size ≤ 2 ^ 63) :
    AllMean (fun b lo hi => RangeClaim ConLeche.Frontend.builtinPreludeText.toUTF8 b Pb lo hi) PureAcceptsOwn b := fun n lo h0 h =>
  ConLecheX86.Hand.Own.Strong.pureAcceptsOwn_of_accPins hpins (accPins_of_accOwnB rfl (accOwnB_of_ranges n lo h0 (fun r1 r => list_count hb r1 r) h))

end Doppio.Par.Link

#print axioms Doppio.Par.Link.workerStep_of
#print axioms Doppio.Par.Link.parseStep_of
#print axioms Doppio.Par.Link.foldStep_of
#print axioms Doppio.Par.Link.all_of
