import DoppioParAsm.EntryFirst
import DoppioParAsm.CutClaim
import ConLecheX86.Isa.Loose

/-!
# `rg_cl_fold` with its later tries

When the first try gives up at `cl_exhausted` and the flag is not zero, the release's text at `cl_again` starts the fold anew, now
with the release's `drv_fold`. That loop does not read the word at 2560. It goes over all records of the list whose count stands at
1200, and `cap_restart` has put the lowered count back there. So its yes is about the records from 0 to `hi`, more than was asked.

`Tries` says that precisely, together with what the first try needs. `fold_range` is the theorem about `rg_cl_fold` from it. What
the release proves about its own later tries (`ConLecheX86/F2/Again/Twice.lean`, `Retry.lean`) is about the whole list; the files
`Release/Low*.lean` and `Release/Second.lean` go through that argument again with the cut view.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (WM)
open ConLecheX86.Check (CallArgs bytesOf textImage SliceOk)
open ConLecheX86.Check.V2.DomKeep (SameKeys)
open ConLecheX86.Isa ConLecheX86.Isa.OutKeep
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (RO2)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.F9.ClCheck (padOf Wof Lof BootOK)
open ConLecheX86.Prove.F9.ArmX (withTbl)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells)
open ConLecheX86.Prove.Exit (Saved ExitCells ExitPost rejectCode declineCode)
open ConLecheX86.F2.Again (Flag codeMark GoUp GoRegsAt OutRegs exhaustedCode leaveCode exhausted_off exhausted_on)

namespace Doppio.Par.EntryR

/-- **Where a run of `rg_cl_fold` may end**: back at the caller with 1, 2 or 3, which claim nothing, or with 0, and then `Claim`. -/
def Ended [XHost] (Claim : Prop) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  (∃ v : BitVec 64, (v = 1#64 ∨ v = 2#64 ∨ v = 3#64) ∧ Returned v R ra t st) ∨ (Returned 0#64 R ra t st ∧ Claim)

/-- **What the first try needs** at the host of the instance: parts `P` with the base and the top that the entry has set (`base`, `top`)
and with its view of the lowered heap (`Low`), the call of `cap_tiers` at the cut view, the loop's contract (`drvFold_beside`), and what
its exit 0 says (`claim`; `rangeEnd_claim`). -/
structure TryAt [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] (code ro : Program) (k0 k1 : Nat) (x : CallArgs) (lo hi : BitVec 64) (base top : BitVec 64) (Low : Heap → Prop)
    (Claim : Prop) where
  P : PartsF2 code ro k0 k1
  T : CutTiers P hi.toNat
  ok : BootOK x → SliceOk x.work x.wlen → (∃ hT, Low hT) → CutOK P T x
  base : P.B x = base
  top : P.top x = top
  view : ∀ hT, Low hT → exactly hT ⊢ CutView (P.M x).I (P.E x) hi.toNat x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ (P.TierIn x ∗ (CntCell (Wof x) lo ∗ anyHeap))
  record : (P.M x).I.P.Rec → WM (P.M x).I.P.St Unit
  fold : (withTbl (rangeFoldC (P.M x).I record (P.L x))).Meets 0 (Kraken.Labels.label! "rg_drv_fold")
  claim : RangeEnd P x record lo.toNat hi.toNat → Claim

/-- The first try from the entry of `cap_tiers`: the return with 0 and the claim, or a give-up. The end names no part. -/
theorem TryAt.runs [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] (hlab : ConLecheX86.F2.Flush.Tiers.tiersLab = "cap_tiers") {code ro : Program} {k0 k1 : Nat} {x : CallArgs}
    {lo hi base top : BitVec 64} {Low : Heap → Prop} {Claim : Prop} (F : TryAt code ro k0 k1 x lo hi base top Low Claim) (hb : BootOK x) (hs : SliceOk x.work x.wlen)
    {hT : Heap} (hL : Low hT) {w : Saved} {ra : BitVec 64} {Fr F' : SepProp} (hFr : Fr ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F')) (hrR : RdOK w.ersp 8)
    {k : Nat} (hk : XInfixAt rest k) {s : MachineData} (h14 : s.regs.r14.toBitVec = Wof x) (h15 : s.regs.r15.toBitVec = base) (hsp : s.regs.rsp.toBitVec = top - 8#64) (hdf : s.df = false)
    (hm : s.dmem ⊨ (exactly hT ∗ ((top - 8#64) ↦₆₄ (Host.addrOf k).toBitVec) ∗ NatOpTblCells) ∗ Fr) :
    Runs (Kraken.Labels.label! "cap_tiers") s fun st => (OutRegs w ra st.pc st.data ∧ Claim ∧ st.data.dmem ⊨ (w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F')) ∨
      (RdOK (Wof x) 56 ∧ GoUp x base Fr st.pc st.data) := by
  obtain ⟨P, T, ok, hbase, htop, view, record, fold, claim⟩ := F
  subst hbase htop
  have hok := ok hb hs ⟨hT, hL⟩
  refine Runs.mono (from_first hlab hok fold (view hT hL) hFr hrR hk ⟨h14, h15, hsp, hdf⟩ hm) ?_
  rintro st (⟨h1, h2, h3⟩ | hu)
  · exact Or.inl ⟨h1, claim h2, h3⟩
  · exact Or.inr ⟨hok.saves, hu⟩

/-- **What the two tries have to do**, for one call of `rg_cl_fold` (its registers and memory at the label: `t`), once the entry has
lowered the count in the heap `hT` and written `lo`. `m0` is the memory where the first try starts, `hF` the heap that it leaves alone. There is a set `Q` of places such
that:
1. the first try can be made at the host that lets it write only to places of `Q` (`TryAt`), at the base and the top of the parts `P`;
2. when it has given up in a state `s` with the flag not zero, and has written only to places of `Q` (`SameOut`) and mapped or
   unmapped nothing (`SameKeys`), then a run from `cl_again` returns, and if it returns 0, the claim holds for a range from some
   `lo' ≤ lo` up to `hi`.

`Release/Second.lean` proves the second part and gives `Q`. The facts about `m0` must stay: a run from `cl_again` over any memory
whatever would check any list whatever. -/
def Tries [X : XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (Claim : Nat → Nat → Prop)
    (x : CallArgs) (lo hi : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ∀ (hT hE hF : Heap) (ws : List (BitVec 64)) (m0 : DataMem), Marked P x lo hi (savedOf t) hT hE ws → SameKeys t.dmem m0 →
    (FirstFrame code ro k0 k1 x (savedOf t) ra.toBitVec (ws.getD 273 0#64) hE ws R).holds hF → m0 ⊨ (exactly hT ∗ memRegion (P.top x - 8#64) 8 ∗ NatOpTblCells) ∗ exactly hF →
    ∃ Q : Nat → Prop, Nonempty (@TryAt (X.narrow Q) _ code ro k0 k1 x lo hi (P.B x) (P.top x) (fun h => h = hT) (Claim lo.toNat hi.toNat)) ∧
      ∀ s : MachineData, ws.getD 273 0#64 ≠ 0#64 →
        s.regs.r14.toBitVec = Wof x → s.regs.r15.toBitVec = P.B x → s.df = false → SameKeys m0 s.dmem → SameOut (fun y => X.wr y ∧ Q y) m0 s.dmem →
        s.dmem ⊨ anyHeap ∗ exactly hF →
        Runs (Kraken.Labels.label! "cl_again") s (Ended (∃ lo', lo' ≤ lo.toNat ∧ Claim lo' hi.toNat) R ra t)

/-- The right part of an assertion as one heap. -/
theorem exact_frame {m : DataMem} {A B : SepProp} (h : m ⊨ A ∗ B) : ∃ hB : Heap, B.holds hB ∧ m ⊨ A ∗ exactly hB := by
  obtain ⟨_, ⟨h1, h2, hd, rfl, ha, hb⟩, hm⟩ := h
  exact ⟨h2, hb, _, ⟨h1, h2, hd, rfl, ha, rfl⟩, hm⟩

/-- **`rg_cl_fold`.** A run from the label returns to the caller with 1, 2 or 3, or with 0, and then the claim holds for the range
from `lo` to `hi`. The hypotheses:
`hlab`, `hk`, `hmark`, `hI`, `htbl`, `hfree`, `hcall`, `hg`: as in `first_try`;
`hrej`, `hdec`, `hexh`, `hlea`: the texts of the release's exits stand in the program;
`htry`: what the two tries have to do (`Tries`);
`hmono`: the claim for a range is the claim for a range inside it (`RangeClaim.mono`). -/
theorem fold_range [X : XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat}
    (hlab : ConLecheX86.F2.Flush.Tiers.tiersLab = "cap_tiers") {k : Nat} (hk : XInfixAt EntryR.code k) {km : Nat} (hmark : XInfixAt codeMark km)
    {kr kd ke kl : Nat} (hrej : XInfixAt rejectCode kr) (hdec : XInfixAt declineCode kd) (hexh : XInfixAt exhaustedCode ke) (hlea : XInfixAt leaveCode kl)
    (P : PartsF2 code ro k0 k1) (Inv : CallArgs → List (BitVec 8) → Prop)
    (hI : ∀ x w s, CallAccFold code ro k0 k1 x s → Inv x w → pointsToBytes x.work w ∗ pointsToBytesRO x.pins (bytesOf x.pb) ∗ textImage code ro k0 k1 ⊢ JAgain P x ∗ anyHeap)
    (htbl : ∀ a, RO2 code ro k0 k1 a ⊢ NatOpTblCells ∗ RO2 code ro k0 k1 a) {x : CallArgs} (hfree : LoFree P x) {lo hi : BitVec 64}
    {Claim : Nat → Nat → Prop} (hmono : ∀ lo', lo' ≤ lo.toNat → Claim lo' hi.toNat → Claim lo.toNat hi.toNat)
    {R : SepProp} {ra : Int64} {t : MachineData} (htry : Tries P Claim x lo hi R ra t)
    (hcall : Kraken.X64.SysV.Call 0 (Satisfies (callPreFold code ro k0 k1 Inv x ∗ R)) ra t) (hg : GivenAt code ro k0 k1 x lo hi t) :
    Runs (Kraken.Labels.label! "rg_cl_fold") t (Ended (Claim lo.toNat hi.toNat) R ra t) := by
  have hmem := sysv_call_heap (by decide : 0 ≤ 2 ^ 64) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hwt : (savedOf t).Of t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrR : RdOK (savedOf t).ersp 8 := hg.acc.2.2.2.1
  have hs := hg.call.2.2.2.2.2.2.2.2.1
  have H1 := (ecuts code ro k0 k1 Inv x lo hi R ra t).runs_label (fun | .entry => er_entry hk P Inv hI htbl hmark x hfree lo hi R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hg, hal⟩ hmem
  refine eventually_trans _ _ _ _ (eventually_keeps (Loose.sameKeys_closed _ t.dmem) (fun _ => Iff.rfl) H1) ?_
  rintro ⟨d, pc⟩ ⟨hout | ⟨hpc, hregs, kg, hkg, hT, hE, ws, hM, hm⟩, hkeys⟩
  · exact Eventually.done _ (Or.inl ⟨3#64, Or.inr (Or.inr rfl), hout⟩)
  dsimp only at hpc hregs hm hkeys
  subst hpc
  obtain ⟨hF, hf, hm⟩ := exact_frame hm
  have hFr : exactly hF ⊢ ExitCells (Wof x) (savedOf t) ∗ (((savedOf t).ersp ↦₆₄ ra.toBitVec) ∗ (Flag (Wof x) (ws.getD 273 0#64) ∗ (anyHeap ∗ R))) := entails_trans (exactly_of hf) (frame_exits hM.words)
  have hm0 := Satisfies.mono (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))) hm
  obtain ⟨Q, ⟨F⟩, hsecond⟩ := htry hT hE hF ws d.dmem hM hkeys hf hm0
  have R1 := @TryAt.runs (X.narrow Q) _ hlab code ro k0 k1 x lo hi _ _ _ _ F hM.boot hs hT rfl (savedOf t) ra.toBitVec (exactly hF) _ hFr hrR
    kg hkg d hregs.1 hregs.2.1 hregs.2.2.1 hregs.2.2.2 hm
  have R2 := @eventually_keeps _ (X.narrow Q) (Loose.sameKeys_closed _ d.dmem) _ _ (fun _ => Iff.rfl) R1
  refine eventually_trans _ _ _ _ (eventually_widen X Q (@eventually_sameOut (X.narrow Q) _ _ R2)) ?_
  rintro ⟨st, pc⟩ ⟨⟨hend, hk2⟩, ho2⟩
  dsimp only at hk2 ho2
  have hFR : ∀ v : BitVec 64, Flag (Wof x) v ∗ (anyHeap ∗ R) ⊢ anyHeap ∗ R := fun v => by
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)
  rcases hend with ⟨h1, h2, h3⟩ | ⟨hrS, hgu, u14, u15, udf, um⟩
  · exact Eventually.done _ (Or.inr ⟨back_returned hwt (hFR _) h1 h3, h2⟩)
  dsimp only at hgu u14 u15 udf um
  have hfl : RdOK (Wof x + 57741312#64) 8 := RdOK.of_wr hM.flag
  have um' : st.dmem ⊨ ExitCells (Wof x) (savedOf t) ∗ ((savedOf t).ersp ↦₆₄ ra.toBitVec) ∗ (Flag (Wof x) (ws.getD 273 0#64) ∗ (anyHeap ∗ R)) := by
    refine Satisfies.mono ?_ um
    refine entails_trans (sepConj_mono_right hFr) ?_
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = ExitCells (Wof x) (savedOf t) ∗ ((savedOf t).ersp ↦₆₄ ra.toBitVec) ∗ (Flag (Wof x) (ws.getD 273 0#64) ∗ ((anyHeap ∗ anyHeap) ∗ R)))) ?_
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))))
  rcases hgu with rfl | rfl | rfl
  · exact (leave_other hrej hdec (Or.inl rfl) u14 hrS hrR um').mono fun st' h => Or.inl (exit_returned hwt (hFR _) udf h)
  · exact (leave_other hrej hdec (Or.inr rfl) u14 hrS hrR um').mono fun st' h => Or.inl (exit_returned hwt (hFR _) udf h)
  by_cases hv : ws.getD 273 0#64 = 0#64
  · rw [hv] at um'
    exact (exhausted_off hexh hlea u14 hrS hfl hrR um').mono fun st' h => Or.inl (exit_returned hwt (hFR _) udf ⟨3#64, Or.inr (Or.inr rfl), h⟩)
  refine eventually_trans _ _ _ _ (exhausted_on X hexh u14 hfl hv (Satisfies.mono ?_ um')) ?_
  · refine entails_trans (Entails.of_eq (by ac_rfl : _ = Flag (Wof x) (ws.getD 273 0#64) ∗ (ExitCells (Wof x) (savedOf t) ∗ ((savedOf t).ersp ↦₆₄ ra.toBitVec) ∗ (anyHeap ∗ R)))) ?_
    exact sepConj_mono_right (entails_anyHeap _)
  rintro ⟨st2, pc2⟩ ⟨hpc2, hr2, hd2, hm2⟩
  dsimp only at hpc2 hr2 hd2 hm2
  subst hpc2
  refine Runs.mono (hsecond st2 hv (by rw [hr2]; exact u14) (by rw [hr2]; exact u15) (by rw [hd2]; exact udf)
    (by rw [hm2]; exact hk2) (by rw [hm2]; exact ho2) (by rw [hm2]; exact um)) ?_
  rintro st3 (h | ⟨h, lo', hle, hc⟩)
  · exact Or.inl h
  · exact Or.inr ⟨h, hmono lo' hle hc⟩

/-- **An exit 0 of `rg_cl_fold` is the worker's claim**: `fold_range` in con-leche's words. The hypotheses are those of `fold_range`. -/
theorem fold_rangeClaim [X : XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat}
    (hlab : ConLecheX86.F2.Flush.Tiers.tiersLab = "cap_tiers") {k : Nat} (hk : XInfixAt EntryR.code k) {km : Nat} (hmark : XInfixAt codeMark km)
    {kr kd ke kl : Nat} (hrej : XInfixAt rejectCode kr) (hdec : XInfixAt declineCode kd) (hexh : XInfixAt exhaustedCode ke) (hlea : XInfixAt leaveCode kl)
    (P : PartsF2 code ro k0 k1) (Inv : CallArgs → List (BitVec 8) → Prop)
    (hI : ∀ x w s, CallAccFold code ro k0 k1 x s → Inv x w → pointsToBytes x.work w ∗ pointsToBytesRO x.pins (bytesOf x.pb) ∗ textImage code ro k0 k1 ⊢ JAgain P x ∗ anyHeap)
    (htbl : ∀ a, RO2 code ro k0 k1 a ⊢ NatOpTblCells ∗ RO2 code ro k0 k1 a) {x : CallArgs} (hfree : LoFree P x) {lo hi : BitVec 64}
    {preB : ByteArray} {R : SepProp} {ra : Int64} {t : MachineData} (htry : Tries P (RangeClaim preB x.b x.pb) x lo hi R ra t)
    (hcall : Kraken.X64.SysV.Call 0 (Satisfies (callPreFold code ro k0 k1 Inv x ∗ R)) ra t) (hg : GivenAt code ro k0 k1 x lo hi t) :
    Runs (Kraken.Labels.label! "rg_cl_fold") t (Ended (RangeClaim preB x.b x.pb lo.toNat hi.toNat) R ra t) :=
  fold_range hlab hk hmark hrej hdec hexh hlea P Inv hI htbl hfree (fun _ h c => c.mono h (Nat.le_refl _)) htry hcall hg

/-- **The last leg of a later try**, from its entry of `cap_tiers` or `cap_tiers_2` (`tiersLab`): the release's `drv_fold` over the first
`n` records. An exit 0 says that a worker's fold from 0 has gone over them. The hypotheses: `hk`, `hTl`: the call and what stands behind
it; `T`, `H`, `hfold`: the release's two callees, `drv_fold` as the release proves it (`hfold` is its contract); `hFr`, `hrR`: the frame;
`hs`, `hm`: the registers and the memory, with the count at `n`. That the restart comes here with that memory is shown in
`Release/Second.lean`. -/
theorem later_last [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} {tl : Program} (hTl : ConLecheX86.F2.Again.TailOK tl) {k : Nat}
    (hk : XInfixAt (ConLecheX86.F2.Again.drvCall ++ tl) k) (P : PartsF2 code ro k0 k1) {n : Nat} {T : CutTiers P n} {x : CallArgs} (H : CutOK P T x)
    (record : (P.M x).I.P.Rec → WM (P.M x).I.P.St Unit)
    (hfold : (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (P.M x).I (P.L x)).Meets 0 (Kraken.Labels.label! "drv_fold")) {w : Saved} {ra : BitVec 64} {Fr F : SepProp}
    (hFr : Fr ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F)) (hrR : RdOK w.ersp 8) {s : MachineData} (hs : GoRegsAt P x s)
    (hm : s.dmem ⊨ CutMemAt P n x emp (Host.addrOf k).toBitVec ∗ Fr) :
    Runs (Kraken.Labels.label! ConLecheX86.F2.Flush.Tiers.tiersLab) s (CutEnd P x record 0 n w ra F Fr) :=
  cutFold_runs (l := "drv_fold") (X := fun _ => emp) hTl hk P H (foldAny_release hfold) hFr hrR hs hm

end Doppio.Par.EntryR

#print axioms Doppio.Par.EntryR.fold_range
#print axioms Doppio.Par.EntryR.fold_rangeClaim
#print axioms Doppio.Par.EntryR.later_last
