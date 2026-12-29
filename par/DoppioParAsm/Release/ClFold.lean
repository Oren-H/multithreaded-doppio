import DoppioParAsm.Release.PartsAt
import DoppioParAsm.Release.ViewFree
import DoppioParAsm.Release.ViewMore
import ConLecheX86.F2.Again.WalkText

/-!
# `rg_cl_fold` at the release's own parts

The end of step 5: **an exit 0 of `rg_cl_fold` is the worker's claim** (`cl_fold_claim`), in a host whose code is the release's text and
more, for the parts that the release's top theorem uses. No contract of a routine is left as a hypothesis except those in `Rest`, which
the release proves.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk Code bytesOf textImage)
open ConLecheX86.Compose (HostOf hostOf_narrow)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (foldHostOK_of_acc)
open ConLecheX86.F2.Compose.C (PartsF2 JAC)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt)
open ConLecheX86.F2.Compose.Supply
open ConLecheX86.F2.Compose.Supply.HclImcMAt
open ConLecheX86.F2.Compose.TopB (reads_of tiT)
open ConLecheX86.F2.Compose.HostT ConLecheX86.F2.Compose.HostT2
open ConLecheX86.F2.Again ConLecheX86.F2.Again.Narrow
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open Doppio.Par.EntryR (Ended Tries GivenAt)
open Doppio.Par.Second (Known FirstAt LaterAt tries_of)

namespace Doppio.Par.Release

/-- The call's memory holds the work area's bytes, all of them. -/
theorem work_bytes [XHost] {code ro : Program} {k0 k1 : Nat} {Inv : CallArgs → List (BitVec 8) → Prop} {x : CallArgs} {A B F : SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ (callPreFold code ro k0 k1 Inv x ∗ F)) : ∃ bs F0, bs.length = x.wlen ∧ m ⊨ pointsToBytes x.work bs ∗ F0 := by
  have h : A ∗ B ∗ (callPreFold code ro k0 k1 Inv x ∗ F) ⊢
      ∃∗ w : List (BitVec 8), ⌜w.length = x.wlen ∧ Inv x w⌝ ∗ (pointsToBytes x.work w ∗ (A ∗ B ∗ pointsToBytesRO x.pins (bytesOf x.pb) ∗ textImage code ro k0 k1 ∗ F)) := by
    unfold callPreFold
    simp only [sepExists_sepConj, sepConj_sepExists]
    exact sepExists_elim fun w => entails_trans (Entails.of_eq (by ac_rfl)) (fun _ hh => ⟨w, hh⟩)
  obtain ⟨g, ⟨w, hw⟩, hg⟩ := satisfies_iff.mp (hm.mono h)
  dsimp only at hw
  rw [pure_sepConj] at hw
  exact ⟨w, _, hw.1.1, satisfies_iff.mpr ⟨g, hw.2, hg⟩⟩

/-- **The arena and the stack are where the entry says**, by the memory that `cl_parse` leaves. -/
theorem layout_ok [XHost] {code ro : Program} {k0 k1 : Nat} {Inv : CallArgs → List (BitVec 8) → Prop} {x : CallArgs} {A B F G : SepProp} {φ : Prop} {m : DataMem}
    (hI : ∀ w, Inv x w → pointsToBytes x.work w ∗ pointsToBytesRO x.pins (bytesOf x.pb) ∗ textImage code ro k0 k1 ⊢ (⌜φ⌝ ∗ G) ∗ anyHeap)
    (hm : m ⊨ A ∗ B ∗ (callPreFold code ro k0 k1 Inv x ∗ F)) : φ := by
  have h : A ∗ B ∗ (callPreFold code ro k0 k1 Inv x ∗ F) ⊢ ⌜φ⌝ ∗ (G ∗ (anyHeap ∗ (A ∗ B ∗ F))) := by
    unfold callPreFold
    simp only [sepExists_sepConj, sepConj_sepExists]
    refine sepExists_elim fun w => ?_
    refine entails_trans (Entails.of_eq (show _ = ⌜w.length = x.wlen ∧ Inv x w⌝ ∗ ((pointsToBytes x.work w ∗ pointsToBytesRO x.pins (bytesOf x.pb) ∗ textImage code ro k0 k1) ∗ (A ∗ B ∗ F)) by ac_rfl)) ?_
    refine pure_elim fun hw => ?_
    exact entails_trans (sepConj_mono_left (hI w hw.2)) (Entails.of_eq (by ac_rfl))
  obtain ⟨g, hw, -⟩ := satisfies_iff.mp (hm.mono h)
  rw [pure_sepConj] at hw
  exact hw.1

section
variable (r : Rest) (h : XHost) [hh : HostOf C R] (E : Std.Rco Int64 → Prop) {k0 k1 : Nat} (hc : Code C k0) (hr : Code R k1)

/-- The parts in the host that may write only to `Q`. -/
noncomputable def ownN (Q : Nat → Prop) (b : Bool) : @PartsF2 (sign b) ((moreCode h E).narrow Q) C R k0 k1 :=
  @own k0 k1 r (h.narrow Q) (hostOf_narrow Q) E (sign b) hc hr

theorem own_reads (b : Bool) (x : CallArgs) : @Reads (moreCode h E) (sign b) C R k0 k1 (own r h E (sign b) hc hr) x :=
  reads_more h E x (@reads_of h (sign b) k0 k1 x _ rfl rfl rfl rfl rfl rfl)

theorem ownN_reads (Q : Nat → Prop) (b : Bool) (x : CallArgs) : @Reads ((moreCode h E).narrow Q) (sign b) C R k0 k1 (ownN r h E hc hr Q b) x :=
  reads_more (h.narrow Q) E x (@reads_of (h.narrow Q) (sign b) k0 k1 x _ rfl rfl rfl rfl rfl rfl)

/-- The cut call in the narrowed host. -/
noncomputable def cutN (Q : Nat → Prop) (b : Bool) (n : Nat) : @CutTiers ((moreCode h E).narrow Q) (sign b) C R k0 k1 (ownN r h E hc hr Q b) n :=
  @cutMore k0 k1 (sign b) (h.narrow Q) E _ n (@cutAt k0 k1 (h.narrow Q) (hostOf_narrow Q) (sign b) (@ownIn k0 k1 r (h.narrow Q) (hostOf_narrow Q) (sign b) hc hr) n)

set_option maxHeartbeats 1000000 in
/-- **The narrowed host still gives the fold and the call of `cap_tiers` all that they write**: the release's `narrow_facts`. -/
theorem cutN_ok {x : CallArgs} (hF : @FoldHostOK h.toHost (moreCode h E) C R k0 k1 x) (hs : SliceOk x.work x.wlen) (hb : BootOK x) (hel : ElOK x)
    {q : FrontGhost (@MMi (moreCode h E) x).I} (hq : Known (moreCode h E) x q) (b : Bool) (n : Nat) :
    @CutOK ((moreCode h E).narrow (@part (moreCode h E) x q)) (sign b) C R k0 k1 (ownN r h E hc hr _ b) n (cutN r h E hc hr _ b n) x := by
  have htbl : RdOK ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length) := ConLecheX86.F2.Compose.B.htrd_f2
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := narrow_facts (X1 := h) (q := ghost (moreCode h E) h x q) hF hb hel hs htbl hq.1 hq.2.2 hq.2.1.2.1 (sign b)
    (fun b => @ConLecheX86.F2.Compose.PinsM.ERec2 (h.narrow (@part (moreCode h E) x q)) b)
    (@tiT (h.narrow (@part (moreCode h E) x q)) (sign b)) (@ConLecheX86.F2.Compose.Supply.S5LawsAt.roomZAt (h.narrow (@part (moreCode h E) x q)))
    (@ConLecheX86.F2.Compose.Supply.ArenaAt.armArenaAt (h.narrow (@part (moreCode h E) x q)) (sign b))
    (@arm_top (h.narrow (@part (moreCode h E) x q)) (sign b) x) (@arm_n (h.narrow (@part (moreCode h E) x q)) (sign b) x hel)
  exact @CutOK.mk ((moreCode h E).narrow (@part (moreCode h E) x q)) (sign b) C R k0 k1 _ n _ x hb hel hs n1 n2 n3 n4
    (fun e h14 h15 _ => @cut_acc (h.narrow (@part (moreCode h E) x q)) (sign b) (fun b => @MMi (h.narrow (@part (moreCode h E) x q)) b) n _ _ _ _ _ _ _ x e (n7 e h14 h15)) n5 n6

/-- What a claim about the call `x` is. -/
abbrev ClaimOf (x : CallArgs) : Nat → Nat → Prop := RangeClaim preB x.b x.pb

/-- **What the first try needs**, in the narrowed host. The hypotheses: the places of the four texts of the loop. -/
noncomputable def firstN {x : CallArgs} (hF : @FoldHostOK h.toHost (moreCode h E) C R k0 k1 x) (hs : SliceOk x.work x.wlen) (lo hi : BitVec 64)
    {j1 j2 j3 j4 : Nat} (hj1 : @XInfixAt (moreCode h E) kindCode j1) (hj2 : @XInfixAt (moreCode h E) GateR.code j2)
    (hj3 : @XInfixAt (moreCode h E) StepR.code j3) (hj4 : @XInfixAt (moreCode h E) FoldR.codeR j4)
    (q : FrontGhost (@MMi (moreCode h E) x).I) (hq : Known (moreCode h E) x q) (hb : BootOK x) (hel : ElOK x) :
    @FirstAt ((moreCode h E).narrow (@part (moreCode h E) x q)) (sign false) C R k0 k1 (ownN r h E hc hr _ false) x lo hi (ClaimOf x lo.toNat hi.toNat) :=
  @FirstAt.mk ((moreCode h E).narrow (@part (moreCode h E) x q)) (sign false) C R k0 k1 _ x lo hi _ (ownN_reads r h E hc hr _ false x)
    (cutN r h E hc hr _ false hi.toNat) (cutN_ok r h E hc hr hF hs hb hel hq false hi.toNat) (recordM3R ((mapAtOf x).M.lim2 x.b.size))
    (@rangeFold_at (h.narrow (@part (moreCode h E) x q)) (hostOf_narrow _) E (@Rest.given r (h.narrow (@part (moreCode h E) x q)) (hostOf_narrow _)) x _ _ _ _ hj1 hj2 hj3 hj4)
    (fun H => @rangeEnd_at (h.narrow (@part (moreCode h E) x q)) (sign false) df dfa x lo.toNat hi.toNat H)

/-- **What a later try needs**, in the narrowed host. -/
noncomputable def laterN {x : CallArgs} (hF : @FoldHostOK h.toHost (moreCode h E) C R k0 k1 x) (hs : SliceOk x.work x.wlen) (n : Nat)
    (q : FrontGhost (@MMi (moreCode h E) x).I) (hq : Known (moreCode h E) x q) (hb : BootOK x) (hel : ElOK x) (b : Bool) :
    @LaterAt ((moreCode h E).narrow (@part (moreCode h E) x q)) (sign b) C R k0 k1 (ownN r h E hc hr _ b) x n (ClaimOf x 0 n) :=
  @LaterAt.mk ((moreCode h E).narrow (@part (moreCode h E) x q)) (sign b) C R k0 k1 _ x n _ (ownN_reads r h E hc hr _ b x)
    (cutN r h E hc hr _ b n) (cutN_ok r h E hc hr hF hs hb hel hq b n) (recordM3R ((mapAtOf x).M.lim2 x.b.size))
    (@ConLecheX86.F2.Prove.F9.ClCheckCap.PartsCE.fold ((moreCode h E).narrow (@part (moreCode h E) x q)) (sign b) C R k0 k1
      (@PartsF2.toPartsCE (sign b) ((moreCode h E).narrow (@part (moreCode h E) x q)) C R k0 k1 (ownN r h E hc hr _ b)) x)
    (fun H => @rangeEnd_at (h.narrow (@part (moreCode h E) x q)) (sign b) df dfa x 0 n H)

/-- **What `cl_parse` leaves for the fold**, in the release's words: the same property that the release's top theorem hands from its
first call to its second. -/
def Between [XHost] (k0 k1 : Nat) : CallArgs → List (BitVec 8) → Prop :=
  InvOfH C R k0 k1 (JAC (fun _ _ [H : XHost] [HostOf C R] [S : ConLecheX86.F2.Flush.Tiers.SecondRun] hc hr => (ownIn r H S hc hr).parts) k0 k1)

omit hh in
/-- The release's routines and exits stand beside more code too. -/
theorem around_more (A : @Around h) : @Around (moreCode h E) := by
  obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, ⟨_, a4⟩, ⟨_, a5⟩, ⟨_, a6⟩, ⟨_, a7⟩, ⟨_, a8⟩, ⟨_, a9⟩, a10⟩ := A
  exact @Around.mk (moreCode h E) ⟨_, xinfix_moreCode h E a1⟩ ⟨_, xinfix_moreCode h E a2⟩ ⟨_, xinfix_moreCode h E a3⟩ ⟨_, xinfix_moreCode h E a4⟩ ⟨_, xinfix_moreCode h E a5⟩
    ⟨_, xinfix_moreCode h E a6⟩ ⟨_, xinfix_moreCode h E a7⟩ ⟨_, xinfix_moreCode h E a8⟩ ⟨_, xinfix_moreCode h E a9⟩ (meets_moreCode h E a10)

include hc hr in
set_option maxHeartbeats 1000000 in
/-- **An exit 0 of `rg_cl_fold` is the worker's claim, at the release's own parts.**

`h`: the host of a checked call of the release's text (`HostOf`); `moreCode h E`: the same host, in which the spans of `E` may be
executed too. Run from the label `rg_cl_fold`, called by the calling convention with the arguments of `cl_fold` and the range `lo`, `hi`
in `rdx`, `rcx`, over the memory that `cl_parse` leaves (`Between`), the program comes back to its caller with 1, 2 or 3, or with 0, and
then con-leche accepts the records `lo ≤ k < hi` of the file, each in the environment of all records before it (`RangeClaim`).

The hypotheses:
`r`: three theorems of the release (`Rest`);
`hc`, `hr`: the release's text and its read-only data stand at `k0` and `k1`;
`hk`, `hj1` to `hj4`: the texts of `rg_cl_fold`, `rg_decl_kind`, `rg_decl_gate`, `rg_decl_step` and `rg_drv_fold` stand in the program;
`hcall`: the call, with the memory; `R` is what the caller keeps;
`hg`: the call's arguments and its access to memory, as in the release's call of `cl_fold`, and the range. -/
theorem cl_fold_claim {k j1 j2 j3 j4 : Nat} (hk : @XInfixAt (moreCode h E) EntryR.code k) (hj1 : @XInfixAt (moreCode h E) kindCode j1)
    (hj2 : @XInfixAt (moreCode h E) GateR.code j2) (hj3 : @XInfixAt (moreCode h E) StepR.code j3) (hj4 : @XInfixAt (moreCode h E) FoldR.codeR j4)
    {x : CallArgs} {lo hi : BitVec 64} {F : SepProp} {ra : Int64} {t : MachineData}
    (hcall : Kraken.X64.SysV.Call 0 (Satisfies (callPreFold C R k0 k1 (Between r k0 k1) x ∗ F)) ra t)
    (hg : @GivenAt (moreCode h E) C R k0 k1 x lo hi t) :
    @Runs (moreCode h E) (Kraken.Labels.label! "rg_cl_fold") t (@Ended (moreCode h E) (RangeClaim preB x.b x.pb lo.toNat hi.toNat) F ra t) := by
  have hacc : @CallAccFold (moreCode h E) C R k0 k1 x t := @GivenAt.acc (moreCode h E) _ _ _ _ _ _ _ _ hg
  have hs : SliceOk x.work x.wlen := (@GivenAt.call (moreCode h E) _ _ _ _ _ _ _ _ hg).2.2.2.2.2.2.2.2.1
  have hF : @FoldHostOK h.toHost (moreCode h E) C R k0 k1 x := @foldHostOK_of_acc (moreCode h E) C R k0 k1 x t hacc
  have A0 : @Around h := around_at (ro := R)
  have A := around_more h E A0
  obtain ⟨_, hmark⟩ := @Around.mark (moreCode h E) A
  obtain ⟨_, hrej⟩ := @Around.reject (moreCode h E) A
  obtain ⟨_, hdec⟩ := @Around.decline (moreCode h E) A
  obtain ⟨_, hexh⟩ := @Around.exhausted (moreCode h E) A
  obtain ⟨_, hlea⟩ := @Around.leave (moreCode h E) A
  have hmem := sysv_call_heap (by decide : 0 ≤ 2 ^ 64) hcall
  have hI : ∀ y w s, @CallAccFold (moreCode h E) C R k0 k1 y s → Between r k0 k1 y w →
      pointsToBytes y.work w ∗ pointsToBytesRO y.pins (bytesOf y.pb) ∗ textImage C R k0 k1 ⊢
        @JAgain (moreCode h E) (sign false) C R k0 k1 (own r h E (sign false) hc hr) y ∗ anyHeap := by
    intro y w s hacc hI
    refine entails_trans (pre_of_invOfH h (@foldHostOK_of_acc (moreCode h E) C R k0 k1 y s hacc) hh hI) (sepConj_mono_left ?_)
    letI := ConLecheX86.F2.Flush.Tiers.firstRun
    exact entails_trans (jOfPartsA_out (fun hc hr => (ownIn r _ _ hc hr).parts) hc hr y) (Entails.of_eq (ja_again _ y))
  have htry : @Tries (moreCode h E) (sign false) C R k0 k1 (own r h E (sign false) hc hr) (ClaimOf x) x lo hi F ra t := by
    refine tries_of (moreCode h E) (own r h E (sign false) hc hr) (ownN r h E hc hr) (own_reads r h E hc hr false x) (fun q hq => hq.2.2.2) hF hs hacc.2.2.1 A
      (fun q hq hb hel => firstN r h E hc hr hF hs lo hi hj1 hj2 hj3 hj4 q hq hb hel) (fun q hq hb hel b => laterN r h E hc hr hF hs hi.toNat q hq hb hel b) hacc.2.2.2.1 (work_bytes hmem)
  refine @EntryR.fold_rangeClaim (moreCode h E) (sign false) C R k0 k1 rfl _ hk _ hmark _ _ _ _ hrej hdec hexh hlea (own r h E (sign false) hc hr) (Between r k0 k1) hI
    (fun a => ConLecheX86.F2.Compose.B.htbl2_of_htbl (ConLecheX86.F2.Compose.B.htbl_f2 k0 k1 hc hr) a) x
    (@ViewCells.loFree_of (moreCode h E) (sign false) C R k0 k1 _ x (own_reads r h E hc hr false x) hs (layout_ok (fun w hw => hI x w t hacc hw) hmem)) lo hi preB F ra t htry hcall hg

end

/-- **The same for a program that is the release's text with more behind it** (`HostWith`; `hostWith_call` gives it for the host of a
checked call): it is enough that the five texts of the worker are parts of what is added. -/
theorem cl_fold_claim_with (r : Rest) {extra : Program} [H : XHost] [hw : HostWith C extra R] {k0 k1 : Nat} (hc : Code C k0) (hr : Code R k1)
    (h0 : EntryR.code <:+: extra) (h1 : kindCode <:+: extra) (h2 : GateR.code <:+: extra) (h3 : StepR.code <:+: extra) (h4 : FoldR.codeR <:+: extra)
    {x : CallArgs} {lo hi : BitVec 64} {F : SepProp} {ra : Int64} {t : MachineData}
    (hcall : Kraken.X64.SysV.Call 0 (Satisfies (callPreFold C R k0 k1 (Between r k0 k1) x ∗ F)) ra t) (hg : GivenAt C R k0 k1 x lo hi t) :
    Runs (Kraken.Labels.label! "rg_cl_fold") t (Ended (RangeClaim preB x.b x.pb lo.toNat hi.toNat) F ra t) := by
  obtain ⟨_, p0⟩ := hw.placed h0
  obtain ⟨_, p1⟩ := hw.placed h1
  obtain ⟨_, p2⟩ := hw.placed h2
  obtain ⟨_, p3⟩ := hw.placed h3
  obtain ⟨_, p4⟩ := hw.placed h4
  obtain ⟨h, E, ho, rfl, -⟩ := hw.out
  exact @cl_fold_claim r h ho E k0 k1 hc hr _ _ _ _ _ p0 p1 p2 p3 p4 x lo hi F ra t hcall hg

end Doppio.Par.Release

#print axioms Doppio.Par.Release.cl_fold_claim_with
