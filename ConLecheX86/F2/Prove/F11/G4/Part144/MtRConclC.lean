import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.G4.Part144.MtRConclB
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.P2Major
import ConLecheX86.F2.Prove.F7.Whnf
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.Part144.MtRConclC
import ConLecheX86.Prove.F11.DreadSlotsModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC inferC defeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.ConclC
open_if_ns ConLecheX86.Prove.F11.G4.Part144.ConclC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

open ConLecheX86.Prove.F11.G4.P6 hiding mtC pbC
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt
open_if_ns ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy ConLecheX86.F2.Prove.F11.G4.Part144.Mt
open ConLecheX86.F2.Prove.F11.G4.Part144.ConclB

variable (T : TierI) [XHost]

/-- **Every handle the spine buffer stands for is live.** `spine_fill`'s model step is `getAppArgs`, which on a well-formed store at a live node is the store's pure `appArgsP` and leaves
the state (`Dread.getAppArgs_run`), and every argument of a live spine is live
(`Dread.SlotsModel.appArgsP_live`). The caller carries the result forward with its calls' own `Ext`. -/
theorem cc_spine_live {σ0 σ' : RState} {res : Handle} {v : List Handle}
    (hwf : σ0.store.WF2) (hl : LiveE σ0.store res)
    (hm : (@getAppArgs RState T.I coreWalkFuel res).run σ0 = .ok (v, σ')) :
    ∀ h ∈ v, LiveE σ0.store h := by
  have hst : @IndCtx.store RState T.I σ0 = σ0.store := T.store_eq σ0
  rw [@Dread.getAppArgs_run RState T.I σ0 (by rw [hst]; exact hwf.toWF) coreWalkFuel res
      (by rw [hst]; exact hl) (WalkPureAux.lt_fuel (ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hl))] at hm
  simp only [Except.ok.injEq, Prod.mk.injEq] at hm
  intro h hh
  rw [← hm.1, hst] at hh
  exact (Dread.SlotsModel.appArgsP_live hwf.toWF res hl h hh).1

/-- The thirteen frame slots at call 5's return. -/
def Slots5 (a : IArgs T MtA) (p : Pre4) (n : Nat) (buf : BitVec 64) (sp : BitVec 64) : SepProp :=
  (sp ↦₆₄ BitVec.ofNat 64 a.a.c) ∗ ((sp + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.d) ∗
    ((sp + 16#64) ↦₆₄ p.ciA) ∗ ((sp + 24#64) ↦₆₄ p.fvsA) ∗
    ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 p.res) ∗ ((sp + 40#64) ↦₆₄ p.wsA) ∗
    ((sp + 48#64) ↦₆₄ p.ihsA) ∗ cellsDown (sp + 56#64) 4 ∗
    ((sp + 88#64) ↦₆₄ BitVec.ofNat 64 n) ∗ ((sp + 96#64) ↦₆₄ buf)

/-- The memory at call 5's return. -/
def Mem5 (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (p : Pre4) (l : Nat)
    (ihs : List Handle) (x5 : KImg T.V) (φ5 : Nat) (n : Nat) (spine : List Handle)
    (buf rt5 sp : BitVec 64) : SepProp :=
  SavedSlots sp ra t ∗ Slots5 T a p n buf sp ∗
    KCells T.V a.S a.B x5 ∗ KnotWords a.S a.lim φ5 false ∗ IbRoom a.S a.rb rt5 a.rl ∗
    (GRO a.a.G a.a.g a.a.q ∗ CctRO a.a.X a.a.x) ∗ RoomRecs T a p l ihs buf ∗
    (IbList buf (u32s spine) ∗
      memRegion (buf + BitVec.ofNat 64 (4 * n)) (rt5.toNat - (buf.toNat + 4 * n))) ∗
    memRegion a.lo (sp.toNat - a.lo.toNat) ∗ R

/-- The thirteen frame slots at call 7's return: call 6's answer sits in the low half of slot 72, and the
four scratch slots hold whatever the earlier steps left. -/
def Slots7 (a : IArgs T MtA) (p : Pre4) (n : Nat) (buf : BitVec 64) (sp : BitVec 64)
    (v56 v64 v72 v80 : BitVec 64) : SepProp :=
  (sp ↦₆₄ BitVec.ofNat 64 a.a.c) ∗ ((sp + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.d) ∗
    ((sp + 16#64) ↦₆₄ p.ciA) ∗ ((sp + 24#64) ↦₆₄ p.fvsA) ∗
    ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 p.res) ∗ ((sp + 40#64) ↦₆₄ p.wsA) ∗
    ((sp + 48#64) ↦₆₄ p.ihsA) ∗ ((sp + 56#64) ↦₆₄ v56) ∗ ((sp + 64#64) ↦₆₄ v64) ∗
    ((sp + 72#64) ↦₆₄ v72) ∗ ((sp + 80#64) ↦₆₄ v80) ∗
    ((sp + 88#64) ↦₆₄ BitVec.ofNat 64 n) ∗ ((sp + 96#64) ↦₆₄ buf)

/-- **THE INTERFACE AT CALL 8**: the memory at call 7's return, which is the memory at the first instruction
of call 8's five loads. The cut table's vocabulary throughout, with two differences from `Mem5` that the two
calls made: the room's top is `rt7` (what `ib_gen_mot_var` took is the junk region `[rt5, rt7)`) and the CCT
is open. -/
def Mem7 (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (p : Pre4) (l : Nat)
    (ihs : List Handle) (x7 : KImg T.V) (φ7 : Nat) (n : Nat) (spine : List Handle)
    (cx w0 w1 w2 : BitVec 64) (v56 v64 v72 v80 : BitVec 64) (buf rt5 rt7 sp : BitVec 64) : SepProp :=
  SavedSlots sp ra t ∗ Slots7 T a p n buf sp v56 v64 v72 v80 ∗
    KCells T.V a.S a.B x7 ∗ KnotWords a.S a.lim φ7 false ∗ IbRoom a.S a.rb rt7 a.rl ∗
    (GRO a.a.G a.a.g a.a.q ∗ ConLecheX86.Prove.F11.G4.Part144.ConclC.CctOpen cx a.a.x w0 w1 w2) ∗ RoomRecs T a p l ihs buf ∗
    (IbList buf (u32s spine) ∗
      memRegion (buf + BitVec.ofNat 64 (4 * n)) (rt5.toNat - (buf.toNat + 4 * n))) ∗
    memRegion rt5 (rt7.toNat - rt5.toNat) ∗
    memRegion a.lo (sp.toNat - a.lo.toNat) ∗ R

open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits)

theorem mem7_tmaj_fold (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (p : Pre4)
    (l : Nat) (ihs : List Handle) (x : KImg T.V) (φ : Nat) (n : Nat) (spine : List Handle)
    (cx w0 w1 w2 : BitVec 64) (v56 v64 v72 v80 : BitVec 64) (buf rt5 rt7 sp : BitVec 64)
    (c : Nat) (hc : c < a.a.g.cls.length)
    (hci : p.ciA = gMS a.a.q.gw + BitVec.ofNat 64 (64 * c))
    (tm : List (BitVec 64)) (htmok : TmOK a.a.g.cls[c] tm) (hrdtm : RdOK p.ciA 64) :
    (SavedSlots sp ra t ∗ Slots7 T a p n buf sp v56 v64 v72 v80 ∗
      KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt7 a.rl ∗
      ((((p.ciA ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) (a.a.g.cls[c]).ds ∗ HsRO (tmPfvs tm) (a.a.g.cls[c]).pfvs ∗
            CsRO (tmCtors tm) (a.a.g.cls[c]).ctors ∗ NfsTblRO (tmNfs tm) (a.a.g.cls[c]).nfs) ∗
          ConLecheX86.Prove.F11.G4.Part144.ConclC.cc_groTmajHole a.a.G a.a.g a.a.q c) ∗ ConLecheX86.Prove.F11.G4.Part144.ConclC.CctOpen cx a.a.x w0 w1 w2) ∗ RoomRecs T a p l ihs buf ∗
      (IbList buf (u32s spine) ∗
        memRegion (buf + BitVec.ofNat 64 (4 * n)) (rt5.toNat - (buf.toNat + 4 * n))) ∗
      memRegion rt5 (rt7.toNat - rt5.toNat) ∗
      memRegion a.lo (sp.toNat - a.lo.toNat) ∗ R) ⊢
      Mem7 T a R ra t p l ihs x φ n spine cx w0 w1 w2 v56 v64 v72 v80 buf rt5 rt7 sp := by
  unfold Mem7
  rw [ConLecheX86.Prove.F11.G4.Part144.ConclC.cc_gro_tmaj_split hc, ← hci]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (sepConj_mono_left
      (ConLecheX86.F2.Prove.F11.G4.P2.Major.tmaj_fold p.ciA _ tm ⟨htmok, hrdtm⟩))))))))

/-- **`Mem5` with the CCT record open**, the form the caller has it in; everything else of `Mem5` untouched.
Out of range of the class table this is the whole of the hand-over's fold: the target major is the function's
own there, owned inside `RoomRecs`' `TmHeld`, and joining its words back is a rewrite. -/
theorem mem5_cct_fold (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (p : Pre4)
    (l : Nat) (ihs : List Handle) (x : KImg T.V) (φ : Nat) (n : Nat) (spine : List Handle)
    (w0 w1 w2 : BitVec 64) (buf rt5 sp : BitVec 64)
    (hcok : CctOK a.a.x [w0, w1, w2]) (hrdX : RdOK a.a.X 24)
    (hrdk : RdOK w2 (8 * a.a.x.kinds.length)) :
    (SavedSlots sp ra t ∗ Slots5 T a p n buf sp ∗
      KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt5 a.rl ∗
      (GRO a.a.G a.a.g a.a.q ∗ ConLecheX86.Prove.F11.G4.Part144.ConclC.CctOpen a.a.X a.a.x w0 w1 w2) ∗ RoomRecs T a p l ihs buf ∗
      (IbList buf (u32s spine) ∗
        memRegion (buf + BitVec.ofNat 64 (4 * n)) (rt5.toNat - (buf.toNat + 4 * n))) ∗
      memRegion a.lo (sp.toNat - a.lo.toNat) ∗ R) ⊢
      Mem5 T a R ra t p l ihs x φ n spine buf rt5 sp := by
  unfold Mem5
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
      (ConLecheX86.Prove.F11.G4.Part144.ConclC.cct_fold a.a.X a.a.x w0 w1 w2 hcok hrdX hrdk)))))))

/-- **`Mem5` with BOTH read-only records open**, the form the caller has in range of the class table: the
class record is the `c`-th TMAJ of the G's MS, opened by `gro_tmaj_split`, and its eight words are cells with
word 0 in halves. -/
theorem mem5_tmaj_fold (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (p : Pre4)
    (l : Nat) (ihs : List Handle) (x : KImg T.V) (φ : Nat) (n : Nat) (spine : List Handle)
    (w0 w1 w2 : BitVec 64) (buf rt5 sp : BitVec 64)
    (c : Nat) (hc : c < a.a.g.cls.length)
    (hci : p.ciA = gMS a.a.q.gw + BitVec.ofNat 64 (64 * c))
    (tm : List (BitVec 64)) (htmok : TmOK a.a.g.cls[c] tm) (hrdtm : RdOK p.ciA 64)
    (hcok : CctOK a.a.x [w0, w1, w2]) (hrdX : RdOK a.a.X 24)
    (hrdk : RdOK w2 (8 * a.a.x.kinds.length)) :
    (SavedSlots sp ra t ∗ Slots5 T a p n buf sp ∗
      KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt5 a.rl ∗
      ((((p.ciA ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) (a.a.g.cls[c]).ds ∗ HsRO (tmPfvs tm) (a.a.g.cls[c]).pfvs ∗
            CsRO (tmCtors tm) (a.a.g.cls[c]).ctors ∗ NfsTblRO (tmNfs tm) (a.a.g.cls[c]).nfs) ∗
          ConLecheX86.Prove.F11.G4.Part144.ConclC.cc_groTmajHole a.a.G a.a.g a.a.q c) ∗ ConLecheX86.Prove.F11.G4.Part144.ConclC.CctOpen a.a.X a.a.x w0 w1 w2) ∗
        RoomRecs T a p l ihs buf ∗
      (IbList buf (u32s spine) ∗
        memRegion (buf + BitVec.ofNat 64 (4 * n)) (rt5.toNat - (buf.toNat + 4 * n))) ∗
      memRegion a.lo (sp.toNat - a.lo.toNat) ∗ R) ⊢
      Mem5 T a R ra t p l ihs x φ n spine buf rt5 sp := by
  unfold Mem5
  rw [ConLecheX86.Prove.F11.G4.Part144.ConclC.cc_gro_tmaj_split hc, ← hci]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (sepConj_mono
      (sepConj_mono_left (ConLecheX86.F2.Prove.F11.G4.P2.Major.tmaj_fold p.ciA _ tm ⟨htmok, hrdtm⟩))
      (ConLecheX86.Prove.F11.G4.Part144.ConclC.cct_fold a.a.X a.a.x w0 w1 w2 hcok hrdX hrdk)))))))

/-- **The memory of the tail with the room's records joined up to the room's top**: `Mem7` with the spine
buffer the conclusion filled, its padding and the junk the two calls left above it given back to the records.
This is the form the `cp1` cut asks for, minus the array `ib_alloc` has not handed out yet. -/
def Mem10 (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (p : Pre4) (l : Nat)
    (ihs : List Handle) (x : KImg T.V) (φ : Nat) (n : Nat) (cx w0 w1 w2 : BitVec 64)
    (v56 v64 v72 v80 : BitVec 64) (buf allA sp : BitVec 64) : SepProp :=
  SavedSlots sp ra t ∗ Slots7 T a p n buf sp v56 v64 v72 v80 ∗
    KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb allA a.rl ∗
    (GRO a.a.G a.a.g a.a.q ∗ ConLecheX86.Prove.F11.G4.Part144.ConclC.CctOpen cx a.a.x w0 w1 w2) ∗ RoomRecs T a p l ihs allA ∗
    memRegion a.lo (sp.toNat - a.lo.toNat) ∗ R

/-- **The spine buffer and the junk above it given back.** The only step of the hand-over that is a weakening
and not a rearrangement: the filled buffer is `4 n` owned bytes, and those bytes, the padding and the junk
`[rt5, allA)` are exactly the bytes between the ihs array and the room's top. -/
theorem mem7_up (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (p : Pre4) (l : Nat)
    (ihs : List Handle) (x : KImg T.V) (φ : Nat) (n : Nat) (spine : List Handle)
    (cx w0 w1 w2 v56 v64 v72 v80 : BitVec 64) (buf rt5 allA sp : BitVec 64)
    (hspine : spine.length = n)
    (hihsE : p.ihsA.toNat + 4 * a.a.x.nF ≤ buf.toNat)
    (hbufn : buf.toNat + 4 * n ≤ rt5.toNat) (hrt5 : rt5.toNat ≤ allA.toNat) :
    Mem7 T a R ra t p l ihs x φ n spine cx w0 w1 w2 v56 v64 v72 v80 buf rt5 allA sp ⊢
      Mem10 T a R ra t p l ihs x φ n cx w0 w1 w2 v56 v64 v72 v80 buf allA sp := by
  have hu : (u32s spine).length = n := by rw [List.length_map]; exact hspine
  have hbn : (buf + BitVec.ofNat 64 (4 * n)).toNat = buf.toNat + 4 * n :=
    toNat_add_ofNat (by have := rt5.isLt; omega)
  have hsp : IbList buf (u32s spine) ⊢
      memRegion buf ((buf + BitVec.ofNat 64 (4 * n)).toNat - buf.toNat) := by
    rw [hbn, show buf.toNat + 4 * n - buf.toNat = 4 * (u32s spine).length from by rw [hu]; omega]
    exact ibList_memRegion _ _ (by rw [hu]; have := rt5.isLt; omega)
  have hie : (p.ihsA + BitVec.ofNat 64 (4 * a.a.x.nF)).toNat = p.ihsA.toNat + 4 * a.a.x.nF :=
    toNat_add_ofNat (by have := buf.isLt; omega)
  refine Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (sepConj_mono_left hsp))))))))) ?_
  unfold Mem10 ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.RoomRecs
  rw [← hie,
    ← memRegion_join (lo := p.ihsA + BitVec.ofNat 64 (4 * a.a.x.nF)) (mid := buf) (hi := allA)
      (by omega) (by omega),
    ← memRegion_join (lo := buf) (mid := buf + BitVec.ofNat 64 (4 * n)) (hi := allA)
      (by omega) (by omega),
    ← memRegion_join (lo := buf + BitVec.ofNat 64 (4 * n)) (mid := rt5) (hi := allA)
      (by omega) hrt5, ← hbn]
  xent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
set_option x86wp.loop.litIndex true in
/-- **Call 10 and the fall-through into `cp1`**: `ib_alloc(rdi 4 (nF + l))` at the room's top, the array's
base stored into frame slot 56 and `rcx` zeroed, then the block ends and control falls into
`ib_class_minor_ty__cp1` at `j = 0`. -/
theorem r_concl_tail10 {k : Nat} (hk : XInfixAt mtCodeF2 k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (gc : GC T)
    (n : Nat) (spine : List Handle) (buf rt5 : BitVec 64)
    (w0 w1 w2 v56 v64 v72 v80 : BitVec 64) (s : MachineData)
    (hrt : gc.rt = gc.allA + BitVec.ofNat 64 (round8 (4 * (a.a.x.nF + gc.l))))
    (hsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 136#64)
    (hbx : s.regs.rbx.toBitVec = a.a.G) (h12 : s.regs.r12.toBitVec = a.a.X)
    (hbp : s.regs.rbp.toBitVec.toNat = gc.l) (hax : s.regs.rax.toBitVec.toNat = gc.concl)
    (h14s : s.regs.r14 = t.regs.r14) (h15s : s.regs.r15 = t.regs.r15)
    (hdf : s.df = false) (hkept : Kept t s)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B)
    (hent : ∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (mtC T (nd + 64)).args a s0 ∧
      (mtC T (nd + 64)).acc a s0)
    (hal16 : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hlrec : gc.l = (recsUpto a.a.x a.a.x.nF).length) (hihl : gc.ihs.length = gc.l)
    (hfvl : gc.fvs.length = a.a.x.nF) (hbsl : gc.bs.length = a.a.x.nF)
    (htmat : TmAt T a gc.toPre4) (hlive : GhLive gc.σ.store gc.toPre4 gc.ihs)
    (hcl : LiveE gc.σ.store gc.concl)
    (hcd : @Mt.CDone RState T.I a.a.g a.a.c a.a.x a.a.d a.σ gc.bs gc.ihs gc.concl gc.σ)
    (hbseq : gc.bs = gc.fvs.map (Dread.fvarTyP gc.σ.store))
    (hrep : KRep T.V a.fe gc.x gc.σ) (hgeo : IGeom T a.x gc.x) (hka : KAcc T.V a.S a.B gc.x)
    (hext : a.σ.store.Ext gc.σ.store) (hphi : gc.φ ≤ a.φ)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store gc.σ.store a.x.img gc.x.img)
    (hrtle : a.rt.toNat ≤ gc.allA.toNat) (hroom : IbRoomOK a.rb gc.allA a.rl)
    (haddr : Addrs T a gc.toPre4 gc.allA)
    (hcok : CctOK a.a.x [w0, w1, w2]) (hrdX : RdOK a.a.X 24)
    (hrdk : RdOK w2 (8 * a.a.x.kinds.length))
    (hspine : spine.length = n) (hbufn : buf.toNat + 4 * n ≤ rt5.toNat)
    (hbufle : gc.toPre4.ihsA.toNat + 4 * a.a.x.nF ≤ buf.toNat)
    (hrt5 : rt5.toNat ≤ gc.allA.toNat) (hlnF : gc.l ≤ a.a.x.nF) :
    wpS ⸨prog|
  movl %eax, 80(%rsp)
  movl 4(%r12), %edi
  addq %rbp, %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 56(%rsp)
  xorl %ecx, %ecx⸩
      (fun s' => Runs (Host.addrOf (k + List.length ConLecheX86.F2.Prove.F11.G4.P6.MinorTy.b0 + List.length ConLecheX86.F2.Prove.F11.G4.P6.MinorTy.b1 +
          List.length ConLecheX86.F2.Prove.F11.G4.P6.MinorTy.b2 + List.length ConLecheX86.F2.Prove.F11.G4.P6.MinorTy.b3)) s'
        ((cuts2 T nd a R ra t).Tgt ((mtC T (nd + 64)).Outcome 0 a R ra t) (a.a.x.nF + gc.l + 3)))
      (fun a_1 s' => Runs a_1 s'
        ((cuts2 T nd a R ra t).Tgt ((mtC T (nd + 64)).Outcome 0 a R ra t) (a.a.x.nF + gc.l + 3)))
      s (SepProp.Satisfies (Mem7 T a R ra t gc.toPre4 gc.l gc.ihs gc.x gc.φ n spine
        a.a.X w0 w1 w2 v56 v64 v72 v80 buf rt5 gc.allA s.regs.rsp.toBitVec)) := by
  obtain ⟨s0, hs0, hargs, hacc⟩ := hent
  obtain ⟨-, -, hmr, -, hftop, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hc0, -, -, hdnf, -, -⟩ := id hmr
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (144 + (nd + 64)) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec := by
    rw [hsp]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := s.regs.rsp.toBitVec.isLt; omega
  have hspN : s.regs.rsp.toBitVec.toNat + 136 = t.regs.rsp.toBitVec.toNat := by
    rw [← hts, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := t.regs.rsp.toBitVec.isLt; omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) (by omega)
  rw [hts] at hsr hsw
  have halS : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hwr56 : WrOK (s.regs.rsp.toBitVec + 56#64) 8 := hsw.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hwr80 : WrOK (s.regs.rsp.toBitVec + 80#64) 8 := hsw.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hnF : (BitVec.extractLsb' 32 32 w0).toNat = a.a.x.nF := hcok.nf
  have hnFlt := (BitVec.extractLsb' 32 32 w0).isLt
  have hrd := hrdX
  rw [← h12] at hrd
  refine P2.wpS_sat_ent (mem7_up T a R ra t gc.toPre4 gc.l gc.ihs gc.x gc.φ n spine a.a.X w0 w1 w2
    v56 v64 v72 v80 buf rt5 gc.allA s.regs.rsp.toBitVec hspine hbufle hbufn hrt5) ?_
  unfold Mem10 Slots7 ConLecheX86.Prove.F11.G4.Part144.ConclC.CctOpen
  rw [← h12]
  have hbig : 4 * (a.a.x.nF + gc.l) < 2 ^ 64 := by
    have h2 := haddr.fvs2
    have h3 := haddr.ws2
    have h4 := haddr.ihs2
    have := gc.allA.isLt
    rw [hfvl] at h2
    omega
  have hlo' : s.regs.rsp.toBitVec -
      BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := a.lo.isLt; have := s.regs.rsp.toBitVec.isLt; omega
  have hwrA : WrOK gc.allA (a.rl.toNat - gc.allA.toNat) := room_wr T hacc hrtle (by
    have := hroom.le2; omega)
  xstep 4
  have hrdiN : ((s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.extractLsb' 32 32 w0)) <<< 2).toNat
      = 4 * (a.a.x.nF + gc.l) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_setWidth, hnF, hbp,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  xcallRe hal with (⟨a.rb, gc.allA, a.rl⟩ : AllocArgs)
  case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
  case hroom => omega
  case hD => have := s.regs.rsp.toBitVec.isLt; omega
  case hmem =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hlo', h14s, h14]
    xent
  case hal => exact halS
  case hdf => first | rfl | exact hdf
  case hargs => exact hroom
  case hacc =>
    show IbRoomAcc _ _ _
    show IbRoomAcc _ _ _
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [h14s, h14]
    exact ⟨hra.1, hra.2.1, hra.2.2.1, hwrA⟩
  case hstk =>
    obtain ⟨hsr8, hsw8⟩ := harea.guard (slack := 144) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 from by
      rw [hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt; omega] at hsr8 hsw8
    refine ⟨hsr8.within ?_, hsw8.within ?_⟩ <;>
      simp only [Reg64s.get64, BitVec.sub_zero] <;> bv_omega
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14s
    · rw [F7.callEntry_r15]; exact h15s
    · exact ConLecheX86.Prove.F11.G4.Part144.ConclC.cc_end_any hm' (by xent)
  case hret =>
    intro s10 hres10
    refine P2.wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact Entails.refl _) (fun hpost => ?_)
    obtain ⟨hfit, hraxA⟩ := hpost
    simp only [Reg64s.get64, P2.callEntry_rdi', P2.callEntry_r14', hrdiN] at hfit ⊢
    rw [hlo', h14s, h14, ← hrt]
    have hr8le : gc.allA.toNat + round8 (4 * (a.a.x.nF + gc.l)) ≤ a.rl.toNat := by
      have h1 := ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_round8_lt (4 * (a.a.x.nF + gc.l))
      have h2 := ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_round8_mod (4 * (a.a.x.nF + gc.l))
      have h3 := hroom.al_top
      have h4 := hroom.al_lim
      have h5 := hroom.le2
      omega
    have hrtN : gc.rt.toNat = gc.allA.toNat + round8 (4 * (a.a.x.nF + gc.l)) := by
      rw [hrt, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := a.rl.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hroomOK' : IbRoomOK a.rb gc.rt a.rl := by
      refine ⟨?_, ?_, ?_, hroom.al_lim⟩
      · have := hroom.le1; omega
      · omega
      · have h2 := ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_round8_mod (4 * (a.a.x.nF + gc.l))
        have h3 := hroom.al_top
        omega
    have hrtle' : a.rt.toNat ≤ gc.rt.toNat := by
      have := ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_round8_ge (4 * (a.a.x.nF + gc.l)); omega
    have hallAfit : gc.allA.toNat + 4 * (a.a.x.nF + gc.l) ≤ gc.rt.toNat := by
      have := ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_round8_ge (4 * (a.a.x.nF + gc.l)); omega
    xstep 2
    xrun hk
    xcut (Cut.cp1 gc 0)
    · exact ⟨⟨hsp, hbx, h12, hbp, hlrec, hihl, hfvl, hbsl, htmat, hlive, hcl, (by first | rfl | exact h14s), (by first | rfl | exact h15s),
        (by first | rfl | exact hdf), hkept, h14, h15, ⟨s0, hs0, hargs, hacc⟩, hal16, hcd, hbseq,
        hrep, hgeo, hka, hext, hphi, hext_pk, hrtle', hroomOK', haddr, hallAfit⟩,
        Nat.zero_le _, trivial, hraxA⟩
    · have hw : gc.allA.toNat + round8 (4 * (a.a.x.nF + gc.l)) < 2 ^ 64 := by
        have := a.rl.isLt; omega
      have hv80 : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 gc.concl := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hax]
      rw [ConLecheX86.Prove.F11.G4.Part144.ConclC.take_zero_bs]
      have hrax10 : s10.regs.rax.toBitVec = gc.allA := hraxA
      refine Satisfies.mono ?_ (Satisfies.mono (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono (ConLecheX86.Prove.F11.G4.Part144.ConclC.alloc_all_at gc.allA a.a.x.nF gc.l hrtN hw)
          (sepConj_mono_left (ConLecheX86.Prove.F11.G4.Part144.ConclC.slot_lo_give _ _ _)))))) hm)
      rw [hrax10, hv80, h12]
      simp only [ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.ConclSlots, slotLo, cellsDown, sepConj_emp, Nat.mul_zero, Nat.sub_zero,
        BitVec.add_zero]
      rw [cctRO_eq, sepExists_sepConj_right, sepExists_sepConj_left, sepExists_sepConj_right,
        sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
        sepExists_sepConj_right]
      refine Entails.trans ?_ (Entails.sepExists_intro [w0, w1, w2])
      simp only [CctROw]
      rw [pure_sepConj_of_true ⟨hcok, hrdX, hrdk⟩, pointsToWords64RO_cons,
        pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp,
        ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves a.a.X w0, show cctKinds [w0, w1, w2] = w2 from rfl]
      xnormt
      xent
    · exact ConLecheX86.Prove.F11.G4.Part144.ConclC.cp1_meas_lt _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
set_option x86wp.loop.litIndex true in
theorem r_concl_calls89 {k : Nat} (hk : XInfixAt mtCodeF2 k) (nd : Nat)
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GH T)
    (σ7 : RState) (x7 : KImg T.V) (φ7 : Nat)
    (n : Nat) (spine : List Handle) (buf rt5 rt7 : BitVec 64) (mc capp : Handle)
    (w0 w1 w2 v56 v64 v72 v80 : BitVec 64) (s : MachineData)
    (hdi : s.regs.rdi.toBitVec.toNat = mc) (hsi : s.regs.rsi.toBitVec = buf)
    (hdx : s.regs.rdx.toBitVec.toNat = g.ci.nPc)
    (hv72 : (BitVec.extractLsb' 0 32 v72).toNat = capp)
    (hlmc : LiveE σ7.store mc) (hlcapp : LiveE σ7.store capp)
    (hsplive : ∀ h ∈ spine, LiveE σ7.store h)
    (hsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 136#64)
    (hbx : s.regs.rbx.toBitVec = a.a.G) (h12 : s.regs.r12.toBitVec = a.a.X)
    (hbp : s.regs.rbp.toBitVec.toNat = g.l)
    (h14s : s.regs.r14 = t.regs.r14) (h15s : s.regs.r15 = t.regs.r15)
    (hdf : s.df = false) (hkept : Kept t s)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B)
    (hent : ∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (mtC T (nd + 64)).args a s0 ∧
      (mtC T (nd + 64)).acc a s0)
    (hal16 : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hlrec : g.l = (recsUpto a.a.x a.a.x.nF).length) (hihl : g.ihs.length = g.l)
    (hfvl : g.fvs.length = a.a.x.nF) (hlnF : g.l ≤ a.a.x.nF)
    (htmat : TmAt T a g.toPre4) (hlive : GhLive σ7.store g.toPre4 g.ihs)
    (hrep : KRep T.V a.fe x7 σ7) (hgeo : IGeom T a.x x7) (hka : KAcc T.V a.S a.B x7)
    (hext : a.σ.store.Ext σ7.store) (hphi : φ7 ≤ a.φ)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ7.store a.x.img x7.img)
    (hrtle : a.rt.toNat ≤ buf.toNat) (hroom : IbRoomOK a.rb rt7 a.rl)
    (haddr : Addrs T a g.toPre4 buf)
    (hspine : spine.length = n) (hbufn : buf.toNat + 4 * n ≤ rt5.toNat)
    (hrt5 : rt5.toNat ≤ rt7.toNat)
    (hcok : CctOK a.a.x [w0, w1, w2]) (hrdX : RdOK a.a.X 24)
    (hrdk : RdOK w2 (8 * a.a.x.kinds.length))
    (hcd : ∀ (concl : Handle) (σ9 : RState),
      (@mkAppNF2 RState T.I mc (spine.drop g.ci.nPc ++ [capp])).run σ7 = .ok (concl, σ9) →
      (∀ h ∈ g.fvs, LiveE σ9.store h) →
      @Mt.CDone RState T.I a.a.g a.a.c a.a.x a.a.d a.σ (g.fvs.map (Dread.fvarTyP σ9.store)) g.ihs concl σ9) :
    wpS ⸨prog|
  movq 88(%rsp), %rcx
  callq mk_app_n
  movl %eax, %edi
  movl 72(%rsp), %esi
  callq st_mk_app
  movl %eax, 80(%rsp)
  movl 4(%r12), %edi
  addq %rbp, %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 56(%rsp)
  xorl %ecx, %ecx⸩
      (fun s' => Runs (Host.addrOf (k + List.length ConLecheX86.F2.Prove.F11.G4.P6.MinorTy.b0 + List.length ConLecheX86.F2.Prove.F11.G4.P6.MinorTy.b1 +
          List.length ConLecheX86.F2.Prove.F11.G4.P6.MinorTy.b2 + List.length ConLecheX86.F2.Prove.F11.G4.P6.MinorTy.b3)) s'
        ((cuts2 T nd a R ra t).Tgt ((mtC T (nd + 64)).Outcome 0 a R ra t) (a.a.x.nF + g.l + 3)))
      (fun a_1 s' => Runs a_1 s'
        ((cuts2 T nd a R ra t).Tgt ((mtC T (nd + 64)).Outcome 0 a R ra t) (a.a.x.nF + g.l + 3)))
      s (SepProp.Satisfies (Mem7 T a R ra t g.toPre4 g.l g.ihs x7 φ7 n spine
        a.a.X w0 w1 w2 v56 v64 v72 v80 buf rt5 rt7 s.regs.rsp.toBitVec)) := by
  obtain ⟨s0, hs0, hargs, hacc⟩ := hent
  obtain ⟨-, -, hmr, -, hftop, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (144 + (nd + 64)) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec := by
    rw [hsp]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := s.regs.rsp.toBitVec.isLt; omega
  have hspN : s.regs.rsp.toBitVec.toNat + 136 = t.regs.rsp.toBitVec.toNat := by
    rw [← hts, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := t.regs.rsp.toBitVec.isLt; omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) (by omega)
  rw [hts] at hsr hsw
  have halS : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hareaS : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h144 := harea.below (n := 144) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt; omega] at h144
  have hrd72 : RdOK (s.regs.rsp.toBitVec + 72#64) 8 := hsr.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hrd88 : RdOK (s.regs.rsp.toBitVec + 88#64) 8 := hsr.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hwr56 : WrOK (s.regs.rsp.toBitVec + 56#64) 8 := hsw.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hwr80 : WrOK (s.regs.rsp.toBitVec + 80#64) 8 := hsw.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hn64 : n < 2 ^ 64 := by have := rt5.isLt; omega
  have hc88 : (BitVec.ofNat 64 n).toNat = n := ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_ofNat_toNat hn64
  have hcapp32 : capp < 2 ^ 32 := by
    rw [← hv72]; exact (BitVec.extractLsb' 0 32 v72).isLt
  have h32sp : ∀ h ∈ spine.drop g.ci.nPc, h < 2 ^ 32 := fun h hh =>
    (ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hrep.1 (hsplive h (List.mem_of_mem_drop hh))).2.2.2.2
  have hrdbuf : RdOK (buf + BitVec.ofNat 64 (4 * g.ci.nPc)) (4 * (spine.drop g.ci.nPc).length) := by
    by_cases hnp : g.ci.nPc ≤ n
    · have hlen : (spine.drop g.ci.nPc).length = n - g.ci.nPc := by
        rw [List.length_drop, hspine]
      have hofs : (buf + BitVec.ofNat 64 (4 * g.ci.nPc)).toNat = buf.toNat + 4 * g.ci.nPc :=
        toNat_add_ofNat (by have := rt5.isLt; omega)
      have hrl := hroom.le2
      refine room_rd T hacc ?_ ?_
      · rw [hofs]; omega
      · rw [hofs, hlen]; omega
    · have hlen : (spine.drop g.ci.nPc).length = 0 := by
        rw [List.length_drop, hspine]; omega
      rw [hlen]
      exact fun j hj => absurd hj (by omega)
  unfold Mem7 Slots7
  rw [ConLecheX86.Prove.F11.G4.Part144.ConclC.cb_ibList_split' buf spine g.ci.nPc]
  xstep 1
  refine cb_call8_mk_app T (F := ?F8) (by xtgt) han
    (⟨a.S, a.B, a.fe, x7, σ7, φ7, false, a.lo, a.lim,
      ⟨mc, buf, g.ci.nPc, spine.drop g.ci.nPc⟩⟩ : KArgs T.V AnA)
    rfl h32sp hrdbuf ?hmem ?h14c ?h15c ?hdi8 ?hsi8 ?hdx8 ?hcx8 hspine.symm hlmc hsplive
    hrep (Nat.le_trans hphi hftop) hlim ?hneedc hka hareaS halS ?hdfc ?hret ?hend
  case hmem => simp only [KAt, ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.RoomRecs, sepConj_emp]; xent
  case h14c => rw [h14s]; exact h14
  case h15c => rw [h15s]; exact h15
  case hdi8 => first | exact hdi | (dsimp only; exact hdi)
  case hsi8 => first | exact hsi | (dsimp only; exact hsi)
  case hdx8 => first | exact hdx | (dsimp only; exact hdx)
  case hcx8 =>
    first
      | exact hc88
      | (show (BitVec.ofNat 64 n).toNat = n; exact hc88)
      | simpa using hc88
  case hneedc =>
    show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
    omega
  case hdfc => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14s
    · rw [F7.callEntry_r15]; exact h15s
    · exact ConLecheX86.Prove.F11.G4.Part144.ConclC.cc_end_any hm' (by xent)
  case hret =>
    intro s8 v8 σ8 x8 φ8 hm8 hrax8 hlive8 hrep8 hgeo8 hext8 hphi8 hext8_pk
    have hv832 : v8 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep8.1.wf2 hlive8
    have hrax8' : s8.regs.rax.toBitVec.toNat = v8 := by
      simp only [afterCall] at hrax8; exact hrax8
    delta KAt
    dsimp only
    simp only [afterCall]
    rw [X86WP.Heap.pointsTo64_halves (s.regs.rsp.toBitVec + 72#64) v72]
    xstep 2
    refine cb_call9_mk_app T (F := ?F9) (by xtgt) hap
      (⟨a.S, a.B, a.fe, x8, σ8, φ8, false, a.lo, a.lim,
        ⟨v8, capp⟩⟩ : KArgs T.V ConLecheX86.Prove.F7.HH)
      rfl ?hmem9 ?h149 ?h159 ?hdi9 ?hsi9 ?hlu ?hlc ?hrep9 ?htop9 ?hlo9 ?hneed9 ?hacc9 ?harea9
      ?hal9 ?hdf9 hm8 ?hret9 ?hend9
    case hmem9 =>
      delta KAt
      dsimp only
      first | xent | xentU
    case h149 => first | (rw [h14s]; exact h14) | exact h14s
    case h159 => first | (rw [h15s]; exact h15) | exact h15s
    case hdi9 =>
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s8.regs.rax.toBitVec)).toNat = v8
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by omega)),
        BitVec.toNat_setWidth, hrax8', Nat.mod_eq_of_lt hv832]
    case hsi9 =>
      show (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 v72)).toNat = capp
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by omega))]
      exact hv72
    case hlu => exact hlive8
    case hlc => exact hlcapp.ext hext8
    case hrep9 => exact hrep8
    case htop9 => exact Nat.le_trans hphi8 (Nat.le_trans hphi hftop)
    case hlo9 => exact hlim
    case hneed9 =>
      show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
      omega
    case hacc9 => exact hka.of_geom hgeo8
    case harea9 => exact hareaS
    case hal9 => exact halS
    case hdf9 => first | rfl | exact hdf
    case hend9 =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14s
      · rw [F7.callEntry_r15]; exact h15s
      · exact ConLecheX86.Prove.F11.G4.Part144.ConclC.cc_end_any hm' (by xent)
    case hret9 =>
      intro s9 concl σ9 x9 φ9 hm9 hrax9 hlcl hrep9 hgeo9 hext9 hphi9 hext9_pk
      have hE : σ7.store.Ext σ9.store := by
        first
          | exact hext8.trans hext9
          | exact ConLecheX86.Model.Store.Ext.trans hext8 hext9
      have hrax9' : s9.regs.rax.toBitVec.toNat = concl := by
        simp only [afterCall] at hrax9; exact hrax9
      have hlive9 : GhLive σ9.store g.toPre4 g.ihs := by
        obtain ⟨hr, hf, hw, hi, htm, hds⟩ := hlive
        exact ⟨hr.ext hE, fun h hh => (hf h hh).ext hE, fun h hh => (hw h hh).ext hE,
          fun h hh => (hi h hh).ext hE, (P2.TmLiveD.ext hE ⟨htm, hds⟩).1,
          (P2.TmLiveD.ext hE ⟨htm, hds⟩).2⟩
      simp only [afterCall]
      refine P2.wpS_sat_ent (show _ ⊢ Mem7 T a R ra t g.toPre4 g.l g.ihs x9 φ9 n spine
          a.a.X w0 w1 w2 v56 v64 v72 v80 buf rt5 rt7 s.regs.rsp.toBitVec from ?_) ?_
      ·
        simp only [KAt, emp_sepConj]
        unfold Mem7 Slots7 ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.RoomRecs
        rw [ConLecheX86.Prove.F11.G4.Part144.ConclC.cb_ibList_split' buf spine g.ci.nPc,
          X86WP.Heap.pointsTo64_halves (s.regs.rsp.toBitVec + 72#64) v72]
        xnormt
        xent
      · exact r_concl_tail10 T hk nd hal a R ra t
          ⟨⟨g.toPre4, g.i, g.l, g.ihs, g.σ0, σ9, x9, φ9,
            rt7 + BitVec.ofNat 64 (round8 (4 * (a.a.x.nF + g.l)))⟩,
            rt7, concl, g.fvs.map (Dread.fvarTyP σ9.store)⟩
          n spine buf rt5 w0 w1 w2 v56 v64 v72 v80 _ rfl
          (by first | exact hsp | (show _ = s.regs.rsp.toBitVec + 136#64; exact hsp))
          hbx h12 hbp hrax9' (by first | rfl | exact h14s) (by first | rfl | exact h15s)
          (by first | rfl | exact hdf) hkept h14 h15 ⟨s0, hs0, hargs, hacc⟩ hal16 hlrec hihl hfvl
          (by rw [List.length_map]; exact hfvl) htmat hlive9 hlcl (hcd concl σ9 hm9 hlive9.2.1) rfl
          hrep9 (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo8 hgeo9)))
          (ConLecheX86.F2.Prove.F7.KAcc.of_geom hka (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo8 hgeo9))
          (by first | exact hext.trans hE | exact ConLecheX86.Model.Store.Ext.trans hext hE)
          (Nat.le_trans hphi9 (Nat.le_trans hphi8 hphi))
          (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hE hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext8 hext9 hext8_pk hext9_pk))
          (show a.rt.toNat ≤ rt7.toNat by omega) hroom
          (⟨haddr.fvs1, haddr.fvs2, haddr.ws2,
            show g.toPre4.ihsA.toNat + 4 * a.a.x.nF ≤ rt7.toNat by
              have := haddr.ihs2; omega⟩ : Addrs T a g.toPre4 rt7)
          hcok hrdX hrdk hspine hbufn haddr.ihs2 hrt5 hlnF

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem r_concl_from_call6 {k : Nat} (hk : XInfixAt mtCodeF2 k) (nd : Nat)
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GH T)
    (σ5 : RState) (x5 : KImg T.V) (φ5 : Nat)
    (n : Nat) (spine : List Handle) (buf rt5 : BitVec 64) (f6 : Handle) (s : MachineData)
    (hsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 136#64)
    (hbx : s.regs.rbx.toBitVec = a.a.G) (h12 : s.regs.r12.toBitVec = a.a.X)
    (hbp : s.regs.rbp.toBitVec.toNat = g.l)
    (hax : s.regs.rax.toBitVec.toNat = f6) (hf6 : LiveE σ5.store f6)
    (hlrec : g.l = (recsUpto a.a.x a.a.x.nF).length) (hihl : g.ihs.length = g.l)
    (hfvl : g.fvs.length = a.a.x.nF) (hwsl : g.ws.length = a.a.x.nF)
    (htmat : TmAt T a g.toPre4) (hlive : GhLive σ5.store g.toPre4 g.ihs)
    (h14s : s.regs.r14 = t.regs.r14) (h15s : s.regs.r15 = t.regs.r15)
    (hdf : s.df = false) (hkept : Kept t s)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B)
    (hent : ∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (mtC T (nd + 64)).args a s0 ∧
      (mtC T (nd + 64)).acc a s0)
    (hal16 : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hrep : KRep T.V a.fe x5 σ5) (hgeo : IGeom T a.x x5) (hka : KAcc T.V a.S a.B x5)
    (hext : a.σ.store.Ext σ5.store) (hphi : φ5 ≤ a.φ)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ5.store a.x.img x5.img)
    (hrtle : a.rt.toNat ≤ buf.toNat) (hroom : IbRoomOK a.rb rt5 a.rl)
    (haddr : Addrs T a g.toPre4 buf)
    (hspine : spine.length = n) (hbufn : buf.toNat + 4 * n ≤ rt5.toNat)
    (hcd : ∀ (capp mc concl : Handle) (σ6 σ7 σ9 : RState),
      (@mkAppNF2 RState T.I f6 g.fvs).run σ5 = .ok (capp, σ6) →
      (@ClassGen.motVarF2 RState T.I a.a.g a.a.c).run σ6 = .ok (mc, σ7) →
      (@mkAppNF2 RState T.I mc (spine.drop g.ci.nPc ++ [capp])).run σ7 = .ok (concl, σ9) →
      (∀ h ∈ g.fvs, LiveE σ9.store h) →
      @Mt.CDone RState T.I a.a.g a.a.c a.a.x a.a.d a.σ (g.fvs.map (Dread.fvarTyP σ9.store)) g.ihs concl σ9)
    (hopened : Opened T a g.toPre4 g.σ0)
    (hsplive : ∀ h ∈ spine, LiveE σ5.store h)
    (hlnF : g.l ≤ a.a.x.nF) :
    wpS ⸨prog|
  movl %eax, %edi
  movq 24(%rsp), %rsi
  xorl %edx, %edx
  movl 4(%r12), %ecx
  callq mk_app_n
  movl %eax, 72(%rsp)
  movq %rbx, %rdi
  movq 0(%rsp), %rsi
  callq ib_gen_mot_var
  movl %eax, %edi
  movq 96(%rsp), %rsi
  movq 16(%rsp), %rax
  movl 8(%rax), %edx
  movq 88(%rsp), %rcx
  callq mk_app_n
  movl %eax, %edi
  movl 72(%rsp), %esi
  callq st_mk_app
  movl %eax, 80(%rsp)
  movl 4(%r12), %edi
  addq %rbp, %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 56(%rsp)
  xorl %ecx, %ecx⸩
      (fun s' => Runs (Host.addrOf (k + List.length ConLecheX86.F2.Prove.F11.G4.P6.MinorTy.b0 + List.length ConLecheX86.F2.Prove.F11.G4.P6.MinorTy.b1 +
          List.length ConLecheX86.F2.Prove.F11.G4.P6.MinorTy.b2 + List.length ConLecheX86.F2.Prove.F11.G4.P6.MinorTy.b3)) s'
        ((cuts2 T nd a R ra t).Tgt ((mtC T (nd + 64)).Outcome 0 a R ra t) (a.a.x.nF + g.l + 3)))
      (fun a_1 s' => Runs a_1 s'
        ((cuts2 T nd a R ra t).Tgt ((mtC T (nd + 64)).Outcome 0 a R ra t) (a.a.x.nF + g.l + 3)))
      s (SepProp.Satisfies (Mem5 T a R ra t g.toPre4 g.l g.ihs x5 φ5 n spine buf rt5
        s.regs.rsp.toBitVec)) := by
  obtain ⟨s0, hs0, hargs, hacc⟩ := hent
  obtain ⟨-, -, hmr, -, hftop, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hc0, -, -, hdnf, -, -⟩ := id hmr
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (144 + (nd + 64)) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hc64 : a.a.c < 2 ^ 64 := by rw [← hc0]; exact s0.regs.rsi.toBitVec.isLt
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec := by
    rw [hsp]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := s.regs.rsp.toBitVec.isLt; omega
  have hspN : s.regs.rsp.toBitVec.toNat + 136 = t.regs.rsp.toBitVec.toNat := by
    rw [← hts, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := t.regs.rsp.toBitVec.isLt; omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) (by omega)
  rw [hts] at hsr hsw
  have halS : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := s.regs.rsp.toBitVec.isLt; omega
  have hrd0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by
    rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  have hrd16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hsr.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hrd24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hsr.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hwr56 : WrOK (s.regs.rsp.toBitVec + 56#64) 8 := hsw.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hwr72 : WrOK (s.regs.rsp.toBitVec + 72#64) 8 := hsw.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hrd72 : RdOK (s.regs.rsp.toBitVec + 72#64) 8 := RdOK.of_wr hwr72
  have hwr80 : WrOK (s.regs.rsp.toBitVec + 80#64) 8 := hsw.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hrd88 : RdOK (s.regs.rsp.toBitVec + 88#64) 8 := hsr.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hrd96 : RdOK (s.regs.rsp.toBitVec + 96#64) 8 := hsr.within (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  unfold Mem5
  rw [cctRO_eq, sepExists_sepConj_right, sepExists_sepConj_left, sepExists_sepConj_right,
    sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
    sepExists_sepConj_right]
  refine ConLecheX86.Prove.F11.G4.Part144.wpS_sepExists fun cw => ?_
  simp only [CctROw, sepConj_assoc, sepConj_pure_left_comm]
  refine ConLecheX86.Prove.F11.G4.Part144.wpS_pure fun hcct => ?_
  obtain ⟨hcok, hrd, hrdk⟩ := hcct
  rw [pure_sepConj_of_true ⟨hcok, hrd, hrdk⟩]
  match cw, hcok.len with
  | [w0, w1, w2], _ =>
    simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp]
    have hrdX : RdOK a.a.X 24 := hrd
    rw [← h12] at hrd
    rw [← h12, ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves]
    have hnF : (BitVec.extractLsb' 32 32 w0).toNat = a.a.x.nF := hcok.nf
    have hnFlt := (BitVec.extractLsb' 32 32 w0).isLt
    unfold Slots5
    rw [ConLecheX86.Prove.F11.G4.Part144.ConclC.slots4]
    have hrtf : a.rt.toNat ≤ g.fvsA.toNat := Nat.le_trans (rt_le_tmTop T htmat) haddr.fvs1
    have hfvsHi : g.fvsA.toNat + 4 * a.a.x.nF ≤ a.rl.toNat := by
      have h2 := haddr.fvs2
      have h3 := haddr.ws2
      have h4 := haddr.ihs2
      have h5 := hroom.le2
      rw [hfvl] at h2
      omega
    have hrdF : RdOK g.fvsA (4 * g.fvs.length) := by
      rw [hfvl]; exact room_rd T hacc hrtf hfvsHi
    have h32fvs : ∀ h ∈ g.fvs, h < 2 ^ 32 := fun h hh =>
      (ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hrep.1 (hlive.2.1 h hh)).2.2.2.2
    have h32f6 : f6 < 2 ^ 32 :=
      (ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hrep.1 hf6).2.2.2.2
    have hraxv : s.regs.rax.toBitVec = BitVec.ofNat 64 f6 := by
      apply BitVec.eq_of_toNat_eq
      rw [hax, BitVec.toNat_ofNat]
      omega
    xstep 4
    refine cb_wpS_callK_lend T (F := ?F6) (by xtgt) han
      (⟨a.S, a.B, a.fe, x5, σ5, φ5, false, a.lo, a.lim, ⟨f6, g.fvsA, 0, g.fvs⟩⟩ : KArgs T.V AnA)
      (IbList g.fvsA (u32s g.fvs)) _ SepProp.emp (ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_lends_u32s g.fvsA g.fvs)
      ?hx ?hdup ?hmem ?h14c ?h15c ?hregs ?hrepc ?hn ?htop ?hloc ?hneedc ?haccc ?hxacc ?hareac
      ?halc ?hdfc ?hret ?hend
    case hx =>
      dsimp only
      rw [ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_base_zero]
      exact ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_hsRO_of_lent h32fvs hrdF
    case hdup => rw [emp_sepConj]; exact Entails.refl _
    case hmem => simp only [KAt, ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.RoomRecs, sepConj_emp]; xent
    case h14c => rw [h14s]; exact h14
    case h15c => rw [h15s]; exact h15
    case hregs =>
      refine ⟨?_, rfl, rfl, ?_, hf6, hlive.2.1⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = f6
        rw [hraxv]; exact ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_setWidth_handle h32f6
      · rw [ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_callEntry_rcx, ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_callEntry_rdx]
        show g.fvs.length = (BitVec.setWidth 64 (BitVec.extractLsb' 32 32 w0)).toNat - (0#64).toNat
        have hz : (0#64).toNat = 0 := by simp
        rw [hz, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hnFlt (by omega)), hnF, hfvl]
        omega
    case hrepc => exact hrep
    case hn => exact Nat.le_trans hphi hftop
    case htop => exact Nat.le_trans hphi hftop
    case hloc => exact hlim
    case hneedc =>
      show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
      omega
    case haccc => exact hka
    case hxacc => trivial
    case hareac =>
      have h144 := harea.below (n := 144) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
        rw [hsp]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        have := s.regs.rsp.toBitVec.isLt; omega] at h144
    case halc => exact halS
    case hdfc => exact hdf
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14s
      · rw [F7.callEntry_r15]; exact h15s
      · exact ConLecheX86.Prove.F11.G4.Part144.ConclC.cc_end_any hm' (by xent)
    case hret =>
      intro s6 v6 σ6 x6 φ6 hm6 hres6 hrep6 hgeo6 hext6 hphi6 hext6_pk
      obtain ⟨hrax6, hlive6⟩ := hres6
      delta KAt
      dsimp only
      simp only [afterCall]
      refine P2.wpS_sat_ex (by
        conv => lhs; simp only [memRegion_eight, sepExists_sepConj, sepConj_sepExists]
        exact entails_refl _) (fun w56 => ?_)
      refine P2.wpS_sat_ex (entails_refl _) (fun w64 => ?_)
      refine P2.wpS_sat_ex (entails_refl _) (fun w72 => ?_)
      refine P2.wpS_sat_ex (entails_refl _) (fun w80 => ?_)
      xstep 1
      have hrt5 : a.rt.toNat ≤ rt5.toNat := by omega
      xstep 2
      xcallI hmv with (⟨a.S, a.B, a.fe, x6, σ6, φ6, a.lo, a.lim, a.rb, rt5, a.rl,
          ⟨a.a.G, a.a.g, a.a.q, a.a.c⟩⟩ : IArgs T P1.GA) (frame := F7)
      case hmem => delta IAt P1.motVarSig; dsimp only; xent
      case h14 => rw [h14s]; exact h14
      case h15 => rw [h15s]; exact h15
      case hregs =>
        refine ⟨?_, ?_⟩
        · show s.regs.rbx.toBitVec = a.a.G
          exact hbx
        · show (BitVec.ofNat 64 a.a.c).toNat = a.a.c
          exact ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_ofNat_toNat hc64
      case hrep => exact hrep6
      case htop => exact Nat.le_trans hphi6 (Nat.le_trans hphi hftop)
      case hlo => exact hlim
      case hneed =>
        show a.lo.toNat + (nd + 16) + 8 ≤ s.regs.rsp.toBitVec.toNat
        omega
      case hroom => exact hroom
      case hacc => exact hka.of_geom hgeo6
      case hracc => exact hra.mono hrt5 hroom.le2
      case hxacc => trivial
      case harea =>
        have h144 := harea.below (n := 144) (by omega)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
          rw [hsp]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
          have := s.regs.rsp.toBitVec.isLt; omega] at h144
      case hal => exact halS
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14s
        · rw [F7.callEntry_r15]; exact h15s
        · exact ConLecheX86.Prove.F11.G4.Part144.ConclC.cc_end_any hm' (by xent)
      case hret =>
        intro s7 v7 σ7 x7 φ7 rt7 hm7 hres7 hrep7 hgeo7 hka7 hext7 hphi7 hext7_pk hrt7 hroom7
        obtain ⟨hrax7, hlive7⟩ := hres7
        refine wpS_conseq (M' := SepProp.Satisfies (Mem7 T a R ra t g.toPre4 g.l g.ihs x7 φ7 n spine
            a.a.X w0 w1 w2 w80 w72
            (putW w64 0 Width.W32 (BitVec.setWidth 32 s6.regs.rax.toBitVec)) w56
            buf rt5 rt7 s.regs.rsp.toBitVec))
          (fun m hm => SepProp.Satisfies.mono ?_ hm) ?_
        · rw [h12]
          delta IAt P1.motVarSig Mem7 Slots7 ConLecheX86.Prove.F11.G4.Part144.ConclC.CctOpen ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.RoomRecs
          dsimp only
          rw [show cctKinds [w0, w1, w2] = w2 from rfl]
          xent
        ·
          have hrax6' : s6.regs.rax.toBitVec.toNat = v6 := by
            simp only [afterCall] at hrax6; exact hrax6
          have hrax7' : s7.regs.rax.toBitVec.toNat = v7 := by
            simp only [afterCall] at hrax7; exact hrax7
          have hv632 : v6 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep6.1.wf2 hlive6
          have hv732 : v7 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep7.1.wf2 hlive7
          have hE57 : σ5.store.Ext σ7.store := by
            first
              | exact hext6.trans hext7
              | exact ConLecheX86.Model.Store.Ext.trans hext6 hext7
          have hv72c : (BitVec.extractLsb' 0 32
              (putW w64 0 Width.W32 (BitVec.setWidth 32 s6.regs.rax.toBitVec))).toNat = v6 := by
            rw [show BitVec.extractLsb' 0 32
                (putW w64 0 Width.W32 (BitVec.setWidth 32 s6.regs.rax.toBitVec))
                = BitVec.setWidth 32 s6.regs.rax.toBitVec from by
              simpa [BitVec.extractLsb'] using putW_read w64 (o := 0) (w := Width.W32)
                (BitVec.setWidth 32 s6.regs.rax.toBitVec) (by decide)]
            rw [BitVec.toNat_setWidth, hrax6', Nat.mod_eq_of_lt hv632]
          have hlive7g : GhLive σ7.store g.toPre4 g.ihs := by
            obtain ⟨hr, hf, hw, hi, htm, hds⟩ := hlive
            exact ⟨hr.ext hE57, fun h hh => (hf h hh).ext hE57, fun h hh => (hw h hh).ext hE57,
              fun h hh => (hi h hh).ext hE57, (P2.TmLiveD.ext hE57 ⟨htm, hds⟩).1,
              (P2.TmLiveD.ext hE57 ⟨htm, hds⟩).2⟩
          have hsplive7 : ∀ h ∈ spine, LiveE σ7.store h := fun h hh => (hsplive h hh).ext hE57
          unfold Mem7 Slots7
          xstep 2
          by_cases hc : a.a.c < a.a.g.cls.length
          ·
            have hcieq : g.ci = a.a.g.cls[a.a.c]'hc := by
              obtain ⟨σ1, σ2, hrun, -, -⟩ := hopened
              unfold targetMajorAtF2 at hrun
              rw [show a.a.g.cls[a.a.c]? = some (a.a.g.cls[a.a.c]'hc) from by
                first
                  | exact List.getElem?_eq_getElem hc
                  | exact getElem?_pos _ _ hc] at hrun
              rw [StateT.run_pure, WalkPureAux.pure_ok] at hrun
              simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
              exact hrun.1.symm
            have hciI : g.ciA = gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c) := by
              simpa only [ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.TmAt, ite_eq_left hc] using htmat
            rw [ConLecheX86.Prove.F11.G4.Part144.ConclC.cc_gro_tmaj_split hc]
            refine P2.wpS_sat_ex (by
              conv => lhs; simp only [TmajRO, sepConj_assoc, sepExists_sepConj, sepConj_sepExists]
              exact entails_refl _) (fun tm => ?_)
            refine P2.wpS_sat_pure (by
              conv => lhs; simp only [TmajROw, sepConj_assoc, sepConj_pure_left_comm]
              exact entails_refl _) (fun htmj => ?_)
            obtain ⟨htmok, hrdtm⟩ := htmj
            match tm, htmok.len with
            | [t0, t1, t2, t3, t4, t5, t6, t7], _ =>
              have hrdci : RdOK g.ciA 64 := by rw [hciI]; exact hrdtm
              have hnpcw : (BitVec.extractLsb' 0 32 t1).toNat = g.ci.nPc := by
                rw [hcieq]
                first
                  | exact htmok.npc
                  | simpa [BitVec.extractLsb'] using htmok.npc
              have hrd8 : RdOK (g.ciA + 8#64) 4 := by
                rw [hciI]
                refine hrdtm.within ?_
                rw [show gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c) + 8#64 -
                    (gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c)) = 8#64 by bv_omega]
                decide
              simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp]
              rw [← hciI, ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves (g.ciA + 8#64) t1]
              xstep 2
              refine P2.wpS_sat_ent (SepProp.entails_trans (show _ ⊢ _ from ?_)
                (mem7_tmaj_fold T a R ra t g.toPre4 g.l g.ihs x7 φ7 n spine a.a.X w0 w1 w2
                  w80 w72 (putW w64 0 Width.W32 (BitVec.setWidth 32 s6.regs.rax.toBitVec)) w56
                  buf rt5 rt7 s.regs.rsp.toBitVec a.a.c hc hciI [t0, t1, t2, t3, t4, t5, t6, t7]
                  htmok hrdci)) ?_
              ·
                unfold Slots7
                simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp]
                rw [ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves (g.ciA + 8#64) t1]
                first | xent | xentU
              · exact r_concl_calls89 T hk nd han hap hal a R ra t g σ7 x7 φ7 n spine buf rt5 rt7 v7 v6
                  w0 w1 w2 w80 w72 (putW w64 0 Width.W32 (BitVec.setWidth 32 s6.regs.rax.toBitVec)) w56
                  _
                  (by
                    show (BitVec.setWidth 64 (BitVec.setWidth 32 s7.regs.rax.toBitVec)).toNat = v7
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by omega)),
                      BitVec.toNat_setWidth, hrax7', Nat.mod_eq_of_lt hv732])
                  (by first | rfl | assumption)
                  (by
                    show (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 t1)).toNat = g.ci.nPc
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by omega))]
                    exact hnpcw)
                  hv72c hlive7 (hlive6.ext hext7) hsplive7
                  (by first | exact hsp | simpa using hsp)
                  hbx h12 hbp (by first | rfl | exact h14s) (by first | rfl | exact h15s)
                  (by first | rfl | exact hdf) hkept h14 h15 ⟨s0, hs0, hargs, hacc⟩ hal16
                  hlrec hihl hfvl hlnF htmat hlive7g hrep7
                  (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo6) hgeo7)) hka7
                  (hext.trans hE57) (Nat.le_trans hphi7 (Nat.le_trans hphi6 hphi))
                  (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hE57 hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext6 hext7 hext6_pk hext7_pk))
                  hrtle hroom7 haddr hspine hbufn hrt7 hcok hrdX hrdk
                  (fun concl σ9 h hl9 => hcd v6 v7 concl σ6 σ7 σ9 hm6 hm7 h hl9)
          ·
            obtain ⟨hcia, hrt64, htmok⟩ :
                g.ciA = a.rt ∧ a.rt.toNat + 64 ≤ g.fvsA.toNat ∧
                  TmOK g.ci (P1.tmDefaultWords g.ci.ind g.ci.lvls) := by
              simpa only [ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.TmAt, ite_eq_right hc] using htmat
            have hcib : g.ciA.toNat + 64 ≤ a.rl.toNat := by
              have h1 := haddr.fvs2
              have h2 := haddr.ws2
              have h3 := haddr.ihs2
              have h4 := hroom.le2
              have h5 := hbufn
              have h6 := hrt7
              rw [hcia]
              omega
            have hci8 : (g.ciA + 8#64).toNat = g.ciA.toNat + 8 := by
              rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from by decide]
              omega
            have hrd8 : RdOK (g.ciA + 8#64) 4 := by
              refine room_rd T hacc ?_ ?_ <;> rw [hci8] <;> rw [hcia] at hcib ⊢ <;> omega
            have hnpcw : (BitVec.extractLsb' 0 32 (0#64 : BitVec 64)).toNat = g.ci.nPc := by
              first
                | exact htmok.npc
                | simpa [BitVec.extractLsb', P1.tmDefaultWords] using htmok.npc
            simp only [ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.RoomRecs, ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.TmHeld, ite_eq_right hc, P1.tmDefaultWords, pointsToWords64_cons,
              pointsToWords64_nil, sepConj_emp]
            rw [X86WP.Heap.pointsTo64_halves (g.ciA + 8#64) (0#64 : BitVec 64)]
            xstep 2
            refine P2.wpS_sat_ent (show _ ⊢ Mem7 T a R ra t g.toPre4 g.l g.ihs x7 φ7 n spine
                a.a.X w0 w1 w2 w80 w72
                (putW w64 0 Width.W32 (BitVec.setWidth 32 s6.regs.rax.toBitVec)) w56
                buf rt5 rt7 s.regs.rsp.toBitVec from ?_) ?_
            ·
              unfold Mem7 Slots7
              simp only [ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.RoomRecs, ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy.TmHeld, ite_eq_right hc, P1.tmDefaultWords, pointsToWords64_cons,
                pointsToWords64_nil, sepConj_emp]
              rw [X86WP.Heap.pointsTo64_halves (g.ciA + 8#64) (0#64 : BitVec 64)]
              first | xent | xentU
            · exact r_concl_calls89 T hk nd han hap hal a R ra t g σ7 x7 φ7 n spine buf rt5 rt7 v7 v6
                w0 w1 w2 w80 w72 (putW w64 0 Width.W32 (BitVec.setWidth 32 s6.regs.rax.toBitVec)) w56
                _
                (by
                  show (BitVec.setWidth 64 (BitVec.setWidth 32 s7.regs.rax.toBitVec)).toNat = v7
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by omega)),
                    BitVec.toNat_setWidth, hrax7', Nat.mod_eq_of_lt hv732])
                (by first | rfl | assumption)
                (by
                  show (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 (0#64 : BitVec 64))).toNat = g.ci.nPc
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by omega))]
                  exact hnpcw)
                hv72c hlive7 (hlive6.ext hext7) hsplive7
                (by first | exact hsp | simpa using hsp)
                hbx h12 hbp (by first | rfl | exact h14s) (by first | rfl | exact h15s)
                (by first | rfl | exact hdf) hkept h14 h15 ⟨s0, hs0, hargs, hacc⟩ hal16
                hlrec hihl hfvl hlnF htmat hlive7g hrep7
                (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo6) hgeo7)) hka7
                (hext.trans hE57) (Nat.le_trans hphi7 (Nat.le_trans hphi6 hphi))
                (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hE57 hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext6 hext7 hext6_pk hext7_pk))
                hrtle hroom7 haddr hspine hbufn hrt7 hcok hrdX hrdk
                (fun concl σ9 h hl9 => hcd v6 v7 concl σ6 σ7 σ9 hm6 hm7 h hl9)

end ConLecheX86.F2.Prove.F11.G4.Part144.ConclC
