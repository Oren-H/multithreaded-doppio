import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCuts
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockModel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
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
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

/-! ## 1. The two pins: the machine's H words are the model's two reads -/

theorem memberNames_not_contains {p : BlockShape} {v : Handle}
    (h : ∀ m, m < p.k → (p.members.getD m default).cvT.name ≠ v) :
    p.memberNames.contains v = false := by
  have hnm : v ∉ p.memberNames := by
    intro hv
    simp only [BlockShape.memberNames, List.mem_map] at hv
    obtain ⟨ms, hms, hmv⟩ := hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hms
    refine h i hi ?_
    have hg : p.members.getD i default = p.members[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hg]
    exact hmv
  simpa using hnm

section Pins

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false)
  (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))

theorem pin_true_run (hpins : BoolPinsLaw (tierE W K I hI hN)) {fe : EnvV} {st : Store}
    {hs : List (BitVec 32)} (hOK : (tierE W K I hI hN).V.hOK fe st hs) (s0 : RState)
    (hext : st.Ext s0.store) (hwf : s0.store.WF) :
    (@pinBoolTrueF2 RState I) s0 = .ok ((hs.getD 43 0#32).toNat, s0) :=
  (hpins fe st hs hOK (ConLeche.boolTrueName, 43)
    (by first | simp [boolPins] | exact List.Mem.head _)).2 s0 hext hwf

theorem pin_false_run (hpins : BoolPinsLaw (tierE W K I hI hN)) {fe : EnvV} {st : Store}
    {hs : List (BitVec 32)} (hOK : (tierE W K I hI hN).V.hOK fe st hs) (s0 : RState)
    (hext : st.Ext s0.store) (hwf : s0.store.WF) :
    (@pinBoolFalseF2 RState I) s0 = .ok ((hs.getD 44 0#32).toNat, s0) :=
  (hpins fe st hs hOK (ConLeche.boolFalseName, 44)
    (by first | simp [boolPins] | exact List.Mem.tail _ (List.Mem.head _))).2 s0 hext hwf

/-- **The four facts `checkBlockQ_run` asks of the pins**: the two runs (the state unchanged) and the two
`contains`, at any state `s0` whose store the view's store extends. -/
theorem pins_run (hpins : BoolPinsLaw (tierE W K I hI hN)) {fe : EnvV} {st : Store}
    {hs : List (BitVec 32)} (hOK : (tierE W K I hI hN).V.hOK fe st hs) {p : BlockShape}
    (hnp : ∀ m, m < p.k → (p.members.getD m default).cvT.name ≠ (hs.getD 43 0#32).toNat ∧
      (p.members.getD m default).cvT.name ≠ (hs.getD 44 0#32).toNat)
    (s0 : RState) (hext : st.Ext s0.store) (hwf : s0.store.WF) :
    (@pinBoolTrueF2 RState I) s0 = .ok ((hs.getD 43 0#32).toNat, s0) ∧
      (@pinBoolFalseF2 RState I) s0 = .ok ((hs.getD 44 0#32).toNat, s0) ∧
      p.memberNames.contains (hs.getD 43 0#32).toNat = false ∧
      p.memberNames.contains (hs.getD 44 0#32).toNat = false :=
  ⟨pin_true_run W K I hI hN hpins hOK s0 hext hwf, pin_false_run W K I hI hN hpins hOK s0 hext hwf,
    memberNames_not_contains (fun m hm => (hnp m hm).1),
    memberNames_not_contains (fun m hm => (hnp m hm).2)⟩

theorem checkBlockQ_run_pins (hpins : BoolPinsLaw (tierE W K I hI hN)) {fe : EnvV} {st : Store}
    {hs : List (BitVec 32)} (hOK : (tierE W K I hI hN).V.hOK fe st hs)
    {mode : ConLeche.CheckMode} {block : List CInfoH} {p : BlockShape}
    (hnp : ∀ m, m < p.k → (p.members.getD m default).cvT.name ≠ (hs.getD 43 0#32).toNat ∧
      (p.members.getD m default).cvT.name ≠ (hs.getD 44 0#32).toNat)
    {s0 s1 s2 s3 s4 s5 s6 : RState} {ms : List MemberShape} {isRec : Bool} {q : BlockPass}
    {Q : List ProjTableH} {fe₃ : EnvV} (hext : st.Ext s0.store) (hwf : s0.store.WF)
    (hc : nameNodup (p.allCtors.map (·.1.name)) = true) (hm : nameNodup p.memberNames = true)
    (hr : @reduceMembersF2 RState I mode fe p.nP p.members s0 = .ok (ms, s1))
    (hi : @blockIsRec RState I p s1 = .ok (isRec, s2))
    (hp : @checkBlockPassOnceF2 RState I mode fe { p with members := ms } isRec s2 = .ok (q, s3))
    (ht : @blockTablesF2 RState I p p.projMembers s3 = .ok (some Q, s4))
    (hl : @checkBlockTailF2 RState I mode block q Q s4 = .ok (fe₃, s5))
    (hb : (@bumpLGenN RState I (if fe.ovl.length < fe₃.ovl.length then 1 else 0)) s5 = .ok ((), s6)) :
    @checkBlockQ RState I mode fe block p s0 = .ok (Q, s6) :=
  have h := pins_run W K I hI hN hpins hOK hnp s0 hext hwf
  checkBlockQ_run hc hm h.1 h.2.1 h.2.2.1 h.2.2.2 hr hi hp ht hl hb

end Pins

/-! ## 2. The access fact of the extended record -/

section Acc

variable [XHost]

/-- **The extended record is readable.** `ROAcc` of a cons asks `RdOK` of the chunk's bytes and `ROAcc` of the
rest, so the read access of the two new chunks beside the caller's `ROAcc R` is all it takes. -/
theorem frz_roacc {R : RO} {rt : BitVec 64} {hdr' mw' : List (BitVec 64)}
    (hhdr : RdOK rt (8 * hdr'.length)) (hmw : RdOK (rt + 72#64) (8 * mw'.length)) (hR : ROAcc R) :
    ROAcc ((rt, hdr') :: (rt + 72#64, mw') :: R) :=
  ⟨hhdr, hmw, hR⟩

end Acc

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock
