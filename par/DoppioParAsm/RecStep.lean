import ConLecheX86.F2.Flush.Below.ArmsBelow2
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.FlushInstTheMAt
import ConLecheX86.Hand.F2.Prove.F9.CurLawsLAt
import ConLecheX86.Prove.F9.DeclStepNames
import DoppioParAsm.CounterFold
import DoppioParAsm.Kind
import DoppioParModel.Worker

/-!
# What the declaration level and the flush need of a recorded declaration

`BasisStable`, `RecFacts` and `RecCur` (`Counter.lean`, `CounterFold.lean`), at the release's view. A step of a worker
before its range is either the step of the release, with the release's facts, or the string gate and an install
(`recStep_cases`): the install appends one constant with the record's own name, keeps every node, and the cursor goes on
as behind a checked declaration.

The one fact that is asked for here is `GateBelow`: the string gate keeps the part of the arena below its top. The release
proves it (`BelowHyps2.hGb`, `ConLecheX86/F2/Compose/Supply/BelowAll.lean`).
-/

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.F9.IfaceWholeAt (ifaceWholeMapAtR initOf)
open ConLecheX86.F2.Prove.F9.FlushInst
open ConLecheX86.F2.Prove.F9.Arms.WholeM (armsWhole)
open ConLecheX86.F2.Prove.F9.Arms.Whole (KW)
open ConLecheX86.F2.Prove.F9.Arms (ArmsIR AtDeclR)
open ConLecheX86.F2.Prove.F9.Cur (curNext curNext_words CuAt CurF)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Prove.F11.BelowKeep (ExtTop)
open ConLecheX86.Prove.Cap16.Names (NamesIn)

namespace Doppio.Par

section
variable {C : CoreI} {K : ColdI C}

/-- **The two steps of a worker before its range**: the release's step, or the string gate and an install. -/
theorem recStep_cases {ind : List CInfoH → Nat → AM C Unit} {front : ByteArray → ByteArray → Except Exit (DS C × List DeclH)}
    {r : DeclH} {σ σ' : DS C}
    (h : declStep (withKind (thePartsRF2 C K ind front) (recordM C (kindPartsHRF2 C K ind).kind)) r σ = .ok ((), σ')) :
    declStep (thePartsRF2 C K ind front) r σ = .ok ((), σ') ∨
      ∃ (σ1 : DS C) (cv : CValH) (v : Handle) (c : CInfoH),
        pinC C (K.strGateBeforeH σ.pins σ.pst σ.inl σ.wk (EnvV.ofT σ.env σ.wk) r) σ = .ok ((), σ1) ∧
        installH C c (markM C cv v σ1) = .ok ((), σ') ∧ c.cv.name ∈ r.names ∧
        (markM C cv v σ1).cur = curNext r σ1.cur := by
  obtain ⟨σ1, hg, hk, ha, hb, hf⟩ := declStep_inv h
  have full : (kindPartsHRF2 C K ind).kind r σ1 = .ok ((), σ') →
      declStep (thePartsRF2 C K ind front) r σ = .ok ((), σ') := fun hk => declStep_of hg hk ha hb hf
  have hk' : recordM C (kindPartsHRF2 C K ind).kind r σ1 = .ok ((), σ') := hk
  cases r with
  | thmDecl cv v =>
    unfold recordM at hk'
    dsimp only at hk'
    split at hk'
    · exact .inl (full hk')
    · exact .inr ⟨σ1, cv, v, _, hg, hk', by simp [DeclH.names, CInfoH.cv], rfl⟩
  | defnDecl cv v hint =>
    unfold recordM at hk'
    dsimp only at hk'
    split at hk'
    · exact .inl (full hk')
    split at hk'
    · exact .inl (full hk')
    · exact .inr ⟨σ1, cv, v, _, hg, hk', by simp [DeclH.names, CInfoH.cv], rfl⟩
  | opaqueDecl cv v =>
    unfold recordM at hk'
    dsimp only at hk'
    split at hk'
    · exact .inl (full hk')
    split at hk'
    · exact .inl (full hk')
    · exact .inr ⟨σ1, cv, v, _, hg, hk', by simp [DeclH.names, CInfoH.cv], rfl⟩
  | axiomDecl cv => exact .inl (full hk')
  | quotDecl k cv => exact .inl (full hk')
  | indDecl b nP => exact .inl (full hk')

end

variable [XHost] (M : LMap) {L2 : Lim2}

/-- The string gate keeps the arena below its top. -/
def GateBelow (L2 : Lim2) : Prop :=
  ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV}
    {r : DeclH} {σ : RState} {p : Pins.PinSt} {σ' : RState},
    (KW L2).strGateBeforeH pins pst inl wk V r σ = .ok (p, σ') → ExtTop σ.store σ'.store

section
variable (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB)

/-- What a recorded declaration leaves, at the release's model: the gate, then an install. -/
theorem recStep_m3 {r : DeclH} {σ σ' : St L2}
    (h : declStep (withKind (ifaceWholeMapAtR M O L).P (recordM3R L2)) r σ = .ok ((), σ')) :
    declStep (ifaceWholeMapAtR M O L).P r σ = .ok ((), σ') ∨
      ∃ (σ1 : St L2) (cv : CValH) (v : Handle) (c : CInfoH),
        pinC (CW L2) ((KW L2).strGateBeforeH σ.pins σ.pst σ.inl σ.wk (EnvV.ofT σ.env σ.wk) r) σ = .ok ((), σ1) ∧
        installH (CW L2) c (markM (CW L2) cv v σ1) = .ok ((), σ') ∧ c.cv.name ∈ r.names ∧
        (markM (CW L2) cv v σ1).cur = curNext r σ1.cur :=
  recStep_cases h

theorem basisStable_whole : BasisStable (ifaceWholeMapAtR M O L) (recordM3R L2) := by
  intro σ g σ' g' r hl hg _ h
  exact ConLecheX86.F2.Link.basisOkM3RU5_stableR (rd := rd) (room := room) (cap := cap) (preB := preB) L2 hg.1 hl.1 h

/-- **The cursor behind a recorded declaration** is where a checked one leaves it. -/
theorem recStep_cur {r : DeclH} {σ σ' : St L2}
    (h : declStep (withKind (ifaceWholeMapAtR M O L).P (recordM3R L2)) r σ = .ok ((), σ')) :
    σ'.cur = curNext r σ.cur := by
  rcases recStep_m3 M O L h with h | ⟨σ1, cv, v, c, hg, hi, -, hc⟩
  · have h' : declStep (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB (initOf M)) r σ = .ok ((), σ') := h
    exact ConLecheX86.F2.Prove.F9.Cur.declStep_cur h'
  · rw [ConLecheX86.F2.Prove.F9.Cur.installH_cur hi, hc, pinC_cur hg]

theorem recStep_inl {r : DeclH} {σ σ' : St L2}
    (h : declStep (withKind (ifaceWholeMapAtR M O L).P (recordM3R L2)) r σ = .ok ((), σ')) : σ'.inl = σ.inl := by
  rcases recStep_m3 M O L h with h | ⟨σ1, cv, v, c, hg, hi, -, -⟩
  · exact declStep_twin_inl M O L h
  · have e1 : σ1.inl = σ.inl := ConLecheX86.Prove.Cap16.Inl.pinC_inl hg
    exact (ConLecheX86.Prove.Cap16.Inl.installH_inl hi).trans e1

theorem recStep_below (hGb : GateBelow L2) (DFA : DeclFacts2At M L2) {r : DeclH} {σ σ' : St L2}
    (hok : ConLecheX86.Prove.F11.BelowKeep.StOK σ.rs.store)
    (h : declStep (withKind (ifaceWholeMapAtR M O L).P (recordM3R L2)) r σ = .ok ((), σ')) :
    ConLecheX86.Prove.F11.BelowKeep.StOK σ'.rs.store ∧
      (∀ g : Handle, g < σ.rs.store.top → σ'.rs.store.nodes[g]? = σ.rs.store.nodes[g]?) ∧
      σ.rs.store.top ≤ σ'.rs.store.top := by
  rcases recStep_m3 M O L h with h | ⟨σ1, cv, v, c, hg, hi, -, -⟩
  · exact DFA.below_stOK hok h
  · have e1 : ExtTop σ.rs.store σ1.rs.store := ConLecheX86.Prove.F11.BelowKeep.ArmsKeep.pinC_extTop (fun _ _ _ hr => hGb hr) hg
    have hx := e1.trans (ConLecheX86.F2.Compose.BelowTop.DeclStep.installH_extTop (L2 := L2) (σ := markM (CW L2) cv v σ1) hi) hok
    exact ⟨hx.1, hx.2.2, hx.2.1.top⟩

theorem recStep_names (DFA : DeclFacts2At M L2) {r : DeclH} {σ σ' : St L2} (hwf : σ.rs.store.WF2)
    (h : declStep (withKind (ifaceWholeMapAtR M O L).P (recordM3R L2)) r σ = .ok ((), σ')) :
    ∀ (k : Nat) (c : CInfoH), σ'.env.consts[k]? = some c → σ.env.consts[k]? = some c ∨ c.cv.name ∈ r.names := by
  rcases recStep_m3 M O L h with h | ⟨σ1, cv, v, c, hg, hi, hn, -⟩
  · exact DFA.names hwf h
  · exact NamesIn.trans (NamesIn.of_env_eq (ConLecheX86.Prove.Cap16.Names.pinC_env hg))
      (ConLecheX86.Prove.Cap16.Names.installH_names (σ := markM (CW L2) cv v σ1) hi hn)

/-- **What the flush needs of a recorded declaration**, at the release's flush. -/
theorem recFacts_whole (hGb : GateBelow L2) (DFA : DeclFacts2At M L2) (Cv : CapView O)
    (V : ConLecheX86.Prove.F9.FlushInst.BndSplit (ifaceWholeMapAtR M O L))
    (Fl : St L2 → DG O → St L2 → DG O → Prop) (hFl : ∀ σ g σ' g', Fl σ g σ' g' → FlMoveW Cv σ g σ' g') :
    RecFacts (ifaceWholeMapAtR M O L) (recordM3R L2) (flushWAt M O L DFA Cv V Fl hFl) where
  live σ g σ' g' r r0 hl _ hg := by
    refine ⟨(ifaceWholeMapAtR M O L).live_kind σ g σ' g' r hl.1 hg, ?_⟩
    have hpt := Cv.pt_grows _ _ _ _ (growsW_o hg)
    exact hpt.symm ▸ hl.2
  small S B s g s' g' _ _ hg := V.small_grows S B s g s' g' hg
  tiled σ g σ' g' r hT hI hL hs hg := tiledW_step Cv hT hg (recStep_inl M O L hs)
    (fun hok => recStep_below M O L hGb DFA hok hs) hL.2 (recStep_names M O L DFA hI.1.1.wf2 hs) hI.1.1.wf2

end

/-- **What `drv_fold`'s cursor needs of a recorded declaration.** -/
theorem recCur_whole (F11 Front : Outer L2) (Lw : Nat) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) (DFA : DeclFacts2At M L2) :
    RecCur (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2) (theFlushCMAt M F11 Front Lw L DFA)
      (CuAt M F11 Front Lw L) := by
  intro d k r σ g σ' g' _ _ hd hl _ _ hc hs hg
  have he := recStep_cur M (theOuterCM F11 Front M Lw) L hs
  exact ⟨he.trans (curNext_words hd _), CurF.step hl hc hg he⟩

end Doppio.Par

#print axioms Doppio.Par.recFacts_whole
#print axioms Doppio.Par.recCur_whole
