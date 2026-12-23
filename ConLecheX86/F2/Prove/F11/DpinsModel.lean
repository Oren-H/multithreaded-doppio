import ConLecheX86.F2.Prove.F11.DpinsLemmas
import ConLecheX86.Prove.F11.DpinsDigits
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DpinsModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Pins
open_if_ns ConLecheX86.Prove.F11.Pins
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI)

/-! ## 1. One generated name -/

/-- One generated name: `internNNode (.str n (← internSMk x))`. -/
noncomputable def genName (n : Handle) (x : String) : RM Handle :=
  do @internNNodeF2 RState T.I (.str n (← @internSMkF2 RState T.I x))

theorem genName_ok {σ σ' σ'' : RState} {n h v : Handle} {x : String}
    (hs : Red.runW (·.internSC2 x) σ = .ok (h, σ')) (hn : Red.runW (·.mkNStr2 n h) σ' = .ok (v, σ'')) :
    genName T n x σ = .ok (v, σ'') := by
  have hs' : @internSMkF2 RState T.I x σ = .ok (h, σ') := by
    show @internMkF2 RState T.I (.s x) σ = _
    rw [tier_internMk]; exact hs
  have hn' : @internNNodeF2 RState T.I (.str n h) σ' = .ok (v, σ'') := by
    show @internF2 RState T.I (.n (.str n h)) σ' = _
    rw [tier_intern]; exact hn
  unfold genName
  rw [RM.bind_ok hs']
  exact hn'

theorem mkNAnon_ok {σ σ' : RState} {v : Handle} (h : Red.runW (·.mkNAnon2) σ = .ok (v, σ')) :
    @internNNodeF2 RState T.I .anonymous σ = .ok (v, σ') := by
  show @internF2 RState T.I (.n .anonymous) σ = _
  rw [tier_intern]; exact h

/-! ## 2. The loops, one model step per iteration -/

section Loops

variable {α β : Type}

end Loops

/-! ## 3. The pure checks -/

/-! ## 4. The composition -/

theorem trp_ok {p : BlockShape} {block : List CInfoH} {σ0 σ1 σ2 σ3 : RState}
    {want : List Handle} {n0 : Handle} {wantAux : List Handle}
    (h1 : blockRecLpsOk p = true)
    (h2 : @blockRecNamesUnreservedF2 RState T.I p.recs σ0 = .ok (true, σ0))
    (h3 : p.members.mapM (fun ms => genName T ms.cvT.name "rec") σ0 = .ok (want, σ1))
    (h3c : ((p.recs.filter fun rc => rc.tgt < p.k).map (·.cvR.name)).length = want.length ∧
       (∀ n ∈ want, n ∈ (p.recs.filter fun rc => rc.tgt < p.k).map (·.cvR.name)) ∧
       (∀ n ∈ (p.recs.filter fun rc => rc.tgt < p.k).map (·.cvR.name), n ∈ want))
    (h4 : (match p.members with
       | [] => @internNNodeF2 RState T.I .anonymous
       | ms :: _ => pure ms.cvT.name) σ1 = .ok (n0, σ2))
    (h5 : (List.range (p.recs.filter fun rc => !(rc.tgt < p.k)).length).mapM
       (fun i => genName T n0 s!"rec_{i + 1}") σ2 = .ok (wantAux, σ3))
    (h5c : (∀ n ∈ wantAux, n ∈ (p.recs.filter fun rc => !(rc.tgt < p.k)).map (·.cvR.name)) ∧
       (∀ n ∈ (p.recs.filter fun rc => !(rc.tgt < p.k)).map (·.cvR.name), n ∈ wantAux))
    (h6 : nameNodup (p.recs.map (·.cvR.name)) = true)
    (h7 : ∃ cvTs cs rs, blockSplit block = some (cvTs, cs, rs) ∧ cvTs.length = p.k ∧ rs.length = p.recs.length ∧
       p.allCtors.map (·.1.name) = cs.map (·.1.name)) :
    @targetRecPinsMkF2 RState T.I p block σ0 = .ok ((), σ3) := by
  obtain ⟨cvTs, cs, rs, hsp, hT, hR, hC⟩ := h7
  have hset : @blockRecNameSetOkMkF2 RState T.I p.members (p.recs.filter fun rc => rc.tgt < p.k) σ0 =
      .ok (true, σ1) := by
    unfold blockRecNameSetOkMkF2
    have h3' : (p.members.mapM fun (ms : MemberShape) => do
        @internNNodeF2 RState T.I (.str ms.cvT.name (← @internSMkF2 RState T.I "rec"))) σ0 = .ok (want, σ1) := h3
    rw [RM.bind_ok h3']
    show Except.ok (_, σ1) = _
    rw [ConLecheX86.Prove.F11.Pins.setOk_of h3c.1 h3c.2.1 h3c.2.2]
  have h5' : ((List.range (p.recs.filter fun (rc : RecShape) => !(rc.tgt < p.k)).length).mapM
       (fun i => do @internNNodeF2 RState T.I (.str n0 (← @internSMkF2 RState T.I s!"rec_{i + 1}")))) σ2 =
       .ok (wantAux, σ3) := h5
  have hlenA : wantAux.length = (p.recs.filter fun rc => !(rc.tgt < p.k)).length := by
    rw [ConLecheX86.Prove.F11.Pins.mapM_ok_length _ _ h5, List.length_range]
  have haux := ConLecheX86.Prove.F11.Pins.setOk_of (got := (p.recs.filter fun rc => !(rc.tgt < p.k)).map (·.cvR.name)) (want := wantAux)
    (by rw [List.length_map, hlenA]) h5c.1 h5c.2
  have hspl : (cvTs.length == p.k && rs.length == p.recs.length &&
      p.allCtors.map (·.1.name) == cs.map (·.1.name)) = true := by
    simp [hT, hR, hC]
  unfold targetRecPinsMkF2
  simp only [h1, hsp]
  rw [ConLecheX86.Prove.F11.Pins.ite_t trivial, RM.bind_ok h2, ConLecheX86.Prove.F11.Pins.ite_t rfl, RM.bind_ok hset, ConLecheX86.Prove.F11.Pins.ite_t rfl]
  cases hm : p.members with
  | nil =>
    simp only [hm] at h4 ⊢
    rw [RM.bind_ok h4, RM.bind_ok h5', ConLecheX86.Prove.F11.Pins.ite_t haux, ConLecheX86.Prove.F11.Pins.ite_t h6, ConLecheX86.Prove.F11.Pins.ite_t hspl]
    rfl
  | cons ms tl =>
    simp only [hm] at h4 ⊢
    have e : (Except.ok (ms.cvT.name, σ1) : Except Stop (Handle × RState)) = .ok (n0, σ2) := h4
    cases e
    rw [RM.bind_ok (show (pure ms.cvT.name : RM Handle) σ1 = .ok (ms.cvT.name, σ1) from rfl), RM.bind_ok h5',
      ConLecheX86.Prove.F11.Pins.ite_t haux, ConLecheX86.Prove.F11.Pins.ite_t h6, ConLecheX86.Prove.F11.Pins.ite_t hspl]
    rfl

end ConLecheX86.F2.Prove.F11.Pins
