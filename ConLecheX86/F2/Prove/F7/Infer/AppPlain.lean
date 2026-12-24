import ConLecheX86.F2.Prove.F7.Infer.AppCuts
import ConLecheX86.F2.Prove.F7.RangeCK
import ConLecheX86.F2.Prove.UwL.RD1
import ConLecheX86.F2.Models.LamWantedLink
import ConLecheX86.Hand.Prove.F7.DomMatch.Knot0

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-- `dom_match_go0`'s knot form with the fit of the term among the registers' facts. -/
noncomputable def domMatchFitK [XHost] (V : KView) (nd : Nat) : Contract (KArgs V DMA) :=
  rmC V { regs := fun σ x t => DMA.goRegs σ x t ∧ (∀ v ∈ x.cs, lbrCut σ.store v.toNat 0 = true) ∧ ∀ E, σ.store.decodeE x.e = some E → E.looseBVarsBounded (0 + x.cs.length) = true,
          res := resHit, xcells := DMA.xcells, xacc := DMA.xacc, need := nd } (fun x _ _ => domMatchCallH x.e x.args x.t) fuelTop

theorem domMatchFitK_of [XHost] {V : KView} {nd : Nat} {e : Int64} (h : (ConLecheX86.Hand.Prove.F7.DomMatch.domMatchGo0FK V nd).Meets 0 e) :
    (domMatchFitK V nd).Meets 0 e := by
  intro a R ra t hcall hargs hacc hstk
  obtain ⟨h1, h2, ⟨h3, hf⟩, h4⟩ := hargs
  exact h a R ra t hcall ⟨⟨h1, h2, h3, h4⟩, hf⟩ hacc hstk

/-- A live node's stored range is the same in every larger store. -/
theorem lbr_live {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : LiveE st h) : st'.lbr h = st.lbr h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Store.node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  simp only [Store.lbr, Store.hdrD, Store.hdr?, hent, hx.nodes h ent hent]

/-- A term that decodes is live. -/
theorem live_of_dec {st : Store} {h : Handle} {X : Expr} (hd : st.decodeE h = some X) : LiveE st h := by
  rw [Store.decodeE.eq_def] at hd
  unfold LiveE
  cases hv : st.viewE? h with
  | none => rw [hv] at hd; simp at hd
  | some v => rfl

/-- **The three tests in one word**: the tower's byte, a stored range and a second one, taken together in 16 bits. -/
theorem three_zero {e : Bool} {l : Nat} (hl : l < 2 ^ 16) (x : BitVec 32) :
    (BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat))) ||| BitVec.ofNat 64 l) ||| BitVec.setWidth 16 (x >>> 16) = 0#16) ↔
      e = false ∧ l = 0 ∧ BitVec.setWidth 32 (BitVec.setWidth 16 (x >>> 16)) = 0#32 := by
  rw [BitVec.or_eq_zero_iff, BitVec.setWidth_or, BitVec.or_eq_zero_iff, and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · cases e <;> decide
  · constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
      have h'' : l % 2 ^ 64 % 2 ^ 16 = 0 := h'
      omega
    · rintro rfl; rfl
  · constructor
    · intro h; rw [h]; rfl
    · intro h
      have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth] at h'
      have h'' : (BitVec.setWidth 16 (x >>> 16)).toNat % 2 ^ 32 = 0 := h'
      have h3 := (BitVec.setWidth 16 (x >>> 16)).isLt
      apply BitVec.eq_of_toNat_eq
      show _ = 0
      omega

/-- The parts of an arrow that names no variable from `k` on. -/
theorem pi_bounded {st : Store} (hwf : st.WF) {ty dom body : Handle} (hv : st.viewE? ty = some (.forallE dom body)) {k : Nat}
    (hb : ∀ E, st.decodeE ty = some E → E.looseBVarsBounded k = true) :
    (∀ E, st.decodeE dom = some E → E.looseBVarsBounded k = true) ∧ ∀ E, st.decodeE body = some E → E.looseBVarsBounded (k + 1) = true := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hb' := hb T hT
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hT
  have hT' : opt2 Expr.forallE (st.decodeE dom) (st.decodeE body) = some T := hT
  rw [ConLecheX86.Link.opt2_eq_some] at hT'
  obtain ⟨et, eb, ht, hbd, rfl⟩ := hT'
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb'
  exact ⟨fun E h => by rw [ht] at h; cases h; exact hb'.1, fun E h => by rw [hbd] at h; cases h; exact hb'.2⟩

section

variable [XHost] {W : KView} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD}

/-- In a larger store, at any image and fuel. -/
theorem PlainArgs.ext {g : G W} (h : PlainArgs W y g) (hl : ArgsOK g.σ.store g.args) {σ' : RState} (hx : g.σ.store.Ext σ'.store)
    (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) : PlainArgs W y ⟨g.args, g.nd, σ', x', φ'⟩ :=
  ⟨h.full, h.plain, fun a ha => (lbr_live hx (hl.2 a ha)).trans (h.args a ha)⟩

/-- At the arguments from a later one on. -/
theorem PlainArgs.drop {g : G W} (h : PlainArgs W y g) (i : Nat) : PlainArgs W y ⟨g.args.drop i, g.nd, g.σ, g.x, g.φ⟩ :=
  ⟨h.full, h.plain, fun a ha => h.args a (List.mem_of_mem_drop ha)⟩

theorem PlainArgs.pend {g : G W} (h : PlainArgs W y g) (i : Nat) : ∀ a ∈ accOf g.args 0 i, g.σ.store.lbr a = 0 := by
  intro a ha
  unfold accOf at ha
  exact h.args a (List.mem_of_mem_take ha)

theorem PlainArgs.cs {g : G W} (h : PlainArgs W y g) {i : Nat} (h32 : ∀ a ∈ accOf g.args 0 i, a < 2 ^ 32) :
    ∀ v ∈ (accOf g.args 0 i).map (BitVec.ofNat 32), g.σ.store.lbr v.toNat = 0 := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 a ha)]
  exact h.pend i a ha

/-- **A type of stored range 0 begins the loop**, at any argument. -/
theorem PlainLoop.closed {g : G W} (h : PlainArgs W y g) (hwf : g.σ.store.WF) {ty : Handle} (h0 : g.σ.store.lbr ty = 0) (i : Nat) : PlainLoop W y g ty i :=
  ⟨h, fun E hE => by
    have h1 := Expr.looseBVarsBounded_iff.mp (ConLecheX86.Link.bounded_of_lbr hwf hE h0)
    exact Expr.looseBVarsBounded_iff.mpr (by omega), fun _ => h0⟩

/-- In a larger store, at any image and fuel. -/
theorem PlainLoop.ext {g : G W} {ty : Handle} {i : Nat} (h : PlainLoop W y g ty i) (hwf : g.σ.store.WF) (hl : ArgsOK g.σ.store g.args) (ht : LiveE g.σ.store ty)
    {σ' : RState} (hx : g.σ.store.Ext σ'.store) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) :
    PlainLoop W y ⟨g.args, g.nd, σ', x', φ'⟩ ty i := by
  refine ⟨h.toPlainArgs.ext hl hx x' φ', fun E hE => ?_, fun h0 => (lbr_live hx ht).trans (h.start h0)⟩
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (dec_of_live hwf ht)
  have h1 : σ'.store.decodeE ty = some T := ConLecheX86.Link.decodeE_ext hx hT
  have hE' : σ'.store.decodeE ty = some E := hE
  rw [h1] at hE'
  cases hE'
  exact h.bound _ hT

/-- The domain of the arrow. -/
theorem PlainLoop.dom {g : G W} {ty dom body : Handle} {i : Nat} (h : PlainLoop W y g ty i) (hwf : g.σ.store.WF) (hv : g.σ.store.viewE? ty = some (.forallE dom body)) :
    PlainLoop W y g dom i :=
  ⟨h.toPlainArgs, (pi_bounded hwf hv h.bound).1, fun h0 => by
    have h1 : g.σ.store.lbr ty = max (g.σ.store.lbr dom) (lbrPred (g.σ.store.lbr body)) := congrArg Hdr.lbr (ConLecheX86.Link.hdrD_of_viewE hwf hv)
    have h2 := h.start h0
    show g.σ.store.lbr dom = 0
    omega⟩

/-- **The body of the arrow, at the next argument.** -/
theorem PlainLoop.next {g : G W} {ty dom body : Handle} {i : Nat} (h : PlainLoop W y g ty i) (hwf : g.σ.store.WF)
    (hv : g.σ.store.viewE? ty = some (.forallE dom body)) : PlainLoop W y g body (i + 1) :=
  ⟨h.toPlainArgs, (pi_bounded hwf hv h.bound).2, fun h0 => absurd h0 (Nat.succ_ne_zero i)⟩

theorem PlainLoop.bvar {g : G W} {dom c : Handle} {i : Nat} (h : PlainLoop W y g dom i) (hwf : g.σ.store.WF) (hv : g.σ.store.viewE? dom = some (.bvar c)) : c < i := by
  have hb := h.bound (.bvar c) (by rw [ConLecheX86.Link.decodeE_of_view hwf hv])
  simpa only [Expr.looseBVarsBounded, decide_eq_true_eq] using hb

/-- **The fit that `dom_match_go0` asks.** -/
theorem PlainLoop.fits {g : G W} {dom ta : Handle} {i : Nat} {top : BitVec 64} (h : PlainLoop W y g dom i) (hi : i ≤ g.args.length)
    (h32 : ∀ a ∈ accOf g.args 0 i, a < 2 ^ 32) :
    ConLecheX86.Hand.Prove.F7.DomMatch.Go.Fits
      (ConLecheX86.Hand.Prove.F7.DomMatch.gOf (kargs W y g.x g.σ g.φ (⟨dom, top, (accOf g.args 0 i).map (BitVec.ofNat 32), ta⟩ : DMA))) dom 0 := by
  refine ⟨fun v hv => ?_, fun E hE => ?_⟩
  · have h0 := h.toPlainArgs.cs h32 v hv
    show lbrCut g.σ.store v.toNat 0 = true
    simp only [lbrCut, h0]; decide
  · show E.looseBVarsBounded (0 + ((accOf g.args 0 i).map (BitVec.ofNat 32)).length) = true
    rw [List.length_map, accOf_length (Nat.zero_le _) hi, Nat.sub_zero, Nat.zero_add]
    exact h.bound E hE

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
