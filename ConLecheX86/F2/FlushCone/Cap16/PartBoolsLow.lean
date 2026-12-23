import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterK2Pre
import ConLecheX86.Prove.F9.BoolsLow
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.Cap16.ZeroAfter

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.Prove.Cap16.ZeroAfter (BoolsLow)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2 TiledW capViewCM)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)

/-- **Interning**: at a well-formed store two handles that hold the same node are one. -/
theorem node?_inj {st : Store} (hwf : st.WF) {v : Node} {h1 h2 : Handle}
    (e1 : st.node? h1 = some v) (e2 : st.node? h2 = some v) : h1 = h2 := by
  have a := (hwf.index v h1).mpr e1
  have b := (hwf.index v h2).mpr e2
  rw [a] at b
  exact Option.some.inj b

/-- **ZavLow's three facts from the field**, at a well-formed store, for the kept handles that `KeptMore.bools`
names. -/
theorem lowOf_boolsLow {st : Store} {wk : Wk} {P : Nat} {bt bf : BitVec 64} (hwf : st.WF)
    (hb : BoolsLow st wk P)
    (hk : ∃ nil : Handle, st.node? nil = some (.ls []) ∧
      st.node? bt.toNat = some (.e (.const (wk.get .boolTrueName) nil)) ∧
      st.node? bf.toNat = some (.e (.const (wk.get .boolFalseName) nil))) :
    bt.toNat < P ∧ bf.toNat < P ∧ ∀ nil : Handle, st.node? nil = some (.ls []) → nil < P := by
  obtain ⟨n0, t0, f0, hn0, ht0, hf0, en, et, ef⟩ := hb
  obtain ⟨n1, en1, et1, ef1⟩ := hk
  have hn : n1 = n0 := node?_inj hwf en1 en
  subst hn
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [node?_inj hwf et1 et]; exact ht0
  · rw [node?_inj hwf ef1 ef]; exact hf0
  · rw [node?_inj hwf hx en]; exact hn0

section

variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)

theorem zavLow_of
    (hT : ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw)) (w : M3W (ICM M F11 Front Lw L)),
      M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      BoolsLow w.s.core.store w.s.wk w.g.o.2.promoTop.toNat) :
    ZavLow M F11 Front Lw L W DF (RV := RV) (promote := promote) scan := by
  intro S B s' g' w hp
  have hW := pureW_before M F11 Front Lw L W DF scan hp
  exact lowOf_boolsLow hW.1.1.wf (hT S B s' g' w hp) hW.1.2.2.2.2.2.bools

/-- **`ZavLow` with no premise**: the field `zavLow_of` takes is `TiledW.bools_low` at `capViewCM`,
whose promotion top is `S_PROMO_TOP` by `rfl`, and `M3Pure`'s third conjunct is that `TiledW`. -/
theorem zavLow : ZavLow M F11 Front Lw L W DF (RV := RV) (promote := promote) scan :=
  zavLow_of M F11 Front Lw L W DF scan (fun S B s' g' w hp =>
    (show TiledW (capViewCM F11 Front M Lw) w.s w.g from hp.2.2.1).bools_low)

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfter
