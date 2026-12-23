import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC inferC defeqC
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRK

/-! ## Read-only lists of handles -/

theorem map_toNat_inj : ∀ {ws vs : List (BitVec 32)}, ws.map BitVec.toNat = vs.map BitVec.toNat → ws = vs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, map_toNat_inj h.2]

/-- The cell `j` of the list, zero-extended, is the handle `hs[j]`. -/
theorem getD_of_map {vs : List (BitVec 32)} {hs : List Handle} (hv : vs.map BitVec.toNat = hs) {j : Nat}
    (hj : j < hs.length) : (BitVec.setWidth 64 (vs.getD j 0#32)).toNat = hs[j] := by
  subst hv
  have hj' : j < vs.length := by simpa using hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_map,
    BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le vs[j].isLt (by decide))

variable [XHost]

/-- With the cells' list `vs` in hand (it stands for `hs`, and the list is readable), `HsRO L hs` is `L ↦₃₂ᵣ* vs`. -/
theorem hsRO_eq {L : BitVec 64} {hs : List Handle} {vs : List (BitVec 32)}
    (hv : vs.map BitVec.toNat = hs) (hrd : RdOK L (4 * vs.length)) : HsRO L hs = (L ↦₃₂ᵣ* vs) := by
  apply SepProp.Entails.antisymm
  · unfold HsRO
    refine sepExists_elim fun ws => ?_
    refine pure_elim fun hw => ?_
    have e : ws = vs := map_toNat_inj (hw.1.trans hv.symm)
    subst e
    exact entails_refl _
  · unfold HsRO
    exact entails_trans (pure_intro (P := L ↦₃₂ᵣ* vs) ⟨hv, hrd⟩)
      (sepExists_intro (P := fun ws : List (BitVec 32) =>
        ⌜ws.map BitVec.toNat = hs ∧ RdOK L (4 * ws.length)⌝ ∗ (L ↦₃₂ᵣ* ws)) vs)

/-- **Opening `HsRO` in a WP goal**: the read-only list's cells `vs`, the handles they stand for, `RdOK`. -/
theorem wpS_hsRO {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {L : BitVec 64} {hs : List Handle} (hP : P ⊢ HsRO L hs ∗ F)
    (h : ∀ vs : List (BitVec 32), vs.map BitVec.toNat = hs → RdOK L (4 * vs.length) →
      wpS p Q E s (SepProp.Satisfies ((L ↦₃₂ᵣ* vs) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hm' := SepProp.Satisfies.mono hP hm
  unfold HsRO at hm'
  rw [sepExists_sepConj] at hm'
  obtain ⟨hh, ⟨vs, hvs⟩, hk⟩ := hm'
  dsimp only at hvs
  rw [sepConj_assoc, pure_sepConj] at hvs
  exact h vs hvs.1.1 hvs.1.2 m ⟨hh, hvs.2, hk⟩

/-! ## The knot form and the re-wrap -/

variable (T : ConLecheX86.F2.Prove.F11.TierI)

/-- **`ib_close_tele` in the knot form at read-only domains**: `closeTeleIC`'s signature (`G4.CtA.regs`, `resH`,
`HsRO lA bs`, `need = nd`) read as a knot signature, M4b's `closeTelescope bs i body`, rank `fuelTop`. -/
noncomputable def closeTeleRK (nd : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F11.G4.CtA) :=
  ConLecheX86.F2.Prove.F7.rmC T.V { regs := ConLecheX86.Prove.F11.G4.CtA.regs, res := ConLecheX86.Prove.F7.resH, xcells := (fun x => HsRO x.lA x.bs), xacc := (fun _ => True), need := nd }
    (fun x fe _ => (fun (x : ConLecheX86.Prove.F11.G4.CtA) (_ : EnvV) => @closeTelescopeF2 RState T.I x.bs x.i x.body) x fe)
    ConLecheX86.Prove.F7.fuelTop

/-- `ibWC` with no written cells and no extra facts on the ghost is `ibC`. -/
theorem ibC_of_ibWC_emp {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {d : Nat} {f : Int64}
    (h : (ConLecheX86.F2.Prove.F11.ibWC T sig (fun _ => emp) m (fun _ => True)).Meets d f) :
    (ConLecheX86.F2.Prove.F11.ibC T sig m).Meets d f := by
  refine Contract.Meets.refine h ?_
  intro y t _ R hargs hacc _
  refine ⟨y, emp, ?_, ⟨hargs, trivial⟩, hacc, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
  · show ConLecheX86.F2.Prove.F7.KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        sig.xcells y.a ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (ConLecheX86.F2.Prove.F7.KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        (sig.xcells y.a ∗ emp) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ emp
    simp only [sepConj_emp]
    exact entails_refl _
  · rw [sepConj_emp]
    exact entails_refl _

/-- **The re-wrap**: `ib_close_tele` meeting `closeTeleRK` meets the G4 callers' `closeTeleIC`. -/
theorem closeTeleIC_of_RK {nd : Nat} {l : Int64} (h : (closeTeleRK T nd).Meets 0 l) :
    (ConLecheX86.F2.Prove.F11.G4.closeTeleIC T nd).Meets 0 l :=
  ibC_of_ibWC_emp T (ConLecheX86.F2.Prove.F11.ibKW.toWC T (ConLecheX86.F2.Compose.Bridge.B70.ibKW_of_rmC_def T
    ConLecheX86.Prove.F11.G4.CtA.regs ConLecheX86.Prove.F7.resH
    (fun x => HsRO x.lA x.bs) (fun _ => True) nd (fun x _ => @closeTelescopeF2 RState T.I x.bs x.i x.body)
    (fun _ => True) h))

end ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRK
