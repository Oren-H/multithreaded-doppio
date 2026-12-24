import ConLecheX86.Prove.F5.InstLiftGoRMiss
import ConLecheX86.Prove.F5.InstLiftGoRApp
import ConLecheX86.Prove.F5.InstLiftGoRBin
import ConLecheX86.Prove.F5.InstLiftGoRLet
import ConLecheX86.Prove.F5.InstLiftGoRProj
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Compose.Bridge.FreshT
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.M3a.LiftLink
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11 (TierI IbList)
open ConLecheX86.Prove.F11.Tbl (ILA)
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.Compose.Bridge (withArea meets_area FreshFrom freshT)
open ConLecheX86.Prove.F5.InstLift (valsOf rangeAt ilKind VsOK)

namespace ConLecheX86.Prove.F5.InstLiftK

/-! ## The view of the walk words and the scratch words -/

section View

variable [XHost]

end View

/-! ## The tables view of the native -/

/-- **`V.T` with the geometry of `tv0`** in its predicate (KGeom's `tGeom`). -/
def geomT (V : KView) (tv0 : V.T.Img) : Tables where
  Img := V.T.Img
  cells := V.T.cells
  ok st img vi := V.T.ok st img vi ∧ V.tGeom tv0 vi
  acc := V.T.acc
  noro := V.T.noro

/-! ## The model -/

theorem runStoreW_ok {σ : Type} [IndCtx σ] {α : Type} {f : Store → Option (α × Store)} {s : σ} {a : α}
    {st' : Store} (hf : f (IndCtx.store s) = some (a, st')) :
    (runStoreW f : AM σ α) s = .ok (a, IndCtx.setStore s st') := by
  simp [runStoreW, getStore, setStore, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem decode_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

theorem live_of_decode {st : Store} {h : Handle} {E : Expr} (hd : st.decodeE h = some E) : LiveE st h := by
  obtain ⟨v, hv⟩ := view_of_isSome (st := st) (x := h) (by simp [hd])
  unfold LiveE; rw [hv]; rfl

/-- The native's array of values is the model's: `valsOf (u32s vs) = vs.toArray.reverse` (u32 handles). -/
theorem valsOf_u32s {vs : List Handle} (h : ∀ v ∈ vs, v < 2 ^ 32) : valsOf (u32s vs) = vs.toArray.reverse := by
  have hid : (vs.map (BitVec.ofNat 32)).map (·.toNat) = vs := by
    have hc : ∀ v ∈ vs, ((fun x : BitVec 32 => x.toNat) ∘ BitVec.ofNat 32) v = id v := fun v hv => by
      simp only [Function.comp_apply, BitVec.toNat_ofNat, id]
      exact Nat.mod_eq_of_lt (h v hv)
    rw [List.map_map, List.map_congr_left hc, List.map_id]
  unfold valsOf u32s
  rw [List.map_reverse, hid, List.reverse_toArray]

theorem vsOK_of {st : Store} (hwf : st.WF) {vs : List Handle} (hl : ∀ h ∈ vs, LiveE st h) :
    VsOK st vs.toArray.reverse := by
  intro i hi
  have hm : vs.toArray.reverse[i] ∈ vs := List.mem_toArray.mp (Array.mem_reverse.mp (Array.getElem_mem hi))
  exact decode_live hwf (hl _ hm)

theorem valsDec_of {st : Store} {a : Array Handle} (E : Expr) (h : VsOK st a) :
    ConLecheX86.Link.ValsDec st a (a.map fun x => (st.decodeE x).getD E).toList := by
  refine ⟨by simp, fun i h1 _ => ?_⟩
  simp only [Array.toList_map, List.getElem_map, Array.getElem_toList]
  obtain ⟨E', hE'⟩ := Option.isSome_iff_exists.mp (h i h1)
  simp [hE']

theorem range_eq {t : MachineData} {top : BitVec 64} {n : Nat} (hsi : t.regs.rsi.toBitVec = top)
    (hdx : t.regs.rdx.toBitVec.toNat = n) : rangeAt t = top - BitVec.ofNat 64 (4 * n) := by
  show t.regs.rsi.toBitVec - t.regs.rdx.toBitVec * 4#64 = _
  rw [hsi]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hdx]
  omega

/-! ## The knot form -/

section Knot

variable [XHost]

def sigZ (nd : Nat) : KSig ILA Handle :=
  { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.top ∧
      t.regs.rdx.toBitVec.toNat = x.vs.length ∧ t.regs.rcx.toBitVec.toNat = x.d ∧ LiveE σ.store x.e ∧
      (∀ h ∈ x.vs, LiveE σ.store h) ∧ 4 * x.vs.length ≤ x.top.toNat ∧ x.d < 2 ^ 32,
    res := resH,
    xcells := fun x => IbList (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (u32s x.vs),
    xacc := fun x => RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length), need := nd }

end Knot

end ConLecheX86.Prove.F5.InstLiftK
