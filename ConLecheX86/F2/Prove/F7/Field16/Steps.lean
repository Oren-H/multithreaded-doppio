import ConLecheX86.F2.Prove.F7.Field16.Cuts
import ConLecheX86.F2.Prove.F7.ProjFieldEntry

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField16
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.ProjField

section
variable [XHost] {V : KView} {n : Nat} {x : KArgs V PA} {t s : MachineData} {g : Sf V}

/-- The frame's facts at another state of the machine. -/
theorem PreS.same (h : PreS V n x t g s) {s' : MachineData} (hrsp : s'.regs.rsp = s.regs.rsp := by rfl) (hdf : s'.df = false := by first | rfl | assumption)
    (hk : Kept t s' := by first | assumption | exact ⟨rfl, rfl, rfl, rfl⟩) (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl)
    (h12 : s'.regs.r12 = s.regs.r12 := by rfl) : PreS V n x t g s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  exact ⟨by rw [hrsp]; exact a1, hdf, hk, h14.trans a4, h15.trans a5, by rw [h14]; exact a6, by rw [h15]; exact a7, by rw [h12]; exact a8, by rw [hrsp]; exact a9,
    by rw [hrsp]; exact a10, by rw [hrsp]; exact a11, by rw [hrsp]; exact a12, by rw [hrsp]; exact a13, a14⟩

/-- The access facts at the frame's image. -/
theorem PreS.kacc (h : PreS V n x t g s) : KAcc V x.S x.B g.xi := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hacc, hG, -⟩ := h
  exact hacc.of_geom hG

/-- The frame's facts behind a call: the model state has gone on. -/
theorem PreS.step (h : PreS V n x t g s) {σ' : RState} {xi' : KImg V} {φ' : Nat} (hrep : KRep V x.fe xi' σ') (hG : KGeom V g.xi xi')
    (hX : g.σ.store.Ext σ'.store) (hφ : φ' ≤ g.φ) (hpk : KPadsKept g.σ.store σ'.store g.xi.img xi'.img) {s' : MachineData}
    (hrsp : s'.regs.rsp = s.regs.rsp := by rfl) (hdf : s'.df = false := by first | rfl | assumption)
    (hk : Kept t s' := by first | assumption | exact ⟨rfl, rfl, rfl, rfl⟩) (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl)
    (h12 : s'.regs.r12 = s.regs.r12 := by rfl) : PreS V n x t { g with σ := σ', xi := xi', φ := φ' } s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22⟩ := h.same hrsp hdf hk h14 h15 h12
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, Nat.le_trans hφ a15, Nat.le_trans hφ a16, Nat.le_trans hφ a17, hrep, a19,
    a20.trans hG, a21.trans hX, KPadsKept.trans a21 hX a22 hpk⟩

omit [XHost] in
/-- **One argument is passed**: the node, its function and its argument, at any store that has grown from the call's. -/
theorem Down.step {as : List Handle} {m c : Nat} {st : Store} (hwf : x.σ.store.WF) (h : Down V x as (m + 1) c) (hm : m < as.length) (hX : x.σ.store.Ext st) :
    ∃ f a, st.viewE? c = some (.app f a) ∧ Down V x as m f ∧ as[m]? = some a := by
  obtain ⟨hl, hL⟩ := h
  obtain ⟨f, a, hv, -, hLf, ha⟩ := step_take hL hm
  exact ⟨f, a, hX.viewE? hv, ⟨(ConLecheX86.F2.Prove.F5.Spine.app_kids hwf hv).2.2.1, hLf⟩, ha⟩

omit [XHost] in
/-- The step in the image: the two units of the node, and their bounds. -/
theorem Down.units {as : List Handle} {m c : Nat} {st : Store} {img : StoreImg2} (hwf : x.σ.store.WF) (h : Down V x as (m + 1) c) (hm : m < as.length)
    (hX : x.σ.store.Ext st) (hok : StoreImgOK2 st img) :
    ∃ f a, Down V x as m f ∧ as[m]? = some a ∧ c + 2 < img.us.length ∧ (BitVec.setWidth 64 (img.us.getD (c + 1) 0#32)).toNat = f ∧
      (BitVec.setWidth 64 (img.us.getD (c + 2) 0#32)).toNat = a ∧ (img.us.getD (c + 2) 0#32).toNat = a ∧ LiveE st a ∧ a < 2 ^ 32 := by
  obtain ⟨f, a, hv, hf, ha⟩ := h.step hwf hm hX
  obtain ⟨hu1, hu2, hlf, hla, hlt, h32, -, hl⟩ := app_units hok hv
  have hf32 : f < 2 ^ 32 := Nat.lt_trans hlf h32
  have ha32 : a < 2 ^ 32 := Nat.lt_trans hla h32
  exact ⟨f, a, hf, ha, hlt, by rw [hu1]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hf32, by rw [hu2]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext ha32,
    by rw [hu2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha32, hl, ha32⟩

omit [XHost] in
/-- The pair at a place of the two lists. -/
theorem pair_get {as bs : List Handle} {m j u w : Nat} (ha : as[m + j]? = some u) (hb : bs[m + j]? = some w) :
    ((as.drop m).zip (bs.drop m))[j]? = some (u, w) := by
  rw [List.getElem?_zip_eq_some, List.getElem?_drop, List.getElem?_drop]
  exact ⟨ha, hb⟩

end

end ConLecheX86.F2.Prove.F7.ProjField16
