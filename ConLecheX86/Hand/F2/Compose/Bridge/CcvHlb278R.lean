import ConLecheX86.F2.Prove.F5.HasLooseBVarKF11
import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.Compose.Bridge.CcvHlb278
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR

open Kraken.X64

set_option autoImplicit false
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack FuelCell TowerCell LimitCell)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc CcvD)
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F9.Arms (CcvI)
open ConLecheX86.F2.Prove.F5
open ConLecheX86.Compose.Bridge.CcvHlb278 (pure_of_sat resZ_of_toNat)
namespace ConLecheX86.F2.Compose.Bridge.CcvHlb278
variable [XHost] (T : TierI) (K : ColdI T.core)
  (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) (cap : Nat)
/-- R copy of `rdOf` (the marking resolve step). -/
def rdOfR {α : Type} (a : CcvI.WArgs (T.toCcvR K hlb hf cap) α) : Read.RdArgs :=
  ⟨a.σ.core.store, a.g.1.x.img, a.g.1.lim, a.lo⟩

/-- R copy of `restWLc` (the marking resolve step). -/
def restWLcR {α : Type} (L : HasLooseBVar.LbvView T.V) (a : CcvI.WArgs (T.toCcvR K hlb hf cap) α) : SepProp :=
  (((a.S + 72#64) ↦₆₄ BitVec.ofNat 64 a.g.1.x.img.top) ∗
      ((a.S + 80#64) ↦₆₄ BitVec.ofNat 64 a.g.1.x.img.limit) ∗ ((a.S + 88#64) ↦₆₄ BitVec.ofNat 64 (a.g.1.x.img.limit - 3)) ∗
      HotCellsApp2 a.S a.g.1.x.img.tapp ∗
      HotCellsLam2 a.S a.g.1.x.img.tlam ∗
      HotCellsPi2 a.S a.g.1.x.img.tpi) ∗
  (T.V.T.cells a.S a.g.1.x.tv ∗ T.V.envCells a.S a.B a.g.1.x.env ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (a.S + 8192#64) a.g.1.x.hs) ∗
      L.krest a.S a.B a.g.1.x.kept) ∗
  (FuelCell a.S a.g.1.φ ∗ TowerCell a.S false) ∗
  (IbRoom a.S a.d.rb a.g.1.rt a.d.rl ∗ a.d.b.cells ∗
      memRegion a.d.rt0 (a.g.1.rt.toNat - a.d.rt0.toNat))

/-- R copy of `lbvOf` (the marking resolve step). -/
def lbvOfR {α : Type} (L : HasLooseBVar.LbvView T.V) (a : CcvI.WArgs (T.toCcvR K hlb hf cap) α) : Read.LbvArgs :=
  ⟨rdOfR T K hlb hf cap a, L.lbvI a.g.1.x.kept⟩

/-- R copy of `pre_eqL` (the marking resolve step). -/
theorem pre_eqLR {α β : Type} (L : HasLooseBVar.LbvView T.V) (sig : CcvI.WSig (T.toCcvR K hlb hf cap) α β)
    (m : CcvI.WArgs (T.toCcvR K hlb hf cap) α → Except Exit (β × DS T.core))
    (a : CcvI.WArgs (T.toCcvR K hlb hf cap) α) (t : MachineData)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B) :
    (((T.toCcvR K hlb hf cap).amW sig m).pre a t)
      = (Read.LbvCells (lbvOfR T K hlb hf cap L a) t ∗
          (⌜CcvQ T a.S a.B a.d a.σ.core a.g.1⌝ ∗ restWLcR T K hlb hf cap L a)) := by
  simp only [CcvI.amW, TierI.toCcvR, Read.LbvCells, Read.RdCells, lbvOfR, rdOfR, restWLcR, CcvW, CcvCells, KCells,
    StoreCells2, KnotWords, LimitCell, L.cells, h14, h15]
  simp only [sepConj_assoc]
  ac_nf

/-- R copy of `gBack` (the marking resolve step). -/
def gBackR {α : Type} (a : CcvI.WArgs (T.toCcvR K hlb hf cap) α) (k' : T.V.Kept) : CcvGT T :=
  ⟨{ a.g.1 with x := { a.g.1.x with kept := k' } }, a.g.2⟩

/-- R copy of `post_cellsL` (the marking resolve step). -/

theorem post_cellsLR {α : Type} (L : HasLooseBVar.LbvView T.V) (a : CcvI.WArgs (T.toCcvR K hlb hf cap) α)
    (t : MachineData) (k' : T.V.Kept) (ws' : List (BitVec 64))
    (hlbv : L.lbvI k' = ⟨(L.lbvI a.g.1.x.kept).base, ws'⟩)
    (hkr : ∀ S B, L.krest S B k' = L.krest S B a.g.1.x.kept)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B) :
    ((Read.RdCells (rdOfR T K hlb hf cap a) t ∗ Read.LbvImg.cells ⟨(L.lbvI a.g.1.x.kept).base, ws'⟩ a.S) ∗
        restWLcR T K hlb hf cap L a)
      = (CcvCells T a.S a.B a.d (gBackR T K hlb hf cap a k').1 ∗
          memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) := by
  simp only [gBackR, CcvCells, KCells, StoreCells2, KnotWords, LimitCell, Read.RdCells, rdOfR, restWLcR, L.cells,
    hlbv, hkr, h14, h15]
  simp only [sepConj_assoc]
  ac_nf

/-- R copy of `q_back` (the marking resolve step). -/
theorem q_backR {α : Type} (a : CcvI.WArgs (T.toCcvR K hlb hf cap) α) (k' : T.V.Kept)
    (hq : CcvQ T a.S a.B a.d a.σ.core a.g.1)
    (hk' : T.V.keptOK a.g.1.fe a.g.1.x.img k' a.σ.core) (hgk : T.V.keptGeom a.g.1.x.kept k') :
    CcvQ T a.S a.B a.d a.σ.core (gBackR T K hlb hf cap a k').1 := by
  obtain ⟨⟨r1, r2, r3, r4, -⟩, ⟨c1, c2, c3, c4, c5⟩, q3, q4, q5, q6⟩ := hq
  exact ⟨⟨r1, r2, r3, r4, hk'⟩, ⟨c1, c2, c3, c4, T.V.keptGeom_acc hgk c5⟩, q3, q4, q5, q6⟩

/-- R copy of `grows_back` (the marking resolve step). -/
theorem grows_backR {α : Type} (a : CcvI.WArgs (T.toCcvR K hlb hf cap) α) (k' : T.V.Kept)
    (hgk : T.V.keptGeom a.g.1.x.kept k') :
    (T.toCcvR K hlb hf cap).Grows a.σ a.g a.σ (gBackR T K hlb hf cap a k') := by
  obtain ⟨g1, g2, g3, -, g5⟩ := IGeom.refl T a.g.1.x
  exact ⟨Store.Ext.refl _, ⟨g1, g2, g3, hgk, g5⟩, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, rfl, rfl, id⟩

/-- R copy of `q_of_sat` (the marking resolve step). -/
theorem q_of_satR {α β : Type} (sig : CcvI.WSig (T.toCcvR K hlb hf cap) α β)
    (m' : CcvI.WArgs (T.toCcvR K hlb hf cap) α → Except Exit (β × DS T.core))
    {a : CcvI.WArgs (T.toCcvR K hlb hf cap) α} {t : MachineData} {R : SepProp} {mm : Mem 64}
    (h : mm ⊨ ((T.toCcvR K hlb hf cap).amW sig m').pre a t ∗ R) :
    CcvQ T a.S a.B a.d a.σ.core a.g.1 := by
  simp only [CcvI.amW, TierI.toCcvR, CcvW] at h
  rw [sepConj_assoc] at h
  exact pure_of_sat h

/-- R copy of `hlbW_of_readC` (the marking resolve step). -/

theorem hlbW_of_readCR (L : HasLooseBVar.LbvView T.V)
    (hhlb : ∀ (st : Store) (e : Handle) (b : Bool),
      looseBVarInS st 4294967295 e 0 = some b → hlb st e = b)
    (hc : Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    ((T.toCcvR K hlb hf cap).hlbW).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") := by
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res hc ?_
  intro a t m R hargs hacc hsat
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hlo, -⟩ := hargs
  obtain ⟨-, harea⟩ := hacc
  have hq : CcvQ T a.S a.B a.d a.σ.core a.g.1 := q_of_satR T K hlb hf cap _ _ hsat
  have hkok : T.V.keptOK a.g.1.fe a.g.1.x.img a.g.1.x.kept a.σ.core := hq.1.2.2.2.2
  obtain ⟨hlen, hwrap, hliok⟩ := L.ok hkok
  refine ⟨lbvOfR T K hlb hf cap L a, ⌜CcvQ T a.S a.B a.d a.σ.core a.g.1⌝ ∗ restWLcR T K hlb hf cap L a,
    Entails.of_eq (pre_eqLR T K hlb hf cap L _ _ a t.noMem h14 h15), ?_, ?_, ?_,
    fun _ _ => trivial, fun _ _ h => h⟩
  · refine ⟨hq.1.1, ?_, hlen, hwrap, hliok, ?_⟩
    · show a.lo.toNat + 64 ≤ a.g.1.lim.toNat
      have : a.lo.toNat + cStackSlack ≤ a.g.1.lim.toNat := hlo
      simp only [cStackSlack] at this
      omega
    · show (a.σ.core.store.decodeE t.noMem.regs.rdx.toBitVec.toNat).isSome = true
      rw [show t.noMem.regs.rdx.toBitVec.toNat = a.a from hdx]
      exact hlive.2
  · refine ⟨?_, ?_, harea, ?_⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * a.g.1.x.img.us.length)
      rw [show t.noMem.regs.r15.toBitVec = a.B from h15]
      exact RdOK.of_wr hq.2.1.1.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [show t.noMem.regs.r14.toBitVec = a.S from h14]
      exact RdOK.of_wr (hq.2.1.1.1.sub 56 8 (by omega))
    · show (L.lbvI a.g.1.x.kept).acc t.noMem.regs.r14.toBitVec
      rw [show t.noMem.regs.r14.toBitVec = a.S from h14]
      exact L.acc hq.2.1.2.2.2.2
  · intro s hres
    obtain ⟨b, hb, hrax⟩ := hres
    have hsiN : t.noMem.regs.rsi.toBitVec.toNat = 4294967295 := by rw [hsi]; rfl
    have hdiN : t.noMem.regs.rdi.toBitVec.toNat = 0 := by rw [hdi]; rfl
    have hwalk : looseBVarInS a.σ.core.store 4294967295 a.a 0 = some b := by
      simp only [lbvOfR, rdOfR, hsiN, hdiN, hdx] at hb
      simpa using hb
    have hv : hlb a.σ.core.store a.a = b := hhlb _ _ _ hwalk
    intro mm hp
    simp only [Read.hasLooseBVarInC, Read.lbvReadC, lbvOfR, sepExists_sepConj] at hp
    obtain ⟨ws', hp1⟩ := hp
    dsimp only at hp1
    rw [sepConj_assoc, pure_sepConj] at hp1
    obtain ⟨⟨hws', hwok⟩, hp2⟩ := hp1
    obtain ⟨k', hk', hgk, hlbv, hkr⟩ := L.back ws' hkok hws' hwok
    rw [show t.regs.r14.toBitVec = a.S from h14, sepConj_pure_left_comm, pure_sepConj] at hp2
    obtain ⟨-, hp3⟩ := hp2
    rw [post_cellsLR T K hlb hf cap L a t.noMem k' ws' hlbv hkr h14 h15] at hp3
    have hW : ((⌜CcvQ T a.S a.B a.d a.σ.core (gBackR T K hlb hf cap a k').1⌝ ∗
        CcvCells T a.S a.B a.d (gBackR T K hlb hf cap a k').1) ∗
          memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)).holds mm := by
      rw [sepConj_assoc]
      exact pure_intro (q_backR T K hlb hf cap a k' hq hk' hgk) mm hp3
    exact ⟨b, (a.σ, gBackR T K hlb hf cap a k'), (pure_intro
      ⟨by rw [← hv]; rfl, resZ_of_toNat hrax, grows_backR T K hlb hf cap a k' hgk⟩) mm hW⟩

end ConLecheX86.F2.Compose.Bridge.CcvHlb278
