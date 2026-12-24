import ConLecheX86.F2.Prove.UwL.Given
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F5.MkAppN2

open Kraken.X64

open ConLeche
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (LiveE KnotWords)

namespace ConLecheX86.F2.Prove.UwL

theorem dec_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

variable [XHost]

theorem appK_of_meets (V : KView) (hV : TablesKeep2 V.T) {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 entry) (nd : Nat) :
    (mkAppK V nd).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hla, hlb⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hso, hvok, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, -⟩, -, -⟩ := hacc
  have hda : (y.σ.store.decodeE y.a.a).isSome := dec_live hso.wf hla
  have hdb : (y.σ.store.decodeE y.a.b).isSome := dec_live hso.wf hlb
  refine ⟨⟨y.σ.store, y.x.img, y.a.a, y.a.b⟩,
    V.T.cells y.S y.x.tv ∗ V.envCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      V.keptCells y.S y.B y.x.kept ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_,
    fun _ _ => trivial, ?_⟩
  · show KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗ _
    rw [h14, h15]
    unfold KCells
    exact Entails.of_eq (by ac_rfl)
  · exact ⟨hso, hda, hdb, hdi, hsi⟩
  · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img
    rw [h14, h15]; exact hsa
  · intro s
    show (∃∗ st' : Store, ∃∗ img' : StoreImg2, _) ∗ _ ⊢ _
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hm, hso', hgr⟩ => ?_
    obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hda
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 hdb
    obtain ⟨-, hext, hdec⟩ := ConLecheX86.Link.mkApp2_spec hso.wf hef hea hm
    have hstep : StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Prove.F5.MkAppN.step_mkApp (ConLecheX86.F2.Prove.F5.MkAppN.step_refl _ _) hso hm hgr (Store.Ext.refl _) ⟨hda, hdb⟩
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', y.x.tv, y.x.env, y.x.kept, y.x.hs⟩ : KImg V) (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, ConLecheX86.F2.Prove.F5.MkAppN.liveE_of_decodeE (by rw [hdec]; rfl)⟩,
      ⟨hso', hV.app hm hso hso' hgr hvok, V.env_step henv hso hext hstep, V.h_step hh hext, V.kept_step hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩, hext, Nat.le_refl _, KPadsKept.of_old hso.top hgr.old⟩)
    · show StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ _ ⊢
        KCells V y.S y.B ⟨img', y.x.tv, y.x.env, y.x.kept, y.x.hs⟩ ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      rw [h14, h15]
      unfold KCells
      exact Entails.of_eq (by ac_rfl)
    · have hmE : y.σ.store.internE2 (.app y.a.a y.a.b) = some (s.regs.rax.toBitVec.toNat, st') := hm
      show mkEF2 (.app y.a.a y.a.b) y.σ = _
      exact ConLecheX86.Link.liftW_ok.mpr ⟨st', hmE, rfl⟩
  · rintro a s ⟨ha, hsp, h14', h15', hdf, hk⟩
    exact ⟨Or.inr (Or.inr ha), h14', h15', hdf, hk⟩

end ConLecheX86.F2.Prove.UwL
