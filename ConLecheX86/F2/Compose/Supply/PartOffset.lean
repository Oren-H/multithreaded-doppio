import ConLecheX86.F2.Compose.Bridge.NatK
import ConLecheX86.F2.Prove.F7.Offset

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KnotWords LiveE)

namespace ConLecheX86.F2.Compose.Supply.Part76

/-- `natPredH?MkF2` on a literal `m + 1`: the read, then the maker's pad-first literal `m`. -/
theorem natPred_run {fe : EnvV} {σ : RState} {a h : Handle} {m : Nat} {st' : Store}
    (hv : σ.store.viewE? a = some (.natLit (m + 1)))
    (hm : σ.store.mkNatLitC2 m = some (h, st')) :
    natPredH?MkF2 fe a σ = .ok (some h, { σ with store := st' }) := by
  rw [ConLecheX86.F2.Prove.F7.Offset.np_eq,
    ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.F2.Prove.F7.Offset.viewE_run hv)]
  show (mkEMkF2 (.natLit m) >>= fun r => pure (some r)) σ = _
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.F2.Compose.Bridge.NatK.mkEMk_run hm)]
  rfl

variable [XHost]

variable {V : ConLecheX86.F2.Prove.F7.KView}

/-- **`nat_pred` in the knot form**: its native contract, met with a reservation `d ≤ nd`, gives
`Offset.natPredC V nd` at every view with a nat link. -/
theorem natPredK_of_predC (Lk : ConLecheX86.F2.Compose.Bridge.NatK.NatKLink V) {d nd : Nat} (hd : d ≤ nd)
    {e : Int64} (h : ConLecheX86.F2.Prove.Nat.Node.predC.Meets d e) :
    (ConLecheX86.F2.Prove.F7.Offset.natPredC V nd).Meets 0 e := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hv⟩, hrep, -, -, -, hlo⟩ := hargs
  obtain ⟨m, hv⟩ := hv
  obtain ⟨hso, htok, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, -, -, hka⟩, -, harea⟩ := hacc
  obtain ⟨hgo, hpo⟩ := Lk.G.ok htok
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  refine ⟨(⟨y.σ.store, y.x.img, Lk.G.gen y.x.tv, Lk.lr y.x.kept, Lk.base y.S, Lk.lsp y.x.kept, y.a.h, m + 1⟩,
      y.lo),
    Lk.G.fr y.S y.x.tv ∗ V.envCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (Lk.rest0 y.S y.B y.x.kept ∗ ConLecheX86.Prove.Nat.Node.BoolCells y.S (Lk.bt y.x.kept) (Lk.bf y.x.kept)) ∗
      KnotWords y.S y.lim y.φ y.e ∗ emp,
    ?_, ⟨⟨⟨⟨hso, hgo, hpo⟩, Lk.lit hkept, hdi, ConLecheX86.Link.node?_of_viewE hv, Lk.len hkept⟩,
      Nat.le_add_left 1 m⟩, Nat.le_trans (Nat.add_le_add_left hd _) hlo⟩,
    ?_, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  ·
    show (StoreCells2 y.B y.S y.x.img ∗ V.T.cells y.S y.x.tv ∗ V.envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ V.keptCells y.S y.B y.x.kept) ∗
        KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (Lk.G.cells _ _)))) ?_
    rw [Lk.cells, Lk.rest_lit]
    show _ ⊢ (ConLecheX86.F2.Prove.Nat.Node.EntryCells t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img
      (Lk.G.gen y.x.tv) (Lk.lr y.x.kept) (Lk.base y.S) (Lk.lsp y.x.kept) ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14', h15']
    unfold ConLecheX86.F2.Prove.Nat.Node.EntryCells
    xentU
  ·
    refine ⟨?_, harea⟩
    show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧ GenAcc (Lk.G.gen y.x.tv) ∧ _
    rw [h14', h15']
    exact ⟨hsa, Lk.G.acc hta, Lk.acc hkept hka⟩
  ·
    intro s
    show (ConLecheX86.F2.Prove.Nat.Node.MadePost y.σ.store y.x.img (Lk.G.gen y.x.tv) (Lk.lr y.x.kept)
        (Lk.base y.S) (Lk.lsp y.x.kept) (m + 1 - 1) t s ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _ ⊢ _
    rw [Nat.add_sub_cancel]
    unfold ConLecheX86.F2.Prove.Nat.Node.MadePost GenMadePost2
    rw [h14', h15']
    simp only [sepConj_assoc, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Entails.sepExists_elim fun lsp' => Entails.sepExists_elim fun st' =>
      Entails.sepExists_elim fun img' => Entails.sepExists_elim fun g' => ?_
    refine Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, hf, hpad⟩ => ?_
    simp only [sepConj_pure_left_comm _ (lsp'.length = _)]
    refine Entails.pure_left fun hlen => ?_
    have hm' : y.σ.store.internC2 (.e (.natLit m)) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hext : y.σ.store.Ext st' := ConLecheX86.F2.Compose.Bridge.NatK.ext_of_internC2 hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.NatK.storeStep_of_internC2 hso hm' hf hgr hso'.wf
    refine Entails.sepExists_right (some s.regs.rax.toBitVec.toNat)
      (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', Lk.G.upd y.x.tv g', y.x.env, Lk.upd y.x.kept lsp', y.x.hs⟩ : ConLecheX86.F2.Prove.F7.KImg V)
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨natPred_run hv hm,
      ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveE_of_internE hso.wf hm⟩,
      ⟨hso', Lk.G.made htok hso (ConLecheX86.Compose.Bridge.NatK.inGen_natLit _)
          (ConLecheX86.F2.Compose.Bridge.B11.GenMake.of_internC2 hm') hso' hgo' hpo' hgr hgb hgl
          (ConLecheX86.F2.Compose.Bridge.B11.padsOK_natLit hso hm' hgr hpad),
        V.env_step henv hso hext hstep, V.h_step hh hext, Lk.upd_ok hlen (V.kept_step hkept hso hext hstep)⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, Lk.tgeom hgb hgl, rfl, rfl, Lk.upd_geom _ _⟩, hext, Nat.le_refl _,
        ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    show _ ⊢ (StoreCells2 y.B y.S img' ∗ V.T.cells y.S (Lk.G.upd y.x.tv g') ∗ V.envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        V.keptCells y.S y.B (Lk.upd y.x.kept lsp')) ∗
        KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
    refine entails_trans ?_ (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (Lk.G.upd_cells _ _ _))))
    rw [Lk.cells, Lk.upd_rest, Lk.rest_lit, Lk.upd_lsp, Lk.upd_bt, Lk.upd_bf]
    xentU

end ConLecheX86.F2.Compose.Supply.Part76
