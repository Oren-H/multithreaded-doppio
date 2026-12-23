import ConLecheX86.Compose.Bridge.EnvFindKnot
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Compose.Bridge.RefinePost
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt TableAt)
open ConLecheX86.F2.Prove.Env (EnvRep FindArgs envFindC envFindTableC)

namespace ConLecheX86.F2.Compose.Bridge.EnvFindKnot
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

theorem crec_ne_zero {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    (hrep : EnvRep st V img e) (h : CRecAt e c rax rdx) : rax ≠ 0#64 := by
  obtain ⟨o, ⟨hax, -, hok⟩ | ⟨hax, -, hok⟩⟩ := h
  · have h1 := hok.1
    have h2 := hrep.et_le
    have h3 := hrep.eb_geom
    intro h0
    rw [h0] at hax
    have := congrArg BitVec.toNat hax
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  · have h1 := hok.1
    have h2 := hrep.rt_le
    have h3 := hrep.rb_geom
    intro h0
    rw [h0] at hax
    have := congrArg BitVec.toNat hax
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega

/-- A table `env_find_table` returns lies above address 0: word `p` of ENV, `0 < p ≤ et`. -/
theorem table_ne_zero {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {tb : ProjTableH}
    {rax rdx rcx : BitVec 64} (hrep : EnvRep st V img e) (h : TableAt e tb rax rdx rcx) : rax ≠ 0#64 := by
  obtain ⟨o, p, c, -, -, hax, -, -, -, -, hp, hpt, -⟩ := h
  have h2 := hrep.et_le
  have h3 := hrep.eb_geom
  unfold ConLecheX86.Prove.Env.tableWords at hpt
  intro h0
  rw [h0] at hax
  have := congrArg BitVec.toNat hax
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

/-- The model's lookup runs on the state's own store and keeps the state. -/
theorem find_run (T : ConLecheX86.F2.Prove.F11.TierI) (fe : EnvV) (n : Handle) (σ : RState) :
    (@EnvV.find? RState T.I fe n) σ = .ok (EnvV.findV σ.store fe n, σ) := by
  rw [← T.store_eq]; rfl

/-- The model's table lookup runs on the state's own store and keeps the state. -/
theorem findTable_run (T : ConLecheX86.F2.Prove.F11.TierI) (fe : EnvV) (n : Handle) (σ : RState) :
    (@EnvV.findTable? RState T.I fe n) σ = .ok (EnvV.findTableV σ.store fe n, σ) := by
  rw [← T.store_eq]; rfl

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem g4EnvFindK_of_envFindC (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {entry : Int64}
    (h : envFindC.Meets 0 entry) : (ConLecheX86.F2.Prove.F11.G4.envFindK T nd).Meets 0 entry := by
  refine ConLecheX86.Compose.Bridge.Contract.Meets.refine_post h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hdn⟩, hrep, -, hφt, -, -⟩ := hargs
  obtain ⟨⟨hsa, -, hea, -, -⟩, -, -⟩ := hacc
  have henv : EnvRep y.σ.store y.fe y.x.img (L.img y.x.env) := L.ok _ _ _ _ hrep.2.2.1
  refine ⟨⟨y.σ.store, y.fe, y.x.img, L.img y.x.env, y.a.n, 0, y.φ⟩,
    T.V.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      T.V.keptCells y.S y.B y.x.kept ∗ LimitCell y.S y.lim ∗ TowerCell y.S y.e ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ hx => hx⟩
  ·
    simp only [ConLecheX86.F2.Prove.F11.G4.envFindK, ConLecheX86.F2.Prove.F7.rmC, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, envFindC, L.cells,
      ConLecheX86.Prove.Env.FuelCell, ConLecheX86.Prove.F7.FuelCell, emp_sepConj]
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
    xentU
  ·
    have hft : fuelTop = 4611686018427387904 := rfl
    exact ⟨⟨hrep.1, henv, ConLecheX86.Compose.Bridge.EnvFindKnot.liveN hdn, hdi⟩, show y.φ < 2 ^ 64 by omega⟩
  ·
    show ConLecheX86.Prove.Store.StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧
      EnvAcc (L.img y.x.env)
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
    exact ⟨hsa, L.acc _ _ _ hea⟩
  ·
    rintro s ⟨hres, -, -, -, -⟩
    dsimp only at hres
    have hresF : ConLecheX86.Prove.F11.G4.resFound (EnvV.findV y.σ.store y.fe y.a.n) y.σ s := by
      unfold ConLecheX86.Prove.F11.G4.resFound
      cases hv : EnvV.findV y.σ.store y.fe y.a.n with
      | none => rw [hv] at hres; exact hres.1
      | some c => rw [hv] at hres; exact crec_ne_zero henv hres
    have E : envFindC.post ⟨y.σ.store, y.fe, y.x.img, L.img y.x.env, y.a.n, 0, y.φ⟩ t.noMem s ∗
        (T.V.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
          T.V.keptCells y.S y.B y.x.kept ∗ LimitCell y.S y.lim ∗ TowerCell y.S y.e ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
        (ConLecheX86.F2.Prove.F11.G4.envFindK T nd).post y t.noMem s := by
      simp only [envFindC, sepExists_sepConj_left]
      refine Entails.sepExists_elim fun f' => ?_
      simp only [sepConj_assoc]
      refine Entails.pure_left fun hf' => ?_
      refine Entails.sepExists_right (EnvV.findV y.σ.store y.fe y.a.n) (Entails.sepExists_right y.σ
        (Entails.sepExists_right y.x (Entails.sepExists_right f' ?_)))
      refine entails_trans ?_ (pure_intro ⟨find_run T y.fe y.a.n y.σ, hresF, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
        Store.Ext.refl _, hf', fun _ _ _ => rfl⟩)
      simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, L.cells, ConLecheX86.Prove.Env.FuelCell, ConLecheX86.Prove.F7.FuelCell,
        emp_sepConj]
      rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
      xentU
    exact fun hp hq => ⟨E hp hq, trivial⟩

set_option maxHeartbeats 4000000 in
theorem tblEnvFindK_of_envFindC (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {entry : Int64}
    (h : envFindC.Meets 0 entry) : (ConLecheX86.F2.Prove.F11.Tbl.envFindK T nd).Meets 0 entry := by
  refine ConLecheX86.Compose.Bridge.Contract.Meets.refine_post h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hdn⟩, hrep, -, hφt, -, -⟩ := hargs
  obtain ⟨⟨hsa, -, hea, -, -⟩, -, -⟩ := hacc
  have henv : EnvRep y.σ.store y.fe y.x.img (L.img y.x.env) := L.ok _ _ _ _ hrep.2.2.1
  refine ⟨⟨y.σ.store, y.fe, y.x.img, L.img y.x.env, y.a.v, 0, y.φ⟩,
    T.V.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      T.V.keptCells y.S y.B y.x.kept ∗ LimitCell y.S y.lim ∗ TowerCell y.S y.e ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ hx => hx⟩
  · simp only [ConLecheX86.F2.Prove.F11.Tbl.envFindK, ConLecheX86.F2.Prove.F7.rmC, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, envFindC, L.cells,
      ConLecheX86.Prove.Env.FuelCell, ConLecheX86.Prove.F7.FuelCell, emp_sepConj]
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
    xentU
  · have hft : fuelTop = 4611686018427387904 := rfl
    exact ⟨⟨hrep.1, henv, ConLecheX86.Compose.Bridge.EnvFindKnot.liveN hdn, hdi⟩, show y.φ < 2 ^ 64 by omega⟩
  · show ConLecheX86.Prove.Store.StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧
      EnvAcc (L.img y.x.env)
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
    exact ⟨hsa, L.acc _ _ _ hea⟩
  · rintro s ⟨hres, -, -, -, -⟩
    dsimp only at hres
    have hresF : ConLecheX86.Prove.F11.Tbl.resSomeZ (EnvV.findV y.σ.store y.fe y.a.v) y.σ s := by
      unfold ConLecheX86.Prove.F11.Tbl.resSomeZ
      cases hv : EnvV.findV y.σ.store y.fe y.a.v with
      | none => rw [hv] at hres; exact ⟨fun _ => rfl, fun _ => hres.1⟩
      | some c =>
        rw [hv] at hres
        exact ⟨fun h0 => absurd h0 (crec_ne_zero henv hres), fun h0 => nomatch h0⟩
    have E : envFindC.post ⟨y.σ.store, y.fe, y.x.img, L.img y.x.env, y.a.v, 0, y.φ⟩ t.noMem s ∗
        (T.V.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
          T.V.keptCells y.S y.B y.x.kept ∗ LimitCell y.S y.lim ∗ TowerCell y.S y.e ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
        (ConLecheX86.F2.Prove.F11.Tbl.envFindK T nd).post y t.noMem s := by
      simp only [envFindC, sepExists_sepConj_left]
      refine Entails.sepExists_elim fun f' => ?_
      simp only [sepConj_assoc]
      refine Entails.pure_left fun hf' => ?_
      refine Entails.sepExists_right (EnvV.findV y.σ.store y.fe y.a.v) (Entails.sepExists_right y.σ
        (Entails.sepExists_right y.x (Entails.sepExists_right f' ?_)))
      refine entails_trans ?_ (pure_intro ⟨find_run T y.fe y.a.v y.σ, hresF, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
        Store.Ext.refl _, hf', fun _ _ _ => rfl⟩)
      simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, L.cells, ConLecheX86.Prove.Env.FuelCell, ConLecheX86.Prove.F7.FuelCell,
        emp_sepConj]
      rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
      xentU
    exact fun hp hq => ⟨E hp hq, trivial⟩

set_option maxHeartbeats 4000000 in
theorem tblEnvFindTableK_of_envFindTableC (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {entry : Int64}
    (h : envFindTableC.Meets 0 entry) : (ConLecheX86.F2.Prove.F11.Tbl.envFindTableK T nd).Meets 0 entry := by
  refine ConLecheX86.Compose.Bridge.Contract.Meets.refine_post h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hdn⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨⟨hsa, -, hea, -, -⟩, -, -⟩ := hacc
  have henv : EnvRep y.σ.store y.fe y.x.img (L.img y.x.env) := L.ok _ _ _ _ hrep.2.2.1
  refine ⟨⟨y.σ.store, y.fe, y.x.img, L.img y.x.env, y.a.v, 0, 0⟩,
    T.V.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      T.V.keptCells y.S y.B y.x.kept ∗ LimitCell y.S y.lim ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗
      TowerCell y.S y.e ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat),
    ?_, ?_, ?_, ?_, fun _ _ hx => hx.elim⟩
  · simp only [ConLecheX86.F2.Prove.F11.Tbl.envFindTableK, ConLecheX86.F2.Prove.F7.rmC, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, envFindTableC, L.cells,
      emp_sepConj]
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
    xentU
  · exact ⟨hrep.1, henv, ConLecheX86.Compose.Bridge.EnvFindKnot.liveN hdn, hdi⟩
  · show ConLecheX86.Prove.Store.StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧
      EnvAcc (L.img y.x.env)
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
    exact ⟨hsa, L.acc _ _ _ hea⟩
  · intro s hres
    simp only [envFindTableC] at hres
    have hresF : ConLecheX86.Prove.F11.Tbl.resSomeZ (EnvV.findTableV y.σ.store y.fe y.a.v) y.σ s := by
      unfold ConLecheX86.Prove.F11.Tbl.resSomeZ
      cases hv : EnvV.findTableV y.σ.store y.fe y.a.v with
      | none => rw [hv] at hres; exact ⟨fun _ => rfl, fun _ => hres.1⟩
      | some tb =>
        rw [hv] at hres
        exact ⟨fun h0 => absurd h0 (table_ne_zero henv hres.1), fun h0 => nomatch h0⟩
    have E : envFindTableC.post ⟨y.σ.store, y.fe, y.x.img, L.img y.x.env, y.a.v, 0, 0⟩ t.noMem s ∗
        (T.V.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
          T.V.keptCells y.S y.B y.x.kept ∗ LimitCell y.S y.lim ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗
          TowerCell y.S y.e ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
        (ConLecheX86.F2.Prove.F11.Tbl.envFindTableK T nd).post y t.noMem s := by
      refine Entails.sepExists_right (EnvV.findTableV y.σ.store y.fe y.a.v) (Entails.sepExists_right y.σ
        (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
      refine entails_trans ?_ (pure_intro ⟨findTable_run T y.fe y.a.v y.σ, hresF, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
        Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩)
      simp only [envFindTableC, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, L.cells, emp_sepConj]
      rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
      xentU
    exact fun hp hq => ⟨E hp hq, trivial⟩

end ConLecheX86.F2.Compose.Bridge.EnvFindKnot
