import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.NatK
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.PadsLit
import ConLecheX86.F2.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Compose.Bridge.MakerKnotIntern
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.Nat.NatEntries
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.View.RBitsIntern
import ConLecheX86.F2.Model2.RepairC2Back
import ConLecheX86.F2.Model2.RepairResOK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KnotWords LiveE)

namespace ConLecheX86.F2.Compose.Bridge.NatK

/-! ## The store step of one make -/

/-- A pad-first intern's store step (second form): the image grew, the made node's cache words are 0, `decl`,
`natRes`, `strRes` unchanged, the R clause (`storeStepR_internC2'`). A hit keeps the nodes (the store, or for a chunk
`padTop2` of it). -/
theorem storeStep_of_internC2 {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hok : StoreImgOK2 st img) (hint : st.internC2 v = some (h, st'))
    (hf : ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 v, Fresh02 img img' h w) (hgr : Grow2 img img')
    (hwf' : st'.WF) : ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img' := by
  have hfl := ConLecheX86.Link.Kept.intern_fieldsC2 hint
  refine ⟨hgr, ?_, hfl.1, hfl.2.1, hfl.2.2,
    ConLecheX86.F2.Prove.View.storeStepR_internC2' hok.wf hwf' hint⟩
  intro g ent hg' hn w hw
  rcases ConLecheX86.Model.Store.internC2_cases hint with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hg'] at hn; exact absurd hn (by simp)
  · rw [ConLecheX86.Model.Store.hitSt_nodes] at hg'; rw [hg'] at hn; exact absurd hn (by simp)
  · rw [ConLecheX86.Link.addNode2_nodes] at hg'
    split at hg'
    · rename_i htop
      subst htop
      cases hg'
      exact hf w hw (by rw [hok.top]; exact top_le_place _ _)
    · rw [hg'] at hn; exact absurd hn (by simp)

/-- A find-first intern's store step (second form), for a node of any kind (the R clause from both stores'
invariants, `storeStepR_intern'`). -/
theorem storeStep_of_intern2W {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hok : StoreImgOK2 st img) (hint : st.intern2 v = some (h, st'))
    (hf : ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 v, Fresh02 img img' h w) (hgr : Grow2 img img')
    (hwf' : st'.WF) : ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img' := by
  have hfl := ConLecheX86.Link.Kept.intern_fieldsF2 hint
  refine ⟨hgr, ?_, hfl.1, hfl.2.1, hfl.2.2, ConLecheX86.F2.Prove.View.storeStepR_intern' hok.wf hwf' hint⟩
  intro g ent hg' hn w hw
  rcases ConLecheX86.Link.intern2_cases hint with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hg'] at hn; exact absurd hn (by simp)
  · rw [ConLecheX86.Link.addNode2_nodes] at hg'
    split at hg'
    · rename_i htop
      subst htop
      cases hg'
      exact hf w hw (by rw [hok.top]; exact top_le_place _ _)
    · rw [hg'] at hn; exact absurd hn (by simp)

/-- A pad-first intern grows the store (found: the store, or `padTop2` of it; added: `addNode2`). -/
theorem ext_of_internC2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hint : st.internC2 v = some (h, st')) : st.Ext st' := by
  rcases ConLecheX86.Model.Store.internC2_cases hint with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact ConLecheX86.Model.Store.hitSt_ext _ _
  · exact ConLecheX86.Link.addNode2_ext hwf v

/-! ## The models' runs -/

/-- The knot monad's `mkEMkF2 v` (models' copy of the alias's `mkEMk`, over the pad-first `internEC2`) runs with the
store's answer, the state's store replaced. -/
theorem mkEMk_run {σ : RState} {v : NodeE} {h : Handle} {st' : Store}
    (hi : σ.store.internEC2 v = some (h, st')) : mkEMkF2 v σ = .ok (h, { σ with store := st' }) :=
  ConLecheX86.Link.liftW_ok.mpr ⟨st', hi, rfl⟩

theorem modZero_eq (op : ConLeche.Cached.NatBinOp) (n : Nat) :
    ConLecheX86.F2.Prove.Nat.Node.modZero op n = natModZero op n := by
  cases op <;> cases n <;> rfl

/-- `succM` on a size not above the bound runs the maker's pad-first literal. -/
theorem succM_run {x : ConLecheX86.Prove.F7.ReduceNat.HN} {fe : EnvV} {e : Bool} {σ : RState} {h : Handle}
    {st' : Store} (hmax : σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault)
    (hsz : ConLeche.Cached.natSizeBytes (x.n + 1) ≤ ConLeche.Cached.maxNatSizeDefault)
    (hm : σ.store.mkNatLitC2 (x.n + 1) = some (h, st')) :
    ConLecheX86.F2.Prove.F7.ReduceNat.succM x fe e σ = .ok (h, { σ with store := st' }) := by
  show (maxNatSizeH >>= _) σ = _
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.Compose.Bridge.NatK.maxNatSizeH_run σ)]
  have hn : ¬ ConLeche.Cached.natSizeBytes (x.n + 1) > σ.maxNatSize := by rw [hmax]; omega
  simp only [hn, ↓reduceIte]
  exact mkEMk_run hm

/-- `binM`, a number: not refused before or after; the find-first literal at `x % 0`, the maker's pad-first one
at every other result. -/
theorem binM_run_num {x : ConLecheX86.Prove.F7.ReduceNat.BinA} {fe : EnvV} {e : Bool} {σ : RState} {v : Nat}
    {h : Handle} {st' : Store} (hmax : σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault)
    (hr : ConLeche.Cached.natOpRefusal ConLeche.Cached.maxNatSizeDefault x.op x.n1 x.n2 = none)
    (hv : natBinOpValue x.op x.n1 x.n2 = .inl v)
    (hrr : ConLeche.Cached.natResultRefused ConLeche.Cached.maxNatSizeDefault x.op (.lit (.natVal v)) = false)
    (hm : (if natModZero x.op x.n2 then σ.store.mkNatLit2 v else σ.store.mkNatLitC2 v) = some (h, st')) :
    ConLecheX86.F2.Prove.F7.ReduceNat.binM x fe e σ = .ok (h, { σ with store := st' }) := by
  show (maxNatSizeH >>= _) σ = _
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.Compose.Bridge.NatK.maxNatSizeH_run σ)]
  rw [← hmax] at hr hrr
  simp only [hr, hv, hrr, Bool.false_eq_true, ↓reduceIte]
  cases hz : natModZero x.op x.n2
  · rw [hz] at hm
    simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
    exact mkEMk_run hm
  · rw [hz] at hm
    simp only [↓reduceIte] at hm ⊢
    exact ConLecheX86.F2.Compose.Bridge.mkE_run hm

/-- `binM`, a boolean: not refused, the constant `Bool.true` / `Bool.false` over the empty level list, both
already in the store (find-first hits; the state unchanged). -/
theorem binM_run_bool {x : ConLecheX86.Prove.F7.ReduceNat.BinA} {fe : EnvV} {e : Bool} {σ : RState} {b : Bool}
    {nil h : Handle} (hmax : σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault)
    (hr : ConLeche.Cached.natOpRefusal ConLeche.Cached.maxNatSizeDefault x.op x.n1 x.n2 = none)
    (hv : natBinOpValue x.op x.n1 x.n2 = .inr b)
    (hnil : σ.store.internLs2 [] = some (nil, σ.store))
    (hc : σ.store.internE2 (.const (fe.wk.get (if b then .boolTrueName else .boolFalseName)) nil) =
      some (h, σ.store)) :
    ConLecheX86.F2.Prove.F7.ReduceNat.binM x fe e σ = .ok (h, σ) := by
  show (maxNatSizeH >>= _) σ = _
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.Compose.Bridge.NatK.maxNatSizeH_run σ)]
  rw [← hmax] at hr
  simp only [hr, hv]
  have hl : lsNilF2 σ = .ok (nil, σ) := ConLecheX86.Link.liftW_ok.mpr ⟨σ.store, hnil, rfl⟩
  show (lsNilF2 >>= _) σ = _
  rw [ConLecheX86.Prove.F7.RM.bind_ok hl]
  exact ConLecheX86.F2.Compose.Bridge.mkE_run hc

variable [XHost]

/-- **What a knot view gives the nat lifts** (second form): T_GEN in its tables, the limb space,
the bool words and the literal word in its kept tables, the numeral bound. -/
structure NatKLink (V : ConLecheX86.F2.Prove.F7.KView) where
  /-- T_GEN inside the view's tables. -/
  G : B11.GenPart V.T
  tgeom : ∀ {i : V.T.Img} {g : GenImg}, g.base = (G.gen i).base → g.lg = (G.gen i).lg →
    V.tGeom i (G.upd i g)
  /-- T_GEN's cells given back unchanged beside the frame are the tables' cells (`nat_binop`'s bool answer). -/
  back : ∀ S i, GenCells S (G.gen i) ∗ G.fr S i ⊢ V.T.cells S i
  /-- The limb space's base at the state block `S`. -/
  base : BitVec 64 → BitVec 64
  /-- The limb words, the two bool words. -/
  lsp : V.Kept → List (BitVec 64)
  bt : V.Kept → BitVec 64
  bf : V.Kept → BitVec 64
  /-- The kept tables' other cells. -/
  rest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  cells : ∀ S B k, V.keptCells S B k =
    (rest S B k ∗ ConLecheX86.Prove.Nat.Node.LimbCells S (base S) (lsp k) ∗
      ConLecheX86.Prove.Nat.Node.BoolCells S (bt k) (bf k))
  /-- The limb words replaced. -/
  upd : V.Kept → List (BitVec 64) → V.Kept
  upd_lsp : ∀ k l, lsp (upd k l) = l
  upd_bt : ∀ k l, bt (upd k l) = bt k
  upd_bf : ∀ k l, bf (upd k l) = bf k
  upd_rest : ∀ S B k l, rest S B (upd k l) = rest S B k
  upd_ok : ∀ {fe img k σ} {l : List (BitVec 64)}, l.length = (lsp k).length → V.keptOK fe img k σ →
    V.keptOK fe img (upd k l) σ
  upd_geom : ∀ k l, V.keptGeom k (upd k l)
  acc : ∀ {fe img k σ S B}, V.keptOK fe img k σ → V.keptAcc S B k → WrOK (base S) (8 * (lsp k).length)
  len : ∀ {fe img k σ}, V.keptOK fe img k σ → (lsp k).length < 2 ^ 53
  bools : ∀ {fe img k σ hs}, V.keptOK fe img k σ → StoreImgOK2 σ.store img → V.hOK fe σ.store hs →
    ConLecheX86.F2.Prove.Nat.Node.BoolsOK σ.store (fe.wk.get .boolTrueName) (fe.wk.get .boolFalseName)
      (bt k) (bf k)
  /-- The literal word inside the rest, and its meaning. -/
  lr : V.Kept → BitVec 64
  rest0 : BitVec 64 → BitVec 64 → V.Kept → SepProp
  rest_lit : ∀ S B k, rest S B k = (LitCell S (lr k) ∗ rest0 S B k)
  lit : ∀ {fe img k σ}, V.keptOK fe img k σ → LitResOK σ.store (lr k)
  /-- The numeral bound is the default. -/
  max : ∀ {fe img k σ}, V.keptOK fe img k σ → σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault

variable {V : ConLecheX86.F2.Prove.F7.KView}

theorem succK_of_succC (Lk : NatKLink V) {d nd : Nat} (hd : d ≤ nd) {e : Int64}
    (h : ConLecheX86.F2.Prove.Nat.Node.succC.Meets d e) :
    (ConLecheX86.F2.Prove.F7.ReduceNat.succK V nd).Meets 0 e := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hnd⟩, hrep, -, -, -, hlo⟩ := hargs
  obtain ⟨hso, htok, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, -, -, hka⟩, -, harea⟩ := hacc
  obtain ⟨hgo, hpo⟩ := Lk.G.ok htok
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  refine ⟨(⟨y.σ.store, y.x.img, Lk.G.gen y.x.tv, Lk.lr y.x.kept, Lk.base y.S, Lk.lsp y.x.kept, y.a.h, y.a.n⟩,
      y.lo),
    Lk.G.fr y.S y.x.tv ∗ V.envCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (Lk.rest0 y.S y.B y.x.kept ∗ ConLecheX86.Prove.Nat.Node.BoolCells y.S (Lk.bt y.x.kept) (Lk.bf y.x.kept)) ∗
      KnotWords y.S y.lim y.φ y.e ∗ emp,
    ?_, ⟨⟨⟨hso, hgo, hpo⟩, Lk.lit hkept, hdi, hnd, Lk.len hkept⟩, Nat.le_trans (Nat.add_le_add_left hd _) hlo⟩,
    ?_, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  ·
    show (StoreCells2 y.B y.S y.x.img ∗ V.T.cells y.S y.x.tv ∗ V.envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ V.keptCells y.S y.B y.x.kept) ∗
        KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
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
    show ((⌜ConLeche.Cached.natSizeBytes (y.a.n + 1) ≤ ConLecheX86.Prove.Nat.Node.maxNat⌝ ∗
      ConLecheX86.F2.Prove.Nat.Node.MadePost y.σ.store y.x.img (Lk.G.gen y.x.tv) (Lk.lr y.x.kept) (Lk.base y.S)
        (Lk.lsp y.x.kept) (y.a.n + 1) t s) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _ ⊢ _
    unfold ConLecheX86.F2.Prove.Nat.Node.MadePost GenMadePost2
    rw [h14', h15']
    simp only [sepConj_assoc, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Entails.sepExists_elim fun lsp' => Entails.sepExists_elim fun st' =>
      Entails.sepExists_elim fun img' => Entails.sepExists_elim fun g' => ?_
    refine Entails.pure_left fun hsz => Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, hf, hpad⟩ => ?_
    simp only [sepConj_pure_left_comm _ (lsp'.length = _)]
    refine Entails.pure_left fun hlen => ?_
    have hm' : y.σ.store.internC2 (.e (.natLit (y.a.n + 1))) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hext : y.σ.store.Ext st' := ext_of_internC2 hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_internC2 hso hm' hf hgr hso'.wf
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', Lk.G.upd y.x.tv g', y.x.env, Lk.upd y.x.kept lsp', y.x.hs⟩ : ConLecheX86.F2.Prove.F7.KImg V)
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨succM_run (Lk.max hkept) hsz hm,
      ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveE_of_internE hso.wf hm⟩,
      ⟨hso', Lk.G.made htok hso (ConLecheX86.Compose.Bridge.NatK.inGen_natLit _) (B11.GenMake.of_internC2 hm')
          hso' hgo' hpo' hgr hgb hgl (B11.padsOK_natLit hso hm' hgr hpad),
        V.env_step henv hso hext hstep, V.h_step hh hext, Lk.upd_ok hlen (V.kept_step hkept hso hext hstep)⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, Lk.tgeom hgb hgl, rfl, rfl, Lk.upd_geom _ _⟩, hext, Nat.le_refl _,
        ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    show _ ⊢ (StoreCells2 y.B y.S img' ∗ V.T.cells y.S (Lk.G.upd y.x.tv g') ∗ V.envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ V.keptCells y.S y.B (Lk.upd y.x.kept lsp')) ∗
        KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
    refine entails_trans ?_ (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (Lk.G.upd_cells _ _ _))))
    rw [Lk.cells, Lk.upd_rest, Lk.rest_lit, Lk.upd_lsp, Lk.upd_bt, Lk.upd_bf]
    xentU

theorem binopK_of_binopC (Lk : NatKLink V) {d nd : Nat} (hd : d ≤ nd) {e : Int64}
    (h : ConLecheX86.F2.Prove.Nat.Node.binopC.Meets d e) :
    (ConLecheX86.F2.Prove.F7.ReduceNat.binopK V nd).Meets 0 e := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hn1, hn2⟩, hrep, -, -, -, hlo⟩ := hargs
  obtain ⟨hso, htok, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, -, -, hka⟩, -, harea⟩ := hacc
  obtain ⟨hgo, hpo⟩ := Lk.G.ok htok
  have hbools := Lk.bools hkept hso hh
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  refine ⟨(⟨y.σ.store, y.x.img, Lk.G.gen y.x.tv, Lk.lr y.x.kept, Lk.base y.S, Lk.lsp y.x.kept,
      y.fe.wk.get .boolTrueName, y.fe.wk.get .boolFalseName, Lk.bt y.x.kept, Lk.bf y.x.kept, y.a.op, y.a.h1, y.a.h2,
      y.a.n1, y.a.n2⟩, y.lo),
    Lk.G.fr y.S y.x.tv ∗ V.envCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      Lk.rest0 y.S y.B y.x.kept ∗ KnotWords y.S y.lim y.φ y.e ∗ emp,
    ?_, ⟨⟨⟨hso, hgo, hpo⟩, Lk.lit hkept, hbools,
        hdi.trans (ConLecheX86.Compose.Bridge.NatK.opIdx_eq y.a.op).symm, hsi, hdx, hn1, hn2, Lk.len hkept⟩,
      Nat.le_trans (Nat.add_le_add_left hd _) hlo⟩,
    ?_, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  ·
    show (StoreCells2 y.B y.S y.x.img ∗ V.T.cells y.S y.x.tv ∗ V.envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ V.keptCells y.S y.B y.x.kept) ∗
        KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (Lk.G.cells _ _)))) ?_
    rw [Lk.cells, Lk.rest_lit]
    show _ ⊢ (ConLecheX86.F2.Prove.Nat.Node.NodeCells t.regs.r15.toBitVec t.regs.r14.toBitVec _ ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14', h15']
    unfold ConLecheX86.F2.Prove.Nat.Node.NodeCells
    xentU
  ·
    refine ⟨?_, harea⟩
    show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧ GenAcc (Lk.G.gen y.x.tv) ∧ _
    rw [h14', h15']
    exact ⟨hsa, Lk.G.acc hta, Lk.acc hkept hka⟩
  ·
    intro s
    show (ConLecheX86.F2.Prove.Nat.Node.NodePost ⟨y.σ.store, y.x.img, Lk.G.gen y.x.tv, Lk.lr y.x.kept,
      Lk.base y.S, Lk.lsp y.x.kept, y.fe.wk.get .boolTrueName, y.fe.wk.get .boolFalseName, Lk.bt y.x.kept,
      Lk.bf y.x.kept, y.a.op, y.a.h1, y.a.h2, y.a.n1, y.a.n2⟩ t s ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _ ⊢ _
    unfold ConLecheX86.F2.Prove.Nat.Node.NodePost
    rcases hv : ConLecheX86.Prove.Nat.Node.opValue y.a.op y.a.n1 y.a.n2 with v | b
    ·
      simp only []
      unfold GenMadePost2
      rw [h14', h15']
      simp only [sepConj_assoc, sepExists_sepConj_left, sepExists_sepConj_right]
      refine Entails.sepExists_elim fun lsp' => Entails.sepExists_elim fun st' =>
        Entails.sepExists_elim fun img' => Entails.sepExists_elim fun g' => ?_
      refine Entails.pure_left fun hR => Entails.pure_left fun hRR =>
        Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, hf, hpad⟩ => ?_
      simp only [sepConj_pure_left_comm _ (lsp'.length = _)]
      refine Entails.pure_left fun hlen => ?_
      have hmk : B11.GenMake y.σ.store (.e (.natLit v)) s.regs.rax.toBitVec.toNat st' ∧ y.σ.store.Ext st' ∧
          ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' ∧
          LiveE st' s.regs.rax.toBitVec.toNat ∧
          (if natModZero y.a.op y.a.n2 then y.σ.store.mkNatLit2 v else y.σ.store.mkNatLitC2 v) =
            some (s.regs.rax.toBitVec.toNat, st') ∧
          (Store.PadsOK2 y.σ.store y.x.img.us → Store.PadsOK2 st' img'.us) := by
        unfold ConLecheX86.F2.Prove.Nat.Node.litMade at hm
        simp only [] at hm
        rw [modZero_eq] at hm
        unfold ConLecheX86.F2.Prove.Nat.Node.litPadAt at hpad
        rw [modZero_eq] at hpad
        cases hz : natModZero y.a.op y.a.n2
        · rw [hz] at hm hpad
          simp only [Bool.false_eq_true, ↓reduceIte] at hm hpad ⊢
          have hm' : y.σ.store.internC2 (.e (.natLit v)) = some (s.regs.rax.toBitVec.toNat, st') := hm
          exact ⟨B11.GenMake.of_internC2 hm', ext_of_internC2 hso.wf hm',
            storeStep_of_internC2 hso hm' hf hgr hso'.wf,
            ConLecheX86.F2.Compose.Bridge.liveE_of_internE hso.wf hm, hm, B11.padsOK_natLit hso hm' hgr hpad⟩
        · rw [hz] at hm hpad
          simp only [↓reduceIte] at hm hpad ⊢
          have hm' : y.σ.store.intern2 (.e (.natLit v)) = some (s.regs.rax.toBitVec.toNat, st') := hm
          exact ⟨Or.inl hm', ConLecheX86.F2.Compose.Bridge.MakerKnot.ext_of_intern hso.wf hm',
            storeStep_of_intern2W hso hm' hf hgr hso'.wf,
            ConLecheX86.F2.Compose.Bridge.liveE_of_internE2 hso.wf hm, hm, Store.PadsOK2.intern2_ok hso hm' hgr hpad⟩
      obtain ⟨hgm, hext, hstep, hlive, hrun, hpz⟩ := hmk
      refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
        (Entails.sepExists_right
          (⟨img', Lk.G.upd y.x.tv g', y.x.env, Lk.upd y.x.kept lsp', y.x.hs⟩ : ConLecheX86.F2.Prove.F7.KImg V)
        (Entails.sepExists_right y.φ ?_)))
      refine entails_trans ?_ (pure_intro ⟨binM_run_num (Lk.max hkept) hR hv hRR hrun,
        ⟨rfl, hlive⟩,
        ⟨hso', Lk.G.made htok hso (ConLecheX86.Compose.Bridge.NatK.inGen_natLit _) hgm hso' hgo' hpo' hgr hgb hgl hpz,
          V.env_step henv hso hext hstep, V.h_step hh hext, Lk.upd_ok hlen (V.kept_step hkept hso hext hstep)⟩,
        ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, Lk.tgeom hgb hgl, rfl, rfl, Lk.upd_geom _ _⟩, hext, Nat.le_refl _,
          ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
      show _ ⊢ (StoreCells2 y.B y.S img' ∗ V.T.cells y.S (Lk.G.upd y.x.tv g') ∗ V.envCells y.S y.B y.x.env ∗
          ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
          V.keptCells y.S y.B (Lk.upd y.x.kept lsp')) ∗
          KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      refine entails_trans ?_
        (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (Lk.G.upd_cells _ _ _))))
      rw [Lk.cells, Lk.upd_rest, Lk.rest_lit, Lk.upd_lsp, Lk.upd_bt, Lk.upd_bf]
      xentU
    ·
      simp only []
      rw [h14', h15']
      simp only [sepConj_assoc, sepExists_sepConj_left, sepExists_sepConj_right]
      refine Entails.sepExists_elim fun lsp' => ?_
      refine Entails.pure_left fun hR => Entails.pure_left fun hrax => ?_
      simp only [sepConj_pure_left_comm _ (lsp'.length = _)]
      refine Entails.pure_left fun hlen => ?_
      obtain ⟨nil, hnil, hT, hF⟩ := hbools
      have hc : y.σ.store.internE2 (.const (y.fe.wk.get (if b then .boolTrueName else .boolFalseName)) nil) =
          some (s.regs.rax.toBitVec.toNat, y.σ.store) := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hrax ⊢
          rw [hrax]
          exact hF
        · simp only [↓reduceIte] at hrax ⊢
          rw [hrax]
          exact hT
      refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right y.σ
        (Entails.sepExists_right
          (⟨y.x.img, y.x.tv, y.x.env, Lk.upd y.x.kept lsp', y.x.hs⟩ : ConLecheX86.F2.Prove.F7.KImg V)
        (Entails.sepExists_right y.φ ?_)))
      refine entails_trans ?_ (pure_intro ⟨binM_run_bool (Lk.max hkept) hR hv hnil hc,
        ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveE_of_internE2 hso.wf hc⟩, ⟨hso, htok, henv, hh, Lk.upd_ok hlen hkept⟩,
        ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, V.tGeom_refl _, rfl, rfl, Lk.upd_geom _ _⟩, Store.Ext.refl _,
        Nat.le_refl _, fun _ _ _ => rfl⟩)
      show _ ⊢ (StoreCells2 y.B y.S y.x.img ∗ V.T.cells y.S y.x.tv ∗ V.envCells y.S y.B y.x.env ∗
          ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
          V.keptCells y.S y.B (Lk.upd y.x.kept lsp')) ∗
          KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      refine entails_trans ?_ (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (Lk.back _ _))))
      rw [Lk.cells, Lk.upd_rest, Lk.rest_lit, Lk.upd_lsp, Lk.upd_bt, Lk.upd_bf]
      xentU

end ConLecheX86.F2.Compose.Bridge.NatK
