import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.F2.Prove.F9.LpsNodup
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.Prove.F9.ArmsRoom
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.IfaceWhole (AccW sat_pure_ofW)

namespace ConLecheX86.F2.Prove.F9.Arms.BridgeEnv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

open ConLecheX86.F2.Prove.F9.Arms.Whole
open ConLecheX86.Prove.View hiding WholeImg WholeCells WholeRep WholeAcc WholeLaws wholeKView wEnvCells wEnvOK
  wEnvAcc wEnv wT wTGeom KeptW keptCellsW keptAccW keptGeomW KeptOKW keptOKW keptLitRestW
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.Store (StoreCells2 StoreImgOK2 StoreAcc2 StoreImg2)
open ConLecheX86.Prove.Env (EnvCells CRecAt EnvAcc EnvImg)
open ConLecheX86.F2.Prove.Env (EnvRep FindArgs)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc LpsAt u32At lpsWords)

variable [XHost] {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-! ## The consequence rule with the inner contract's `res` in the post step -/

open Std Std.ExtHashMap in
/-- **`Contract.Meets.refine` with `res` in the post step**: as
`refine`, but the memory step of the return may use the inner contract's `res` at that return. -/
theorem meets_refine_res {α β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-! ## The arms' post, built from the model's answer -/

/-- **The arms' post from one answer**: the model's `m` gives `v` and the state `σ'`, the return registers say `v`,
the layout `g'` is a growth: then the cells of `σ'` laid out as `g'` (and the stack area) are the post. -/
theorem amC_post_intro {α β : Type} {A : ArmsIR} {sig : ASigR A α β} {m : AArgsR A α → Except Exit (β × DS A.C)}
    {y : AArgsR A α} {t s : MachineData} (v : β) (σ' : DS A.C) (g' : A.G)
    (hm : m y = .ok (v, σ')) (hr : sig.res v σ' s) (hg : A.Grows y.σ y.g σ' g') :
    (ACellsR A y.S y.B y.d σ' g' ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (amCR A sig m).post y t s :=
  fun hh hp => ⟨v, (σ', g'), pure_intro ⟨hm, hr, hg⟩ hh hp⟩

/-! ## The view's pure part, read off the pre -/

/-! ## env_find -/

/-- The layout `g` with the fuel word's value `f` (an env_find call moves only the fuel). -/
def withPhi (g : DG O) (f : Nat) : DG O := ⟨g.w, g.lim, f, g.o⟩

/-- A layout that differs only in the fuel is a growth (`GrowsW` does not speak of the fuel). -/
theorem growsW_phi (σ : St L2) (g : DG O) (f : Nat) : GrowsW O σ g σ (withPhi O g f) :=
  growsW_refl O O.grows_refl σ g

/-- env_find's ghost at the arms' call: the state's store and boundary view, the view's images, the name, the fuel. -/
def findX (σ : St L2) (g : DG O) (n : Handle) : FindArgs :=
  { st := σ.rs.store, V := fvW σ, img := g.w.img, e := g.w.env, n := n, f := g.phi }

omit [XHost] in
theorem crecAt_ne_zero {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    (hrep : EnvRep st V img e) (h : CRecAt e c rax rdx) : rax ≠ 0#64 := by
  obtain ⟨o, ⟨hax, -, hok⟩ | ⟨hax, -, hok⟩⟩ := h
  · have h6 : o + 6 ≤ e.et := hok.1
    have hle := hrep.et_le
    have hg := hrep.eb_geom
    intro h0
    have h1 := congrArg BitVec.toNat (hax.symm.trans h0)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    omega
  · have h6 : o + 6 ≤ e.rt := hok.1
    have hle := hrep.rt_le
    have hg := hrep.rb_geom
    intro h0
    have h1 := congrArg BitVec.toNat (hax.symm.trans h0)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    omega

/-- env_find's answer: `rax ≠ 0` exactly when the model finds the name. -/
theorem resNZ_of_find {x : FindArgs} {t s : MachineData} (hrep : EnvRep x.st x.V x.img x.e)
    (hr : ConLecheX86.F2.Prove.Env.envFindC.res x t s) :
    (s.regs.rax.toBitVec ≠ 0#64) ↔ (x.V.findV x.st x.n).isSome = true := by
  obtain ⟨hr, -⟩ := hr
  cases hf : x.V.findV x.st x.n with
  | none =>
    rw [hf] at hr
    exact ⟨fun hne => absurd hr.1 hne, fun hc => by simp at hc⟩
  | some c =>
    rw [hf] at hr
    exact ⟨fun _ => rfl, fun _ => crecAt_ne_zero hrep hr⟩

/-- The access facts env_find asks, at the registers. -/
theorem acc_env {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) {img : StoreImg2} {e : EnvImg}
    (h : StoreAcc2 B S img ∧ EnvAcc e) : StoreAcc2 r15 r14 img ∧ EnvAcc e := by
  rw [h14, h15]; exact h

/-! ## lps_nodup -/

omit [XHost] in
/-- A word list split at word `l` and again `k` words further. -/
theorem words3 (a : BitVec 64) (ws : List (BitVec 64)) (l k : Nat) (hl : l ≤ ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take l) ∗ ((a + BitVec.ofNat 64 (8 * l)) ↦₆₄* (ws.drop l).take k) ∗
      ((a + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 (8 * ((ws.drop l).take k).length)) ↦₆₄* (ws.drop l).drop k) := by
  have e1 : (ws.take l).length = l := by rw [List.length_take]; omega
  conv => lhs; rw [← List.take_append_drop l ws, ← List.take_append_drop k (ws.drop l)]
  rw [WordList.words_append, WordList.words_append, e1]

/-- DECL / BLOCK without the slice of BLOCK from word `l`, `k` words long. -/
def declRest (S : BitVec 64) (d : DeclImg) (l k : Nat) : SepProp :=
  ((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
    ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
    ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
    (d.db ↦₆₄* d.dw) ∗ (d.bb ↦₆₄* d.bw.take l) ∗
    ((d.bb + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 (8 * ((d.bw.drop l).take k).length)) ↦₆₄*
      (d.bw.drop l).drop k)

omit [XHost] in
theorem declCells_split (S : BitVec 64) (d : DeclImg) (l k : Nat) (hl : l ≤ d.bw.length) :
    DeclCells S d = (((d.bb + BitVec.ofNat 64 (8 * l)) ↦₆₄* (d.bw.drop l).take k) ∗ declRest S d l k) := by
  simp only [DeclCells, declRest]
  rw [words3 d.bb d.bw l k hl]
  ac_rfl

omit [XHost] in
/-- A word of the slice is the word of the whole list. -/
theorem getD_slice (ws : List (BitVec 64)) (l k j : Nat) (hj : j < k) :
    ((ws.drop l).take k).getD j 0#64 = ws.getD (l + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos hj]

omit [XHost] in
/-- lps_nodup's answer: `rax = 1` or `0` as `b`, so `eax ≠ 0` exactly when `b`. -/
theorem resZ_of_if {s : MachineData} {b : Bool} (h : s.regs.rax.toBitVec = (if b then 1#64 else 0#64)) :
    (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32) ↔ b = true := by
  rw [h]; cases b <;> decide

/-- lps_nodup's ghost at the arms' call: the slice of BLOCK from word `j` that holds the counted list. -/
def lpsX (d : DeclImg) (j : Nat) (lps : List Handle) : ConLecheX86.Prove.F9.LpsNodup.Args :=
  { lb := d.bb + BitVec.ofNat 64 (8 * j), lw := (d.bw.drop j).take (lpsWords lps.length), o := 0, as := lps }

def quotAfter (g : DG O) (img2 : StoreImg2) (vi1 : ConLecheX86.Prove.Store.StoreTImg) (e2 : EnvImg)
    (lr' : BitVec 64) (o' : O.O) : DG O :=
  ⟨⟨img2, vi1, { e2 with off := g.w.env.off ++ [g.w.env.et] }, { g.w.kept with lr := lr' }, g.w.hs⟩,
    g.lim, g.phi, o'⟩

/-- **G2, outer part: the outer areas across the install.** When the store is well formed, `quotAtH` made `c` on
`st1` and the model's install
(`installBasisH` at `st1`) gives `σ'`, the outer areas' cells at `σ` with ghost `o` give their cells at `σ'` with
some ghost `o'` they grow to. -/
def InstallQuotOuterGap : Prop :=
  ∀ (S B : BitVec 64) (σ σ' : St L2) (o : O.O) (q : QuotKind) (cv : CValH) (c : CInfoH) (st1 : Store),
    σ.rs.store.WF →
    quotAtHF2 σ.rs.store q cv = some (c, st1) →
    installBasisH (CW L2) c { σ with core := (CW L2).withStore σ.core st1 } = .ok ((), σ') →
    ∃ o' : O.O, O.grows σ o σ' o' ∧ (O.cells S B σ o ⊢ O.cells S B σ' o')

/-! ## `env_install_quot`: the bridge under the three open hypotheses -/

abbrev wTq (tv0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : Store) : ConLecheX86.Prove.Store.Tables2 :=
  ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.wTg tv0) st0

/-- **The native contract over every such view**: its ghost carries the view's two parameters. -/
def qC : Contract (Σ p : ConLecheX86.Prove.Store.StoreTImg × Store,
    ConLecheX86.F2.Prove.Env.InstallQuot.Args (wTq p.1 p.2)) where
  pre x t := (ConLecheX86.F2.Prove.Env.InstallQuot.installQuotC (wTq x.1.1 x.1.2)).pre x.2 t
  args x t := (ConLecheX86.F2.Prove.Env.InstallQuot.installQuotC (wTq x.1.1 x.1.2)).args x.2 t
  post x t s := (ConLecheX86.F2.Prove.Env.InstallQuot.installQuotC (wTq x.1.1 x.1.2)).post x.2 t s
  res x t s := (ConLecheX86.F2.Prove.Env.InstallQuot.installQuotC (wTq x.1.1 x.1.2)).res x.2 t s
  ends x t a s := (ConLecheX86.F2.Prove.Env.InstallQuot.installQuotC (wTq x.1.1 x.1.2)).ends x.2 t a s
  acc x t := (ConLecheX86.F2.Prove.Env.InstallQuot.installQuotC (wTq x.1.1 x.1.2)).acc x.2 t

theorem qC_meets {D : Nat}
    (h : ∀ tv0 st0, (ConLecheX86.F2.Prove.Env.InstallQuot.installQuotC (wTq tv0 st0)).Meets D l) : qC.Meets D l :=
  fun x R ra t hc ha hacc hs => h x.1.1 x.1.2 x.2 R ra t hc ha hacc hs

def qX (σ : St L2) (g : DG O) (d : DeclImg) (a : QRec) :
    ConLecheX86.F2.Prove.Env.InstallQuot.Args (wTq g.w.tv σ.rs.store) :=
  { st := σ.rs.store, img := g.w.img, vi := g.w.tv, E := σ.env, wk := σ.wk, e := g.w.env, d := d, hs := g.w.hs,
    lr := g.w.kept.lr, j := a.k, r := a.r, q := a.q, cv := a.cv }

def keptNoLit (S : BitVec 64) (k : KeptW) : SepProp :=
  keptLitRestW S k

/-- **The frame of env_install_quot**: the kept tables but `S_LIT_RES`, the stack limit, the fuel word, the tower
word, the outer areas. -/
def frameQ (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  keptNoLit S g.w.kept ∗ ((S + 56#64) ↦₆₄ g.lim) ∗ ConLecheX86.Prove.F7.FuelCell S g.phi ∗
    ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B σ g.o

/-- The arms' view is env_install_quot's cells, the frame and the view's pure part. -/
theorem split_quot (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) :
    (DeclCells S d ∗ VW O S B σ g) =
      (⌜PureW O S B σ g⌝ ∗ ((StoreCells2 B S g.w.img ∗ wT.cells S g.w.tv ∗ EnvCells S g.w.env ∗
        ((S + 704#64) ↦₆₄ g.w.kept.lr) ∗ X86WP.Heap.pointsToWords32 (S + 8192#64) g.w.hs ∗ DeclCells S d) ∗
        frameQ O S B σ g)) := by
  rw [v_whole]
  simp only [WholeCells, wEnvCells, RestW, frameQ, keptNoLit, keptLitRestW, keptCellsW, ConLecheX86.Prove.Store.LitCell,
    ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, WholeRead.words32_eq]
  ac_rfl

/-- The access facts env_install_quot asks, at the registers. -/
theorem acc_quot {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) {d : DeclImg} {σ : St L2} {g : DG O}
    (hP : PureW O S B σ g) (hA : AccW S B) (hD : DeclAcc S d) :
    StoreAcc2 r15 r14 g.w.img ∧ wT.acc r14 g.w.tv ∧ EnvAcc g.w.env ∧ DeclAcc r14 d ∧
      X86WP.RdOK (r14 + 8192#64) (4 * g.w.hs.length) := by
  rw [h14, h15]
  have hW := hP.2.1 hA
  have hH := hP.2.2.2.1
  exact ⟨hW.1, hW.2.1, hW.2.2.1, hD, (X86WP.RdOK.of_wr hA.1).sub 8192 (4 * g.w.hs.length) (by omega)⟩

omit [XHost] in
theorem q_ex0 {α : Sort _} {F M Q : SepProp} {P : α → SepProp} (h : ∀ a, (P a ∗ F) ∗ M ⊢ Q) :
    ((∃∗ a, P a) ∗ F) ∗ M ⊢ Q := by
  rw [sepExists_sepConj_left, sepExists_sepConj_left]
  exact sepExists_elim h

omit [XHost] in
theorem q_pure2 {φ : Prop} {P F M Q : SepProp} (h : φ → (P ∗ F) ∗ M ⊢ Q) : ((⌜φ⌝ ∗ P) ∗ F) ∗ M ⊢ Q := by
  rw [sepConj_assoc ⌜φ⌝ P F, sepConj_assoc ⌜φ⌝ (P ∗ F) M]
  exact pure_elim h

omit [XHost] in
theorem q_ex {α : Sort _} {A B F M Q : SepProp} {C : α → SepProp} (h : ∀ a, ((A ∗ (B ∗ C a)) ∗ F) ∗ M ⊢ Q) :
    ((A ∗ (B ∗ (∃∗ a, C a))) ∗ F) ∗ M ⊢ Q := by
  rw [sepExists_sepConj_right B, sepExists_sepConj_right A, sepExists_sepConj_left, sepExists_sepConj_left]
  exact sepExists_elim h

omit [XHost] in
theorem q_pure3 {φ : Prop} {A B C F M Q : SepProp} (h : φ → ((A ∗ (B ∗ C)) ∗ F) ∗ M ⊢ Q) :
    ((A ∗ (B ∗ (⌜φ⌝ ∗ C))) ∗ F) ∗ M ⊢ Q := by
  rw [sepConj_pure_left_comm B φ C, sepConj_pure_left_comm A φ (B ∗ C), sepConj_assoc ⌜φ⌝ (A ∗ (B ∗ C)) F,
    sepConj_assoc ⌜φ⌝ ((A ∗ (B ∗ C)) ∗ F) M]
  exact pure_elim h

omit [XHost] in
/-- `EnvCells` does not read the ghost offsets. -/
theorem envCells_off (S : BitVec 64) (e : EnvImg) (o : List Nat) : EnvCells S { e with off := o } = EnvCells S e :=
  rfl

omit [XHost] in
/-- The model's install succeeds when the name is not declared at the store `st1`. -/
theorem install_ok {σ : St L2} {c : CInfoH} {st1 : Store} (hdecl : σ.env.declared st1 c.cv.name = false) :
    ∃ σ', installBasisH (CW L2) c { σ with core := (CW L2).withStore σ.core st1 } = .ok ((), σ') := by
  unfold installBasisH
  split
  · next hc => exact absurd (hc.symm.trans hdecl) (by decide)
  · exact ⟨_, rfl⟩

end ConLecheX86.F2.Prove.F9.Arms.BridgeEnv
