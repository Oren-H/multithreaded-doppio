import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.WantSig
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.M3b.Runs
import ConLecheX86.M1.LinkIntern
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.Prove.F7.Infer.LetIO
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.Infer.LetNestCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.LetIO
open_if_ns ConLecheX86.Prove.F7.Infer.Body.LetIO
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body

/-- The store's and the view's cells besides the arena. -/
def KRest (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
      V.keptCells S B x.kept

/-- The cells of the knot form with the arena at the address `B'` (`r15`) taken out (`delta`: no equation lemma of
another module's definition is made here). -/
theorem KCells_at {V : KView} {S B B' : BitVec 64} {x : KImg V} (h : B' = B) :
    KCells V S B x = (X86WP.Heap.pointsToWords32 B' x.img.us) ∗ KRest V S B x := by
  subst h
  delta KCells StoreCells2 KRest
  simp only [sepConj_assoc]

/-! ## Store facts -/

section Facts
variable {st : Store} {img : StoreImg2}

theorem view_span (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE} (hv : st.viewE? h = some e) :
    1 ≤ h ∧ h + (Node.e e).units ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  obtain ⟨hs1, hs2⟩ := hok.wf2.span h ent he
  have := hok.wf2.top_le
  have := hok.wf2.cap_le
  rw [hnode] at hs2
  have hs1' : 2 ≤ (h : Nat) := hs1
  have hs2' : (h : Nat) + (Node.e e).units ≤ st.top := hs2
  rw [hok.arena.len]
  exact ⟨by omega, by omega, by omega⟩

/-- `view_span` with the node's unit count named (`w`, given as a literal by the caller: 8 for `letE`, 3 for `lam`
and `forallE`), so that the bound is a fact over `Nat` that `omega` reads (a fact over `Handle` is not read by it). -/
theorem view_spanW (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE} (hv : st.viewE? h = some e) (w : Nat)
    (hw : (Node.e e).units = w) : 1 ≤ h ∧ h + w ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 := by
  rw [← hw]; exact view_span hok hv

theorem view_fields (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE} (hv : st.viewE? h = some e) :
    FieldsOK2 img.us h (.e e) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have := (hok.arena.node h ent he).2
  rw [hnode] at this
  exact this

end Facts

section Model
variable {k : KnotH} {fe : EnvV} {d : Nat} {i : Handle}

theorem bodyM_true {L : Lim2} {K : EnvV → Nat → Bool → KnotH} {n : Nat} {x : HFD} {fe : EnvV} {e : Bool}
    (hf : x.f = true) : bodyM L K n x fe e = inferBodyIOHF2 (K fe n e) fe x.d x.i := by
  simp only [bodyM, hf, ↓reduceIte]

/-- **The `let` clause at io 1**: `inst1 b v`, then `inferIO`. -/
theorem let1_model {ty v b : Handle} {σ0 : RState} (hv : σ0.store.viewE? i = some (.letE ty v b)) :
    ∀ r σ', (inst1HF2 b v >>= fun ob => k.inferIO d ob) σ0 = .ok (r, σ') → inferBodyIOHF2 k fe d i σ0 = .ok (r, σ') := by
  intro r σ' h
  delta inferBodyIOHF2
  rw [F7.RM.bind_ok (ConLecheX86.Link.viewE_ok.2 ⟨hv, rfl⟩)]
  exact h

/-- **The `∀` clause at io 1**: `inferIO ty`, `whnf`, the sort `u`, the fresh `fvar d ty`, `inst1 body fv`,
`inferIO (d + 1)`, `ensureSort (d + 1)`, `imax u v`, `sort`. -/
theorem pi1_model {ty body : Handle} {σ0 σ1 σ2 σ3 σ4 σ5 σ6 σ7 σ8 : RState}
    {tty w u fv ob bt w2 u2 iu r : Handle}
    (hv : σ0.store.viewE? i = some (.forallE ty body)) (h1 : k.inferIO d ty σ0 = .ok (tty, σ1))
    (h2 : k.whnf d tty σ1 = .ok (w, σ2)) (h2v : σ2.store.viewE? w = some (.sort u))
    (hs : σ2.strict = false) (hw : σ2.store.WF2) (hT : (σ2.store.viewE? ty).isSome)
    (h3 : openC opF2 d ty true σ2 = .ok (fv, σ3)) (h4 : inst1HF2 body fv 0 (putCtx σ3 (ctxAt d fv σ2.store.ctx)) = .ok (ob, σ4))
    (h5 : k.inferIO (d + 1) ob σ4 = .ok (bt, σ5)) (h6 : k.whnf (d + 1) bt σ5 = .ok (w2, σ6))
    (h6v : σ6.store.viewE? w2 = some (.sort u2)) (h7 : mkLF2 (.imax u u2) (putCtx σ6 σ2.store.ctx) = .ok (iu, σ7))
    (h8 : mkEF2 (.sort iu) σ7 = .ok (r, σ8)) : inferBodyIOHF2 k fe d i σ0 = .ok (r, σ8) := by
  delta inferBodyIOHF2
  rw [F7.RM.bind_ok (ConLecheX86.Link.viewE_ok.2 ⟨hv, rfl⟩)]
  dsimp only
  rw [F7.RM.bind_ok h1, F7.RM.bind_ok h2, F7.RM.bind_ok (ConLecheX86.Link.viewE_ok.2 ⟨h2v, rfl⟩)]
  dsimp only
  have hopen : withOpenF2 d ty (fun fv => do
      let ob ← inst1HF2 body fv
      let bt ← k.inferIO (d + 1) ob
      ensureSortH k (d + 1) bt) true σ2 = .ok (u2, putCtx σ6 σ2.store.ctx) :=
    (withOpenF2_eq hs hw hT h3).trans (under_ok (by
      rw [F7.RM.bind_ok h4, F7.RM.bind_ok h5]
      exact ConLecheX86.Prove.F7.Infer.Body.LetIO.ensureSort_run h6 h6v))
  refine (F7.RM.bind_ok hopen).trans ?_
  rw [F7.RM.bind_ok h7]; exact h8

/-- **The `λ` clause at io 1**: the binder opened, `inst1 body fv`, `inferIO (d + 1)`, the binder closed, `forallE ty bAbs`. -/
theorem lam1_model {ty body : Handle} {σ0 σ1 σ2 σ3 σ4 σ5 : RState} {fv ob bt ba r : Handle}
    (hv : σ0.store.viewE? i = some (.lam ty body)) (hs : σ0.strict = false) (hw : σ0.store.WF2) (hT : (σ0.store.viewE? ty).isSome)
    (h1 : openC opF2 d ty true σ0 = .ok (fv, σ1))
    (h2 : inst1HF2 body fv 0 (putCtx σ1 (ctxAt d fv σ0.store.ctx)) = .ok (ob, σ2)) (h3 : k.inferIO (d + 1) ob σ2 = .ok (bt, σ3))
    (h4 : clF2 d [fv] bt σ3 = .ok (ba, σ4)) (h5 : mkEF2 (.forallE ty ba) (putCtx σ4 σ0.store.ctx) = .ok (r, σ5)) :
    inferBodyIOHF2 k fe d i σ0 = .ok (r, σ5) := by
  delta inferBodyIOHF2
  rw [F7.RM.bind_ok (ConLecheX86.Link.viewE_ok.2 ⟨hv, rfl⟩)]
  dsimp only
  refine (F7.RM.bind_ok ((withOpenF2_eq hs hw hT h1).trans (under_ok ?_))).trans h5
  rw [F7.RM.bind_ok h2, F7.RM.bind_ok h3]
  exact h4

end Model

theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf.span h ent he
  have hs2 : (h : Nat) + ent.node.words ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.words := by
    rw [hnode]; cases e <;> simp only [Node.words] <;> (try split) <;> omega
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  rintro rfl
  exact absurd hs.1 (by decide)

theorem sort_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {w : Nat} {r : BitVec 64}
    (hr : r.toNat = w) (hl : LiveE st w)
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD r.toNat 0#32)) = 3#32) :
    ∃ u, st.viewE? w = some (.sort u) := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  rw [hr] at ht
  have htg : (BitVec.setWidth 8 (img.us.getD w 0#32)).toNat = tagOf (.e e) := viewE_tag8 hok hv
  have h3 := congrArg BitVec.toNat ht
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h3
  have hlt := (BitVec.setWidth 8 (img.us.getD w 0#32)).isLt
  have h3' : tagOf (.e e) = 3 := by omega
  cases e <;> first | exact ⟨_, hv⟩ | exact absurd h3' (of_decide_eq_false rfl)

/-! ## The fields the arms read, in the normaliser's form -/

/-- A zero-extended unit read at `k` units past a register `r = h` (`movl c(%r15,%r,4)`, `k = c / 4`). -/
theorem uval {us : List (BitVec 32)} {r : BitVec 64} {h k j a : Nat} (hr : r.toNat = h) (hj : h + k = j)
    (hu : (us.getD j 0#32).toNat = a) : (BitVec.setWidth 64 (us.getD (r.toNat + k) 0#32)).toNat = a := by
  have hl := (us.getD j 0#32).isLt
  rw [hr, hj, BitVec.toNat_setWidth]
  omega

/-- The two units of a packed 64-bit field (`u64At us j = pack a b`: unit `j` is `a`, unit `j + 1` is `b`). -/
theorem unit_pack {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (us.getD j 0#32).toNat = a ∧ (us.getD (j + 1) 0#32).toNat = b := by
  have e : ((us.getD (j + 1) 0#32) ++ (us.getD j 0#32)).toNat = (pack a b).toNat := congrArg BitVec.toNat h
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (us.getD j 0#32).isLt, Nat.shiftLeft_eq] at e
  have h1 := (us.getD j 0#32).isLt
  have h2 := (us.getD (j + 1) 0#32).isLt
  simp only [pack, BitVec.toNat_ofNat] at e
  have : a + b * 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this] at e
  constructor <;> omega

/-- The children of a 12-byte node (`lam`, `forallE`: units `h + 1`, `h + 2`, `FieldsOK2`). -/
theorem bin_units {us : List (BitVec 32)} {h t b : Nat}
    (hf : us.getD (h + 1) 0 = BitVec.ofNat 32 t ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 b) (ht : t < 2 ^ 32)
    (hb : b < 2 ^ 32) : (us.getD (h + 1) 0#32).toNat = t ∧ (us.getD (h + 2) 0#32).toNat = b := by
  obtain ⟨h1, h2⟩ := hf
  have h1' : us.getD (h + 1) 0#32 = BitVec.ofNat 32 t := h1
  have h2' : us.getD (h + 2) 0#32 = BitVec.ofNat 32 b := h2
  rw [h1', h2', BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hb⟩

/-- The fields of a `letE` node (`FieldsOK2`: word 1 = units `h + 2`, `h + 3` = `pack ty v`; word 3 = units
`h + 6`, `h + 7` = `pack b 0`). -/
theorem let_units {us : List (BitVec 32)} {h t v b : Nat}
    (hf : u64At us (h + 2) = pack t v ∧ u64At us (h + 6) = pack b 0) (ht : t < 2 ^ 32) (hv : v < 2 ^ 32)
    (hb : b < 2 ^ 32) :
    (us.getD (h + 2) 0#32).toNat = t ∧ (us.getD (h + 3) 0#32).toNat = v ∧ (us.getD (h + 6) 0#32).toNat = b := by
  obtain ⟨h1, h2⟩ := hf
  have a1 := unit_pack h1 ht hv
  have a2 := unit_pack h2 hb (by decide)
  exact ⟨a1.1, a1.2, a2.1⟩

theorem bframe_eq {ra : Int64} {t : MachineData} {sp : BitVec 64} (hsp : sp = t.regs.rsp.toBitVec - 88#64) :
    ConLecheX86.F2.Prove.F7.Infer.Body.BFrame ra t =
      ConLecheX86.Prove.F7.Infer.Body.LetIO.Cells5 ra t ∗ (memRegion sp 8 ∗ memRegion (sp + 8#64) 48) := by
  subst hsp
  delta ConLecheX86.F2.Prove.F7.Infer.Body.BFrame ConLecheX86.Prove.F7.Infer.Body.LetIO.Cells5
  rw [show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide)]
  simp only [sepConj_assoc]

/-! ## The stack facts every call of an arm needs -/

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The state at `infer_body__let_io` (ghost: the model state `σ`, the image `x`, the fuel `φ` there): the
registers of an arm, the image standing for `σ`, and the model's run of the body from `y.σ`: whatever the rest
(`inst1 b v`, then `infer` at the io flag `y.a.f`) answers from `σ` is the body's answer. -/
abbrev LioPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (ty v b : Handle) (σ : RState)
    (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧
    s.regs.r13.toBitVec.toNat = y.a.f.toNat ∧ EntryOK W n y t ∧
    y.σ.store.viewE? y.a.i = some (.letE ty v b) ∧ KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x σ ∧
    KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x ∧ y.σ.store.Ext σ.store ∧ φ ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ.store y.x.img x.img ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∧
    (∀ r σ', (inst1HF2 b v >>= fun ob => if y.a.f then (K y.fe n y.e).inferIO y.a.d ob
        else (K y.fe n y.e).infer y.a.d ob) σ = .ok (r, σ') → bodyM L K n y.a y.fe y.e y.σ = .ok (r, σ'))

inductive LCut (V : KView) | arm | lio (σ : RState) (x : KImg V) (φ : Nat)

/-- **What the nest proves**: from `infer_body__lets`, in the state the outermost let's checks leave, every run reaches `infer_body`'s
outcome. -/
def LetsGoal (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (ty v b : Handle) : Prop :=
  ∀ σ x φ s, LetNest.LetsPre L W K n y t ty v b σ x φ s → ∀ m, m ⊨ RetMem W y R ra t x φ →
    Runs (Kraken.Labels.label! "infer_body__lets") { s with dmem := m } ((bodyC L W K n).Outcome 0 y R ra t)

/-- The `let` arm's cuts: its label, and `infer_body__let_io` (reached from both io values). -/
def letCuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (ty v b : Handle) : Cuts (LCut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .arm => "infer_body__let"
    | .lio .. => "infer_body__let_io"
  pre
    | .arm => fun s => ArmPre W n y t (.letE ty v b) s
    | .lio σ x φ => fun s => LioPre L W K n y t ty v b σ x φ s
  mem
    | .arm => fun _ => SepProp.Satisfies (ArmMem W y R ra t)
    | .lio _ x φ => fun _ => SepProp.Satisfies (RetMem W y R ra t x φ)
  meas
    | .arm => fun _ => 1
    | .lio .. => fun _ => 0

/-- **`infer_body__let_io`**: `inst1_m(b, v, 0)`, `infer(ob, io, d)`, `jmp infer_body__ret`. -/
theorem r_lio {k : Nat} (hk : XInfixAt F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) {ni : Nat} (hni : ni + 512 ≤ cStackSlack)
    (hI1 : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Handle)
    (hret : RetGoal L W K n y R ra t) (σ : RState) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) :
    (letCuts L W K n y R ra t ty v b).Region ((bodyC L W K n).Outcome 0 y R ra t) (.lio σ x φ) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hent, hview, hrep, hgeo, hext, hφ, hext_pk, hacc, hcont⟩ := hpre
  have hent' := hent
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent'
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  obtain ⟨hsn, hroom, harea8, hal0⟩ := ConLecheX86.Prove.F7.Infer.Body.LetIO.stack_facts (s := s) hsp hlim hslack harea hal
  refine ConLecheX86.Prove.F7.Infer.Body.LetIO.wpS_ent (P' := (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ (KRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗
    KnotWords y.S y.lim φ y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ (BFrame ra t ∗ R))) ?_ ?_
  · delta RetMem
    rw [KCells_at hBs, hsp]
    xent
  have hwf := hrep.1.wf
  have hview' := hext.viewE? hview
  obtain ⟨hi1, hi4, hlen⟩ := view_spanW hrep.1 hview' 8 rfl
  have hfo := view_fields hrep.1 hview'
  replace hi32 := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hi32
  obtain ⟨hty, hvv, hbb, hlty, hlv, hlb⟩ := let_kids hwf hview'
  have hfu := let_units hfo (by omega) (by omega) (by omega)
  have hacc' := hacc.of_geom hgeo
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hBs ▸ hacc'.1.2.1
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  xcallK2 hI1 with { y with x := x, σ := σ, φ := φ, a := ⟨b, v, 0⟩ } (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs =>
    exact ⟨uval hbx rfl hfu.2.2, uval hbx rfl hfu.2.1, rfl, hlb, hlv⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + ni + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc'
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
    intro s1 o1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    replace hm1 : inst1HF2 b v 0 σ = .ok (o1, σ1) := hm1
    obtain ⟨hax1, hlo1⟩ := hres1
    replace hrep1 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x1 σ1 := hrep1
    replace hgeo1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x1 := hgeo1
    replace hext1 : σ.store.Ext σ1.store := hext1
    replace hφ1 : φ1 ≤ φ := hφ1
    simp only [KAt]
    rw [KCells_at hBs]
    xrun hk stops ["infer_body__ret", "infer_body__binders"]
    xcallK2 hKM.infer with { y with x := x1, σ := σ1, φ := φ1, a := ⟨o1, y.a.f, y.a.d⟩ } (frame := F2)
    case hmem =>
      simp only [KAt]
      rw [KCells_at hBs]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs => exact ⟨zx32 hax1 (hlo1.lt32 hrep1.1.wf), zx32 h13 (ConLecheX86.Prove.F7.Infer.Body.LetIO.bool_lt32 _), h12, hlo1⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφn)
    case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case hlo => exact hslack
    case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc.of_geom (hgeo.trans hgeo1)
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
    case hret =>
      intro s2 r2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      replace hm2 : (if y.a.f = true then (K y.fe n y.e).inferIO y.a.d o1 else (K y.fe n y.e).infer y.a.d o1) σ1 =
        .ok (r2, σ2) := hm2
      obtain ⟨hax2, hlr2⟩ := hres2
      simp only [KAt]
      rw [KCells_at hBs]
      xrun hk stops ["infer_body__ret", "infer_body__binders"]
      refine exit_runs (fun m2 hm2' => runs_trans (hret r2 σ2 x2 φ2 _ ?_ m2 ?_) (fun st hst => Runs.done (Or.inl hst)))
      · exact ⟨hsp, rfl, hkept, h14, h15, hax2, hent, hcont r2 σ2 (by rw [F7.RM.bind_ok hm1]; exact hm2), hlr2,
          hrep2, hgeo.trans (hgeo1.trans hgeo2), hext.trans (hext1.trans hext2), Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans hext2) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk))⟩
      · refine SepProp.Satisfies.mono ?_ hm2'
        delta RetMem
        rw [KCells_at hBs, hsp]
        xent

set_option maxHeartbeats 400000 in
theorem r_let {k : Nat} (hk : XInfixAt F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Handle)
    (hlets : LetsGoal L W K n y R ra t ty v b) :
    (letCuts L W K n y R ra t ty v b).Region ((bodyC L W K n).Outcome 0 y R ra t) .arm := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hent, hview, hrep, hacc⟩ := hpre
  have hent' := hent
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent'
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hcs : cStackSlack = 331776 := rfl
  obtain ⟨hsn, hroom, harea8, hal0⟩ := ConLecheX86.Prove.F7.Infer.Body.LetIO.stack_facts (s := s) hsp hlim hslack harea hal
  refine ConLecheX86.Prove.F7.Infer.Body.LetIO.wpS_ent (P' := (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us) ∗ (KRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗
    KnotWords y.S y.lim y.φ y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ (BFrame ra t ∗ R))) ?_ ?_
  · delta ArmMem
    rw [KCells_at hBs, hsp]
    xent
  have hwf := hrep.1.wf
  obtain ⟨hi1, hi4, hlen⟩ := view_spanW hrep.1 hview 8 rfl
  have hfo := view_fields hrep.1 hview
  replace hi32 := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hi32
  obtain ⟨hty, hvv, hbb, hlty, hlv, hlb⟩ := let_kids hwf hview
  have hfu := let_units hfo (by omega) (by omega) (by omega)
  have hBw : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hBs ▸ hacc.1.2.1
  cases hf : y.a.f
  · rw [hf] at h13
    xrun hk stops ["infer_body__ret", "infer_body__binders"]
    case ht => exact absurd ‹_› (fun h => ConLecheX86.Prove.F7.Infer.Body.LetIO.low32_ne0 h13 h)
    xcallK2 hKM.infer with { y with a := ⟨ty, false, y.a.d⟩ } (frame := F1)
    case hmem =>
      simp only [KAt]
      rw [KCells_at hBs]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs => exact ⟨uval hbx rfl hfu.1, rfl, h12, hlty⟩
    case hrep => exact hrep
    case hn => exact hφn
    case htop => exact hφt
    case hlo => exact hslack
    case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      replace hm1 : (K y.fe n y.e).infer y.a.d ty y.σ = .ok (v1, σ1) := hm1
      obtain ⟨hax1, hlv1⟩ := hres1
      replace hrep1 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x1 σ1 := hrep1
      replace hgeo1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hgeo1
      replace hext1 : y.σ.store.Ext σ1.store := hext1
      replace hφ1 : φ1 ≤ y.φ := hφ1
      simp only [KAt]
      rw [KCells_at hBs]
      xrun hk stops ["infer_body__ret", "infer_body__binders"]
      xcallK2 hKM.whnf with { y with x := x1, σ := σ1, φ := φ1, a := ⟨v1, y.a.d⟩ } (frame := F2)
      case hmem =>
        simp only [KAt]
        rw [KCells_at hBs]
        xent
      case h14 => exact hSs
      case h15 => exact hBs
      case hregs => exact ⟨zx32 hax1 (hlv1.lt32 hrep1.1.wf), h12, hlv1⟩
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1 hφn
      case htop => exact Nat.le_trans hφ1 hφt
      case hlo => exact hslack
      case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hacc.of_geom hgeo1
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
      case hret =>
        intro s2 w2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        replace hm2 : (K y.fe n y.e).whnf y.a.d v1 σ1 = .ok (w2, σ2) := hm2
        obtain ⟨hax2, hlw2⟩ := hres2
        replace hrep2 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x2 σ2 := hrep2
        replace hgeo2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x1 x2 := hgeo2
        replace hext2 : σ1.store.Ext σ2.store := hext2
        replace hφ2 : φ2 ≤ φ1 := hφ2
        replace hax2 : s2.regs.rax.toBitVec.toNat = w2 := hax2
        obtain ⟨-, hw3, -, hwl, hw32⟩ := live_facts hrep2.1 hlw2
        have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x2 := hgeo1.trans hgeo2
        have hX2 : y.σ.store.Ext σ2.store := hext1.trans hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
        have hBw2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hBs ▸ (hacc.of_geom hG2).1.2.1
        have hv2 := hX2.viewE? hview
        obtain ⟨-, hi4', -⟩ := view_spanW hrep2.1 hv2 8 rfl
        have hfu2 := let_units (view_fields hrep2.1 hv2) (by omega) (by omega) (by omega)
        simp only [KAt]
        rw [KCells_at hBs]
        xrun hk stops ["infer_body__ret", "infer_body__binders"]
        case ht =>
          xend
          exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (ConLecheX86.Prove.F7.Infer.Body.LetIO.end_any hm (by xent))
        rename_i htag _
        obtain ⟨u2, hsv⟩ := sort_of_tag hrep2.1 hax2 hlw2 htag
        xcallK2 hKM.infer with { y with x := x2, σ := σ2, φ := φ2, a := ⟨v, false, y.a.d⟩ } (frame := F3)
        case hmem =>
          simp only [KAt]
          rw [KCells_at hBs]
          xent
        case h14 => exact hSs
        case h15 => exact hBs
        case hregs =>
          exact ⟨uval hbx rfl hfu2.2.1, rfl, h12, hlv.ext hX2⟩
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφn)
        case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt)
        case hlo => exact hslack
        case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hacc => exact hacc.of_geom hG2
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
        case hret =>
          intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          replace hm3 : (K y.fe n y.e).infer y.a.d v σ2 = .ok (v3, σ3) := hm3
          obtain ⟨hax3, hlv3⟩ := hres3
          replace hrep3 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x3 σ3 := hrep3
          replace hgeo3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x2 x3 := hgeo3
          replace hext3 : σ2.store.Ext σ3.store := hext3
          replace hφ3 : φ3 ≤ φ2 := hφ3
          replace hax3 : s3.regs.rax.toBitVec.toNat = v3 := hax3
          have hG3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x3 := hG2.trans hgeo3
          have hX3 : y.σ.store.Ext σ3.store := hX2.trans hext3
          have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
          have hBw3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := hBs ▸ (hacc.of_geom hG3).1.2.1
          have hv3 := hX3.viewE? hview
          obtain ⟨-, hi4'', -⟩ := view_spanW hrep3.1 hv3 8 rfl
          have hfu3 := let_units (view_fields hrep3.1 hv3) (by omega) (by omega) (by omega)
          simp only [KAt]
          rw [KCells_at hBs]
          xrun hk stops ["infer_body__ret", "infer_body__binders"]
          xcallK2 hKM.defeq with { y with x := x3, σ := σ3, φ := φ3, a := ⟨v3, ty, y.a.d⟩ } (frame := F4)
          case hmem =>
            simp only [KAt]
            rw [KCells_at hBs]
            xent
          case h14 => exact hSs
          case h15 => exact hBs
          case hregs =>
            exact ⟨zx32 hax3 (hlv3.lt32 hrep3.1.wf), uval hbx rfl hfu3.1, h12, hlv3, hlty.ext hX3⟩
          case hrep => exact hrep3
          case hn => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφn))
          case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt))
          case hlo => exact hslack
          case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
          case hacc => exact hacc.of_geom hG3
          case hxacc => trivial
          case harea => exact harea8
          case hal => exact hal0
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
          case hret =>
            intro s4 b4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
            replace hm4 : (K y.fe n y.e).defeq y.a.d v3 ty σ3 = .ok (b4, σ4) := hm4
            replace hres4 : s4.regs.rax.toBitVec.toNat = b4.toNat := hres4
            replace hrep4 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x4 σ4 := hrep4
            replace hgeo4 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x3 x4 := hgeo4
            replace hext4 : σ3.store.Ext σ4.store := hext4
            replace hφ4 : φ4 ≤ φ3 := hφ4
            have hG4 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x4 := hG3.trans hgeo4
            have hX4 : y.σ.store.Ext σ4.store := hX3.trans hext4
            have hX4_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX3 hext4 hX3_pk hext4_pk)
            have hBw4 : RdOK s.regs.r15.toBitVec (4 * x4.img.us.length) := hBs ▸ (hacc.of_geom hG4).1.2.1
            have hv4 := hX4.viewE? hview
            obtain ⟨-, hi4x, hlen4⟩ := view_spanW hrep4.1 hv4 8 rfl
            have hfu4 := let_units (view_fields hrep4.1 hv4) (by omega) (by omega) (by omega)
            have hlb4 : LiveE σ4.store b := hlb.ext hX4
            obtain ⟨-, hb3, -, hbl4, hb32⟩ := live_facts hrep4.1 hlb4
            have hcx4 : (BitVec.setWidth 64 (x4.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b :=
              uval hbx rfl hfu4.2.2
            obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.1 hlb4
            simp only [KAt]
            rw [KCells_at hBs]
            xrun hk stops ["infer_body__ret", "infer_body__binders", "infer_body__lets"]
            case ht =>
              xend
              exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (ConLecheX86.Prove.F7.Infer.Body.LetIO.end_any hm (by xent))
            ·
              rename_i hb4 htag
              have hbt := resB_true hres4 hb4
              subst hbt
              rw [hcx4] at htag
              obtain ⟨ty', v', b', rfl⟩ := LetNest.tag8 hrep4.1.arena hvb htag
              refine exit_runs (fun m2 hm2' => runs_trans (hlets σ4 x4 φ4 _ ?_ m2 ?_) (fun st hst => Runs.done (Or.inl hst)))
              · refine ⟨hsp, ⟨rfl, hkept, h14, h15, h12, hent, hf, hview, hacc⟩, ⟨hrep4, hG4, hX4,
                  Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)), hX4_pk⟩, hbx, hcx4, ?_⟩
                rw [bodyM_let hf hview, LetNest.let_run hm1 hm2 hsv hm3 hm4 hvb]
                rw [if_pos (show tagOf (.e (.letE ty' v' b')) = 8 from rfl)]
              · refine SepProp.Satisfies.mono ?_ hm2'
                delta RetMem
                rw [KCells_at hBs, hsp]
                xent
            ·
              rename_i hb4 htag
              have hbt := resB_true hres4 hb4
              subst hbt
              rw [hcx4] at htag
              have hn8 := LetNest.ntag8 hrep4.1.arena hvb htag
              xcut (LCut.lio σ4 x4 φ4)
              case pre =>
                exact ⟨hsp, rfl, hkept, h14, h15, hbx, h12, by rw [hf]; exact h13, hent, hview, hrep4, hG4,
                  hX4, Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)), hX4_pk, hacc,
                  fun r σ' h => by
                    rw [bodyM_let hf hview, LetNest.let_run hm1 hm2 hsv hm3 hm4 hvb, if_neg hn8]
                    rw [hf] at h
                    exact h⟩
              case mem =>
                refine SepProp.Satisfies.mono ?_ hm
                delta RetMem
                rw [KCells_at hBs, hsp]
                xent
  · rw [hf] at h13
    xrun hk stops ["infer_body__ret", "infer_body__binders"]
    case ht =>
      xcut (LCut.lio y.σ y.x y.φ)
      case pre =>
        exact ⟨hsp, hdf, hkept, h14, h15, hbx, h12, by rw [hf]; exact h13, hent, hview, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
          Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hacc, fun r σ' h => by
            rw [bodyM_true hf]
            rw [hf] at h
            exact let1_model hview r σ' h⟩
      case mem =>
        refine SepProp.Satisfies.mono ?_ hm
        delta RetMem
        rw [KCells_at hBs, hsp]
        xent
    rename_i hz _
    exact absurd hz (fun h => ConLecheX86.Prove.F7.Infer.Body.LetIO.low32_one h13 h)

/-- **The `let` arm** (`infer_body__let`, both io values, through `infer_body__let_io`): from the state the
dispatch leaves for a `letE` node, every run reaches `infer_body`'s outcome. Hypotheses: the knot's entries at rank
`n`, `inst1_m`'s contract, and the return `infer_body__ret` (`RetGoal`). -/
theorem let_goal {k : Nat} (hk : XInfixAt F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) {ni : Nat} (hni : ni + 512 ≤ cStackSlack)
    (hI1 : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (hret : RetGoal L W K n y R ra t) (hlets : ∀ ty v b, LetsGoal L W K n y R ra t ty v b) :
    ∀ ty v b, ArmGoal L W K "infer_body__let" n y R ra t (.letE ty v b) := by
  intro ty v b s hpre m hm
  exact (letCuts L W K n y R ra t ty v b).runs_label
    (fun | .arm => r_let L W K hk n hKM y R ra t ty v b (hlets ty v b)
         | .lio σ x φ => r_lio L W K hk n hKM hni hI1 y R ra t ty v b hret σ x φ) .arm rfl hpre hm

/-- The instantiation of one variable is a step on the store alone. -/
theorem inst1_store {e v r : Handle} {d : Nat} {σ σ' : RState} (h : inst1HF2 e v d σ = .ok (r, σ')) : ∃ st, σ' = { σ with store := st } := by
  unfold inst1HF2 Red.inst1F2 at h
  obtain ⟨st, -, e⟩ := ConLecheX86.Link.SharedL.runW_ok.mp h
  exact ⟨st, e⟩

/-- The one cut of the `pi` and `lam` arms: their label. -/
def armCuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : NodeE) (lab : String) : Cuts Unit where
  lab _ := lab
  pre _ := fun s => ArmPre W n y t v s
  mem _ := fun _ => SepProp.Satisfies (ArmMem W y R ra t)
  meas _ := fun _ => 0

set_option maxHeartbeats 400000 in
/-- **`infer_body__pi_io`** (io 1): `infer(ty, 1, d)`, `whnf(tty, d)`, the sort test, `u` saved at `0(%rsp)`,
`ctx_open(d, ty, 0)`, `inst1_m(b, fv, 0)`, `infer(ob, 1, d + 1)`, `whnf(bt, d + 1)`, the sort test,
`st_mk_limax(u, v)`, `st_mk_sort(iu)`, `jmp infer_body__ret`. -/
theorem r_pio {k : Nat} (hk : XInfixAt F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    {nf ni nl ns : Nat} (hnf : nf + 512 ≤ cStackSlack) (hni : ni + 512 ≤ cStackSlack)
    (hnl : nl + 512 ≤ cStackSlack) (hns : ns + 512 ≤ cStackSlack)
    (hFV : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hSt : ∀ fe e, KnotSt (K fe n e))
    (hI1 : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hLI : (mkLIMaxK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nl).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (hMS : (mkSortK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ns).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Handle)
    (hret : RetGoal L W K n y R ra t) (hf : y.a.f = true) :
    (armCuts W n y R ra t (.forallE ty b) "infer_body__pi_io").Region ((bodyC L W K n).Outcome 0 y R ra t) () := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hent, hview, hrep, hacc⟩ := hpre
  have hent' := hent
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent'
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hcs : cStackSlack = 331776 := rfl
  obtain ⟨hsn, hroom, harea8, hal0⟩ := ConLecheX86.Prove.F7.Infer.Body.LetIO.stack_facts (s := s) hsp hlim hslack harea hal
  have hSw : WrOK s.regs.rsp.toBitVec (88 + 8) := by
    have h := (harea.guard (slack := 88) (by omega)).2
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 88 = s.regs.rsp.toBitVec from hsp.symm] at h
  refine ConLecheX86.Prove.F7.Infer.Body.LetIO.wpS_ent (P' := (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us) ∗ (KRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗
    KnotWords y.S y.lim y.φ y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗
    (ConLecheX86.Prove.F7.Infer.Body.LetIO.Cells5 ra t ∗ memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 48) ∗ R)) ?_ ?_
  · delta ArmMem
    rw [KCells_at hBs, bframe_eq hsp, hsp]
    xent
  have hwf := hrep.1.wf
  obtain ⟨hi1, hi3, hlen⟩ := view_spanW hrep.1 hview 3 rfl
  have hfo := view_fields hrep.1 hview
  replace hi32 := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hi32
  obtain ⟨hty, hbb, hlty, hlb⟩ := pi_kids hwf hview
  have hfu := bin_units hfo (by omega) (by omega)
  have hBw : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hBs ▸ hacc.1.2.1
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  xcallK2 hKM.infer with { y with a := ⟨ty, true, y.a.d⟩ } (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨uval hbx rfl hfu.1, rfl, h12, hlty⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
  intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  replace hm1 : (K y.fe n y.e).inferIO y.a.d ty y.σ = .ok (v1, σ1) := hm1
  obtain ⟨hax1, hlv1⟩ := hres1
  replace hrep1 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x1 σ1 := hrep1
  replace hgeo1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hgeo1
  replace hext1 : y.σ.store.Ext σ1.store := hext1
  replace hφ1 : φ1 ≤ y.φ := hφ1
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  xcallK2 hKM.whnf with { y with x := x1, σ := σ1, φ := φ1, a := ⟨v1, y.a.d⟩ } (frame := F2)
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zx32 hax1 (hlv1.lt32 hrep1.1.wf), h12, hlv1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 hφn
  case htop => exact Nat.le_trans hφ1 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hgeo1
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
  intro s2 w2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  replace hm2 : (K y.fe n y.e).whnf y.a.d v1 σ1 = .ok (w2, σ2) := hm2
  obtain ⟨hax2, hlw2⟩ := hres2
  replace hrep2 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x2 σ2 := hrep2
  replace hgeo2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x1 x2 := hgeo2
  replace hext2 : σ1.store.Ext σ2.store := hext2
  replace hφ2 : φ2 ≤ φ1 := hφ2
  replace hax2 : s2.regs.rax.toBitVec.toNat = w2 := hax2
  obtain ⟨-, hw3, -, hwl, hw32⟩ := live_facts hrep2.1 hlw2
  have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x2 := hgeo1.trans hgeo2
  have hX2 : y.σ.store.Ext σ2.store := hext1.trans hext2
  have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
  have hP2 : φ2 ≤ y.φ := Nat.le_trans hφ2 hφ1
  have hBw2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hBs ▸ (hacc.of_geom hG2).1.2.1
  have hv2 := hX2.viewE? hview
  obtain ⟨-, hi3', -⟩ := view_spanW hrep2.1 hv2 3 rfl
  have hfu2 := bin_units (view_fields hrep2.1 hv2) (by omega) (by omega)
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (ConLecheX86.Prove.F7.Infer.Body.LetIO.end_any hm (by xent))
  rename_i htag _
  obtain ⟨u, hsv⟩ := sort_of_tag hrep2.1 hax2 hlw2 htag
  obtain ⟨hu, hlu⟩ := sort_kid hrep2.1.wf hsv
  have hfuS := (unit_pack (view_fields hrep2.1 hsv) (by omega) (by decide)).1
  have hs2 := hcf.strict hrep2
  have hty2 : LiveE σ2.store ty := hlty.ext hX2
  xcallKF2 hFV with { y with x := x2, σ := σ2, φ := φ2, a := ⟨y.a.d, ty, true⟩ } (frame := F3)
  case hxi => trivial
  case hxf => exact AfterOne.first _ _
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨h12, uval hbx rfl hfu2.1, ⟨fun _ => rfl, fun _ => rfl⟩, hty2⟩
  case hrep => exact hrep2
  case hn => exact Nat.le_trans hP2 hφt
  case htop => exact Nat.le_trans hP2 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + nf + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hG2
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb hm'))))
  case hret =>
  intro s3 fv σ3' x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
  replace hm3 : openC opF2 y.a.d ty true σ2 = .ok (fv, σ3') := hm3
  obtain ⟨hax3, hlf3⟩ := hres3
  replace hax3 : s3.regs.rax.toBitVec.toNat = fv := hax3
  obtain ⟨hdlt, hext3, -, -, -⟩ := openOK_opF2.opened1 hs2 hrep2.1.wf2 hty2 hm3
  obtain ⟨σ3, hσ3⟩ : ∃ σ3, putCtx σ3' (ctxAt y.a.d fv σ2.store.ctx) = σ3 := ⟨_, rfl⟩
  replace hrep3 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x3 σ3 := hσ3 ▸ hcf.rep _ hrep3
  replace hlf3 : LiveE σ3.store fv := hσ3 ▸ hlf3
  replace hgeo3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x2 x3 := hgeo3
  replace hext3_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ2.store σ3.store x2.img x3.img := hσ3 ▸ hext3_pk
  rw [hσ3] at hext3
  replace hφ3 : φ3 ≤ φ2 := hφ3
  have hd32 : y.a.d < 2 ^ 32 := by omega
  have hG3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x3 := hG2.trans hgeo3
  have hX3 : ExtC y.σ.store σ3.store := (ExtC.of_ext hX2).trans hext3
  have hP3 : φ3 ≤ y.φ := Nat.le_trans hφ3 hP2
  have hBw3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := hBs ▸ (hacc.of_geom hG3).1.2.1
  have hv3 := hX3.viewE? hview
  obtain ⟨-, hi3'', -⟩ := view_spanW hrep3.1 hv3 3 rfl
  have hfu3 := bin_units (view_fields hrep3.1 hv3) (by omega) (by omega)
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  xcallK2 hI1 with { y with x := x3, σ := σ3, φ := φ3, a := ⟨b, fv, 0⟩ } (frame := F4)
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs =>
    exact ⟨uval hbx rfl hfu3.2, zx32 hax3 (hlf3.lt32 hrep3.1.wf), rfl,
      LiveE.extC hlb hX3, hlf3⟩
  case hrep => exact hrep3
  case hn => exact Nat.le_trans hP3 hφt
  case htop => exact Nat.le_trans hP3 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + ni + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hG3
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb hm'))))
  case hret =>
  intro s4 ob σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
  replace hm4 : inst1HF2 b fv 0 σ3 = .ok (ob, σ4) := hm4
  obtain ⟨hax4, hlo4⟩ := hres4
  replace hax4 : s4.regs.rax.toBitVec.toNat = ob := hax4
  replace hrep4 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x4 σ4 := hrep4
  replace hgeo4 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x3 x4 := hgeo4
  replace hext4 : σ3.store.Ext σ4.store := hext4
  replace hφ4 : φ4 ≤ φ3 := hφ4
  have hG4 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x4 := hG3.trans hgeo4
  have hP4 : φ4 ≤ y.φ := Nat.le_trans hφ4 hP3
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  xcallK2 hKM.infer with { y with x := x4, σ := σ4, φ := φ4, a := ⟨ob, true, y.a.d + 1⟩ } (frame := F5)
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zx32 hax4 (hlo4.lt32 hrep4.1.wf), rfl, ConLecheX86.Prove.F7.Infer.Body.LetIO.add1_val h12 hd32, hlo4⟩
  case hrep => exact hrep4
  case hn => exact Nat.le_trans hP4 hφn
  case htop => exact Nat.le_trans hP4 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hG4
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb hm'))))
  case hret =>
  intro s5 bt σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
  replace hm5 : (K y.fe n y.e).inferIO (y.a.d + 1) ob σ4 = .ok (bt, σ5) := hm5
  obtain ⟨hax5, hlb5⟩ := hres5
  replace hrep5 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x5 σ5 := hrep5
  replace hgeo5 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x4 x5 := hgeo5
  replace hext5 : σ4.store.Ext σ5.store := hext5
  replace hφ5 : φ5 ≤ φ4 := hφ5
  have hG5 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x5 := hG4.trans hgeo5
  have hP5 : φ5 ≤ y.φ := Nat.le_trans hφ5 hP4
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  xcallK2 hKM.whnf with { y with x := x5, σ := σ5, φ := φ5, a := ⟨bt, y.a.d + 1⟩ } (frame := F6)
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zx32 hax5 (hlb5.lt32 hrep5.1.wf), ConLecheX86.Prove.F7.Infer.Body.LetIO.add1_val h12 hd32, hlb5⟩
  case hrep => exact hrep5
  case hn => exact Nat.le_trans hP5 hφn
  case htop => exact Nat.le_trans hP5 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hG5
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb hm'))))
  case hret =>
  intro s6 w6 σ6' x6 φ6 hm6 hres6 hrep6 hgeo6 hext6' hφ6 hext6_pk'
  replace hm6 : (K y.fe n y.e).whnf (y.a.d + 1) bt σ5 = .ok (w6, σ6') := hm6
  obtain ⟨hax6, hlw6⟩ := hres6
  replace hax6 : s6.regs.rax.toBitVec.toNat = w6 := hax6
  obtain ⟨σ6, hσ6⟩ : ∃ σ6, putCtx σ6' σ2.store.ctx = σ6 := ⟨_, rfl⟩
  replace hrep6 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x6 σ6 := hσ6 ▸ hcf.rep _ hrep6
  replace hlw6 : LiveE σ6.store w6 := hσ6 ▸ hlw6
  replace hgeo6 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x5 x6 := hgeo6
  replace hext6' : σ5.store.Ext σ6'.store := hext6'
  replace hext6_pk' : ConLecheX86.F2.Prove.F7.KPadsKept σ5.store σ6'.store x5.img x6.img := hext6_pk'
  replace hφ6 : φ6 ≤ φ5 := hφ6
  obtain ⟨-, hw63, -, hw6l, hw632⟩ := live_facts hrep6.1 hlw6
  have hG6 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x6 := hG5.trans hgeo6
  have hP6 : φ6 ≤ y.φ := Nat.le_trans hφ6 hP5
  have hx36 : σ3.store.Ext σ6'.store := hext4.trans (hext5.trans hext6')
  have hX26 : σ2.store.Ext σ6.store := hσ6 ▸ (hext3.snoc hx36).back
  have hX26_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ2.store σ6.store x2.img x6.img := by
    have h : ConLecheX86.F2.Prove.F7.KPadsKept σ2.store σ6'.store x2.img x6.img := ConLecheX86.F2.Prove.F7.KPadsKept.transC hext3 (.of_ext hx36) hext3_pk
      (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4 (hext5.trans hext6') hext4_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext5 hext6' hext5_pk hext6_pk'))
    rw [← hσ6]; exact h
  have hBw6 : RdOK s.regs.r15.toBitVec (4 * x6.img.us.length) := hBs ▸ (hacc.of_geom hG6).1.2.1
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (ConLecheX86.Prove.F7.Infer.Body.LetIO.end_any hm (by xent))
  rename_i htag6
  obtain ⟨u2, hsv6⟩ := sort_of_tag hrep6.1 hax6 hlw6 htag6
  obtain ⟨hu2, hlu2⟩ := sort_kid hrep6.1.wf hsv6
  have hfuS6 := (unit_pack (view_fields hrep6.1 hsv6) (by omega) (by decide)).1
  xcallK2 hLI with { y with x := x6, σ := σ6, φ := φ6, a := ⟨u, u2⟩ } (frame := F7)
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs =>
    exact ⟨uval hax2 rfl hfuS, uval hax6 rfl hfuS6, ConLecheX86.Prove.F7.Infer.Body.LetIO.liveL_ext hX26 hlu, hlu2⟩
  case hrep => exact hrep6
  case hn => exact Nat.le_trans hP6 hφt
  case htop => exact Nat.le_trans hP6 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + nl + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hG6
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb hm'))))
  case hret =>
  intro s7 iu σ7 x7 φ7 hm7 hres7 hrep7 hgeo7 hext7 hφ7 hext7_pk
  replace hm7 : mkLF2 (.imax u u2) σ6 = .ok (iu, σ7) := hm7
  obtain ⟨hax7, hli7⟩ := hres7
  replace hax7 : s7.regs.rax.toBitVec.toNat = iu := hax7
  replace hrep7 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x7 σ7 := hrep7
  replace hgeo7 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x6 x7 := hgeo7
  replace hext7 : σ6.store.Ext σ7.store := hext7
  replace hφ7 : φ7 ≤ φ6 := hφ7
  have hG7 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x7 := hG6.trans hgeo7
  have hP7 : φ7 ≤ y.φ := Nat.le_trans hφ7 hP6
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  xcallK2 hMS with { y with x := x7, σ := σ7, φ := φ7, a := iu } (frame := F8)
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zx32 hax7 (liveL_lt32 hrep7.1.wf hli7), hli7⟩
  case hrep => exact hrep7
  case hn => exact Nat.le_trans hP7 hφt
  case htop => exact Nat.le_trans hP7 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + ns + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hG7
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb hm'))))
  case hret =>
  intro s8 r8 σ8 x8 φ8 hm8 hres8 hrep8 hgeo8 hext8 hφ8 hext8_pk
  replace hm8 : mkEF2 (.sort iu) σ7 = .ok (r8, σ8) := hm8
  obtain ⟨hax8, hlr8⟩ := hres8
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  refine exit_runs (fun m2 hm2' => runs_trans (hret r8 σ8 x8 φ8 _ ?_ m2 ?_) (fun st hst => Runs.done (Or.inl hst)))
  · exact ⟨hsp, rfl, hkept, h14, h15, hax8, hent,
      by rw [bodyM_true hf]; exact pi1_model hview hm1 hm2 hsv hs2 hrep2.1.wf2 hty2 hm3 (hσ3 ▸ hm4) hm5 hm6 (by rw [← hσ6] at hsv6; exact hsv6) (hσ6 ▸ hm7) hm8, hlr8,
      hrep8, hG7.trans hgeo8, hX26.trans (hext7.trans hext8) |> hX2.trans, Nat.le_trans hφ8 hP7,
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 (hX26.trans (hext7.trans hext8)) hX2_pk
        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX26 (hext7.trans hext8) hX26_pk
          (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext7 hext8 hext7_pk hext8_pk))⟩
  · refine SepProp.Satisfies.mono ?_ hm2'
    delta RetMem
    rw [KCells_at hBs, bframe_eq hsp, hsp]
    xent

/-- **`infer_body__pi`**: io 0 jumps to `infer_body__binders` (`hbind`), io 1 to `infer_body__pi_io` (`hpio`). -/
theorem r_pi {k : Nat} (hk : XInfixAt F2.Prove.F7.InferBody.code k) (n : Nat)
    (hbind : ∀ y R ra t ty b, y.a.f = false → ArmGoal L W K "infer_body__binders" n y R ra t (.forallE ty b))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Handle)
    (hpio : y.a.f = true → ArmGoal L W K "infer_body__pi_io" n y R ra t (.forallE ty b)) :
    (armCuts W n y R ra t (.forallE ty b) "infer_body__pi").Region ((bodyC L W K n).Outcome 0 y R ra t) () := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hent, hview, hrep, hacc⟩ := hpre
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hent.2.1
  cases hf : y.a.f
  · rw [hf] at h13
    xrun hk stops ["infer_body__ret", "infer_body__binders", "infer_body__pi_io"]
    case ht => exact absurd ‹_› (fun h => ConLecheX86.Prove.F7.Infer.Body.LetIO.low32_ne0 h13 h)
    refine exit_runs (fun m1 hm1 => runs_trans (hbind y R ra t ty b hf _ ?_ m1 ?_)
      (fun st hst => Runs.done (Or.inl hst)))
    · exact ⟨hsp, hdf, hkept, h14, h15, hbx, h12, by rw [hf]; exact h13, hax, hent, hview, hrep, hacc⟩
    · exact hm1
  · rw [hf] at h13
    xrun hk stops ["infer_body__ret", "infer_body__binders", "infer_body__pi_io"]
    case ht =>
      refine exit_runs (fun m1 hm1 => runs_trans (hpio hf _ ?_ m1 ?_) (fun st hst => Runs.done (Or.inl hst)))
      · exact ⟨hsp, hdf, hkept, h14, h15, hbx, h12, by rw [hf]; exact h13, hax, hent, hview, hrep, hacc⟩
      · exact hm1
    all_goals first
      | (rename_i hz; exact absurd hz (fun h => ConLecheX86.Prove.F7.Infer.Body.LetIO.low32_one h13 h))
      | (rename_i hz _; exact absurd hz (fun h => ConLecheX86.Prove.F7.Infer.Body.LetIO.low32_one h13 h))

section PiGoals
variable {k : Nat} (hk : XInfixAt F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    {nf ni nl ns : Nat} (hnf : nf + 512 ≤ cStackSlack) (hni : ni + 512 ≤ cStackSlack)
    (hnl : nl + 512 ≤ cStackSlack) (hns : ns + 512 ≤ cStackSlack)
    (hFV : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hSt : ∀ fe e, KnotSt (K fe n e))
    (hI1 : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hLI : (mkLIMaxK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nl).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (hMS : (mkSortK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ns).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
include hk hKM hnf hni hnl hns hFV hcf hSt hI1 hLI hMS

theorem pio_arm (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Handle)
    (hret : RetGoal L W K n y R ra t) (hf : y.a.f = true) :
    ArmGoal L W K "infer_body__pi_io" n y R ra t (.forallE ty b) := by
  intro s hpre m hm
  exact (armCuts W n y R ra t (.forallE ty b) "infer_body__pi_io").runs_label
    (fun _ => r_pio L W K hk n hKM hnf hni hnl hns hFV hcf hSt hI1 hLI hMS y R ra t ty b hret hf) () rfl hpre hm

/-- **The `pi` arm** (`infer_body__pi`, both io values): io 0 through `infer_body__binders` (`hbind`), io 1
through `infer_body__pi_io`. -/
theorem pi_goal
    (hbind : ∀ y R ra t ty b, y.a.f = false → ArmGoal L W K "infer_body__binders" n y R ra t (.forallE ty b))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (hret : RetGoal L W K n y R ra t) :
    ∀ ty b, ArmGoal L W K "infer_body__pi" n y R ra t (.forallE ty b) := by
  intro ty b s hpre m hm
  exact (armCuts W n y R ra t (.forallE ty b) "infer_body__pi").runs_label
    (fun _ => r_pi L W K hk n hbind y R ra t ty b
      (fun hf => pio_arm L W K hk n hKM hnf hni hnl hns hFV hcf hSt hI1 hLI hMS y R ra t ty b hret hf)) () rfl hpre hm

end PiGoals

/-- **`infer_body__lam_io`** (io 1): `ctx_open(d, ty, 0)`, `inst1_m(b, fv, 0)`, `infer(ob, 1, d + 1)`, `ctx_close(bt, d, 1)`, `st_mk_pi(ty, bAbs)`,
`jmp infer_body__ret`. -/
theorem r_lamio {k : Nat} (hk : XInfixAt F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    {nf ni na np : Nat} (hnf : nf + 512 ≤ cStackSlack) (hni : ni + 512 ≤ cStackSlack)
    (hna : na + 512 ≤ cStackSlack) (hnp : np + 512 ≤ cStackSlack)
    (hFV : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hSt : ∀ fe e, KnotSt (K fe n e))
    (hI1 : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hAB : (ctxCloseC (ConLecheX86.F2.Prove.F7.KView.withEnv W) na).Meets 0 (Kraken.Labels.label! "ctx_close"))
    (hMP : (mkPiK (ConLecheX86.F2.Prove.F7.KView.withEnv W) np).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Handle)
    (hret : RetGoal L W K n y R ra t) (hf : y.a.f = true) :
    (armCuts W n y R ra t (.lam ty b) "infer_body__lam_io").Region ((bodyC L W K n).Outcome 0 y R ra t) () := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hent, hview, hrep, hacc⟩ := hpre
  have hent' := hent
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent'
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hcs : cStackSlack = 331776 := rfl
  obtain ⟨hsn, hroom, harea8, hal0⟩ := ConLecheX86.Prove.F7.Infer.Body.LetIO.stack_facts (s := s) hsp hlim hslack harea hal
  refine ConLecheX86.Prove.F7.Infer.Body.LetIO.wpS_ent (P' := (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us) ∗ (KRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗
    KnotWords y.S y.lim y.φ y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ (BFrame ra t ∗ R))) ?_ ?_
  · delta ArmMem
    rw [KCells_at hBs, hsp]
    xent
  have hwf := hrep.1.wf
  obtain ⟨hi1, hi3, hlen⟩ := view_spanW hrep.1 hview 3 rfl
  have hfo := view_fields hrep.1 hview
  replace hi32 := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hi32
  obtain ⟨hty, hbb, hlty, hlb⟩ := lam_kids hwf hview
  have hfu := bin_units hfo (by omega) (by omega)
  have hBw : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hBs ▸ hacc.1.2.1
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  have hs0 := hcf.strict hrep
  xcallKF2 hFV with { y with a := ⟨y.a.d, ty, true⟩ } (frame := F1)
  case hxi => trivial
  case hxf => exact AfterOne.first _ _
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨h12, uval hbx rfl hfu.1, ⟨fun _ => rfl, fun _ => rfl⟩, hlty⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + nf + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
  intro s1 fv σ1' x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  replace hm1 : openC opF2 y.a.d ty true y.σ = .ok (fv, σ1') := hm1
  obtain ⟨hax1, hlf1⟩ := hres1
  replace hax1 : s1.regs.rax.toBitVec.toNat = fv := hax1
  obtain ⟨hdlt, hext1, hN1, -, -⟩ := openOK_opF2.opened1 hs0 hrep.1.wf2 hlty hm1
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, putCtx σ1' (ctxAt y.a.d fv y.σ.store.ctx) = σ1 := ⟨_, rfl⟩
  replace hrep1 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x1 σ1 := hσ1 ▸ hcf.rep _ hrep1
  replace hlf1 : LiveE σ1.store fv := hσ1 ▸ hlf1
  replace hgeo1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hgeo1
  replace hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ1.store y.x.img x1.img := hσ1 ▸ hext1_pk
  rw [hσ1] at hext1 hN1
  replace hφ1 : φ1 ≤ y.φ := hφ1
  have hd32 : y.a.d < 2 ^ 32 := by omega
  have hBw1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hBs ▸ (hacc.of_geom hgeo1).1.2.1
  have hv1 := hext1.viewE? hview
  obtain ⟨-, hi3', -⟩ := view_spanW hrep1.1 hv1 3 rfl
  have hfu1 := bin_units (view_fields hrep1.1 hv1) (by omega) (by omega)
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  xcallK2 hI1 with { y with x := x1, σ := σ1, φ := φ1, a := ⟨b, fv, 0⟩ } (frame := F2)
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs =>
    exact ⟨uval hbx rfl hfu1.2, zx32 hax1 (hlf1.lt32 hrep1.1.wf), rfl,
      LiveE.extC hlb hext1, hlf1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 hφt
  case htop => exact Nat.le_trans hφ1 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + ni + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hgeo1
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
  intro s2 ob σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  replace hm2 : inst1HF2 b fv 0 σ1 = .ok (ob, σ2) := hm2
  obtain ⟨hax2, hlo2⟩ := hres2
  replace hax2 : s2.regs.rax.toBitVec.toNat = ob := hax2
  replace hrep2 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x2 σ2 := hrep2
  replace hgeo2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x1 x2 := hgeo2
  replace hext2 : σ1.store.Ext σ2.store := hext2
  replace hφ2 : φ2 ≤ φ1 := hφ2
  have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x2 := hgeo1.trans hgeo2
  have hX2 : ExtC y.σ.store σ2.store := hext1.snoc hext2
  have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hext1 (.of_ext hext2) hext1_pk hext2_pk)
  have hN2 := hN1.step (hcf.strict hrep1) (inst1_store hm2) hext2
  have hP2 : φ2 ≤ y.φ := Nat.le_trans hφ2 hφ1
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  xcallK2 hKM.infer with { y with x := x2, σ := σ2, φ := φ2, a := ⟨ob, true, y.a.d + 1⟩ } (frame := F3)
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zx32 hax2 (hlo2.lt32 hrep2.1.wf), rfl, ConLecheX86.Prove.F7.Infer.Body.LetIO.add1_val h12 hd32, hlo2⟩
  case hrep => exact hrep2
  case hn => exact Nat.le_trans hP2 hφn
  case htop => exact Nat.le_trans hP2 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hG2
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
  intro s3 bt σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
  replace hm3 : (K y.fe n y.e).inferIO (y.a.d + 1) ob σ2 = .ok (bt, σ3) := hm3
  obtain ⟨hax3, hlb3⟩ := hres3
  replace hax3 : s3.regs.rax.toBitVec.toNat = bt := hax3
  replace hrep3 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x3 σ3 := hrep3
  replace hgeo3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x2 x3 := hgeo3
  replace hext3 : σ2.store.Ext σ3.store := hext3
  replace hφ3 : φ3 ≤ φ2 := hφ3
  have hG3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x3 := hG2.trans hgeo3
  have hX3 : ExtC y.σ.store σ3.store := hX2.snoc hext3
  have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX2 (.of_ext hext3) hX2_pk hext3_pk)
  have hN3 : NestAt σ3 y.a.d [fv] := hN2.keep (((hSt y.fe y.e).inferIO _ _).kept (hcf.strict hrep2) hm3) (Nat.le_refl _) fun _ _ hv => hext3.viewE? hv
  have hP3 : φ3 ≤ y.φ := Nat.le_trans hφ3 hP2
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  xcallKF2 hAB with { y with x := x3, σ := σ3, φ := φ3, a := ⟨bt, y.a.d, [fv]⟩ } (frame := F4)
  case hxi => trivial
  case hxf => exact hN3
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zx32 hax3 (hlb3.lt32 hrep3.1.wf), h12, rfl, hlb3⟩
  case hrep => exact hrep3
  case hn => exact Nat.le_trans hP3 hφt
  case htop => exact Nat.le_trans hP3 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hG3
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
  intro s4 ba σ4' x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
  replace hm4 : clF2 y.a.d [fv] bt σ3 = .ok (ba, σ4') := hm4
  obtain ⟨hax4, hla4⟩ := hres4
  replace hax4 : s4.regs.rax.toBitVec.toNat = ba := hax4
  replace hext4 : σ3.store.Ext σ4'.store := hext4
  obtain ⟨σ4, hσ4⟩ : ∃ σ4, putCtx σ4' y.σ.store.ctx = σ4 := ⟨_, rfl⟩
  have hX4 : y.σ.store.Ext σ4.store := hσ4 ▸ (hX3.snoc hext4).back
  have hX4_pk : ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ4.store y.x.img x4.img := by
    have h : ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ4'.store y.x.img x4.img := ConLecheX86.F2.Prove.F7.KPadsKept.transC hX3 (.of_ext hext4) hX3_pk hext4_pk
    rw [← hσ4]; exact h
  replace hrep4 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x4 σ4 := hσ4 ▸ hcf.rep _ hrep4
  replace hla4 : LiveE σ4.store ba := hσ4 ▸ hla4
  replace hgeo4 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x3 x4 := hgeo4
  replace hφ4 : φ4 ≤ φ3 := hφ4
  have hG4 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x4 := hG3.trans hgeo4
  have hP4 : φ4 ≤ y.φ := Nat.le_trans hφ4 hP3
  have hBw4 : RdOK s.regs.r15.toBitVec (4 * x4.img.us.length) := hBs ▸ (hacc.of_geom hG4).1.2.1
  have hv4 := hX4.viewE? hview
  obtain ⟨-, hi3'', -⟩ := view_spanW hrep4.1 hv4 3 rfl
  have hfu4 := bin_units (view_fields hrep4.1 hv4) (by omega) (by omega)
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  xcallK2 hMP with { y with x := x4, σ := σ4, φ := φ4, a := ⟨ty, ba⟩ } (frame := F5)
  case hmem =>
    simp only [KAt]
    rw [KCells_at hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs =>
    exact ⟨uval hbx rfl hfu4.1, zx32 hax4 (hla4.lt32 hrep4.1.wf),
      hlty.ext hX4, hla4⟩
  case hrep => exact hrep4
  case hn => exact Nat.le_trans hP4 hφt
  case htop => exact Nat.le_trans hP4 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hG4
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
  intro s5 r5 σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
  replace hm5 : mkEF2 (.forallE ty ba) σ4 = .ok (r5, σ5) := hm5
  obtain ⟨hax5, hlr5⟩ := hres5
  simp only [KAt]
  rw [KCells_at hBs]
  xrun hk stops ["infer_body__ret", "infer_body__binders"]
  refine exit_runs (fun m2 hm2' => runs_trans (hret r5 σ5 x5 φ5 _ ?_ m2 ?_) (fun st hst => Runs.done (Or.inl hst)))
  · exact ⟨hsp, rfl, hkept, h14, h15, hax5, hent,
      by rw [bodyM_true hf]; exact lam1_model hview hs0 hrep.1.wf2 hlty hm1 (hσ1 ▸ hm2) hm3 hm4 (hσ4 ▸ hm5), hlr5,
      hrep5, hG4.trans hgeo5, hX4.trans hext5, Nat.le_trans hφ5 hP4, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX4 hext5 hX4_pk hext5_pk)⟩
  · refine SepProp.Satisfies.mono ?_ hm2'
    delta RetMem
    rw [KCells_at hBs, hsp]
    xent

/-- **`infer_body__lam` at io 1** jumps to `infer_body__lam_io` (`hlio`). At io 0 the arm is `LamGoal`. -/
theorem r_lam {k : Nat} (hk : XInfixAt F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Handle)
    (hf : y.a.f = true)
    (hlio : ArmGoal L W K "infer_body__lam_io" n y R ra t (.lam ty b)) :
    (armCuts W n y R ra t (.lam ty b) "infer_body__lam").Region ((bodyC L W K n).Outcome 0 y R ra t) () := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hent, hview, hrep, hacc⟩ := hpre
  rw [hf] at h13
  xrun hk stops ["infer_body__ret", "infer_body__binders", "infer_body__lam_io"]
  case ht =>
    refine exit_runs (fun m1 hm1 => runs_trans (hlio _ ?_ m1 ?_) (fun st hst => Runs.done (Or.inl hst)))
    · exact ⟨hsp, hdf, hkept, h14, h15, hbx, h12, by rw [hf]; exact h13, hax, hent, hview, hrep, hacc⟩
    · exact hm1
  all_goals
    have hz : BitVec.setWidth 32 s.regs.r13.toBitVec = 0#32 := by assumption
    exact absurd hz (fun h => ConLecheX86.Prove.F7.Infer.Body.LetIO.low32_one h13 h)

theorem lam_io_goal {k : Nat} (hk : XInfixAt F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    {nf ni na np : Nat} (hnf : nf + 512 ≤ cStackSlack) (hni : ni + 512 ≤ cStackSlack)
    (hna : na + 512 ≤ cStackSlack) (hnp : np + 512 ≤ cStackSlack)
    (hFV : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hSt : ∀ fe e, KnotSt (K fe n e))
    (hI1 : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hAB : (ctxCloseC (ConLecheX86.F2.Prove.F7.KView.withEnv W) na).Meets 0 (Kraken.Labels.label! "ctx_close"))
    (hMP : (mkPiK (ConLecheX86.F2.Prove.F7.KView.withEnv W) np).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hret : ∀ y R ra t, RetGoal L W K n y R ra t) :
    ∀ y R ra t ty b, y.a.f = true → ArmGoal L W K "infer_body__lam_io" n y R ra t (.lam ty b) := by
  intro y R ra t ty b hf s hpre m hm
  exact (armCuts W n y R ra t (.lam ty b) "infer_body__lam_io").runs_label
    (fun _ => r_lamio L W K hk n hKM hnf hni hna hnp hFV hcf hSt hI1 hAB
      hMP y R ra t ty b (hret y R ra t) hf) () rfl hpre hm

end

end ConLecheX86.F2.Prove.F7.Infer.Body.LetIO
