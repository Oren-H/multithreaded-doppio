import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M4b.Base
import ConLecheX86.M3k.Core

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11

/-! ## M4b's context on the knot's state -/

/-- **M4b's context on the knot's state at the tower `e`**: the store is `RState.store`, the core's four entry points are the slots of `K fe knotFuel e`, the level
comparisons the model's (M3k v4: `isEquivLH`, `leqLH`), the constant check `ccv`. -/
@[reducible] def indCtxK (K : EnvV → Nat → Bool → KnotH)
    (ccv : EnvV → CValH → Bool → Bool → Bool → RM Unit) (e : Bool) : IndCtx RState where
  store := RState.store
  setStore := fun s st => { s with store := st }
  infer := fun V d h => (K V knotFuel e).infer d h
  whnf := fun V d h => (K V knotFuel e).whnf d h
  defeq := fun V d a b => (K V knotFuel e).defeq d a b
  ensureSort := fun V d h => ensureSortK (K V knotFuel e) d h
  isEquivL := isEquivLH
  leqL := leqLH
  checkConstantVal := ccv
  bumpGen := fun s => { s with lgen := s.lgen + 1 }

/-- **The tier's view of the machine**: the reduction state's view, the knot family, and the tier's context on
`RState`, which is `indCtxK` at the knot family, the plain tower and the context's own constant check (`I_eq`).
At M4b's instance (`Arms.indCtx (knotCore mkB) Kc`, `K = theKnot mkB`) `I_eq` is `rfl`.
The equations of the store and the core entry points (`store_eq` ... `leqL_eq`, at rank `fuelTop` = `knotFuel`)
follow from it. -/
structure TierI where
  V : KView
  K : EnvV → Nat → Bool → KnotH
  I : IndCtx RState
  I_eq : I = indCtxK K I.checkConstantVal false
  /-- The knot view's cells hold no read-only cell: a caller that made a record lends
  it read-only to a callee and has it back owned (`X86WP.Heap.meets_lend`). At the concrete view (owned env, store
  and kept-table cells) it holds. -/
  cells_noRO : ∀ S B x, SepProp.NoRO (KCells V S B x)

namespace TierI
variable (T : TierI)

theorem store_eq (s) : T.I.store s = s.store := by rw [T.I_eq]; rfl
theorem setStore_eq (s st) : T.I.setStore s st = { s with store := st } := by rw [T.I_eq]; rfl
theorem bumpGen_eq (s) : T.I.bumpGen s = { s with lgen := s.lgen + 1 } := by rw [T.I_eq]; rfl
theorem store_bumpGen (s) : T.I.store (T.I.bumpGen s) = T.I.store s := by rw [T.I_eq]; rfl
theorem bumpGen_setStore (s st) :
    T.I.bumpGen (T.I.setStore s st) = T.I.setStore (T.I.bumpGen s) st := by
  rw [T.I_eq]; cases s; rfl
theorem infer_eq (fe d h) : T.I.infer fe d h = (T.K fe fuelTop false).infer d h := by rw [T.I_eq]; rfl
theorem whnf_eq (fe d h) : T.I.whnf fe d h = (T.K fe fuelTop false).whnf d h := by rw [T.I_eq]; rfl
theorem defeq_eq (fe d a b) : T.I.defeq fe d a b = (T.K fe fuelTop false).defeq d a b := by rw [T.I_eq]; rfl
theorem ensureSort_eq (fe d h) : T.I.ensureSort fe d h = ensureSortK (T.K fe fuelTop false) d h := by
  rw [T.I_eq]; rfl
/-- M4a's `CoreI.isEquivL` at the knot. -/
theorem isEquivL_eq (u v) : T.I.isEquivL u v = isEquivLH u v := by rw [T.I_eq]; rfl
/-- M4a's `CoreI.leqL` at the knot: `leqLH`. -/
theorem leqL_eq (u v) : T.I.leqL u v = leqLH u v := by rw [T.I_eq]; rfl

def KeepsDecl : Prop :=
  (∀ fe n e,
    (∀ d h σ r σ', (T.K fe n e).infer d h σ = .ok (r, σ') → σ'.store.decl = σ.store.decl) ∧
    (∀ d a b σ r σ', (T.K fe n e).defeq d a b σ = .ok (r, σ') → σ'.store.decl = σ.store.decl) ∧
    (∀ d h σ r σ', (T.K fe n e).whnf d h σ = .ok (r, σ') → σ'.store.decl = σ.store.decl)) ∧
  (∀ fe cv a b c σ v σ', T.I.checkConstantVal fe cv a b c σ = .ok (v, σ') → σ'.store.decl = σ.store.decl)

end TierI

variable (T : TierI)

def IGeom (x x' : KImg T.V) : Prop :=
  Geom x.img x'.img ∧ T.V.tGeom x.tv x'.tv ∧ x'.hs = x.hs ∧ T.V.keptGeom x.kept x'.kept ∧
    T.V.envG x.env x'.env

theorem IGeom.of_kgeom {x x' : KImg T.V} (h : KGeom T.V x x') : IGeom T x x' :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2, h.2.2.1 ▸ T.V.envG_refl _⟩

/-- The signature of an F11 function: its argument registers (what it asks of them in the model state), its
return registers, the argument records it reads (handed back unchanged) with their access facts, the records it
makes in the room (`out a v s rt rt'`: the bytes `[rt, rt')` at the return state `s`), the environment view of the
return, and `need`: the stack bytes it uses below `rsp` without a guard. -/
structure ISig (α β : Type) where
  regs : RState → α → MachineData → Prop
  res : β → RState → MachineData → Prop
  xcells : α → SepProp := fun _ => emp
  xacc : α → Prop := fun _ => True
  out : α → β → MachineData → BitVec 64 → BitVec 64 → SepProp :=
    fun _ _ _ rt rt' => memRegion rt (rt'.toNat - rt.toNat)
  view : α → EnvV → β → EnvV := fun _ fe _ => fe
  need : Nat := 0

/-- The ghost of an F11 call: the knot's (`S`, `B`, the view `fe`, the image `x`, the state `σ`, the fuel word
`φ`, the stack area's bottom `lo` and the limit word `lim`), the W_IB room (base `rb`, top `rt`, limit `rl`), the
function's own arguments `a`. -/
structure IArgs (α : Type) where
  S : BitVec 64
  B : BitVec 64
  fe : EnvV
  x : KImg T.V
  σ : RState
  φ : Nat
  lo : BitVec 64
  lim : BitVec 64
  rb : BitVec 64
  rt : BitVec 64
  rl : BitVec 64
  a : α

/-- The knot's ghost of an F11 ghost (tower `false`): what an `rmC` callee is entered with. -/
def IArgs.k {α β : Type} (a : IArgs T α) (b : β) : KArgs T.V β :=
  ⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, false, a.lo, a.lim, b⟩

section Contracts

variable [XHost]

/-- **THE ONE FORM of an F11 function on the core state** (see the module doc): the model's `m a fe` on the state
the bytes stand for, the room grown by the records it made, or a give-up. -/
def ibC {α β : Type} (sig : ISig α β) (m : α → EnvV → RM β) : Contract (IArgs T α) where
  pre a t := KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
    sig.xcells a.a ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)
  args a t := t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧ sig.regs a.σ a.a t ∧
    KRep T.V a.fe a.x a.σ ∧ a.φ ≤ fuelTop ∧ a.lo.toNat + cStackSlack ≤ a.lim.toNat ∧
    a.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat ∧ IbRoomOK a.rb a.rt a.rl
  post a t s := ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64,
    ⌜m a.a a.fe a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep T.V (sig.view a.a a.fe v) x' σ' ∧ IGeom T a.x x' ∧
      KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ a.rt.toNat ≤ rt'.toNat ∧
      IbRoomOK a.rb rt' a.rl⌝ ∗
    (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ sig.xcells a.a ∗
      sig.out a.a v s a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := KAcc T.V a.S a.B a.x ∧ IbRoomAcc a.S a.rt a.rl ∧ sig.xacc a.a ∧ StackArea a.lo t.regs.rsp.toBitVec

/-! ## The outcomes -/

/-- **A give-up** of an F11 function. -/
theorem ibC.out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibC T sig m).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-- **A callee's give-up is the function's.** -/
theorem ibC.out_end_of {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibC T sig m).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hk, hm⟩

/-- **The return** of an F11 function, reservation 0. -/
theorem ibC.out_ret {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData}
    (v : β) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : m a.a a.fe a.σ = .ok (v, σ') ∧ sig.res v σ' st.noMem ∧ KRep T.V (sig.view a.a a.fe v) x' σ' ∧
      IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ a.rt.toNat ≤ rt'.toNat ∧
      IbRoomOK a.rb rt' a.rl)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ sig.xcells a.a ∗
        sig.out a.a v st.noMem a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) :
    (ibC T sig m).Outcome 0 a F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' (Entails.sepExists_right rt' (SepProp.pure_intro hres)))))

/-! ## `ibC` with written argument cells -/

/-- **`ibC` with written argument cells**: the function
also WRITES the cells `wpre a` of an argument record (any bytes before; a SLOT, an RD), so `pre` holds them beside
`sig.xcells`, and `sig.out` describes both the written cells and the room's new bytes. `wargs a` are extra facts on
the ghost (default `True`). The outcomes are ibC's (`ibWC_outcome`), so `ibC.out_ret`, `out_end`, `out_end_of`
serve. -/
def ibWC {α β : Type} (sig : ISig α β) (wpre : α → SepProp) (m : α → EnvV → RM β)
    (wargs : IArgs T α → Prop := fun _ => True) : Contract (IArgs T α) :=
  { ibC T sig m with
    pre := fun a t => KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      (sig.xcells a.a ∗ wpre a.a) ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)
    args := fun a t => (ibC T sig m).args a t ∧ wargs a }

/-- The outcomes of `ibWC` are `ibC`'s. -/
theorem ibWC_outcome {α β : Type} (sig : ISig α β) (wpre : α → SepProp) (m : α → EnvV → RM β)
    (wargs : IArgs T α → Prop) (d : Nat) (a : IArgs T α) (F : SepProp) (ra : Int64) (t : MachineData)
    (st : MachineState) :
    (ibWC T sig wpre m wargs).Outcome d a F ra t st = (ibC T sig m).Outcome d a F ra t st := rfl

end Contracts

end ConLecheX86.Prove.F11
