import ConLecheX86.Compose.Bridge.InstBridgeWhole
import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.Prove.View.RBitsInst
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Views2

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Compose.Bridge.InstBridgeWhole
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.Prove.F7 (NamesOK)
open ConLecheX86.Prove.F11.Blk (InstBridge)
open ConLecheX86.Prove.View (hOKW HOKW litResOK_of_litView)

variable [XHost]

/-! ## The named hypotheses -/

/-- **RESIDUE 1** of `inst`: the payload words survive the install's name-word rewrites. -/
def InstPayloadOK : Prop :=
  ∀ (wk : Wk) (E : EnvT) (cs : List CInfoH) (σ : RState) (img : StoreImg2) (ews : List (BitVec 64))
    (offs : List Nat),
    ConLecheX86.Prove.Store.PayloadOK2 σ.store img.us →
    (∀ o ∈ offs, ∃ vn, σ.store.node? (ConLecheX86.Prove.Env.Block.nameAt ews o) = some (.n vn)) →
    StoreImgOK2 (ConLecheX86.Prove.Env.Block.instAll wk cs (σ.store, E)).1
      { img with us := ConLecheX86.F2.Prove.Env.Block.nwFold ews img.us offs } →
    ConLecheX86.Prove.Store.PayloadOK2 (ConLecheX86.Prove.Env.Block.instAll wk cs (σ.store, E)).1
      (ConLecheX86.F2.Prove.Env.Block.nwFold ews img.us offs)

/-- **RESIDUE 2** of `inst`: the kept tables' EQUAL STATE survives the same word rewrites. -/
def InstKeptOKW (L2 : ConLecheX86.Model.Lim2) : Prop :=
  ∀ (wk : Wk) (E : EnvT) (cs : List CInfoH) (Q : List ProjTableH) (σ : RState) (img : StoreImg2) (k : ConLecheX86.F2.Prove.View.KeptW)
    (ews : List (BitVec 64)) (offs : List Nat) (lr : BitVec 64),
    ConLecheX86.F2.Prove.View.KeptOKW L2 (EnvV.ofT E wk) img k σ →
    (∀ o ∈ offs, ∃ vn, σ.store.node? (ConLecheX86.Prove.Env.Block.nameAt ews o) = some (.n vn)) →
    StoreImgOK2 (ConLecheX86.Prove.Env.Block.instAll wk cs (σ.store, E)).1
      { img with us := ConLecheX86.F2.Prove.Env.Block.nwFold ews img.us offs } →
    ConLecheX86.F2.Prove.View.KeptOKW L2 (EnvV.ofT (ConLecheX86.Prove.Env.Block.envAfter wk σ.store E cs Q) wk)
      { img with us := ConLecheX86.F2.Prove.Env.Block.nwFold ews img.us offs }
      { k with lr := lr }
      { σ with store := (ConLecheX86.Prove.Env.Block.instAll wk cs (σ.store, E)).1 }

/-- **RESIDUE 3** of `inst`, NEW with step 2c: the literal BASIS after the install (its `LitResOK` half is
proved below from `inst`'s own `LitView` hypothesis, so only the basis is left). -/
def InstKeptLitBasis : Prop :=
  ∀ (wk : Wk) (E : EnvT) (cs : List CInfoH) (Q : List ProjTableH) (σ : RState)
    (k : ConLecheX86.F2.Prove.View.KeptW) (lr : BitVec 64),
    ConLecheX86.F2.Prove.View.KeptMore (EnvV.ofT E wk) k σ →
    (∀ h k, σ.store.declOf h = k + 1 → k < E.consts.size) →
    ConLecheX86.Prove.Env.Block.LitView (ConLecheX86.Prove.Env.Block.instAll wk cs (σ.store, E)).1 lr →
    ConLecheX86.Prove.View.LitBasisWk (ConLecheX86.Prove.Env.Block.instAll wk cs (σ.store, E)).1
      (EnvV.ofT (ConLecheX86.Prove.Env.Block.envAfter wk σ.store E cs Q) wk) lr

/-! ## The H area's three facts (`h_wk`) -/

/-! ## What the install keeps -/

omit [XHost] in
/-- T_GEN reads only `node?`, which the install keeps. -/
theorem genOK_instAll {st : Store} {E : EnvT} {wk : Wk} {cs : List CInfoH} {t : GenImg}
    (h : GenOK st t) : GenOK (ConLecheX86.Prove.Env.Block.instAll wk cs (st, E)).1 t where
  lg_pos := h.lg_pos
  lg_le := h.lg_le
  len := h.len
  count := h.count
  limit := h.limit
  limit_lt := h.limit_lt
  sound := fun i hi hne => by
    simp only [ConLecheX86.Prove.Env.Block.instAll_node?]; exact h.sound i hi hne
  complete := fun hdl v hn hg => by
    rw [ConLecheX86.Prove.Env.Block.instAll_node?] at hn; exact h.complete hdl v hn hg
  lg_ge3 := h.lg_ge3
  al8 := h.al8
  nowrap := h.nowrap

end ConLecheX86.F2.Compose.Bridge.InstBridgeWhole
