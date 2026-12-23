-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F9.ArmsBridgeEnv
import ConLecheX86.Prove.Env.InstallQuotLem
import ConLecheX86.Prove.Env.InstallQuotRA
import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Prove.Env.Lit
import ConLecheX86.Prove.Env.InstallV
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.Prove.Store.GenKeep
import ConLecheX86.Prove.View.Laws.KeptStep
import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Prove.View.RBitsInst

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.View
open ConLecheX86.Prove.Store (StoreImgOK StoreAcc StoreImg StoreTImg Grow)
open ConLecheX86.Prove.Env (EnvRep EnvAcc EnvImg EnvGeom nameImg setNW)

namespace ConLecheX86.Compose.Bridge.QuotWhole

open ConLecheX86.Prove.F9.Arms.BridgeEnv (InstallQuotWholeGap quotAfter)

/-- A name handle that decodes is a name node. -/
theorem iq_nameNode {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) : ∃ v, st.node? h = some (.n v) := by
  have hne : st.viewN? h ≠ none := by
    intro h0
    rw [Store.decodeN, h0] at hd
    simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

/-- The install's store step keeps every node (`setDecl`, `setLitRes`): `Store.Ext`. -/
theorem iq_ext_instStep (st : Store) (E : EnvT) (wk : Wk) (c : CInfoH) :
    st.Ext (ConLecheX86.Prove.Env.Block.instStep wk (st, E) c).1 := by
  unfold ConLecheX86.Prove.Env.Block.instStep
  split
  · exact ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩
  · exact ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩

/-- `ConstantInfo.atLps` renames the level parameters only: the name stays. -/
theorem iq_atLps_name (ci : ConstantInfo) (ps : List Name) : (ci.atLps ps).name = ci.name := by
  cases ci <;> rfl

variable [XHost]

end ConLecheX86.Compose.Bridge.QuotWhole
