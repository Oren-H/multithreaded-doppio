import ConLecheX86.Compose.FrPost.BiStore
import ConLecheX86.Compose.FrPost.FrontTopJ5
import ConLecheX86.Prove.Store.TabsZero
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Compose.FrPost.FrontTopJ5
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.FrPost.BiStoreC
import ConLecheX86.F2.Compose.Bridge.FrPreGhost
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.TabsZeroEntry
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.FrPost.TableRunJ5
open_if_ns ConLecheX86.Compose.FrPost.TableRunJ5

open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)

open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf_is)

variable [XHost]

theorem tableRun_J5 {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)} {a : CallArgs} (hok : ElOK a)
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (mapOf a).cStrbuf) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV)
    {S B : BitVec 64}
    (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB (xgJ5 a) g S B) :
    (g.rN.st.WF ∧ ConLecheX86.Link.Kept.Grows (ConLecheX86.Model.Store.empty2 (mapOf a).arenaLimit) g.rN.st) ∧
    ConLecheX86.Prove.View.hOKW
      (ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty
        (ConLecheX86.F2.Compose.FrPost.wkTopC (mapOf a).arenaLimit).names) g.rN.st g.hs ∧
    ConLecheX86.Model.WkOK g.rN.st (ConLecheX86.F2.Compose.FrPost.wkTopC (mapOf a).arenaLimit).names ∧
    (∃ nil : ConLecheX86.Model.Handle, g.rN.st.node? nil = some (.ls []) ∧
      g.rN.st.node? (ConLecheX86.Prove.F10.BiInit.boolW g.hs 67).toNat =
        some (.e (.const ((ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty
          (ConLecheX86.F2.Compose.FrPost.wkTopC (mapOf a).arenaLimit).names).wk.get .boolTrueName) nil)) ∧
      g.rN.st.node? (ConLecheX86.Prove.F10.BiInit.boolW g.hs 68).toNat =
        some (.e (.const ((ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty
          (ConLecheX86.F2.Compose.FrPost.wkTopC (mapOf a).arenaLimit).names).wk.get .boolFalseName) nil))) := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hg
  have hm : (xgJ5 a).bi.mws = ConLecheX86.Model.Builtin.biSteps :=
    ConLecheX86.F2.Compose.Bridge.FrPreGhost.biG_mws _ (xgJ5 a).bi.vi a
  rw [hm] at hrun
  have hrunJ : ConLecheX86.Model.Builtin.runStepsF2 ConLecheX86.Model.Builtin.biStrs
      ConLecheX86.Model.Builtin.biSteps
      ⟨ConLecheX86.Model.Store.empty2 (mapOf a).arenaLimit, ConLecheX86.Model.Builtin.emptyH, []⟩ =
      some g.rN := hrun
  have hc := (mapOf_is hok).limit_range2
  exact ⟨ConLecheX86.F2.Compose.FrPost.grows_runC hc.1 hc.2 hrunJ,
    ConLecheX86.F2.Compose.FrPost.hOKW_runC hc.1 hc.2 hrunJ hH,
    (ConLecheX86.F2.Compose.FrPost.biStore_pins_runC hc.1 hc.2 hrunJ hH).2.2,
    ConLecheX86.F2.Compose.FrPost.biStore_bools_runC hc.1 hc.2 hrunJ hH⟩

/-- **`hzE` at `xgJ5 a`**: the entry image's four tables are zero. -/
theorem hzE_J5 (a : CallArgs) (hW : (Wof a).toNat + (mapOf a).endB ≤ 2 ^ 64) (hal : (Wof a).toNat % 8 = 0) :
    ConLecheX86.Prove.Store.TabsZeroOK2 (xgJ5 a).bi.img
      (ConLecheX86.F2.Prove.F0.LayoutM.gen0M (mapOf a) (Wof a) a.b.size) :=
  ConLecheX86.F2.Prove.F0.TabsZeroEntry.tabsZeroOK_entry (mapOf a) (Wof a) a.b.size
    (ConLecheX86.F2.Prove.F0.TabsZeroEntry.entryMapZero_ofL (Lof a)) hW hal

/-- **`hfuel` at `xgJ5 a`**: the entry's fuel word is `fuelTop`. -/
theorem hfuel_J5 (a : CallArgs) : (xgJ5 a).wi.c.fuel.toNat ≤ ConLecheX86.Prove.F7.fuelTop := by
  show (4611686018427387904#64 : BitVec 64).toNat ≤ ConLecheX86.Prove.F7.fuelTop
  decide

end ConLecheX86.F2.Compose.FrPost.TableRunJ5
