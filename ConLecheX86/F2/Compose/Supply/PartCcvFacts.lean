import ConLecheX86.Prove.View.InitEnvOK
import ConLecheX86.M6.FlagNames
import ConLecheX86.F2.Prove.F11.CcvBridge
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Prove.F9.ArmsWholeRead
import ConLecheX86.F2.Prove.F11.CcvCompose
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR
import ConLecheX86.F2.Compose.TierNoRO
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsCode2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F9.CheckConstantVal
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.View (WholeLaws)

namespace ConLecheX86.F2.Compose.Supply.PartCcvFacts
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

/-! ## Two facts about the well-known name table (no host needed) -/

/-- Two well-known names with the same name are the same. -/
theorem wkN_eq_of_name {k1 k2 : WkN} (h : k1.name = k2.name) : k1 = k2 := by
  have h1 := ConLecheX86.Link.wkN_find_name k1 (ConLecheX86.Link.wkN_mem_all k1)
  have h2 := ConLecheX86.Link.wkN_find_name k2 (ConLecheX86.Link.wkN_mem_all k2)
  rw [h, h2] at h1
  exact (Option.some.inj h1).symm

/-- Two well-known handles that coincide are the handle of one name, under `WkOK`. -/
theorem wkN_eq_of_get_eq {st : Store} {wk : Wk} (h : WkOK st wk) {k1 k2 : WkN}
    (he : wk.get k1 = wk.get k2) : k1 = k2 := by
  have h1 := h k1
  have h2 := h k2
  rw [he] at h1
  exact wkN_eq_of_name (Option.some.inj (h1.symm.trans h2))

/-- A well-known handle is in a list of well-known names iff its name is. -/
theorem nameIn_get {st : Store} {wk : Wk} (h : WkOK st wk) (k : WkN) (L : List WkN) :
    nameIn wk (wk.get k) L = true ↔ L.contains k = true := by
  simp only [nameIn, nameIs, List.any_eq_true, beq_iff_eq, List.contains_iff_mem]
  exact ⟨fun ⟨j, hj, he⟩ => wkN_eq_of_get_eq h he ▸ hj, fun hk => ⟨k, hk, rfl⟩⟩

/-- **Every handle has a word whose flag number says what the well-known names say of it**, at a `wk` whose handles
decode to their names: a well-known handle its name's flag, every other handle 0. This is the content of the
`wkflag` field. -/
theorem nflag_word {st : Store} {wk : Wk} (h : WkOK st wk) (n : Handle) :
    ∃ w, F2.Prove.F9.Arms.NFlagOK wk n w := by
  by_cases hk : ∃ k : WkN, n = wk.get k
  · obtain ⟨k, rfl⟩ := hk
    have hw : F2.Prove.F9.Arms.flagNum
        (BitVec.ofNat 64 ((ConLecheX86.Model.Builtin.wkFlag k).toNat * 2 ^ 32)) =
          (ConLecheX86.Model.Builtin.wkFlag k).toNat % 32 :=
      ConLecheX86.Prove.View.InitEnv.flagNumW_flagWord _ (ConLecheX86.Model.Builtin.wkFlag k).toNat_lt
    have h1 : ∀ j : WkN, nameIs wk (wk.get k) j = true ↔ [j].contains k = true := fun j => by
      rw [← nameIn_get h k [j]]; simp [nameIn]
    refine ⟨BitVec.ofNat 64 ((ConLecheX86.Model.Builtin.wkFlag k).toNat * 2 ^ 32), ?_⟩
    unfold F2.Prove.F9.Arms.NFlagOK
    rw [hw]
    exact ⟨(nameIn_get h k _).trans (ConLecheX86.Prove.View.InitEnv.natOp_flag k).symm,
      (nameIn_get h k _).trans (ConLecheX86.Prove.View.InitEnv.natDivMod_flag k).symm,
      (nameIn_get h k _).trans (ConLecheX86.Prove.View.InitEnv.byteOp_flag k).symm,
      (nameIn_get h k _).trans (ConLecheX86.Prove.View.InitEnv.ofListGate_flag k).symm,
      (h1 _).trans (ConLecheX86.Prove.View.InitEnv.byteSize_flag k).symm,
      (h1 _).trans (ConLecheX86.Prove.View.InitEnv.byteGet_flag k).symm⟩
  · have hne : ∀ j : WkN, nameIs wk n j = false := fun j => by
      simp only [nameIs, beq_eq_false_iff_ne]; exact fun he => hk ⟨j, he⟩
    have hin : ∀ L : List WkN, nameIn wk n L = false := fun L => by
      simp only [nameIn, List.any_eq_false]; exact fun j _ => by simp [hne j]
    refine ⟨0#64, ?_⟩
    simp [F2.Prove.F9.Arms.NFlagOK, natOpNamesH, natDivModNamesH, byteOpNamesH, ofListGateNamesH, hin, hne,
      F2.Prove.F9.Arms.flagNum]

variable [XHost]

/-! ## The four fields the view carries -/

/-! ## The `hdr` field -/

/-! ## The producer -/

end ConLecheX86.F2.Compose.Supply.PartCcvFacts

/-! ## Axioms (checked by the build: `#guard_msgs` fails on any other list) -/
