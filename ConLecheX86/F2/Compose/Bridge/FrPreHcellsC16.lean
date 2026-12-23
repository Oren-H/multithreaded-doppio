import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Prove.F10.FrMainPure
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.Compose.Bridge.FrPreHcells
import ConLecheX86.Compose.Bridge.FrPreHcellsM
import ConLecheX86.Compose.Values.FrPreDeclM
import ConLecheX86.M1.Layout
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.Bridge.FrPreHcellsC16
import ConLecheX86.F2.Compose.Values.FrPreDeclM
import ConLecheX86.F2.Compose.Bridge.FrPreHcells
import ConLecheX86.F2.Prove.F10.FrMainC

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Model.Prep ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.F1.Decl
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F10.HoistC16 (HImg HCells HAcc depsA depsBytes)
open ConLecheX86.F2.Prove.F10.HoistC16 (OpFlag)
open ConLecheX86.F2.Prove.F10.HoistRoom (HNeeds hoistV)
open ConLecheX86.Prove.F10.FrMain (NeedsFrom FlagsOK fm_names_dec)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc zbytes padOf padOf_lt wr_from wr_at)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is writesNoTopB)
open ConLecheX86.F2.Prove.F0.LayoutCapM (writesCapM writesM newWordsM)
open ConLecheX86.F2.Compose.Values.FrPreDeclM (declImg0)
open ConLecheX86.Model.Layout (W_S S_HOISTIX_BASE S_HOISTIX_BYTES S_STACK_TOP S_ARENA_B C_HOISTIX C_HOISTIX_SM
  W_END W_SMALL_MIN)
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas zeroAreas_single at' nb)
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16
open_if_ns ConLecheX86.Compose.Bridge.FrPreHcellsC16
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The two bounds of the capped view, in both maps -/

/-- The bytes `pr_hoist` may use are at most `2 ^ 34` in the map `ofL L` chooses, for every `L`. -/
theorem hoistBytes_ofL (L : Nat) : (ofL L).hoistBytes ≤ 2 ^ 34 := by
  unfold ofL
  split
  · show C_HOISTIX ≤ 2 ^ 34
    decide
  · show C_HOISTIX_SM ≤ 2 ^ 34
    decide

/-- The bytes `pr_hoist` may use lie in the map's hoist area. -/
theorem hoistBytes_le {M : LMap} {L : Nat} (hM : M.Is L) : M.hoistBytes ≤ M.cHoistix := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, hL, -⟩
  · exact Nat.le_refl _
  · exact (ConLecheX86.F2.Prove.F0.LayoutMap.smHoist_end hL).2

/-- DECL's two capacities are at most `2 ^ 28` and `2 ^ 30` in the map `ofL L` chooses, for every `L`. -/
theorem ofL_caps (L : Nat) : (ofL L).cDecl ≤ 2 ^ 28 ∧ (ofL L).cBlock ≤ 2 ^ 30 := by
  unfold ofL
  split
  · decide
  · simp only [small]
    decide

theorem declImg0_caps_of (a : CallArgs) :
    (declImg0 (mapOf a) (Wof a)).cap ≤ 2 ^ 28 ∧ (declImg0 (mapOf a) (Wof a)).bcap ≤ 2 ^ 30 :=
  ofL_caps (Lof a)
/-! ## The ghost -/

/-- **The ghost of the hoist area at the state block `W`**, over the map, in the capped view: its base
`W + M.hoistix`, the bytes `pr_hoist` may use, `M.hoistBytes` (at most `2 ^ 34` by `h`), and its `M.cHoistix` bytes, all
zero. -/
def hiW (M : LMap) (W : BitVec 64) (h : M.hoistBytes ≤ 2 ^ 34) : HImg :=
  ⟨at' W M.hoistix, M.hoistBytes, h, List.replicate M.cHoistix 0#8⟩

/-- **The ghost of the hoist area of a call**: `hiW (mapOf a) (Wof a)`. -/
def hiOf (a : CallArgs) : HImg := hiW (mapOf a) (Wof a) (hoistBytes_ofL (Lof a))

variable [XHost]

/-! ## The relation to the old view -/

/-! ## The cells -/

theorem hcells_of_layout (a : CallArgs) :
    ((Wof a + 1608#64) ↦₆₄ (Wof a + BitVec.ofNat 64 (mapOf a).hoistix)) ∗
      (((Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).hoistBytes) ∗
        (zbytes (Wof a + BitVec.ofNat 64 (mapOf a).hoistix) (mapOf a).cHoistix ∗ (depsA ↦ᵣ depsBytes))) ⊢
    hoistV.cells (Wof a) (hiOf a) := by
  dsimp only [hoistV, HCells, hiOf, hiW, zbytes, at']
  exact entails_refl _

/-! ## What `pr_hoist` asks -/

omit [XHost] in
theorem opFlag_of {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img)
    (hfl : ConLecheX86.F2.Prove.F10.FrMain.FlagsOK st img.us) {n : Handle}
    (hd : (st.decodeN n).isSome) : OpFlag img.us st n :=
  ConLecheX86.F2.Compose.Bridge.FrPreHcells.opFlag_of hok hfl hd

theorem hneeds_of_le (M : LMap) (W : BitVec 64) (h : M.hoistBytes ≤ 2 ^ 34) (hle : M.hoistBytes ≤ M.cHoistix) :
    ∀ st img all d, ConLecheX86.F2.Prove.F10.FrMain.NeedsFrom st img all d → d.cap ≤ 2 ^ 28 →
      d.bcap ≤ 2 ^ 30 → hoistV.needs st img all d (hiW M W h) := by
  intro st img all d hn hc hbc
  obtain ⟨hok, -, hfl, hdec⟩ := hn
  exact ⟨⟨List.replicate (M.cHoistix - M.hoistBytes) 0#8, by
    show List.replicate M.cHoistix 0#8 = List.replicate M.hoistBytes 0#8 ++ _
    rw [List.replicate_append_replicate, Nat.add_sub_cancel' hle]⟩, hc, hbc, hdec, fun r hr n hm => opFlag_of hok hfl (fm_names_dec (hdec r hr) n hm)⟩

theorem hneeds_of (a : CallArgs) (hok : ElOK a) :
    ∀ st img all d, ConLecheX86.F2.Prove.F10.FrMain.NeedsFrom st img all d →
      d.cap = (declImg0 (mapOf a) (Wof a)).cap → d.bcap = (declImg0 (mapOf a) (Wof a)).bcap →
      hoistV.needs st img all d (hiOf a) := by
  intro st img all d hn hc hbc
  have hcaps := declImg0_caps_of a
  exact hneeds_of_le (mapOf a) (Wof a) (hoistBytes_ofL (Lof a)) (hoistBytes_le (mapOf_is hok)) st img all d hn
    (by rw [hc]; exact hcaps.1) (by rw [hbc]; exact hcaps.2)

/-! ## The access facts -/

theorem hacc_of (a : CallArgs) (hb : BootOK a) (hok : ElOK a)
    (hw : WrOK a.work a.wlen) (hdeps : RdOK depsA 120) : hoistV.acc (Wof a) (hiOf a) := by
  have hM := mapOf_is hok
  have hle := hM.ok.endB_le
  have hH : (mapOf a).hoistix + (mapOf a).cHoistix ≤ (mapOf a).endB :=
    hM.ok.inside ((mapOf a).hoistix, (mapOf a).cHoistix)
      (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hok' : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ a.wlen - (padOf a.work).toNat := hok
  have h0 : 0 < ConLecheX86.F2.Model.Layout.W_SMALL_MIN := by decide
  have hwF : WrOK (Wof a) (Lof a) := wr_from a.work hw (by omega)
  refine ⟨?_, hdeps⟩
  show WrOK (Wof a + BitVec.ofNat 64 (mapOf a).hoistix) (List.replicate (mapOf a).cHoistix 0#8).length
  rw [List.length_replicate]
  exact wr_at hwF (mapOf a).hoistix (mapOf a).cHoistix (by omega) rfl

theorem hacc_of_grant {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (hb : BootOK a)
    (hok : ElOK a) (hg : GrantAcc code ro k0 k1 a) (hdeps : RdOK depsA 120) :
    hoistV.acc (Wof a) (hiOf a) :=
  hacc_of a hb hok hg.2.2.2.1 hdeps

end ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16

/-! ## The axioms of what this file adds -/

/-! Axiom prints: bare in this commit; guarded from its build. -/
