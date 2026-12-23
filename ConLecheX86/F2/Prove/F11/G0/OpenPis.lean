import ConLecheX86.F2.Prove.F11.G0.OpenPisCut
import ConLecheX86.F2.Prove.F11.G0.OpenPisEntry
import ConLecheX86.F2.Prove.F11.G0.OpenPisLoop
import ConLecheX86.F2.Prove.F11.G0.OpenPisDone
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G0.OpenCallees
import ConLecheX86.F2.Prove.F11.G0.OpenModel
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.M3a.InstListLinkWF2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.G0.OpenPis
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

variable [XHost]

theorem ib_open_pis_meets_of {σ : Type} [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] (W : SView) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k)
    (hil : (instListWC σ W).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hfv : (mkFVarWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_fvar")) (hIL : OpenPisLoop.IlWF2 σ) :
    (openPisC σ W).Meets 0 (Kraken.Labels.label! "ib_open_pis") :=
  OpenPisCut.meets_of W (ConLecheX86.F2.Prove.F11.G0.OpenPisCode.code_eq_text ▸ hk) hil hfv (OpenPisEntry.r_entry σ W)
    (OpenPisLoop.r_loop σ W hIL) (OpenPisDone.r_done σ W)

/-- `IlWF2` holds: `instantiateListFastShF2` runs `instListWF2` at the store, which keeps `Store.WF2`. -/
theorem ilWF2_holds {σ : Type} [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] : OpenPisLoop.IlWF2 σ := by
  intro s s' x r as hwf hx has hrun
  obtain ⟨xs, hxs⟩ := ConLecheX86.Prove.F11.G0.OpenModel.mapM_some has
  have hvec : ConLecheX86.Link.Ind.Facts.ExprOps.InstLVec (IndCtx.store s) as.toArray xs.reverse := by
    show as.toArray.toList.mapM (IndCtx.store s).decodeE = some xs.reverse.reverse
    rw [List.reverse_reverse]; simpa using hxs
  generalize xs.reverse = ws at hvec
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv)
  unfold instantiateListFastShF2 at hrun
  obtain ⟨st', hw, rfl⟩ := ConLecheX86.Link.Ind.Facts.ExprOpsAux.runStoreW_ok hrun
  obtain ⟨hsz, hel⟩ := ConLecheX86.Link.Ind.Facts.ExprOpsAux.instLVec_rev hvec
  have ha : ConLecheX86.Link.ArgsDec (IndCtx.store s) as.toArray.reverse ws.toArray :=
    ⟨by simpa using hsz, fun i h h' => by simpa using hel i h (by simpa using h')⟩
  rw [(ConLecheX86.Link.Ind.hI (σ := σ)).store_set]
  exact (ConLecheX86.F2.M3a.InstListLinkWF2.instListW_spec_WF2 hwf hE ha hw).1

theorem ib_open_pis_meets {σ : Type} [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] (W : SView) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k)
    (hil : (instListWC σ W).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hfv : (mkFVarWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_fvar")) :
    (openPisC σ W).Meets 0 (Kraken.Labels.label! "ib_open_pis") :=
  ib_open_pis_meets_of W hk hil hfv ilWF2_holds

end ConLecheX86.F2.Prove.F11.G0.OpenPis
