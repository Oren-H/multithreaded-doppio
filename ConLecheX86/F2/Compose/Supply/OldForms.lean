import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86.F2.Prove.F11.MentionsBAny
import ConLecheX86.F2.Prove.F11.G0.FvbRange
import ConLecheX86.F2.Prove.F11.G0.FvbGoMeets
import ConLecheX86.F2.Prove.F9.CrBMeets
import ConLecheX86.F2.Prove.F11.RappOldRow
import ConLecheX86.F2.Prove.F11.RfvBRow
import ConLecheX86.F2.Prove.F11.RfvC

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.Walk (WalksBCode.placed)

namespace ConLecheX86.F2.Compose.Supply.ZeroWords

variable [XHost] [ZeroOK]

theorem mentionsAny_b (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has")) :
    ConLecheX86.F2.Prove.F11.MentionsBGo.mentAnyC.Meets 0 (Kraken.Labels.label! "ib_mentions_any_b") :=
  let ⟨_, h⟩ := ZeroOK.walksB
  let ⟨_, _, _, _, _, _, _, _, _, _, q⟩ := WalksBCode.placed h
  ConLecheX86.F2.Prove.F11.MentionsBAny.mentAny_meets q.mentionsAny hlh ZeroOK.wrap

theorem fvarRange_b {σ : Type} [ConLecheX86.Model.Ind.IndCtx σ] : (ConLecheX86.F2.Prove.F11.G0.fvarRangeBC σ).Meets 0 (Kraken.Labels.label! "ib_fvar_range_b") :=
  let ⟨_, h⟩ := ZeroOK.walksB
  let ⟨_, _, _, _, _, _, _, _, _, _, q⟩ := WalksBCode.placed h
  ConLecheX86.F2.Prove.F11.G0.FvbRange.ib_fvar_range_meets_of q.fvarRange (ConLecheX86.F2.Prove.F11.G0.FvbGo.fvr_go_meets q.fvarRange) ZeroOK.wrap

theorem rappCallees_b {V : ConLecheX86.Prove.Store.Tables2} {dm : Nat} (hc : ConLecheX86.F2.Prove.F11.Rapp.RappCallees V dm) : ConLecheX86.F2.Prove.F11.Rapp.Old.RappCallees V dm :=
  ⟨hc.app, hc.lam, hc.pi, hc.keep, hc.letE, hc.proj, hc.sort, hc.fvar, hc.lzero, ZeroOK.wrap, hc.decl, hc.dm_lt⟩

theorem replaceApps_b {V : ConLecheX86.Prove.Store.Tables2} {dm : Nat} (hc : ConLecheX86.F2.Prove.F11.Rapp.RappCallees V dm)
    (hph : ConLecheX86.F2.Prove.F11.Rapp.phC.Meets 0 (Kraken.Labels.label! "ib_ph_app")) (hcs : (ConLecheX86.F2.Prove.F11.Rapp.csC V).Meets (dm + 16) (Kraken.Labels.label! "ib_canon_sub")) (dd : Nat) :
    (ConLecheX86.F2.Prove.F11.Rapp.Old.rappTopC V dm dd).Meets (dd + 48) (Kraken.Labels.label! "ib_replace_apps_b") :=
  let ⟨_, h⟩ := ZeroOK.walksB
  let ⟨_, _, _, _, _, _, _, _, _, _, q⟩ := WalksBCode.placed h
  ConLecheX86.F2.Prove.F11.Rapp.Old.Row.ib_replace_apps_b_meets q.rapps V dm (rappCallees_b hc) hph hcs dd

theorem replaceFVars_b {V : ConLecheX86.Prove.Store.Tables2} {dm : Nat} (hc : ConLecheX86.F2.Prove.F11.Rfv.RfvCallees V dm) (dd : Nat) :
    (ConLecheX86.F2.Prove.F11.RfvB.rfvTopC V dm dd).Meets (dd + 32) (Kraken.Labels.label! "ib_replace_fvars_b") :=
  let ⟨_, h⟩ := ZeroOK.walksB
  let ⟨_, _, _, _, _, _, _, _, _, _, q⟩ := WalksBCode.placed h
  ConLecheX86.F2.Prove.F11.RfvB.Row.ib_replace_fvars_meets q.rfv V dm
    ⟨hc.app, hc.lam, hc.pi, hc.keep, hc.letE, hc.proj, hc.sort, hc.const, hc.fvar, hc.lzero, hc.appN, ZeroOK.wrap, hc.decl, hc.dm_lt⟩ dd

end ConLecheX86.F2.Compose.Supply.ZeroWords
