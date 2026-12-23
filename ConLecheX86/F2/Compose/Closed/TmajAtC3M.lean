import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86.Hand.Prove.Store.GenVarLsProof
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G4.P1TmajAt
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Compose.Bridge.MakerKnotIntern
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.G4MkSort
import ConLecheX86.F2.Compose.Bridge.MakerStr
import ConLecheX86.F2.Compose.Bridge.LeafMakersA
import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.Prove.Store.MkLListLemmas
import AsmRead
import ConLecheX86.Compose.Bridge.MentAnyI
import ConLecheX86.F2.Prove.Store.MkLListROC2
import ConLecheX86.F2.Prove.Store.MkLListRO2
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Closed.TmajAtC3M

open ConLecheX86.Compose (HostOf)

variable [XHost]

def MkLListKG4TextM : Prop :=
  ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.st_mk_llist k →
    ConLecheX86.Hand.Prove.Store.GenVarLs.genVarLsC.Meets 0 (Kraken.Labels.label! "st_gen_var_ls") →
    ∀ (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.G4.mkLListK T nd).Meets 0 (Kraken.Labels.label! "st_mk_llist")

theorem nanonK_c3M {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nm : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon") := by
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_nanon
  obtain ⟨kf, hkf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix
  exact ConLecheX86.F2.Compose.Bridge.MakerKM.mkNAnonI_of_mkNAnonCM M L T hV (α := Unit)
    ConLecheX86.Prove.F11.G4.resNm (fun _ _ _ h1 h2 => ⟨h1, h2⟩) nm (Nat.zero_le nm)
    (ConLecheX86.F2.Prove.F10.Mk0.st_mk_nanon_meets_full_f2 hk hkf)

theorem llistK_c3M {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (mkLListK_g4_of_textM : MkLListKG4TextM) (M : LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nm : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist") := by
  obtain ⟨k_ll, h_ll⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F1Fast1_st_mk_llist
  obtain ⟨k_gv, h_gv⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls
  exact mkLListK_g4_of_textM h_ll (ConLecheX86.Hand.Prove.Store.GenVarLs.st_gen_var_ls_meets h_gv) M L T hV nm

end ConLecheX86.F2.Compose.Closed.TmajAtC3M
