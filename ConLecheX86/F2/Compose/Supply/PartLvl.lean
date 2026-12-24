import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Prove.View.Laws.KeptStepL
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Compose.FieldsF4b
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Lvl.LeqCode
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86.F2.Prove.Lvl.SimpFn
import ConLecheX86.F2.Prove.Lvl.EquivTop
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views AllF8 AllF4b)

namespace ConLecheX86.F2.Compose.Supply

theorem lvl_equiv_native {code ro : Program} {V : Views}
    (st_mk_lsucc : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lsucc k →
      ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (st_mk_lmax : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lmax k →
      ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (st_mk_limax : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.st_mk_limax k →
      ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (st_mk_lzero : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lzero k →
      ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (A8 : AllF8 code ro V) (A4b : AllF4b code ro V)
    (lvl_leq_core : ∀ [XHost] [HostOf code ro] {T : Tables2} {k : Nat},
      XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k →
      (ConLecheX86.F2.Prove.Lvl.LvlC.simpC T).Meets 0 (Kraken.Labels.label! "lvl_simplify") →
      (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC T).Meets 0 (Kraken.Labels.label! "lvl_subst_m") →
      (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC T).Meets 0 (Kraken.Labels.label! "st_mk_lzero") →
      (ConLecheX86.F2.Prove.Store.mkLSuccVC T).Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
      (ConLecheX86.F2.Prove.Store.mkLMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
      (ConLecheX86.F2.Prove.Store.mkLIMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_limax") →
      (ConLecheX86.F2.Prove.Lvl.LvlC.splitC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT T)).Meets 0 (Kraken.Labels.label! "lvl_leq_split"))
    (p_equiv : ConLecheX86.Text.Version30.fn.lvl_equiv <:+: code)
    (p_simp : ConLecheX86.Text.F2.fn.lvl_simplify <:+: code)
    (p_leq : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: code)
    (p_lsucc : ConLecheX86.Text.Version30.fn.st_mk_lsucc <:+: code)
    (p_lmax : ConLecheX86.Text.Version30.fn.st_mk_lmax <:+: code)
    (p_limax : ConLecheX86.Text.Version30.fn.st_mk_limax <:+: code)
    (p_lzero : ConLecheX86.Text.Version30.fn.st_mk_lzero <:+: code)
    (p_get : ConLecheX86.Text.F2.fn.leqv_get <:+: code)
    (p_put : ConLecheX86.Text.F2.fn.leqv_put <:+: code)
    (lkeep : ∀ [XHost] [HostOf code ro], ConLecheX86.F2.Prove.Lvl.LvlC.LKeep storeT2)
    (lvl_subst : ∀ [XHost] [HostOf code ro] (i0 : StoreTImg),
      (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
        (Kraken.Labels.label! "lvl_subst_m")) :
    ∀ [XHost] [HostOf code ro] (vi0 : StoreTImg),
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_equiv") := by
  intro _ _ vi0
  obtain ⟨_, hke⟩ := HostOf.placed (ro := ro) p_equiv
  obtain ⟨_, hks⟩ := HostOf.placed (ro := ro) p_simp
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) p_leq
  obtain ⟨_, hksu⟩ := HostOf.placed (ro := ro) p_lsucc
  obtain ⟨_, hkma⟩ := HostOf.placed (ro := ro) p_lmax
  obtain ⟨_, hkim⟩ := HostOf.placed (ro := ro) p_limax
  obtain ⟨_, hkz⟩ := HostOf.placed (ro := ro) p_lzero
  obtain ⟨_, hkg⟩ := HostOf.placed (ro := ro) p_get
  obtain ⟨_, hkp⟩ := HostOf.placed (ro := ro) p_put
  have G := ConLecheX86.F2.Compose.Bridge.genPartG vi0
  have hsucc := ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native (d := 0) G (st_mk_lsucc hksu)
  have hmax := ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native (d := 0) G (st_mk_lmax hkma)
  have himax := ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native (d := 0) G (st_mk_limax hkim)
  have hzero := ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native (d := 0) G (st_mk_lzero hkz)
  have hsimp := A4b.lvl_simplify hks hsucc hmax himax (ConLecheX86.F2.Compose.Bridge.lkeep_wTg lkeep vi0)
  have hcore := lvl_leq_core hkl hsimp (lvl_subst vi0) hzero hsucc hmax himax
  exact A4b.lvl_equiv hkl hke (A8.leqv_get hkg) (A8.leqv_put hkp) (ConLecheX86.Hand.Prove.Lvl.LlqLift.simpC_llq hsimp) hcore

end ConLecheX86.F2.Compose.Supply
