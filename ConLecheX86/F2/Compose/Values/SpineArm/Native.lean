import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Values.SpineArm
import ConLecheX86.F2.Prove.View.Laws.KeptStepL
import ConLecheX86.F2.Compose.F4c
import ConLecheX86.F2.Compose.FieldsF4b
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.F10.Mk0Text

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Values.SpineArm

set_option maxRecDepth 100000 in
theorem p3_st_gen_fix :
    ConLecheX86.Text.Version29.fn.st_gen_fix <:+: ConLecheX86.Text.Version29.code := by
  delta ConLecheX86.Text.Version29.code
  infix_tree

theorem fld_st_mk_lzero : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    {k : Nat}, XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lzero k →
    ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero") := by
  intro _ _ k hk
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_st_gen_fix
  exact ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets hk
    (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkf)

theorem fld_st_mk_lsucc : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    {k : Nat}, XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lsucc k →
    ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc") := by
  intro _ _ k hk
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_st_gen_fix
  exact ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets_full hk hkf

theorem fld_st_mk_lmax : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    {k : Nat}, XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lmax k →
    ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax") := by
  intro _ _ k hk
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_st_gen_fix
  exact ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets_full hk hkf

theorem fld_st_mk_limax : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    {k : Nat}, XInfixAt ConLecheX86.Text.Version29.fn.st_mk_limax k →
    ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax") := by
  intro _ _ k hk
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_st_gen_fix
  exact ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets_full hk hkf

theorem native_equivList_c3_of
    (allF8_of3 : ∀ (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Compose.AllF8 ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata V)
    [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (V : ConLecheX86.F2.Compose.Views) :
    ∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivListNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_equiv_list") := by
  obtain ⟨_, h0⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_lvl_equiv_list
  obtain ⟨_, h1⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_lvl_equiv
  obtain ⟨_, h2⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_lvl_leq
  obtain ⟨_, h3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_lvl_simplify
  obtain ⟨_, h4⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_lvl_subst
  obtain ⟨_, h5⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_st_mk_lzero
  obtain ⟨_, h6⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_st_mk_lsucc
  obtain ⟨_, h7⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_st_mk_lmax
  obtain ⟨_, h8⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_st_mk_limax
  obtain ⟨_, h9⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_leqv_get
  obtain ⟨_, h10⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) p3_leqv_put
  intro vi0
  exact ConLecheX86.F2.Compose.F4c.equivListNC_of_fields (code := ConLecheX86.Text.Version29.code)
    (ro := ConLecheX86.Text.Version29.rodata) (V := V)
    (ConLecheX86.F2.Compose.allF4b ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata V) (allF8_of3 V)
    fld_st_mk_lzero fld_st_mk_lsucc fld_st_mk_lmax fld_st_mk_limax
    (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
    (ConLecheX86.F2.Compose.Bridge.lkeep_wTg ConLecheX86.F2.Prove.View.lkeep_storeT vi0)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

end ConLecheX86.F2.Compose.Values.SpineArm
