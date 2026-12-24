import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Values.PartPinsC16
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.Pins.Init
import ConLecheX86.F2.Prove.Pins.Lit
import ConLecheX86.F2.Prove.Pins.StrC16
import ConLecheX86.F2.Prove.F1.PsStrC16Text
import ConLecheX86.F2.Prove.F1.PsNatRun
import ConLecheX86.F2.Prove.PinsC16.SArr
import ConLecheX86.F2.Prove.Pins.Ref
import ConLecheX86.F2.Prove.PinsC16.Idname
import ConLecheX86.F2.Prove.PinsC16.Entry
import ConLecheX86.F2.Prove.PinsC16.Blob
import ConLecheX86.F2.Prove.PinsC16.Op
import ConLecheX86.F2.Prove.PinsC16.OpText
import ConLecheX86.F2.Prove.PinsC16.Variant
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Prove.Store.GenChunkMkFull2
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.MkLListFull2
import ConLecheX86.F2.Prove.PinsC16.OpOnText
import ConLecheX86.F2.Prove.PinsC16.IdnameText
import ConLecheX86.F2.Prove.Pins.RefText
import ConLecheX86.F2.Prove.PinsC16.VariantText
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

namespace ConLecheX86.F2.Compose.ValuesC16

open Kraken.X64.Parser X86WP X86WP.Mech
open ConLecheX86.Compose (HostOf)

variable {code : Program}

theorem pins_lit_of (code ro : Program) : ∀ [XHost] [HostOf code ro] {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.pn_lit k →
      ConLecheX86.Prove.Pins.Lit.litC.Meets 0 (Kraken.Labels.label! "pn_lit") := by
  intro _ _ k hk
  exact ConLecheX86.F2.Prove.Pins.Lit.pn_lit_meets hk

theorem pins_str_of (ro : Program) (I : PinsParts code) :
    ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.pn_str k →
      ConLecheX86.Prove.Pins.StrC16.pnStrC.Meets ConLecheX86.Prove.Pins.StrC16.D
        (Kraken.Labels.label! "pn_str") := by
  intro _ _ k hk
  obtain ⟨kps, hkps⟩ := HostOf.placed (ro := ro) I.ps_str
  exact ConLecheX86.F2.Prove.Pins.StrC16.pn_str_meets
    (ConLecheX86.F2.Prove.F1.PsStrC16.ps_str_meets hkps) hk

/-- `pn_sarr`, from `pn_str` above. -/
theorem pins_sarr_of (ro : Program) (I : PinsParts code) :
    ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.pn_sarr k →
      ConLecheX86.Prove.PinsC16.SArr.pnSArrC.Meets (ConLecheX86.Prove.Pins.StrC16.D + 16)
        (Kraken.Labels.label! "pn_sarr") := by
  intro _ _ k hk
  obtain ⟨ks, hks⟩ := HostOf.placed (ro := ro) I.pn_str
  exact ConLecheX86.F2.Prove.PinsC16.SArr.pn_sarr_meets (pins_str_of (ro := ro) I hks) hk

theorem pins_ref_of (ro : Program) (I : PinsParts code) :
    ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.pn_ref k →
      ∀ {d : Nat}, d < 2 ^ 64 →
        ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets (16 + d) (Kraken.Labels.label! "pn_ref") := by
  intro _ _ k hk d hd
  obtain ⟨kn, hkn⟩ := HostOf.placed (ro := ro) I.ps_nat
  obtain ⟨ka, hka⟩ := HostOf.placed (ro := ro) I.st_mk_nanon
  obtain ⟨kz, hkz⟩ := HostOf.placed (ro := ro) I.st_mk_lzero
  obtain ⟨kf, hkf⟩ := HostOf.placed (ro := ro) I.st_gen_fix
  have h := ConLecheX86.F2.Prove.Pins.Ref.pn_ref_meets (dN := d) (dA := d) (dZ := d)
    ((ConLecheX86.F2.Prove.F1.PsNat.ps_nat_meets hkn).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.F10.Mk0.st_mk_nanon_meets_full_f2 hka hkf).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets_full_f2 hkz hkf).mono_room (Nat.zero_le _) hd)
    hk
  simpa using h

theorem pins_idname_of (ro : Program) (I : PinsParts code) :
    ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.pn_idname k →
      ∀ {d : Nat}, ConLecheX86.Prove.Pins.StrC16.D ≤ d → d < 2 ^ 64 →
        ConLecheX86.F2.Prove.PinsC16.pnIdnameC.Meets (48 + d) (Kraken.Labels.label! "pn_idname") := by
  intro _ _ k hk d hdS hd
  obtain ⟨ks, hks⟩ := HostOf.placed (ro := ro) I.pn_str
  obtain ⟨ki, hki⟩ := HostOf.placed (ro := ro) I.st_intern_str
  obtain ⟨ka, hka⟩ := HostOf.placed (ro := ro) I.st_mk_nanon
  obtain ⟨kn, hkn⟩ := HostOf.placed (ro := ro) I.st_mk_nstr
  obtain ⟨kf, hkf⟩ := HostOf.placed (ro := ro) I.st_gen_fix
  obtain ⟨kv, hkv⟩ := HostOf.placed (ro := ro) I.st_gen_var
  have h := ConLecheX86.F2.Prove.PinsC16.Idname.pn_idname_meets (dS := d) (dI := d) (dA := d) (dN := d)
    ((pins_str_of (ro := ro) I hks).mono_room hdS hd)
    ((ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_str_meets_full_f2 hki hkv).mono_room
      (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.F10.Mk0.st_mk_nanon_meets_full_f2 hka hkf).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkNStr.st_mk_nstr_meets_full hkn hkf).mono_room (Nat.zero_le _) hd)
    hk
  simpa using h

theorem pins_entry_of (ro : Program) (I : PinsParts code) :
    ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.pn_entry k →
      ∀ {d : Nat}, 16 + ConLecheX86.Prove.Pins.StrC16.D ≤ d → d + 72 < 2 ^ 64 →
        ConLecheX86.F2.Prove.PinsC16.pnEntryC.Meets (8 + d + 56) (Kraken.Labels.label! "pn_entry") := by
  intro _ _ k hk d hd1 hd2
  have hd : d < 2 ^ 64 := by lia
  obtain ⟨kr, hkr⟩ := HostOf.placed (ro := ro) I.pn_ref
  obtain ⟨ks, hks⟩ := HostOf.placed (ro := ro) I.pn_str
  obtain ⟨kn, hkn⟩ := HostOf.placed (ro := ro) I.ps_nat
  obtain ⟨ki, hki⟩ := HostOf.placed (ro := ro) I.st_intern_str
  obtain ⟨kapp, hkapp⟩ := HostOf.placed (ro := ro) I.st_mk_app
  haveI := (HostOf.placed (ro := ro) I.st_app_far).elim fun _ hf => (HostOf.placed (ro := ro) I.inst_low).elim fun _ hl => ConLecheX86.F2.Prove.Store.MkApp.farOK_of_place hf hl
  obtain ⟨klam, hklam⟩ := HostOf.placed (ro := ro) I.st_mk_lam
  obtain ⟨kpi, hkpi⟩ := HostOf.placed (ro := ro) I.st_mk_pi
  obtain ⟨kbv, hkbv⟩ := HostOf.placed (ro := ro) I.st_mk_bvar
  obtain ⟨klsucc, hklsucc⟩ := HostOf.placed (ro := ro) I.st_mk_lsucc
  obtain ⟨klmax, hklmax⟩ := HostOf.placed (ro := ro) I.st_mk_lmax
  obtain ⟨klimax, hklimax⟩ := HostOf.placed (ro := ro) I.st_mk_limax
  obtain ⟨klparam, hklparam⟩ := HostOf.placed (ro := ro) I.st_mk_lparam
  obtain ⟨knstr, hknstr⟩ := HostOf.placed (ro := ro) I.st_mk_nstr
  obtain ⟨knnum, hknnum⟩ := HostOf.placed (ro := ro) I.st_mk_nnum
  obtain ⟨kllist, hkllist⟩ := HostOf.placed (ro := ro) I.st_mk_llist
  obtain ⟨ksort, hksort⟩ := HostOf.placed (ro := ro) I.st_mk_sort
  obtain ⟨kconst, hkconst⟩ := HostOf.placed (ro := ro) I.st_mk_const
  obtain ⟨kfvar, hkfvar⟩ := HostOf.placed (ro := ro) I.st_mk_fvar
  obtain ⟨knatlit, hknatlit⟩ := HostOf.placed (ro := ro) I.st_mk_natlit
  obtain ⟨kstrlit, hkstrlit⟩ := HostOf.placed (ro := ro) I.st_mk_strlit
  obtain ⟨kf, hkf⟩ := HostOf.placed (ro := ro) I.st_gen_fix
  obtain ⟨kv, hkv⟩ := HostOf.placed (ro := ro) I.st_gen_var
  obtain ⟨klet, hklet⟩ := HostOf.placed (ro := ro) I.st_mk_let
  obtain ⟨kproj, hkproj⟩ := HostOf.placed (ro := ro) I.st_mk_proj
  exact ConLecheX86.F2.Prove.PinsC16.Entry.pn_entry_meets hd2
    ((pins_ref_of (ro := ro) I hkr (d := 0) (by lia)).mono_room (by lia) hd)
    ((pins_str_of (ro := ro) I hks).mono_room (by lia) hd)
    ((ConLecheX86.F2.Prove.F1.PsNat.ps_nat_meets hkn).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_str_meets_full_f2 hki hkv).mono_room
      (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hkapp).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hklam).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hkpi).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hkbv).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets_full hklsucc hkf).mono_room
      (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets_full hklmax hkf).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets_full hklimax hkf).mono_room
      (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkLParam.st_mk_lparam_meets_full hklparam hkf).mono_room
      (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkNStr.st_mk_nstr_meets_full hknstr hkf).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkNNum.st_mk_nnum_meets_full hknnum hkf).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_full_f2 hkllist).mono_room
      (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hklet).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hkproj).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_d10 hksort hkf).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_d10 hkconst hkf).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 hkfvar hkf).mono_room (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.GenMk.st_mk_natlit_meets_d10 hknatlit hkf).mono_room
      (Nat.zero_le _) hd)
    ((ConLecheX86.F2.Prove.Store.GenMk.st_mk_strlit_meets_d10 hkstrlit hkf).mono_room
      (Nat.zero_le _) hd)
    hk

/-- `pn_blob`, from `pn_lit`, F1's `ps_nat`, `pn_entry` above and three makers. -/
theorem pins_blob_of (ro : Program) (I : PinsParts code) :
    ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.pn_blob k →
      ∀ {d : Nat}, 80 + ConLecheX86.Prove.Pins.StrC16.D ≤ d → d + 72 < 2 ^ 64 →
        ConLecheX86.F2.Prove.PinsC16.pnBlobC.Meets (48 + d) (Kraken.Labels.label! "pn_blob") := by
  intro _ _ k hk d hd1 hd2
  obtain ⟨kl, hkl⟩ := HostOf.placed (ro := ro) I.pn_lit
  obtain ⟨kn, hkn⟩ := HostOf.placed (ro := ro) I.ps_nat
  obtain ⟨ke, hke⟩ := HostOf.placed (ro := ro) I.pn_entry
  obtain ⟨kapp, hkapp⟩ := HostOf.placed (ro := ro) I.st_mk_app
  haveI := (HostOf.placed (ro := ro) I.st_app_far).elim fun _ hf => (HostOf.placed (ro := ro) I.inst_low).elim fun _ hl => ConLecheX86.F2.Prove.Store.MkApp.farOK_of_place hf hl
  obtain ⟨klam, hklam⟩ := HostOf.placed (ro := ro) I.st_mk_lam
  obtain ⟨kpi, hkpi⟩ := HostOf.placed (ro := ro) I.st_mk_pi
  have h := ConLecheX86.F2.Prove.PinsC16.Blob.pn_blob_meets (dL := d) (dN := d) (dE := d) (dM := d)
    ((pins_lit_of code ro hkl).mono_room (d' := d) (Nat.zero_le _) (by lia))
    ((ConLecheX86.F2.Prove.F1.PsNat.ps_nat_meets hkn).mono_room (d' := d) (Nat.zero_le _) (by lia))
    ((pins_entry_of (ro := ro) I hke (d := 16 + ConLecheX86.Prove.Pins.StrC16.D) (by lia)
      (by lia)).mono_room (d' := d) (by lia) (by lia))
    ((ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hkapp).mono_room (d' := d) (Nat.zero_le _) (by lia))
    ((ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hklam).mono_room (d' := d) (Nat.zero_le _) (by lia))
    ((ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hkpi).mono_room (d' := d) (Nat.zero_le _) (by lia)) hk
  simpa using h

/-- `pn_op`, from `pn_lit`, `pn_str`, `pn_blob` and `pn_idname`, all at the field's one reservation `d`. -/
theorem pins_op_of (ro : Program) (I : PinsParts code) :
    ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.pn_op k →
      ∀ {d : Nat}, 128 + ConLecheX86.Prove.Pins.StrC16.D ≤ d → d + 72 < 2 ^ 64 →
        ConLecheX86.F2.Prove.PinsC16.pnOpC.Meets (48 + d) (Kraken.Labels.label! "pn_op") := by
  intro _ _ k hk d hd1 hd2
  obtain ⟨kl, hkl⟩ := HostOf.placed (ro := ro) I.pn_lit
  obtain ⟨ks, hks⟩ := HostOf.placed (ro := ro) I.pn_str
  obtain ⟨kb, hkb⟩ := HostOf.placed (ro := ro) I.pn_blob
  obtain ⟨ki, hki⟩ := HostOf.placed (ro := ro) I.pn_idname
  have h := ConLecheX86.F2.Prove.PinsC16.Op.pn_op_meets (dL := d) (dS := d) (dB := d) (dI := d)
    ((pins_lit_of code ro hkl).mono_room (d' := d) (Nat.zero_le _) (by lia))
    ((pins_str_of (ro := ro) I hks).mono_room (d' := d) (by lia) (by lia))
    ((pins_blob_of (ro := ro) I hkb (d := 80 + ConLecheX86.Prove.Pins.StrC16.D) (by lia)
      (by lia)).mono_room (d' := d) (by lia) (by lia))
    ((pins_idname_of (ro := ro) I hki (d := ConLecheX86.Prove.Pins.StrC16.D) (by lia)
      (by lia)).mono_room (d' := d) (by lia) (by lia)) hk
  simpa using h

theorem pins_dump_of (ro : Program) (I : PinsParts code) :
    ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.pn_dump k →
      ∀ {d : Nat}, 176 + ConLecheX86.Prove.Pins.StrC16.D ≤ d → d + 72 < 2 ^ 64 →
        ConLecheX86.F2.Prove.PinsC16.pnDumpC.Meets (48 + d) (Kraken.Labels.label! "pn_dump") := by
  intro _ _ k hk d hd1 hd2
  obtain ⟨kl, hkl⟩ := HostOf.placed (ro := ro) I.pn_lit
  obtain ⟨ks, hks⟩ := HostOf.placed (ro := ro) I.pn_str
  obtain ⟨ka, hka⟩ := HostOf.placed (ro := ro) I.pn_sarr
  obtain ⟨ki, hki⟩ := HostOf.placed (ro := ro) I.st_intern_str
  obtain ⟨ko, hko⟩ := HostOf.placed (ro := ro) I.pn_op
  obtain ⟨kv, hkv⟩ := HostOf.placed (ro := ro) I.st_gen_var
  have h := ConLecheX86.F2.Prove.PinsC16.OpText.pn_dump_meets (dL := d) (dS := d) (dA := d) (dI := d)
      (dO := d)
    ((pins_lit_of code ro hkl).mono_room (d' := d) (Nat.zero_le _) (by lia))
    ((pins_str_of (ro := ro) I hks).mono_room (d' := d) (by lia) (by lia))
    ((pins_sarr_of (ro := ro) I hka).mono_room (d' := d) (by lia) (by lia))
    ((ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_str_meets_full_f2 hki hkv).mono_room (d' := d)
      (Nat.zero_le _) (by lia))
    ((pins_op_of (ro := ro) I hko (d := 128 + ConLecheX86.Prove.Pins.StrC16.D) (by lia)
      (by lia)).mono_room (d' := d) (by lia) (by lia)) hk
  simpa using h

end ConLecheX86.F2.Compose.ValuesC16
