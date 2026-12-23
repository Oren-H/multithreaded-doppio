import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Bridge.FrAccBiRo
import ConLecheX86.F2.Prove.F9.RoChunks113
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.Prove.F10.FrMainC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open X86WP (XHost)
open ConLecheX86.Engine (xhostOf)
open ConLecheX86.F2.Compose.Bridge.FrAccBiRo (dirLen runBytes_length split_label rdOK_at_label)
open ConLecheX86.F2.Prove.F9.RoChunks (rodata_length rodata_data lab_nil lab_keys lab_desc lab_binfo lab_hstr lab_hreg lab_type lab_ctor lab_rec lab_rule lab_ind lab_cls)

namespace ConLecheX86.F2.Tables.FrAccImage

open ConLecheX86.Text.Version14 (rodata)

/-- **The first `n` bytes of a run of the `.rodata` are in the text's image**. -/
theorem imageSet_run [Host] {code ro : Program} {k0 k1 : Nat} (hro : Code ro k1)
    (hdata : ∀ d ∈ ro, isInstrDir d = false) {pre run post : Program} (hsplit : ro = pre ++ run ++ post) {n : Nat}
    (hn : n ≤ (runBytes (fun i => Host.addrOf (k1 + i)) run pre.length).length) :
    ∀ m, m < n → ConLecheX86.Check.V2.ImageSet code ro k0 k1
      (((Host.addrOf (k1 + pre.length)).toBitVec.toNat + m) % 2 ^ 64) := by
  intro m hm
  have hb := backToBack_ro hro hdata pre.length hsplit rfl
  obtain ⟨i, d, hi, i', hi', he⟩ := runBytes_cover _ run pre.length hb m (by omega)
  have hro' : ro[pre.length + i]? = some d := by
    rw [hsplit, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        rcases Nat.lt_or_ge i run.length with h | h
        · exact h
        · simp [List.getElem?_eq_none h] at hi), hi]
  exact Or.inr ⟨pre.length + i, d, hro', i', hi', he⟩

/-- **A label of the `.rodata` and the `n` directives after it are in the text's image** for `m` bytes, `m` at
most their summed widths. -/
theorem imageSet_at_label [Host] {code : Program} {k0 k1 : Nat}
    (hro : Code rodata k1) (hdata : ∀ d ∈ rodata, isInstrDir d = false) {i n m : Nat} {l : Kraken.Label}
    (hat : rodata[i]? = some (.label l)) (hlen : i + 1 + n ≤ rodata.length)
    (hm : m ≤ (((rodata.drop (i + 1)).take n).map dirLen).sum) :
    ∀ j, j < m → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
      (((Kraken.Labels.label! l).toBitVec.toNat + j) % 2 ^ 64) := by
  have hs := split_label hat hlen
  have hlab : Kraken.Labels.label! l = Host.addrOf (k1 + (rodata.take i).length) :=
    label_ro (ro := rodata) (k1 := k1) (pre := rodata.take i)
      (rest := (rodata.drop (i + 1)).take n ++ rodata.drop (i + 1 + n)) (l := l) hro (by
        conv => lhs; rw [hs]
        simp only [List.append_assoc, List.cons_append])
  have h := imageSet_run (code := code) (k0 := k0) hro hdata hs (n := m) (by
    rw [runBytes_length, List.map_cons]
    simp only [dirLen, List.sum_cons, Nat.zero_add]
    exact hm)
  rw [hlab]
  exact h

set_option maxRecDepth 1000000 in
theorem keys_len : 864 ≤ (((rodata.drop 3070).take 162).map dirLen).sum := by decide +kernel
set_option maxRecDepth 1000000 in
theorem desc_len : 1664 ≤ (((rodata.drop 3233).take 324).map dirLen).sum := by decide +kernel
set_option maxRecDepth 1000000 in
theorem binfo_len : 128 ≤ (((rodata.drop 3558).take 16).map dirLen).sum := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hstr_len : 64 ≤ (((rodata.drop 3575).take 8).map dirLen).sum := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hreg_len : 32 ≤ (((rodata.drop 3584).take 4).map dirLen).sum := by decide +kernel
set_option maxRecDepth 1000000 in
theorem type_len :
    8 * (ConLecheX86.Prove.F1.Desc.descWords 1).length ≤ (((rodata.drop 3589).take 132).map dirLen).sum := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem ctor_len :
    8 * (ConLecheX86.Prove.F1.Desc.descWords 2).length ≤ (((rodata.drop 3722).take 68).map dirLen).sum := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem rec_len :
    8 * (ConLecheX86.Prove.F1.Desc.descWords 3).length ≤ (((rodata.drop 3791).take 92).map dirLen).sum := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem rule_len :
    8 * (ConLecheX86.Prove.F1.Desc.descWords 4).length ≤ (((rodata.drop 3884).take 28).map dirLen).sum := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem ind_len :
    8 * (ConLecheX86.Prove.F1.Desc.descWords 5).length ≤ (((rodata.drop 3913).take 44).map dirLen).sum := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem cls_len : 512 ≤ (((rodata.drop 5014).take 512).map dirLen).sum := by decide +kernel
set_option maxRecDepth 1000000 in
theorem nil_len : 16 ≤ (((rodata.drop 3053).take 16).map dirLen).sum := by decide +kernel
set_option maxRecDepth 1000000 in
theorem pre_len :
    ConLecheX86.F2.Compose.Value.prelude3.length ≤
      (((rodata.drop (ConLecheX86.F2.Compose.Value.preIdx + 1)).take 1996).map dirLen).sum := by
  rw [ConLecheX86.F2.Compose.Value.prelude3_length]
  decide +kernel
set_option maxRecDepth 1000000 in
theorem preLen_len :
    8 ≤ (((rodata.drop (ConLecheX86.F2.Compose.Value.preIdx - 2 + 1)).take 1).map dirLen).sum := by
  decide +kernel

theorem preIdx_room : ConLecheX86.F2.Compose.Value.preIdx + 1 + 1996 ≤ rodata.length := by
  exact Nat.le_trans (by decide) rodata_length

theorem preLenIdx_room : ConLecheX86.F2.Compose.Value.preIdx - 2 + 1 + 1 ≤ rodata.length := by
  exact Nat.le_trans (by decide) rodata_length

section Six

variable [Host] {code : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData} (hro : Code rodata k1)
include hro

theorem tabAcc_xh : @ConLecheX86.Prove.F1.PgTables.TabAcc (xhostOf code rodata k0 k1 a t) := by
  unfold ConLecheX86.Prove.F1.PgTables.TabAcc
  exact ⟨rdOK_at_label (n := 162) hro rodata_data lab_keys (by have := rodata_length; omega) keys_len,
    rdOK_at_label (n := 324) hro rodata_data lab_desc (by have := rodata_length; omega) desc_len,
    rdOK_at_label (n := 16) hro rodata_data lab_binfo (by have := rodata_length; omega) binfo_len,
    rdOK_at_label (n := 8) hro rodata_data lab_hstr (by have := rodata_length; omega) hstr_len,
    rdOK_at_label (n := 4) hro rodata_data lab_hreg (by have := rodata_length; omega) hreg_len⟩

theorem descAcc_xh : @ConLecheX86.Prove.F1.Desc.DescAcc (xhostOf code rodata k0 k1 a t) := by
  unfold ConLecheX86.Prove.F1.Desc.DescAcc
  exact ⟨rdOK_at_label (n := 132) hro rodata_data lab_type (by have := rodata_length; omega) type_len,
    rdOK_at_label (n := 68) hro rodata_data lab_ctor (by have := rodata_length; omega) ctor_len,
    rdOK_at_label (n := 92) hro rodata_data lab_rec (by have := rodata_length; omega) rec_len,
    rdOK_at_label (n := 28) hro rodata_data lab_rule (by have := rodata_length; omega) rule_len,
    rdOK_at_label (n := 44) hro rodata_data lab_ind (by have := rodata_length; omega) ind_len⟩

theorem cls_rdOK_xh :
    @RdOK (xhostOf code rodata k0 k1 a t) (@ConLecheX86.Prove.F1.PsStr.clsAddr (xhostOf code rodata k0 k1 a t))
      512 :=
  rdOK_at_label (n := 512) hro rodata_data lab_cls (by have := rodata_length; omega) cls_len

/-- **`h_nil`**: the 16 bytes at `pf_nat__nil` are in the text's image. -/
theorem nil_img : ∀ j, j < 16 → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
    (((Kraken.Labels.label! "pf_nat__nil").toBitVec.toNat + j) % 2 ^ 64) :=
  imageSet_at_label (n := 16) hro rodata_data lab_nil (by have := rodata_length; omega) nil_len

/-- **`h_pre`** at `preB := Value.prelude3`: the prelude's bytes at `fr_main__prelude_text` are in the image. -/
theorem pre_img : ∀ j, j < ConLecheX86.F2.Compose.Value.prelude3.length → ConLecheX86.Check.V2.ImageSet code rodata
    k0 k1 (((Kraken.Labels.label! "fr_main__prelude_text").toBitVec.toNat + j) % 2 ^ 64) :=
  imageSet_at_label (n := 1996) hro rodata_data ConLecheX86.F2.Compose.Value.rodata_preIdx preIdx_room pre_len

/-- **`h_preLen`**: the 8 bytes at `fr_main__prelude_len` are in the text's image. -/
theorem preLen_img : ∀ j, j < 8 → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
    (((Kraken.Labels.label! "fr_main__prelude_len").toBitVec.toNat + j) % 2 ^ 64) :=
  imageSet_at_label (n := 1) hro rodata_data ConLecheX86.F2.Compose.Value.rodata_preLen.1 preLenIdx_room preLen_len

end Six

theorem image_facts_of_hX [Host] {code : Program} {k0 k1 : Nat} {a₀ : CallArgs} {t₀ : MachineData}
    (hro : Code rodata k1) [inst : XHost] (hX : inst = xhostOf code rodata k0 k1 a₀ t₀) :
    ConLecheX86.Prove.F1.PgTables.TabAcc ∧ ConLecheX86.Prove.F1.Desc.DescAcc ∧
      RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512 ∧
      (∀ j, j < 16 → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
        ((ConLecheX86.Prove.F1.PfNat.nilAddr.toNat + j) % 2 ^ 64)) ∧
      (∀ j, j < ConLecheX86.F2.Compose.Value.prelude3.length → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
        ((ConLecheX86.Prove.F10.FrMain.preA.toNat + j) % 2 ^ 64)) ∧
      (∀ j, j < 8 → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
        ((ConLecheX86.Prove.F10.FrMain.preLenA.toNat + j) % 2 ^ 64)) := by
  subst hX
  exact ⟨tabAcc_xh hro, descAcc_xh hro, cls_rdOK_xh hro, nil_img hro, pre_img hro, preLen_img hro⟩

end ConLecheX86.F2.Tables.FrAccImage
