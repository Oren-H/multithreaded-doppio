import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.PinsF2MHsx
import ConLecheX86.F2.Compose.Values.FrPreH
import ConLecheX86.F2.Tables.FrAccImage
import ConLecheX86.F2.Tables.PinTabsImage
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsRo
import ConLecheX86.Prove.PinsC16.Spec
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.Tabs
import ConLecheX86.Prove.F1.PsStrSpec
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F10.HoistSpecC16

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj toNat_eq_add_sub)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytesRO)
open ConLecheX86.F2.Compose.Bridge.FrAccBiRo (dirLen)
open ConLecheX86.F2.Tables.FrAccImage (imageSet_at_label)
open ConLecheX86.F2.Prove.F9.RoChunks (rodata_length rodata_data lab_cls)

namespace ConLecheX86.F2.Compose.PinsM.HostTie

/-- **Bytes in the image are read-only cells of `RgKw`**: a run of `m` bytes from `p` in `ImageSet`. -/
theorem rgKw_ro_of_img [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {p : BitVec 64} {m : Nat}
    (h : ∀ j, j < m → ConLecheX86.Check.V2.ImageSet code ro k0 k1 ((p.toNat + j) % 2 ^ 64)) :
    ∀ x b, (x - p).toNat < m → RgKw code ro k0 k1 a x (.ro b) := by
  intro x b hx
  have hi : ConLecheX86.Check.V2.ImageSet code ro k0 k1 x.toNat := by
    rw [toNat_eq_add_sub x p]
    exact h _ hx
  exact ⟨Or.inr hi, trivial⟩

set_option maxRecDepth 1000000 in
/-- The 120 directives after `pr_hoist__deps` hold 120 bytes (pure data). -/
theorem deps_len120 :
    120 ≤ (((ConLecheX86.Text.Version14.rodata.drop 4893).take 120).map dirLen).sum := by
  decide +kernel

section Img

variable [XHost] {k0 k1 : Nat}

theorem deps_img (hr : Code ConLecheX86.Text.Version14.rodata k1) :
    ∀ j, j < 120 → ConLecheX86.Check.V2.ImageSet ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1
      ((ConLecheX86.Prove.F10.HoistC16.depsA.toNat + j) % 2 ^ 64) := by
  intro j hj
  exact imageSet_at_label (n := 120) hr rodata_data
    ConLecheX86.F2.Compose.Bridge.FrPreHcellsRo.deps_at (by have := rodata_length; omega) deps_len120 j hj

theorem cls_img (hr : Code ConLecheX86.Text.Version14.rodata k1) :
    ∀ j, j < 512 → ConLecheX86.Check.V2.ImageSet ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1
      ((ConLecheX86.Prove.F1.PsStr.clsAddr.toNat + j) % 2 ^ 64) := by
  intro j hj
  exact imageSet_at_label (n := 512) hr rodata_data lab_cls (by have := rodata_length; omega)
    ConLecheX86.F2.Tables.FrAccImage.cls_len j hj

theorem pinTabs_runs (hr : Code ConLecheX86.Text.Version14.rodata k1) :
    ∀ r ∈ ConLecheX86.Compose.FrPost.pinTabRuns, ∀ j, j < r.2 →
      ConLecheX86.Check.V2.ImageSet ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1
        ((r.1.toNat + j) % 2 ^ 64) := by
  intro r hr' j hj
  exact ConLecheX86.F2.Tables.PinTabsImage.pinTabs_img hr r hr' j hj

end Img

theorem hdeps_of_code : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (k0 k1 : Nat), Code ConLecheX86.Text.Version14.code k0 → Code ConLecheX86.Text.Version14.rodata k1 → ∀ (a : CallArgs),
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
    ∀ x b, (x - ConLecheX86.Prove.F10.HoistC16.depsA).toNat < 120 →
      ConLecheX86.F2.Compose.PinsM.Keep.RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a x (.ro b) := by
  intro _ _ k0 k1 _ hr a _ x b hx
  exact rgKw_ro_of_img (deps_img hr) x b hx

section Supp

variable [XHost] {k0 k1 : Nat} {a : CallArgs}

theorem supp_ro_img {p : BitVec 64} {bs : List (BitVec 8)} (hl : bs.length ≤ 2 ^ 64)
    (h : ∀ j, j < bs.length → ConLecheX86.Check.V2.ImageSet ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata
      k0 k1 ((p.toNat + j) % 2 ^ 64)) :
    Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a) (p ↦ᵣ bs) :=
  supp_bytesRO _ _ hl (rgKw_ro_of_img h)

/-- **`clsAddr ↦ᵣ clsBytes` is supported in the call's region**. -/
theorem supp_cls (hr : Code ConLecheX86.Text.Version14.rodata k1) :
    Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a)
      (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) :=
  supp_ro_img (by rw [ConLecheX86.Prove.F1.PsStr.clsBytes_length]; decide) (by
    rw [ConLecheX86.Prove.F1.PsStr.clsBytes_length]
    exact cls_img hr)

/-- One table of `pinTabRuns` at its bytes is supported. -/
theorem supp_tab (hr : Code ConLecheX86.Text.Version14.rodata k1) {p : BitVec 64} {n : Nat}
    (hm : (p, n) ∈ ConLecheX86.Compose.FrPost.pinTabRuns) {bs : List (BitVec 8)} (hl : bs.length = n)
    (hn : n ≤ 2 ^ 64) :
    Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a) (p ↦ᵣ bs) :=
  supp_ro_img (by rw [hl]; exact hn) (by
    rw [hl]
    exact pinTabs_runs hr (p, n) hm)

/-- **`PinsC16.PinTabs` is supported in the call's region**. -/
theorem supp_pinTabsC16 (hr : Code ConLecheX86.Text.Version14.rodata k1) :
    Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a) ConLecheX86.Prove.PinsC16.PinTabs := by
  unfold ConLecheX86.Prove.PinsC16.PinTabs
  refine supp_sepConj (supp_tab hr (by simp [ConLecheX86.Compose.FrPost.pinTabRuns])
    ConLecheX86.Prove.Pins.Tabs.dumpLits_length (by decide)) ?_
  refine supp_sepConj (supp_tab hr (by simp [ConLecheX86.Compose.FrPost.pinTabRuns])
    ConLecheX86.Prove.Pins.Tabs.opHoff_length (by decide)) ?_
  refine supp_sepConj (supp_tab hr (by simp [ConLecheX86.Compose.FrPost.pinTabRuns])
    ConLecheX86.Prove.Pins.Tabs.opHlen_length (by decide)) ?_
  refine supp_sepConj (supp_tab hr (by simp [ConLecheX86.Compose.FrPost.pinTabRuns])
    ConLecheX86.Prove.Pins.Tabs.opField_length (by decide)) ?_
  refine supp_sepConj (supp_tab hr (by simp [ConLecheX86.Compose.FrPost.pinTabRuns])
    ConLecheX86.Prove.Pins.Tabs.opLits_length (by decide)) ?_
  refine supp_sepConj (supp_tab hr (by simp [ConLecheX86.Compose.FrPost.pinTabRuns])
    ConLecheX86.Prove.Pins.Tabs.blobLits_length (by decide)) ?_
  exact supp_tab hr (by simp [ConLecheX86.Compose.FrPost.pinTabRuns])
    ConLecheX86.Prove.Pins.Tabs.idnameCls_length (by decide)

end Supp

end ConLecheX86.F2.Compose.PinsM.HostTie
