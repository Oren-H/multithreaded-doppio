import ConLecheX86.F2.Compose.PinsF2MHsx
import ConLecheX86.F2.Compose.ValuePreludeText

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK)
open ConLecheX86.F2.Entries (RegionCell SupportedIn)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_pt64 word_in)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw RwApart)

namespace ConLecheX86.F2.Compose.PinsM.Hsx

theorem hsx_of [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (k0 k1 : Nat) (a : CallArgs) (hB : BootOK a)
    (hnm : ∀ x b, (x - (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).ids.nm.base).toNat <
      4 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cIdmap →
      RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a x (.rw b))
    (hlv : ∀ x b, (x - (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).ids.lv.base).toNat <
      4 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cIdmap →
      RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a x (.rw b))
    (hex : ∀ x b, (x - (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).ids.ex.base).toNat <
      4 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cIdmap →
      RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a x (.rw b))
    (hhb : ∀ x b, (x - (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).hi.hb).toNat <
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).hi.area.length →
      RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a x (.rw b))
    (hdeps : ∀ x b, (x - ConLecheX86.Prove.F10.HoistC16.depsA).toNat < 120 →
      RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a x (.ro b)) :
    ∀ g, ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
        ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      Supp (RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a)
        (ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
          g.ids g.hi) := by
  intro g hf
  obtain ⟨-, -, -, -, -, -, -, ⟨_, himg⟩, -, -, -, -, hia, -, -, -, -, -, -, hik, hk⟩ := hf
  have hcap : g.ids.cap + g.ids.xl ≤ 2 ^ 32 := himg.room.le
  have hlvL : g.ids.lv.cells.length = g.ids.cap := himg.room.lv
  have hxmL : g.ids.exm.length = g.ids.xl := himg.masks.len.1
  have hnmW : (ConLecheX86.F2.Compose.FrPostM.HalfMT.whole g.ids).nm.cells.length = g.ids.cap + g.ids.xl := himg.room.nm
  have hexW : (ConLecheX86.F2.Compose.FrPostM.HalfMT.whole g.ids).ex.cells.length = g.ids.cap + g.ids.xl := himg.room.ex
  have hlvW : (ConLecheX86.F2.Compose.FrPostM.HalfMT.whole g.ids).lv.cells.length = g.ids.cap + g.ids.xl := by
    show (g.ids.lv.cells ++ g.ids.exm).length = _
    rw [List.length_append, hlvL, hxmL]
  have hc := hik.places.trans (ConLecheX86.F2.Compose.Bridge.FrPreIdsM.places0 (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM_ok _ _) (Wof a))
  rw [show ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a) g.ids g.hi =
      ConLecheX86.F2.Compose.FrPostM.HalfMT.XTo ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a) (ConLecheX86.F2.Compose.FrPostM.HalfMT.whole g.ids) g.hi from
    ConLecheX86.F2.Compose.FrPostM.HalfMT.xt_whole hlvL hxmL fun h => (hia.off h).1]
  unfold ConLecheX86.F2.Compose.FrPostM.HalfMT.XTo
  refine supp_sepConj (supp_words32 _ _ (by omega) fun x b hx => hnm x b ?_)
    (supp_sepConj (supp_words32 _ _ (by omega) fun x b hx => hlv x b ?_)
      (supp_sepConj (supp_words32 _ _ (by omega) fun x b hx => hex x b ?_) ?_))
  · rw [hnmW, hc] at hx; rw [← hik.nm]; exact hx
  · rw [hlvW, hc] at hx; rw [← hik.lv]; exact hx
  · rw [hexW, hc] at hx; rw [← hik.ex]; exact hx
  show Supp _ (ConLecheX86.Prove.F10.HoistC16.HCells (Wof a) g.hi)
  unfold ConLecheX86.Prove.F10.HoistC16.HCells
  refine supp_sepConj (supp_pt64 _ _ (word_rgKw hB 1608 (by omega) (by omega)))
    (supp_sepConj (supp_pt64 _ _ (word_rgKw hB 2160 (by omega) (by omega)))
      (supp_sepConj (supp_bytes _ _ fun x b hx => hhb x b ?_)
        (supp_bytesRO _ _ (by rw [depsBytes_length16]; omega) fun x b hx => hdeps x b ?_)))
  · rw [hk.1, hk.2.1] at hx; exact hx
  · rw [depsBytes_length16] at hx; exact hx

end ConLecheX86.F2.Compose.PinsM.Hsx
