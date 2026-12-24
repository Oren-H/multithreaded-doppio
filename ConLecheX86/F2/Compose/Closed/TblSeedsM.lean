import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.NestState.TblKeep
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Compose.Closed.PartCallees
import ConLecheX86.F2.Compose.Closed.SeedsC3M
import ConLecheX86.F2.Compose.Closed.NestShareHwfM
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.NestState.TblKeepText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.TblSeedsM

section Mono

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

theorem ibKWC_mono_need_f2 {α β : Type} (sig : ConLecheX86.Prove.F11.ISig α β) (wpre : α → SepProp)
    (m) (wargs) {n : Nat} (hle : sig.need ≤ n) {l : Int64}
    (h : (ConLecheX86.F2.Prove.F11.ibKWC T sig wpre m wargs).Meets 0 l) :
    (ConLecheX86.F2.Prove.F11.ibKWC T { sig with need := n } wpre m wargs).Meets 0 l := by
  refine X86WP.Mech.Contract.Meets.refine h ?_
  intro y t mm R hargs hacc _hm
  obtain ⟨hib, hw⟩ := hargs
  refine ⟨y, SepProp.emp, ?_, ?_, hacc, ?_, ?_, ?_⟩
  · simp only [ConLecheX86.F2.Prove.F11.ibKWC, ConLecheX86.F2.Prove.F11.ibWC, ConLecheX86.F2.Prove.F11.ibC,
      sepConj_emp]
    exact Entails.refl _
  · obtain ⟨h14, h15, hregs, hrep, hphi, hslack, hneed, hroom⟩ := hib
    have hn : ({ sig with need := n } : ConLecheX86.Prove.F11.ISig α β).need = n := rfl
    exact ⟨⟨h14, h15, hregs, hrep, hphi, hslack, by omega, hroom⟩, hw⟩
  · intro s
    simp only [ConLecheX86.F2.Prove.F11.ibKWC, ConLecheX86.F2.Prove.F11.ibWC, ConLecheX86.F2.Prove.F11.ibC,
      sepConj_emp]
    exact Entails.refl _
  · intro s hr; exact hr
  · intro a s he; exact he

theorem nckC_mono_need_f2 {nd nd' : Nat} (hle : nd ≤ nd') {l : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Nest.nckC T nd).Meets 0 l) :
    (ConLecheX86.F2.Prove.F11.Nest.nckC T nd').Meets 0 l := by
  have hb : ConLecheX86.Prove.F11.Nest.nkSig nd' = { ConLecheX86.Prove.F11.Nest.nkSig nd with need := nd' } := rfl
  simp only [ConLecheX86.F2.Prove.F11.Nest.nckC, hb]
  exact ibKWC_mono_need_f2 T (ConLecheX86.Prove.F11.Nest.nkSig nd) _ _ _
    (by simp only [ConLecheX86.Prove.F11.Nest.nkSig]; omega) h

end Mono

theorem tbl_keep_c3M {ro : Program} :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro] (T : ConLecheX86.F2.Prove.F11.TierI),
      (ConLecheX86.F2.Prove.F11.NestSt.tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl") := by
  intro _ _ T
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest1_ib_nest_state
  exact ConLecheX86.F2.Prove.F11.NestSt.Tbl.ib_nest_tbl_meets_keep_text hk
    (ConLecheX86.F2.Compose.Closed.PartCallees.ib_alloc_closed_c3 (ro := ro)) T

theorem walkFuelK_nest_tierOfM {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) :
    (ConLecheX86.F2.Prove.F11.NestN.walkFuelK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
      (Kraken.Labels.label! "ib_walk_fuel") :=
  ConLecheX86.F2.Compose.Bridge.B70.rmC_reindex _ _ _ _
    (fun x : ConLecheX86.Prove.F11.NestN.WFA => (⟨x.e⟩ : ConLecheX86.Prove.F11.E1))
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ => rfl) (fun _ h => h) (Nat.le_refl _) (fun _ _ _ => rfl)
    (ConLecheX86.F2.Compose.Closed.NestShareHwfM.walkFuelK_tierOfM (ro := ro) M V)

theorem seeds_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (nK : Nat),
      nK ≤ 1024 →
      (∀ mode, (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode
        1024).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type")) →
      (ConLecheX86.F2.Prove.F11.Nest.nckC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nK).Meets 0
        (Kraken.Labels.label! "ib_nest_cont_key") →
      (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_seeds") := by
  intro _ _ nK hnK hit hck
  exact ConLecheX86.F2.Compose.Closed.SeedsC3M.ib_nest_seeds_closed_c3M M V
    (walkFuelK_nest_tierOfM (ro := ConLecheX86.Text.Version26.rodata) M V) hit
    (nckC_mono_need_f2 _ hnK hck)

end ConLecheX86.F2.Compose.Closed.TblSeedsM
