import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.Blk.InstallOvl

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Compose.Values.IndOutOvl

variable [XHost]

theorem ovl_crecV (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) :
    ∀ (fe : EnvV) (cs : List CInfoH) (im im' : ConLecheX86.F2.Prove.F7.KImg T.V) (σ σ' : RState) (j0 : Nat),
      ConLecheX86.F2.Prove.F7.KRep T.V fe im σ →
      ConLecheX86.F2.Prove.F7.KRep T.V (EnvV.pushAll cs fe) im' σ' →
      fe.ovl.length = j0 → (ConLecheX86.F2.Prove.F11.Iota.crecV T L).ovl im'.env j0 cs := by
  intro fe cs _ im' _ σ' j0 _ h2 hj
  subst hj
  have h := L.ok _ _ _ _ h2.2.2.1
  have hl := h.ovl_len
  rw [ConLecheX86.Prove.F11.Blk.iovl_pushAll_ovl, List.length_append, List.length_reverse] at hl
  refine ⟨by omega, fun j hj => h.ovl _ _ ?_⟩
  rw [ConLecheX86.Prove.F11.Blk.iovl_pushAll_ovl, List.reverse_append, List.reverse_reverse,
    List.getElem?_append_right (by rw [List.length_reverse]; omega), List.length_reverse,
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]

/-- **`IndOut.ovl` at `IndOut`'s tier**, the field's text with `CV := crecV (Drv.tierE ..) L`. -/
theorem ovl_tierE (W : ConLecheX86.F2.Prove.F7.KView) (Kn : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK Kn I.checkConstantVal false)
    (hN : ∀ S B x, X86WP.Heap.SepProp.NoRO
      (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V) :
    ∀ (fe : EnvV) (cs : List CInfoH)
      (im im' : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V)
      (σ σ' : RState) (j0 : Nat),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V fe im σ →
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V (EnvV.pushAll cs fe) im' σ' →
      fe.ovl.length = j0 →
        (ConLecheX86.F2.Prove.F11.Iota.crecV (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) L).ovl im'.env j0 cs :=
  ovl_crecV (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) L

end ConLecheX86.F2.Compose.Values.IndOutOvl
