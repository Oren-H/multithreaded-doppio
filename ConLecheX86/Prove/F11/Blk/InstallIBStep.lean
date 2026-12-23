import ConLecheX86.Prove.F11.Blk.InstallIBFrame
import ConLecheX86.Prove.F11.Blk.InstallIBModel
import ConLecheX86.Compose.Bridge.Ovl

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.IIns

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)}

/-- **`PushOK` of an IND record from its liveness alone.** -/
theorem pushOK_ind_of_live {st : Store} (hwf : st.WF) {cv : CValH} {caps : IndCapsH}
    (h : G2.CInfoLive st (.indInfo cv caps)) : G2.PushOK st (.indInfo cv caps) := by
  obtain ⟨hcv, ha, hc⟩ := h
  obtain ⟨ht, hn, hp⟩ := ConLecheX86.Compose.Bridge.ovl_cv_of_live hwf hcv
  obtain ⟨hdn, hdp⟩ := ConLecheX86.Compose.Bridge.ovl_decs_of_live hcv
  exact ⟨⟨fun n hm => ConLecheX86.Compose.Bridge.ovl_isName_of_live (hc n hm),
      fun n hm => ConLecheX86.Compose.Bridge.ovl_isName_of_live (ha n hm)⟩, ht,
    ⟨hn, hp, trivial⟩, hdn, hdp, (fun _ _ _ hd => nomatch hd), fun _ _ _ _ _ hd => nomatch hd⟩

end ConLecheX86.Prove.F11.Blk.IIns
