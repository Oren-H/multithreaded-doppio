import ConLecheX86.M4b.Install
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.RecFireLv

namespace ConLecheX86.F2.Prove.F11.Blk.RecFireLv
open_if_ns ConLecheX86.Prove.F11.Blk.RecFireLv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

open ConLecheX86.Model ConLecheX86.Model.Ind

/-- **`recFire` never answers `.levels`.** -/
theorem recFire_ne_levels {σ : Type} [IndCtx σ] {p : BlockShape} {rc : RecShape} {s s' : σ}
    {lv : List Handle} (h : @recFireF2 σ _ p rc s = .ok (.levels lv, s')) : False := by
  unfold recFireF2 at h
  repeat' (first
    | (cases h; done)
    | (obtain ⟨_, _, -, h⟩ := ConLecheX86.Prove.F11.Blk.RecFireLv.amBind_ok_inv h)
    | (split at h))

end ConLecheX86.F2.Prove.F11.Blk.RecFireLv
