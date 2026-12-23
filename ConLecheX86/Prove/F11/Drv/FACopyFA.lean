import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Iota.FlagsAtForms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv

variable [XHost]

omit [XHost] in
theorem inRO_mono {R R' : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hsub : ∀ c ∈ R, c ∈ R')
    (h : InRO R a rec) : InRO R' a rec := by
  obtain ⟨c, hc, o, h1⟩ := h
  exact ⟨c, hsub c hc, o, h1⟩

/-- **`faView` survives the copy**: `FACopy` at `ib_flags_at`'s SHAPE view. -/
theorem faCopy_faView : FACopy Iota.FlagsAt.Forms.faView := by
  intro R R' b pa a1 p0 hdr0 hdr1 s ip hsub hco _hsr hin0 hl0 hin1 hl1 hw hlo2 _hs hhi3 hb1 hbits hfa
  obtain ⟨hdr, mw, cw, hih, him, hic, hv⟩ := hfa
  have he : hdr = hdr0 := hco _ _ _ hih hin0 (by rw [hv.hlen, hl0]; rfl)
  subst he
  refine ⟨hdr1, mw, cw, hin1, ?_, ?_, ?_⟩
  · show InRO R' (hdr1.getD 6 0#64) mw
    rw [hw 6 (by decide) (by decide)]; exact inRO_mono hsub him
  · show InRO R' (hdr1.getD 7 0#64) cw
    rw [hw 7 (by decide) (by decide)]; exact inRO_mono hsub hic
  · refine ⟨?_, ?_, ?_, ?_, ?_, hv.nidx, hv.nctors, hv.flags, hv.nf⟩
    · rw [hl1]; rfl
    · have h0 : lo32 hdr1 0 = lo32 hdr 0 := by simp only [lo32, hw 0 (by decide) (by decide)]
      show (lo32 hdr1 0).toNat = p0.k
      rw [h0]; exact hv.k
    · show (lo32 hdr1 3).getLsbD 0 = p0.large
      rw [hbits 0 (by decide)]; exact hv.large
    · exact hb1
    · show (lo32 hdr1 3).getLsbD 2 = p0.flags.isSome
      rw [hbits 2 (by decide)]; exact hv.hasFlags

end ConLecheX86.Prove.F11.Drv
