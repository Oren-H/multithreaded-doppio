import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## A recursor's handles -/

/-- `RcLive` (the recursor's type and its rules' right-hand sides) carries over to an extension. -/
theorem RcLive.ext {st st' : Store} {rc : RecShape} (hx : st.Ext st') (h : RcLive st rc) :
    RcLive st' rc :=
  ⟨F7.LiveE.ext hx h.1, fun r hr => F7.LiveE.ext hx (h.2 r hr)⟩

end ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## The group-2 view of the block's handles -/

/-- A constant's common data (name a node that decodes, type an expression, level parameters names) carries
over to an extension. -/
theorem CVLiveN.ext {st st' : Store} {cv : CValH} (hx : st.Ext st') (h : CVLiveN st cv) :
    CVLiveN st' cv :=
  ⟨CVLive.ext hx h.1, Leaf.LiveNm.ext hx h.2.1, fun n hn => Leaf.LiveNm.ext hx (h.2.2 n hn)⟩

/-- `G2.ShapeLive` carries over to an extension. -/
theorem ShapeLive.ext {st st' : Store} {p : BlockShape} (hx : st.Ext st') (h : ShapeLive st p) :
    ShapeLive st' p := by
  obtain ⟨hm, hs, hl⟩ := h
  refine ⟨fun ms hms => ?_, Leaf.LiveL.ext hx hs, fun n hn => Leaf.LiveNm.ext hx (hl n hn)⟩
  obtain ⟨h1, h2, h3⟩ := hm ms hms
  exact ⟨CVLiveN.ext hx h1, F7.LiveE.ext hx h2, fun c hc => CVLiveN.ext hx (h3 c hc)⟩

end ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## The drivers' view of the block's handles -/

/-- `Drv.ShapeLive` carries over to an extension. Its last conjunct is the raw `viewL?` fact (not `Leaf.LiveL`
by name), so it is transported by `Store.Ext.viewL?` directly, as `Leaf.LiveL.ext` does. -/
theorem ShapeLive.ext {st st' : Store} {p : BlockShape} (hx : st.Ext st') (h : ShapeLive st p) :
    ShapeLive st' p := by
  obtain ⟨hm, hr, hs⟩ := h
  refine ⟨fun ms hms => ?_, fun rc hrc => F7.LiveE.ext hx (hr rc hrc), ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hm ms hms
    exact ⟨F7.LiveE.ext hx h1, F7.LiveE.ext hx h2, fun c hc => F7.LiveE.ext hx (h3 c hc)⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    rw [hx.viewL? hv]
    rfl

end ConLecheX86.F2.Prove.F11.Drv

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

theorem Stands.ext {T : TierI} {a : IArgs T RbA} {st st' : Store} {p : BlockShape}
    {hdr mw cw rw : List (BitVec 64)} {rt' : BitVec 64}
    (h : Stands T a st p hdr mw cw rw rt') (hx : st.Ext st') :
    Stands T a st' p hdr mw cw rw rt' where
  layout := h.layout
  shape := h.shape
  drv := h.drv
  tgt := h.tgt
  rsf := h.rsf
  live :=
    ⟨G2.ShapeLive.ext hx h.live.1, Drv.ShapeLive.ext hx h.live.2.1,
      fun rc hrc => RcLive.ext hx (h.live.2.2 rc hrc)⟩
  blk := h.blk
  hlps := h.hlps
  ctor0 := h.ctor0
  mlps := h.mlps
  cs := h.cs
  csl := h.csl
  room := h.room
  plv := by
    obtain ⟨us, hl, hq, hv⟩ := h.plv
    exact ⟨us, hl, fun q hq' => hx.node? (hq q hq'), hx.node? hv⟩
  cvr := fun rc hrc => G2.CVLiveN.ext hx (h.cvr rc hrc)

end ConLecheX86.F2.Prove.F11.Blk.RbTail
