import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Blk.TailLpsBridge2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 RO InRO LpsIn TierI IArgs RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

set_option linter.unusedSectionVars false

/-! ## Runs of the chunks -/

/-- A whole chunk is a run of the chunks. -/
theorem gsh_inRO_chunk {R : RO} {a : BitVec 64} {ws : List (BitVec 64)} (h : (a, ws) ∈ R) : InRO R a ws :=
  ⟨(a, ws), h, 0, by simp, by simp, by simp⟩

/-- A run of the chunks `R` is one of every `R'` holding `R`'s chunks. -/
theorem gsh_inRO_mono {R R' : RO} (hR : ∀ c ∈ R, c ∈ R') {a : BitVec 64} {ws : List (BitVec 64)}
    (h : InRO R a ws) : InRO R' a ws := by
  obtain ⟨c, hc, o, h1, h2, h3⟩ := h
  exact ⟨c, hR c hc, o, h1, h2, h3⟩

theorem gsh_lpsIn_mono {R R' : RO} (hR : ∀ c ∈ R, c ∈ R') {L : BitVec 64} {lps : List Handle}
    (h : LpsIn R L lps) : LpsIn R' L lps := by
  obtain ⟨lw, hin, hat⟩ := h
  exact ⟨lw, gsh_inRO_mono hR hin, hat⟩

/-- BLOCK's chunk is one of `rbR`'s. -/
theorem gsh_blk_mem (b : Blk) (rt : BitVec 64) (hdr mw cw rw : List (BitVec 64)) :
    ∀ c ∈ [(b.bb, b.bw)], c ∈ rbR b rt hdr mw cw rw := by
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  simp [rbR]

/-- **A level-parameter list of BLOCK is one in both readings** of `rbR`. -/
theorem gsh_lpsBoth {b : Blk} {rt : BitVec 64} {hdr mw cw rw : List (BitVec 64)} {L : BitVec 64}
    {lps : List Handle} (htop : b.top ≤ b.bw.length) (h : b.LpsL L lps) :
    Dgen.LpsBoth (rbR b rt hdr mw cw rw) b L lps :=
  ⟨h, gsh_lpsIn_mono (gsh_blk_mem b rt hdr mw cw rw) (zLpsIn_of_LpsL b L lps htop h)⟩

/-! ## `GShape` -/

/-- **`Dgen.GShape` of the read-block's shape** from its facts (module note). -/
theorem gshape_of_parts {b : Blk} {rt : BitVec 64} {p : BlockShape} {block : List CInfoH}
    {hdr mw cw rw : List (BitVec 64)}
    (hdrv : Drv.ShapeIn (rbR b rt hdr mw cw rw) rt p hdr mw cw) (htgt : RsTgt p rw) (hrsf : RsFields b p rw)
    (hblk : ∃ o, hdr.getD 5 0#64 = b.bb + BitVec.ofNat 64 (8 * o) ∧ F1.Decl.BlockAt b.bw b.top o block)
    (hlps : b.LpsL (hdr.getD 4 0#64) p.lps)
    (hctor0 : ∀ t (_ht : t < p.members.length),
      (ConLecheX86.Prove.F11.msCtor0 mw t).toNat = ((p.members.take t).map (·.ctors.length)).sum)
    (hmlps : ∀ t (ht : t < p.members.length), b.LpsL (mw.getD (5 * t + 3) 0#64) (p.members[t]).cvT.levelParams)
    (hcs : ConLecheX86.Prove.F11.CsRep p.allCtors cw)
    (hcsl : ∀ j (hj : j < p.allCtors.length),
      b.LpsL (ConLecheX86.Prove.F11.csLps cw j) (p.allCtors[j]).1.levelParams)
    (htop : b.top ≤ b.bw.length) (helim : (lo32 hdr 2).toNat = p.elim) :
    Dgen.GShape (rbR b rt hdr mw cw rw) b rt p (hi32 hdr 3).toNat block hdr mw cw rw := by
  refine ⟨hdrv.hdrIn, hdrv.hlen, hdrv.k, hdrv.nc, hdrv.nr, hdrv.np, helim, hdrv.resSort, hdrv.large, rfl,
    gsh_lpsBoth htop hlps, hblk, hdrv.mwIn, hdrv.mlen, ?_, hdrv.cwIn, hcs, ?_, ?_, hrsf.1, ?_⟩
  · intro t ht
    have hm := hdrv.mem t ht
    exact ⟨hm.name, hm.dname, hm.type, hm.dtype, hm.nidx, hctor0 t ht, hm.nctors, ⟨hmlps t ht, hm.lps⟩, hm.dlps⟩
  · intro j hj
    exact gsh_lpsBoth htop (hcsl j hj)
  · exact gsh_inRO_chunk (by simp [rbR])
  · intro j hj
    have hf := hrsf.2 j hj
    exact ⟨hdrv.recs j hj, hf.name, hf.type, hf.mI, hf.rP, htgt.2 j hj, gsh_lpsBoth htop hf.lps⟩

end ConLecheX86.F2.Prove.F11.Blk.RbTail
