import ConLecheX86.Prove.F11.Blk.GlueCb
import ConLecheX86.Prove.F11.Drv.PassFreezeMs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf (LiveNm)
open ConLecheX86.Prove.F11.Drv.PassFreeze.MsF (cs_slice inRO_sub getD_slice)
open ConLecheX86.Prove.F11.Blk.GlueCb (bkW faW psW inRO_head inRO_mem liveNm_node numCtorsOf_eq)

namespace ConLecheX86.Prove.F11.Blk.GlueCbG

/-- **The SHAPE header at the exact `hdr`, from `GShape`**: every field of `G2.ShapeHdr` (the header words, the
member entries at `SH_MEMBERS + 40 i`, each member's CS entries at `SH_CTORS + 24 (MS_CTOR0 + j)`, the level
parameter lists) is a field of `GShape` at the same `hdr mw cw`. -/
theorem shapeHdr_of_gShape {R : RO} {b : Blk} {pa : BitVec 64} {p : BlockShape} {lv : Handle}
    {block : List CInfoH} {hdr mw cw rw : List (BitVec 64)}
    (hG : Dgen.GShape R b pa p lv block hdr mw cw rw) : G2.ShapeHdr R b p hdr := by
  unfold G2.ShapeHdr
  refine ⟨hG.hlen, hG.k, hG.np, hG.resSort, hG.large, hG.lps.2, fun i hi => ?_⟩
  have hm := hG.mem i hi
  have hml : mw.length = 5 * p.members.length := hG.mlen
  obtain ⟨cwg, hcwg, hrep, hlps⟩ := cs_slice hG (t := i) (m := p.members[i]) (List.getElem?_eq_getElem hi) rfl
  have hc0 : lo32 ((mw.drop (5 * i)).take 5) 2 = msCtor0 mw i := by
    show BitVec.setWidth 32 (((mw.drop (5 * i)).take 5).getD 2 0#64) = BitVec.setWidth 32 (mw.getD (5 * i + 2) 0#64)
    rw [getD_slice mw (5 * i) 5 2 (by omega)]
  unfold G2.MsIn
  refine ⟨(mw.drop (5 * i)).take 5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · have h := inRO_sub hG.mwIn (5 * i) 5 (by omega)
    rwa [show 8 * (5 * i) = 40 * i by omega] at h
  · simp only [List.length_take, List.length_drop]; omega
  · show (BitVec.setWidth 32 (((mw.drop (5 * i)).take 5).getD 0 0#64)).toNat = _
    rw [getD_slice mw (5 * i) 5 0 (by omega)]; exact hm.name
  · show (BitVec.setWidth 32 (((mw.drop (5 * i)).take 5).getD 0 0#64 >>> 32)).toNat = _
    rw [getD_slice mw (5 * i) 5 0 (by omega)]; exact hm.type
  · show (BitVec.setWidth 32 (((mw.drop (5 * i)).take 5).getD 1 0#64)).toNat = _
    rw [getD_slice mw (5 * i) 5 1 (by omega)]; exact hm.dtype
  · show (BitVec.setWidth 32 (((mw.drop (5 * i)).take 5).getD 1 0#64 >>> 32)).toNat = _
    rw [getD_slice mw (5 * i) 5 1 (by omega)]; exact hm.nidx
  · show (BitVec.setWidth 32 (((mw.drop (5 * i)).take 5).getD 2 0#64 >>> 32)).toNat = _
    rw [getD_slice mw (5 * i) 5 2 (by omega)]; exact hm.nctors
  · rw [getD_slice mw (5 * i) 5 3 (by omega)]; exact hm.lps.1
  · rw [hc0, show 24 * j = 8 * (3 * j) by omega]
    have hlen : cwg.length = 3 * p.members[i].ctors.length := hrep.1
    have hsub := inRO_sub hcwg (3 * j) 3 (by omega)
    obtain ⟨e1, e2, e3⟩ := hrep.2 j hj
    unfold G2.CsIn
    refine ⟨(cwg.drop (3 * j)).take 3, hsub, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · show (BitVec.setWidth 32 (((cwg.drop (3 * j)).take 3).getD 0 0#64)).toNat = _
      rw [getD_slice cwg (3 * j) 3 0 (by omega)]; exact e1
    · show (BitVec.setWidth 32 (((cwg.drop (3 * j)).take 3).getD 0 0#64 >>> 32)).toNat = _
      rw [getD_slice cwg (3 * j) 3 0 (by omega)]; exact e2
    · show (BitVec.setWidth 32 (((cwg.drop (3 * j)).take 3).getD 1 0#64)).toNat = _
      rw [getD_slice cwg (3 * j) 3 1 (by omega)]; exact e3
    · rw [getD_slice cwg (3 * j) 3 2 (by omega)]; exact (hlps j hj).1

/-- **`IndGlue.cb` at `bkW`, `faView`, `PassPS faView`, without `ROCoh`**: `cb_glue` with the premise `hcoh`
removed and every other premise in its order. The header at the call's own `hdr` comes from `hgs`
(`shapeHdr_of_gShape`). -/
theorem cb_glue' (x : RbA) (σ : RState) (t : MachineData) (rt rt' : BitVec 64) (p : Ind.BlockShape)
    (hdr mw cw rw : List (BitVec 64)) (mode : ConLeche.CheckMode)
    (hlay : RbLayout x rt rt' hdr mw cw rw) (hsin : G2.ShapeIn (rbR x.b rt hdr mw cw rw) x.b rt p)
    (hdsin : Drv.ShapeIn (rbR x.b rt hdr mw cw rw) rt p hdr mw cw) (hrs : RsTgt p rw)
    (hsl : G2.ShapeLive σ.store p) (_hdsl : Drv.ShapeLive σ.store p) (hrcl : ∀ rc ∈ p.recs, RcLive σ.store rc)
    (hrdi : t.regs.rdi.toBitVec = rt)
    (htop : x.b.top ≤ x.b.bw.length) (hnw : x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64)
    (hgs : ∃ lv, Dgen.GShape (rbR x.b rt hdr mw cw rw) x.b rt p lv x.block hdr mw cw rw ∧
      G4T.ParamLvlsAt σ.store p.lps lv)
    (hni : Drv.ShNIdxRoom p) (hnm : Drv.PassNames σ.store p) :
    Drv.CbA.regs bkW faW psW σ ⟨mode, x.block, rbR x.b rt hdr mw cw rw, x.b, rt, p, hdr, mw⟩ t := by
  have hin : InRO (rbR x.b rt hdr mw cw rw) rt hdr := inRO_head _ _ _
  obtain ⟨lv, hG, hP⟩ := hgs
  have hsh : G2.ShapeHdr (rbR x.b rt hdr mw cw rw) x.b p hdr := shapeHdr_of_gShape hG
  have hda : Drv.DeclAgree p := by
    unfold Drv.DeclAgree
    intro ms hms
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hms
    exact ⟨(hdsin.mem i hi).dname, (hdsin.mem i hi).dlps⟩
  have hna : Tbl.NamesAgree p := by
    unfold Tbl.NamesAgree
    intro ms hms
    exact (hda ms hms).1.symm
  have hrd : Drv.ShapeRd (rbR x.b rt hdr mw cw rw) x.b rt p := by
    unfold Drv.ShapeRd
    refine ⟨hdr, mw, cw, hdsin, hsh, ⟨rw, inRO_mem (by simp [rbR]), hrs⟩, ?_, ?_⟩
    · have hf : (lo32 hdr 3).getLsbD 2 = p.flags.isSome := hdsin.flags
      have hl : (lo32 hdr 3).getLsbD 0 = p.large := hdsin.large
      rw [hf, hl]
      cases hpf : p.flags <;> cases hpl : p.large <;> simp [BlockShape.noRules, hpf, hpl]
    · intro j hj
      obtain ⟨e, _, he, hel, _, _, _, hnr, hik, _⟩ := hdsin.recs j hj
      exact ⟨e, he, hel, hnr, hik⟩
  have hkroom : Drv.ShKRoom p := by
    have h1 := hdsin.mlen
    have h2 := hlay.mlen
    have h3 : x.nT < 2 ^ 16 := Nat.mod_lt _ (by decide)
    unfold Drv.ShKRoom
    unfold BlockShape.k at h1
    omega
  have hctors : p.allCtors.length < 2 ^ 60 := by
    have hnc : (hi32 hdr 0).toNat = p.numCtors := hdsin.nc
    have hlt := (hi32 hdr 0).isLt
    unfold BlockShape.allCtors
    rw [← numCtorsOf_eq]
    unfold BlockShape.numCtors at hnc
    omega
  have hfa : faW (rbR x.b rt hdr mw cw rw) rt p := Drv.TailFA.faView_of_shapeIn hdsin
  have hps : psW σ.store (rbR x.b rt hdr mw cw rw) x.b x.block rt p := by
    unfold psW Drv.PassPS Drv.PassPSG Drv.PassPS0
    exact ⟨⟨⟨hrd, hrcl⟩, ⟨lv, hdr, mw, cw, rw, hG, hP⟩, hnm⟩, hfa, hni, hkroom⟩
  have hbk : bkW (rbR x.b rt hdr mw cw rw) x.b rt p x.block := ⟨hsin, hna⟩
  have hnm : ∀ ms ∈ p.members, ∃ v, σ.store.node? ms.cvT.name = some (.n v) :=
    fun ms hms => liveNm_node (hsl.1 ms hms).1.2.1
  unfold Drv.CbA.regs
  exact ⟨hrdi, hin, hsh, hdsin.mwIn, hdsin.mlen, hsl, hda, hnm, hbk, hfa, hdsin.flags, hps, hctors, htop, hnw⟩

end ConLecheX86.Prove.F11.Blk.GlueCbG
