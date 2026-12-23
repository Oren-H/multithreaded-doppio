import ConLecheX86.Prove.F11.OutAll
import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.Drv.ROCoh
import ConLecheX86.Prove.F11.Drv.ReduceShape

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge.OutVW

/-! ## The view -/

theorem tmOK_clear7 {M : TargetMajor} {w : List (BitVec 64)} (h : TmOK M w) :
    TmOK { M with ctors := [] } (OutAll.clear7 w) := by
  obtain ⟨hlen, hind, hlvls, hnpc, hnidx, hmem, hnpfvs, -, hnnfs, hnds⟩ := h
  refine ⟨by simp [OutAll.clear7, tmWords], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnds⟩
  · simpa [TmInd, OutAll.clear7] using hind
  · simpa [TmLvls, OutAll.clear7] using hlvls
  · simpa [TmNPc, OutAll.clear7] using hnpc
  · simpa [TmNIdx, OutAll.clear7] using hnidx
  · unfold TmMember at hmem ⊢
    simpa [OutAll.clear7] using hmem
  · simpa [TmNPfvs, OutAll.clear7] using hnpfvs
  · show (lo32 (OutAll.clear7 w) 7).toNat = ([] : List (CValH × Nat)).length
    simp only [OutAll.clear7, lo32, List.getD_cons_succ, List.getD_cons_zero, List.length_nil]
    generalize hi32 w 7 = x
    have : BitVec.setWidth 32 (BitVec.setWidth 64 x <<< 32) = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have := x.isLt
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := x.toNat) (by omega)]
      omega
    rw [this]; rfl
  · show (hi32 (OutAll.clear7 w) 7).toNat = M.nfs.length
    simp only [OutAll.clear7, hi32, List.getD_cons_succ, List.getD_cons_zero]
    have e : ∀ x : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 x <<< 32 >>> 32) = x := by
      intro x
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
      have := x.isLt
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (a := x.toNat) (by omega)]
      omega
    rw [e]
    exact hnnfs

/-- **The composition's `OutV`**: the word-level reading of an OUT entry and its TMAJ (see the module note). -/
def outVW : OutAll.OutV where
  cv g w0 _ := (BitVec.setWidth 32 w0).toNat = g.name ∧ (BitVec.setWidth 32 (w0 >>> 32)).toNat = g.type
  tm M w := TmOK M w
  rh hs _ n := hs.length = n
  tm_clear _ _ h := tmOK_clear7 h
  rh_nil := rfl

/-! ## The OUT of `ib_gen_rec_check` stands for its triples at `outVW` -/

theorem getD_take_drop {ws : List (BitVec 64)} {a k : Nat} (hk : k < 4) (_hl : a + 4 ≤ ws.length) :
    ((ws.drop a).take 4).getD k 0#64 = ws.getD (a + k) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  simp [hk]

/-- Entry `j` of an OUT `ow` at `o` (a run of the chunks), read from `GOut`'s clauses through coherence: its
name and type in word `1 + 4j`, its right-hand sides' count, and its TMAJ at the address in word `3 + 4j`. -/
theorem gout_entry {R : RO} {R32 : Dgen.RO32} {o : BitVec 64} {ow : List (BitVec 64)} {g : CValH × TargetMajor × List Handle}
    {j n : Nat} (hc : Drv.ROCoh R) (hin : InRO R o ow) (hlen : ow.length = 1 + 4 * n) (hj : j < n)
    (hoe : OeIn R (o + BitVec.ofNat 64 (8 + 32 * j)) g)
    (he : ∃ e, InRO R (o + BitVec.ofNat 64 (8 + 32 * j)) e ∧ e.length = 4 ∧ (lo32 e 0).toNat = g.1.name ∧
      ∃ tm, InRO R (oeTmaj e) tm ∧ TmOK g.2.1 tm ∧ Dgen.U32In R32 (tmDs tm) g.2.1.ds) :
    (BitVec.setWidth 32 (ow.getD (1 + 4 * j) 0#64)).toNat = g.1.name ∧
      (BitVec.setWidth 32 (ow.getD (1 + 4 * j) 0#64 >>> 32)).toNat = g.1.type ∧
      g.2.2.length = g.2.1.ctors.length ∧
      ∃ tm, InRO R (ow.getD (3 + 4 * j) 0#64) tm ∧ TmOK g.2.1 tm := by
  have hl4 : 1 + 4 * j + 4 ≤ ow.length := by omega
  have hsub : InRO R (o + BitVec.ofNat 64 (8 + 32 * j)) ((ow.drop (1 + 4 * j)).take 4) := by
    have := Drv.InRO.sub hin (1 + 4 * j) 4 hl4
    rwa [show 8 * (1 + 4 * j) = 8 + 32 * j by omega] at this
  have hslen : ((ow.drop (1 + 4 * j)).take 4).length = 4 := by
    simp only [List.length_take, List.length_drop]; omega
  obtain ⟨e, hein, helen, hname, tm, htin, htok, -⟩ := he
  have hee : e = (ow.drop (1 + 4 * j)).take 4 := hc _ _ _ hein hsub (by rw [helen, hslen])
  obtain ⟨e', rw', hein', helen', htype, -, -, -, -, hrl⟩ := hoe
  have hee' : e' = (ow.drop (1 + 4 * j)).take 4 :=
    hc _ _ _ hein' hsub (by rw [hslen]; exact helen')
  have w0 : e.getD 0 0#64 = ow.getD (1 + 4 * j) 0#64 := by
    rw [hee, getD_take_drop (by omega) hl4, Nat.add_zero]
  have w0' : e'.getD 0 0#64 = ow.getD (1 + 4 * j) 0#64 := by
    rw [hee', getD_take_drop (by omega) hl4, Nat.add_zero]
  have w2 : e.getD 2 0#64 = ow.getD (3 + 4 * j) 0#64 := by
    rw [hee, getD_take_drop (by omega) hl4]; congr 1; omega
  refine ⟨?_, ?_, hrl, tm, ?_, htok⟩
  · rw [← w0]; exact hname
  · rw [← w0']; exact htype
  · rw [← w2]; exact htin

/-- **The caller's `hOV` at `outVW`**, under coherent chunks: the OUT `GOut` describes is a run `ows` of the chunks,
its TMAJs are runs at the addresses its entries hold, and `OutRep outVW` holds of them. -/
theorem outRep_of_gout {R : RO} {R32 : Dgen.RO32} {b : Blk} {o : BitVec 64} {gs : List (CValH × TargetMajor × List Handle)}
    (hc : Drv.ROCoh R) (h : Dgen.GOut R R32 b o gs) :
    ∃ ows tas tms, InRO R o ows ∧ tas.length = tms.length ∧
      (∀ i (_ : i < tas.length), InRO R (tas.getD i 0#64) (tms.getD i [])) ∧
      OutAll.OutRep outVW gs ows tas tms := by
  obtain ⟨ow, hin, hlen, hn, hent⟩ := h
  have hE := fun j (hj : j < gs.length) =>
    gout_entry (R32 := R32) hc hin hlen hj (hent j hj).1 (hent j hj).2
  have hT : ∀ j (hj : j < gs.length), ∃ tm, InRO R (ow.getD (3 + 4 * j) 0#64) tm ∧ TmOK gs[j].2.1 tm :=
    fun j hj => (hE j hj).2.2.2
  let f : Nat → List (BitVec 64) := fun j =>
    if hj : j < gs.length then Classical.choose (hT j hj) else []
  have hf : ∀ j (hj : j < gs.length), InRO R (ow.getD (3 + 4 * j) 0#64) (f j) ∧ TmOK gs[j].2.1 (f j) := by
    intro j hj
    simp only [f, dif_pos hj]
    exact Classical.choose_spec (hT j hj)
  refine ⟨ow, (List.range gs.length).map (fun j => ow.getD (3 + 4 * j) 0#64),
    (List.range gs.length).map f, hin, by simp, ?_, hlen, hn, by simp, by simp, ?_⟩
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
    exact (hf i hi).1
  · intro i hi
    obtain ⟨hname, htype, hrl, -⟩ := hE i hi
    have htok : TmOK gs[i].2.1 (f i) := (hf i hi).2
    have hti : ((List.range gs.length).map f).getD i [] = f i := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some]
    have hta : ((List.range gs.length).map (fun j => ow.getD (3 + 4 * j) 0#64)).getD i 0#64 =
        ow.getD (3 + 4 * i) 0#64 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some]
    rw [hti, hta]
    refine ⟨⟨hname, htype⟩, rfl, ?_, htok, ?_⟩
    · rw [htok.len]; rfl
    · show gs[i].2.2.length = (lo32 (f i) 7).toNat
      rw [htok.nctors, hrl]

end ConLecheX86.Compose.Bridge.OutVW
