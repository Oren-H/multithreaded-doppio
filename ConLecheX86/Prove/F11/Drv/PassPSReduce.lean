import ConLecheX86.Prove.F11.Drv.CheckBlockDone
import ConLecheX86.Prove.F11.Drv.ReduceShape
import ConLecheX86.Prove.F11.Drv.PassFreeze
import ConLecheX86.Prove.F11.Iota.FlagsAtForms

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.PSReduce

section Reduce

variable {p : BlockShape} {v : List MemberShape}

/-- The reduced members, one by one: each is the old member with its type replaced. -/
theorem getElem_v (hvl : v.length = p.members.length)
    (hv : ∀ i (h : i < p.members.length),
      v[i]? = some { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } })
    (i : Nat) (h : i < p.members.length) :
    v[i]'(by omega) = { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } } := by
  have := hv i h
  rw [List.getElem?_eq_getElem (by omega)] at this
  exact Option.some.inj this

/-- The constructor groups are kept. -/
theorem map_ctors (hvl : v.length = p.members.length)
    (hv : ∀ i (h : i < p.members.length),
      v[i]? = some { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } }) :
    v.map (·.ctors) = p.members.map (·.ctors) := by
  apply List.ext_getElem
  · simp [hvl]
  · intro i h1 h2
    simp only [List.getElem_map]
    have h2' : i < p.members.length := by simpa using h2
    rw [getElem_v hvl hv i h2']

theorem allCtors_eq (hvl : v.length = p.members.length)
    (hv : ∀ i (h : i < p.members.length),
      v[i]? = some { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } }) :
    ({ p with members := v } : BlockShape).allCtors = p.allCtors := by
  simp only [BlockShape.allCtors]
  rw [map_ctors hvl hv]

theorem ctor0_eq (hvl : v.length = p.members.length)
    (hv : ∀ i (h : i < p.members.length),
      v[i]? = some { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } })
    (t : Nat) :
    ((v.take t).map (·.ctors.length)).sum = ((p.members.take t).map (·.ctors.length)).sum := by
  have hm : v.map (·.ctors.length) = p.members.map (·.ctors.length) := by
    have := congrArg (List.map List.length) (map_ctors hvl hv)
    simpa [List.map_map, Function.comp_def] using this
  rw [List.map_take, List.map_take, hm]

theorem lps_eq (hvl : v.length = p.members.length)
    (hv : ∀ i (h : i < p.members.length),
      v[i]? = some { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } }) :
    ({ p with members := v } : BlockShape).lps = p.lps := by
  simp only [BlockShape.lps]
  rcases hpm : p.members with _ | ⟨m, ms⟩
  · have : v = [] := List.eq_nil_of_length_eq_zero (by rw [hvl, hpm]; rfl)
    subst this; rfl
  · rcases v with _ | ⟨m', vs⟩
    · simp [hpm] at hvl
    · have := getElem_v hvl hv 0 (by simp [hpm])
      simp only [List.getElem_cons_zero, hpm] at this
      rw [this]
      rfl

theorem numCtors_eq (hvl : v.length = p.members.length)
    (hv : ∀ i (h : i < p.members.length),
      v[i]? = some { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } }) :
    numCtorsOf v = numCtorsOf p.members :=
  numCtorsOf_congr v p.members hvl (fun i _ h2 => by rw [getElem_v hvl hv i h2])

end Reduce

/-- The new chunks in front of `R` hold every chunk of `R`. -/
theorem sub_new (R R1 : RO) (rt : BitVec 64) (hdr' mw' : List (BitVec 64)) :
    ∀ c ∈ R, c ∈ R1 ++ (rt, hdr') :: (rt + 72#64, mw') :: R := by
  intro c hc; simp [hc]

theorem gShape_reduce {R R1 : RO} {b : Blk} {pa rt : BitVec 64} {p : BlockShape} {lv : Handle}
    {block : List CInfoH} {hdr mw cw rw hdr' mw' : List (BitVec 64)} {v : List MemberShape}
    (hG : Dgen.GShape R b pa p lv block hdr mw cw rw)
    (h9 : hdr'.length = 9) (h6 : hdr'.getD 6 0#64 = rt + 72#64)
    (hj : ∀ j, j ≠ 6 → hdr'.getD j 0#64 = hdr.getD j 0#64)
    (hml : mw'.length = 5 * p.k) (hmj : ∀ j, j % 5 ≠ 0 → mw'.getD j 0#64 = mw.getD j 0#64)
    (hm0 : ∀ i, i < p.k → lo32 mw' (5 * i) = lo32 mw (5 * i) ∧
      (hi32 mw' (5 * i)).toNat = (v.getD i default).cvT.type)
    (hvl : v.length = p.members.length)
    (hv : ∀ i (h : i < p.members.length),
      v[i]? = some { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } }) :
    Dgen.GShape (R1 ++ (rt, hdr') :: (rt + 72#64, mw') :: R) b rt { p with members := v } lv block hdr' mw' cw rw := by
  have hsub := sub_new R R1 rt hdr' mw'
  have hw : ∀ j, j ≠ 6 → lo32 hdr' j = lo32 hdr j := fun j h => by simp only [lo32, hj j h]
  have hwh : ∀ j, j ≠ 6 → hi32 hdr' j = hi32 hdr j := fun j h => by simp only [hi32, hj j h]
  have hall := allCtors_eq hvl hv
  exact
    { hdrIn := Drv.InRO.chunk (by simp)
      hlen := by rw [h9]; rfl
      k := by
        show (lo32 hdr' 0).toNat = v.length
        rw [hw 0 (by decide), hvl]; exact hG.k
      nc := by
        show (hi32 hdr' 0).toNat = numCtorsOf v
        rw [hwh 0 (by decide), numCtors_eq hvl hv]; exact hG.nc
      nr := by
        show (lo32 hdr' 1).toNat = p.recs.length
        rw [hw 1 (by decide)]; exact hG.nr
      np := by
        show (hi32 hdr' 1).toNat = p.nP
        rw [hwh 1 (by decide)]; exact hG.np
      elim := by
        show (lo32 hdr' 2).toNat = p.elim
        rw [hw 2 (by decide)]; exact hG.elim
      resSort := by
        show (hi32 hdr' 2).toNat = p.resSort
        rw [hwh 2 (by decide)]; exact hG.resSort
      large := by
        show (lo32 hdr' 3).getLsbD 0 = p.large
        rw [hw 3 (by decide)]; exact hG.large
      lvls := by
        show (hi32 hdr' 3).toNat = lv
        rw [hwh 3 (by decide)]; exact hG.lvls
      lps := by
        rw [hj 4 (by decide), lps_eq hvl hv]; exact PassFreeze.LpsBoth.mono hsub hG.lps
      blockAt := by rw [hj 5 (by decide)]; exact hG.blockAt
      mwIn := by
        show InRO _ (hdr'.getD 6 0#64) mw'
        rw [h6]; exact Drv.InRO.chunk (by simp)
      mlen := by
        show mw'.length = 5 * v.length
        rw [hvl]; exact hml
      mem := by
        intro t ht
        have ht' : t < p.members.length := by simpa [hvl] using ht
        have m := hG.mem t ht'
        have e1 : mw'.getD (5 * t + 1) 0#64 = mw.getD (5 * t + 1) 0#64 := hmj _ (by omega)
        have e2 : mw'.getD (5 * t + 2) 0#64 = mw.getD (5 * t + 2) 0#64 := hmj _ (by omega)
        have e3 : mw'.getD (5 * t + 3) 0#64 = mw.getD (5 * t + 3) 0#64 := hmj _ (by omega)
        show Dgen.GMember _ b { p with members := v } mw' t (v[t]'ht)
        rw [getElem_v hvl hv t ht']
        exact
          { name := by
              show (lo32 mw' (5 * t)).toNat = _
              rw [(hm0 t ht').1]; exact m.name
            dname := m.dname
            type := (hm0 t ht').2
            dtype := by
              show (lo32 mw' (5 * t + 1)).toNat = _
              simp only [lo32, e1]; exact m.dtype
            nidx := by
              show (hi32 mw' (5 * t + 1)).toNat = _
              simp only [hi32, e1]; exact m.nidx
            ctor0 := by
              show (lo32 mw' (5 * t + 2)).toNat = ((v.take t).map (·.ctors.length)).sum
              rw [ctor0_eq hvl hv t]
              simp only [lo32, e2]; exact m.ctor0
            nctors := by
              show (hi32 mw' (5 * t + 2)).toNat = _
              simp only [hi32, e2]; exact m.nctors
            lps := by rw [e3]; exact PassFreeze.LpsBoth.mono hsub m.lps
            dlps := m.dlps }
      cwIn := by
        show InRO _ (hdr'.getD 7 0#64) cw
        rw [hj 7 (by decide)]; exact PassFreeze.InRO.mono hsub hG.cwIn
      cs := by rw [hall]; exact hG.cs
      csLps := by
        intro j hj'
        have hj2 : j < p.allCtors.length := by rw [← hall]; exact hj'
        rw [List.getElem_of_eq hall hj']
        exact PassFreeze.LpsBoth.mono hsub (hG.csLps j hj2)
      rwIn := by
        show InRO _ (hdr'.getD 8 0#64) rw
        rw [hj 8 (by decide)]; exact PassFreeze.InRO.mono hsub hG.rwIn
      rlen := hG.rlen
      recs := fun j hj' => by
        show Dgen.GRec _ b (hdr'.getD 8 0#64) rw j _
        rw [hj 8 (by decide)]
        exact { hG.recs j hj' with rsIn := PassFreeze.RsIn.mono hsub (hG.recs j hj').rsIn,
                                   lps := PassFreeze.LpsBoth.mono hsub (hG.recs j hj').lps } }

variable [XHost]

/-- **What a flags view must survive at `ib_reduce_members`' rewrite** (as `FACopy` is for the pass's own copy):
`FA` of `p` at `pa` in coherent chunks `R` gives `FA` of `{ p with members := v }` at `rt` in the chunks with the new
header and member array in front. -/
def FAReduce (FA : FlagsView) : Prop :=
  ∀ (R R1 : RO) (pa rt : BitVec 64) (p : BlockShape) (hdr mw hdr' mw' : List (BitVec 64)) (v : List MemberShape),
    InRO R pa hdr → InRO R (G2.shMembers hdr) mw → hdr.length = 9 → mw.length = 5 * p.k → ROCoh R →
    hdr'.length = 9 → hdr'.getD 6 0#64 = rt + 72#64 → (∀ j, j ≠ 6 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
    mw'.length = 5 * p.k → (∀ j, j % 5 ≠ 0 → mw'.getD j 0#64 = mw.getD j 0#64) →
    v.length = p.members.length →
    (∀ i (h : i < p.members.length),
      v[i]? = some { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } }) →
    FA R pa p → FA (R1 ++ (rt, hdr') :: (rt + 72#64, mw') :: R) rt { p with members := v }

/-- **`ib_flags_at`'s view survives the rewrite**: it reads the header's `SH_K` and flag bits, the members' index
counts, constructor counts and flags, and the constructors' field counts, none of which `ib_reduce_members`
writes. -/
theorem faReduce_faView : FAReduce Iota.FlagsAt.Forms.faView := by
  intro R R1 pa rt p hdr mw hdr' mw' v hhdr hmw hhl hmwl hco h9 h6 hj hml hmj hvl hv hfa
  obtain ⟨hdr0, mw0, cw, hih, him, hic, hF⟩ := hfa
  have e0 : hdr = hdr0 := (hco pa hdr0 hdr hih hhdr (by rw [hF.hlen, hhl]; rfl)).symm
  subst e0
  have e1 : mw = mw0 := (hco _ mw0 mw him hmw (by rw [hF.nctors.1, hmwl])).symm
  subst e1
  have hsub := sub_new R R1 rt hdr' mw'
  have hw : ∀ j, j ≠ 6 → lo32 hdr' j = lo32 hdr j := fun j h => by simp only [lo32, hj j h]
  refine ⟨hdr', mw', cw, Drv.InRO.chunk (by simp), ?_, ?_, ?_⟩
  · show InRO _ (hdr'.getD 6 0#64) mw'
    rw [h6]; exact Drv.InRO.chunk (by simp)
  · show InRO _ (hdr'.getD 7 0#64) cw
    rw [hj 7 (by decide)]; exact PassFreeze.InRO.mono hsub hic
  · have hlen' : mw'.length = 5 * v.length := by rw [hvl]; exact hml
    exact
      { hlen := by rw [h9]; rfl
        k := by
          show (lo32 hdr' 0).toNat = v.length
          rw [hw 0 (by decide), hvl]; exact hF.k
        large := by
          show (lo32 hdr' 3).getLsbD 0 = p.large
          rw [hw 3 (by decide)]; exact hF.large
        isProp := by
          show (lo32 hdr' 3).getLsbD 1 = p.isProp
          rw [hw 3 (by decide)]; exact hF.isProp
        hasFlags := by
          show (lo32 hdr' 3).getLsbD 2 = p.flags.isSome
          rw [hw 3 (by decide)]; exact hF.hasFlags
        nidx := by
          refine ⟨hlen', fun t ht => ?_⟩
          have ht' : t < p.members.length := by simpa [hvl] using ht
          have e1 : mw'.getD (5 * t + 1) 0#64 = mw.getD (5 * t + 1) 0#64 := hmj _ (by omega)
          show (hi32 mw' (5 * t + 1)).toNat = (v[t]'ht).nIdx
          rw [getElem_v hvl hv t ht']
          simp only [hi32, e1]; exact hF.nidx.2 t ht'
        nctors := by
          refine ⟨hlen', fun t ht => ?_⟩
          have ht' : t < p.members.length := by simpa [hvl] using ht
          have e2 : mw'.getD (5 * t + 2) 0#64 = mw.getD (5 * t + 2) 0#64 := hmj _ (by omega)
          show (hi32 mw' (5 * t + 2)).toNat = (v[t]'ht).ctors.length
          rw [getElem_v hvl hv t ht']
          simp only [hi32, e2]; exact hF.nctors.2 t ht'
        flags := by
          have hf := hF.flags
          unfold MsFlags at hf ⊢
          dsimp only
          rcases hpf : p.flags with _ | fl
          · trivial
          · rw [hpf] at hf
            obtain ⟨h1, h2⟩ := hf
            show fl.length = v.length ∧ ∀ t, t < v.length →
              msFlags mw' t &&& 15872#32 = BitVec.ofNat 32 (cifBits (fl.getD t default))
            refine ⟨h1.trans hvl.symm, fun t ht => ?_⟩
            have e4 : mw'.getD (5 * t + 4) 0#64 = mw.getD (5 * t + 4) 0#64 := hmj _ (by omega)
            simp only [msFlags, lo32, e4]
            exact h2 t (by omega)
        nf := by
          intro t ht j hjc
          have ht' : t < p.members.length := by simpa [hvl] using ht
          have hct : (v[t]'ht).ctors = (p.members[t]'ht').ctors := by rw [getElem_v hvl hv t ht']
          have hj' : j < (p.members[t]'ht').ctors.length := by rw [← hct]; exact hjc
          have e2 : mw'.getD (5 * t + 2) 0#64 = mw.getD (5 * t + 2) 0#64 := hmj _ (by omega)
          have c0 : msCtor0 mw' t = msCtor0 mw t := by simp only [msCtor0, lo32, e2]
          obtain ⟨h1, h2⟩ := hF.nf t ht' j hj'
          refine ⟨by rw [c0]; exact h1, ?_⟩
          rw [c0, List.getElem_of_eq hct hjc]
          exact h2 }

theorem psTransfer_passPS {FA : FlagsView} (hFA : FAReduce FA) : CheckBlock.PSTransfer (PassPS FA) := by
  intro st st' R R1 b block pa rt p hdr mw hdr' mw' v hPS hhdr hmw hhl hmwl hco hext h9 h6 hj hml hmj hm0 hvl hv
    hlive
  obtain ⟨⟨h0, ⟨lv, hdr0, mw0, cw, rw, hG, hlv⟩, hnm⟩, hfa, hnr, hkr⟩ := hPS
  have hSR := shapeRd_reduce st st' R R1 b pa rt p hdr mw hdr' mw' v h0 hhdr hmw hhl hmwl hco hext h9 h6 hj hml hmj
    hm0 hvl hv hlive
  have hfa' := hFA R R1 pa rt p hdr mw hdr' mw' v hhdr hmw hhl hmwl hco h9 h6 hj hml hmj hvl hv hfa
  have e0 : hdr = hdr0 := (hco pa hdr0 hdr hG.hdrIn hhdr (by rw [hG.hlen, hhl]; rfl)).symm
  subst e0
  have e1 : mw = mw0 := (hco _ mw0 mw hG.mwIn hmw (by rw [hG.mlen, hmwl])).symm
  subst e1
  refine ⟨⟨hSR, ⟨lv, hdr', mw', cw, rw, gShape_reduce hG h9 h6 hj hml hmj hm0 hvl hv, ?_⟩,
    hnm.ext hext⟩, hfa', ?_, ?_⟩
  · rw [lps_eq hvl hv]
    obtain ⟨us, hl, hus, hlv'⟩ := hlv
    exact ⟨us, hl, fun q hq => hext.node? (hus q hq), hext.node? hlv'⟩
  · intro ms hms
    have hms' : ms ∈ v := hms
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hms'
    have hi' : i < p.members.length := by omega
    rw [getElem_v hvl hv i hi']
    exact hnr (p.members[i]'hi') (List.getElem_mem hi')
  · show v.length < 2 ^ 16
    rw [hvl]; exact hkr

/-- At `ib_flags_at`'s view. -/
theorem psTransfer_passPS_faView : CheckBlock.PSTransfer (PassPS Iota.FlagsAt.Forms.faView) :=
  psTransfer_passPS faReduce_faView

end ConLecheX86.Prove.F11.Drv.PSReduce
