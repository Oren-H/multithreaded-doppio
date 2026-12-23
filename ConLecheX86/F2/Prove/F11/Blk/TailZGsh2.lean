import ConLecheX86.F2.Prove.F11.Blk.TailZShape2
import ConLecheX86.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.Blk.RbCsFlat2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F11 (lo32 hi32 RO InRO shRecs TierI IArgs)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 csA msA rsA MsUpTo MsNIdx RsUpTo
  CountsOK mRecs)
open ConLecheX86.F2.Prove.F11.Blk.TailZShape

variable [XHost] (T : TierI) {nd : Nat}

/-- **`SH_BLOCK`** of the final header: the BLOCK word `bb + 8 o` of the entry the block was read from. -/
theorem zGsh_blk {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {hdr : List (BitVec 64)} {nc bits : Nat} (hhdr : HdrN a hdr nc) :
    ∃ o, (hdrFin hdr bits).getD 5 0#64 = a.a.b.bb + BitVec.ofNat 64 (8 * o) ∧
      F1.Decl.BlockAt a.a.b.bw a.a.b.top o a.a.block :=
  ⟨a.a.o, by rw [hdrFin_getD_ne (by omega)]; exact hhdr.blk, hfx.ent.1.2.2.1.1.2.2.2.2.1⟩

omit [XHost] in
/-- **`SH_LPS`** of the final header: the block's level parameters in BLOCK. -/
theorem zGsh_lps {a : IArgs T RbA} {hdr : List (BitVec 64)} {nc bits : Nat} (hhdr : HdrN a hdr nc)
    {p : BlockShape} (hp : p.lps = lps0 a) :
    a.a.b.LpsL ((hdrFin hdr bits).getD 4 0#64) p.lps := by
  rw [hdrFin_getD_ne (by omega), hp]
  exact hhdr.lps

omit [XHost] in
/-- `hdrFin` keeps the high half of header word 3 (`SH_LVLS`). -/
theorem hi32_hdrFin3 {hdr : List (BitVec 64)} {bits : Nat} (h : 3 < hdr.length) :
    (hi32 (hdrFin hdr bits) 3).toNat = (hi32 hdr 3).toNat := by
  have hgs := hdrFin_getD3 (bits := bits) h
  have hlt := (hi32 hdr 3).isLt
  simp only [hi32, hgs]
  simp only [hi32] at hlt
  simp only [halves, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight] at hlt
  omega

omit [XHost] in
/-- **`SH_LVLS`** of the final header: the interned level list of the block's parameters, at any store where
`paramLevels` made it. -/
theorem zGsh_plv {st : Store} {a : IArgs T RbA} {hdr : List (BitVec 64)} {bits : Nat} {lvls : Handle}
    (hlen : 3 < hdr.length) (hplv : G4T.ParamLvlsAt st (lps0 a) lvls) (hlvlw : (hi32 hdr 3).toNat = lvls)
    {p : BlockShape} (hp : p.lps = lps0 a) :
    G4T.ParamLvlsAt st p.lps (hi32 (hdrFin hdr bits) 3).toNat := by
  rw [hi32_hdrFin3 hlen, hlvlw, hp]
  exact hplv

omit [XHost] in
/-- **`paramLevels` makes the interned level list** (`Dmatch.paramLevels_made`, read in G4T's words): what
the tail's `ib_param_levels` call gives `SH_LVLS`. -/
theorem zGsh_plvRun {lps : List Handle} {s s' : RState} {lv : Handle} (hwf : s.store.WF)
    (hn : ∀ n ∈ lps, (s.store.decodeN n).isSome) (hr : @paramLevelsMkF2 RState T.I lps s = .ok (lv, s')) :
    G4T.ParamLvlsAt s'.store lps lv := by
  obtain ⟨-, -, us, h1, h2, h3⟩ := ConLecheX86.F2.Prove.F11.Dmatch.paramLevels_made T hwf hn hr
  exact ⟨us, h1, h2, h3⟩

/-- **`MS_LPS`** of member `m` of the shape: its level parameters in BLOCK (`MsW.lps` of `TFx.ms`). -/
theorem zGsh_mlps {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {e sv : Handle} {large ip : Bool} {groups : List (List (CValH × Nat))} {recsL : List RecShape}
    (hgl : groups.length = a.a.nT) :
    ∀ m (hm : m < (zShapeAt T a groups recsL e sv large ip g.ns).members.length),
      a.a.b.LpsL (g.mw.getD (5 * m + 3) 0#64)
        ((zShapeAt T a groups recsL e sv large ip g.ns).members[m]).cvT.levelParams := by
  intro m hm
  have hcvl : (cvTs a).length = a.a.nT := hfx.tlen
  have hnsl : g.ns.length = a.a.nT := by
    rw [memberCounts_length T _ _ _ _ _ _ _ _ _ _ hfx.cnt, hcvl]
  have hmeml : (membersOf T a g.ns groups).length = a.a.nT := by
    simp only [membersOf, List.length_map, List.length_zip, hcvl, hnsl, hgl, Nat.min_self]
  have hmn : m < a.a.nT := by
    have : m < (membersOf T a g.ns groups).length := hm
    omega
  have hw := hfx.ms.2 m (cvTs a)[m] hmn (List.getElem?_eq_getElem (by omega))
  have hmt : (zShapeAt T a groups recsL e sv large ip g.ns).members[m] =
      ⟨(cvTs a)[m]'(by omega), (cvTs a)[m]'(by omega), g.ns[m]'(by omega), groups[m]'(by omega)⟩ := by
    show (membersOf T a g.ns groups)[m] = _
    simp only [membersOf, List.getElem_map, List.getElem_zip]
  rw [hmt]
  exact hw.lps

/-- **`MS_CTOR0`** of member `m` of the shape: the count of the constructors of the members before it (the
groups `ib_ctor_groups` made, `cgGroups`; its MS word 2, `cgMs`). -/
theorem zGsh_ctor0 {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {e sv : Handle} {large ip : Bool} {groups : List (List (CValH × Nat))} {recsL : List RecShape}
    (X : CGArgs RState) (hXbw : X.bw = a.a.b.bw) (hXo : X.o = a.a.o)
    (hXblock : X.block = a.a.block) (hXk : X.k = a.a.nT)
    (hmw : g.mw = @cgMs RState T.I X) (hgr : groups = @cgGroups RState T.I X) :
    ∀ m (hm : m < (zShapeAt T a groups recsL e sv large ip g.ns).members.length),
      (ConLecheX86.Prove.F11.msCtor0 g.mw m).toNat =
        (((zShapeAt T a groups recsL e sv large ip g.ns).members.take m).map (·.ctors.length)).sum := by
  letI : IndCtx RState := T.I
  have hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block := hfx.ent.1.2.2.1.1.2.2.2.2.1
  have hcvl : (cvTs a).length = a.a.nT := hfx.tlen
  have hnsl : g.ns.length = a.a.nT := by
    rw [memberCounts_length T _ _ _ _ _ _ _ _ _ _ hfx.cnt, hcvl]
  have hgl : groups.length = a.a.nT := by rw [hgr, cgGroups, List.length_map, List.length_range, hXk]
  have hmeml : (membersOf T a g.ns groups).length = a.a.nT := by
    simp only [membersOf, List.length_map, List.length_zip, hcvl, hnsl, hgl, Nat.min_self]
  have hmwl : g.mw.length = 5 * a.a.nT := hfx.ms.1
  have hsplit := RbCut.split_some hblk
  have hplen := RbCut.parts_len hblk
  have hXctors : X.ctors = (ctors a).map fun c => (c.1, c.2.2) := by
    show cgCtors X.block = _
    rw [hXblock, cgCtors, hsplit]
  have hXnC : X.nC = X.ctors.length := by
    rw [hXctors, List.length_map]
    show (X.bw.getD X.o 0).toNat / 2 ^ 16 % 2 ^ 16 = _
    rw [hXbw, hXo]; exact hplen.2.1.symm
  have hgt : ∀ m (hm : m < groups.length), (groups[m]'hm).length = X.cnt m := by
    intro m hm
    have hmk : m < X.k := by omega
    have h : (groups.getD m []).length = X.cnt m := by
      rw [hgr, cgGroups, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmk]
      simp only [Option.map_some, Option.getD_some]
      rw [cgGroup_eq X hXnC m, List.length_map]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some] at h
    exact h
  have hsum : ∀ m, m ≤ (zShapeAt T a groups recsL e sv large ip g.ns).members.length →
      (((zShapeAt T a groups recsL e sv large ip g.ns).members.take m).map (·.ctors.length)).sum =
        X.ctor0 m := by
    intro m
    induction m with
    | zero => intro _; simp [CGArgs.ctor0]
    | succ m ih =>
      intro hm
      have hm' : m < (membersOf T a g.ns groups).length := hm
      rw [ctor0_succ, List.take_succ, List.map_append, List.sum_append, ih (by omega),
        List.getElem?_eq_getElem hm]
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      congr 1
      show ((membersOf T a g.ns groups)[m]'hm').ctors.length = _
      simp only [membersOf, List.getElem_map, List.getElem_zip]
      exact hgt m (by omega)
  intro m hm
  have hmn : m < a.a.nT := by
    have : m < (membersOf T a g.ns groups).length := hm
    omega
  have hmk : m < X.k := by omega
  have hXms : 5 * m + 2 < X.ms.length := by
    have := @cgMs_length RState T.I X; rw [← hmw] at this; omega
  have hw2 : g.mw.getD (5 * m + 2) 0#64 = BitVec.ofNat 64 (X.ctor0 m + 2 ^ 32 * X.cnt m) := by
    rw [hmw]; exact cgMs_getD_two X m hXms
  have htot := total_le_nC X
  have hnc16 : X.nC < 2 ^ 16 := by
    show (X.bw.getD X.o 0).toNat / 2 ^ 16 % 2 ^ 16 < 2 ^ 16
    exact Nat.mod_lt _ (by decide)
  have hc1 : X.ctor0 m + X.cnt m ≤ X.total := by
    rw [← ctor0_succ]
    have := ctor0_mono X (m + 1) (X.k - (m + 1))
    rw [show m + 1 + (X.k - (m + 1)) = X.k by omega] at this
    exact this
  have hc0 : (ConLecheX86.Prove.F11.msCtor0 g.mw m).toNat = X.ctor0 m := by
    rw [ConLecheX86.Prove.F11.msCtor0, lo32, hw2, lo32_toNat', BitVec.toNat_ofNat]; omega
  rw [hc0, hsum m (by omega)]

/-- **The CS rows of the shape** (`GShape.cs`, `GShape.csLps`' BLOCK half): the CS words `ib_ctor_groups` wrote
are the constructors of the groups in order, each with its level parameters in BLOCK. -/
theorem zGsh_cs {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {e sv : Handle} {large ip : Bool} {groups : List (List (CValH × Nat))} {recsL : List RecShape}
    {cw : List (BitVec 64)}
    (X : CGArgs RState) (hXbw : X.bw = a.a.b.bw) (hXbb : X.bb = a.a.b.bb) (hXo : X.o = a.a.o)
    (hXblock : X.block = a.a.block) (hXk : X.k = a.a.nT)
    (hcw : cw = @cgCsWords RState T.I X) (hgr : groups = @cgGroups RState T.I X) :
    ConLecheX86.Prove.F11.CsRep (zShapeAt T a groups recsL e sv large ip g.ns).allCtors cw ∧
      ∀ j (hj : j < (zShapeAt T a groups recsL e sv large ip g.ns).allCtors.length),
        a.a.b.LpsL (ConLecheX86.Prove.F11.csLps cw j)
          ((zShapeAt T a groups recsL e sv large ip g.ns).allCtors[j]).1.levelParams := by
  letI : IndCtx RState := T.I
  subst hcw hgr
  have hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block := hfx.ent.1.2.2.1.1.2.2.2.2.1
  have hcvl : (cvTs a).length = a.a.nT := hfx.tlen
  have hnsl : g.ns.length = a.a.nT := by
    rw [memberCounts_length T _ _ _ _ _ _ _ _ _ _ hfx.cnt, hcvl]
  have hgl : (@cgGroups RState T.I X).length = a.a.nT := by
    rw [cgGroups, List.length_map, List.length_range, hXk]
  have hsplit := RbCut.split_some hblk
  have hplen := RbCut.parts_len hblk
  have hXctors : X.ctors = (ctors a).map fun c => (c.1, c.2.2) := by
    show cgCtors X.block = _
    rw [hXblock, cgCtors, hsplit]
  have hXnC : X.nC = X.ctors.length := by
    rw [hXctors, List.length_map]
    show (X.bw.getD X.o 0).toNat / 2 ^ 16 % 2 ^ 16 = _
    rw [hXbw, hXo]; exact hplen.2.1.symm
  have hgt : ∀ m (hm : m < (@cgGroups RState T.I X).length),
      ((@cgGroups RState T.I X)[m]'hm).length = X.cnt m := by
    intro m hm
    simp only [cgGroups, List.getElem_map, List.getElem_range]
    rw [cgGroup_eq X hXnC m, List.length_map]
  have hpre : ∀ m, m ≤ (@cgGroups RState T.I X).length →
      (((@cgGroups RState T.I X).take m).map List.length).sum = X.ctor0 m := by
    intro m
    induction m with
    | zero => intro _; simp [CGArgs.ctor0]
    | succ m ih =>
      intro hm
      rw [ctor0_succ, List.take_succ, List.map_append, List.sum_append, ih (by omega),
        List.getElem?_eq_getElem (by omega : m < (@cgGroups RState T.I X).length)]
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [hgt m (by omega)]
  have hgd : ∀ t (ht : t < (@cgGroups RState T.I X).length) j (hj : j < ((@cgGroups RState T.I X)[t]'ht).length),
      (((@cgGroups RState T.I X).getD t []).getD j default) = ((@cgGroups RState T.I X)[t]'ht)[j]'hj := by
    intro t ht j hj
    have h1 : (@cgGroups RState T.I X).getD t [] = (@cgGroups RState T.I X)[t]'ht := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hall : (zShapeAt T a (@cgGroups RState T.I X) recsL e sv large ip g.ns).allCtors =
      (@cgGroups RState T.I X).flatten := by
    show ((membersOf T a g.ns (@cgGroups RState T.I X)).map (·.ctors)).flatten = _
    congr 1
    simp only [membersOf, List.map_map]
    show (((cvTs a).zip g.ns).zip (@cgGroups RState T.I X)).map Prod.snd = _
    rw [List.map_snd_zip]
    simp only [List.length_zip, hcvl, hnsl, hgl, Nat.min_self, Nat.le_refl]
  rw [hall]
  refine ⟨RbCsFlat.csRep_of_groups _ _ ?_ ?_, ?_⟩
  ·
    rw [cgCsWords_length]
    have h := hpre X.k (by omega)
    rw [List.take_of_length_le (by omega)] at h
    rw [h]
  ·
    intro t ht j hj
    rw [hpre t (by omega)]
    have hj' : j < X.cnt t := by rw [← hgt t ht]; exact hj
    obtain ⟨h1, h2, h3, -⟩ := zCsEntry T X hXbw hXbb hXo hXblock hXk hblk (by omega : t < X.k) hj'
    rw [hgd t ht j hj] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  ·
    intro j hj
    have h := RbCsFlat.csLps_of_groups (Loc := fun L lps => a.a.b.LpsL L lps) (@cgGroups RState T.I X)
      (@cgCsWords RState T.I X) 0 ?_ j hj
    · simp only [Nat.zero_add] at h
      exact h
    · intro t ht jj hjj
      simp only [Nat.zero_add]
      rw [hpre t (by omega)]
      have hj' : jj < X.cnt t := by rw [← hgt t ht]; exact hjj
      obtain ⟨-, -, -, h4⟩ := zCsEntry T X hXbw hXbb hXo hXblock hXk hblk (by omega : t < X.k) hj'
      rw [hgd t ht jj hjj] at h4
      exact h4

end ConLecheX86.F2.Prove.F11.Blk.RbTail
