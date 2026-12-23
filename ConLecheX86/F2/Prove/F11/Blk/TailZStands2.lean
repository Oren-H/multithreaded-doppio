import ConLecheX86.F2.Prove.F11.Blk.TailZShape2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockStandsExt2
import ConLecheX86.F2.Prove.F11.Blk.TailLpsLive2
import ConLecheX86.F2.Prove.F11.Blk.TailZGsh2
import ConLecheX86.F2.Prove.F11.Blk.RbNIdxRoom2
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

omit [XHost] in
/-- `mRecs` keeps each recursor's constant. -/
theorem zmRecs_cvR {σ : Type} [IndCtx σ] (nms : List Handle) :
    ∀ (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) (s s' : σ) (L : List RecShape),
      (@mRecs σ _ nms rs) s = .ok (L, s') → L.map (·.cvR) = rs.map (·.1)
  | [], s, s', L, h => by
    simp only [mRecs, List.mapM_nil] at h
    obtain ⟨h1, -⟩ := RbCut.RbmAux.pure_ok h
    subst h1; rfl
  | r :: rs, s, s', L, h => by
    simp only [mRecs, List.mapM_cons] at h
    obtain ⟨b, s1, hb, h⟩ := RbCut.RbmAux.bind_ok h
    obtain ⟨bs, s2, hbs, h⟩ := RbCut.RbmAux.bind_ok h
    obtain ⟨h1, -⟩ := RbCut.RbmAux.pure_ok h
    subst h1
    obtain ⟨tg, s3, -, hb⟩ := RbCut.RbmAux.bind_ok hb
    obtain ⟨h2, -⟩ := RbCut.RbmAux.pure_ok hb
    subst h2
    rw [List.map_cons, List.map_cons, zmRecs_cvR nms rs s1 s2 bs hbs]

/-- **The records stand for the shape** at an exit of rb27-rb29 (`Psmall.stands` for every `e`, `Pflags.stands`). -/
theorem zStands {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {e sv lvls : Handle} {large ip : Bool} {hdr cw : List (BitVec 64)}
    {groups : List (List (CValH × Nat))} {recsL : List RecShape}
    (hhdr : HdrN a hdr g.nc) (hsort : (hi32 hdr 2).toNat = sv)
    (hgroups : (@blockGroups RState T.I (names a) lvls a.a.nPd a.a.nT
      ((ctors a).map fun c => (c.1, c.2.2))) g.σ = .ok (groups, g.σ))
    (hrecsL : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ))
    (X : CGArgs RState) (hXbw : X.bw = a.a.b.bw) (hXbb : X.bb = a.a.b.bb) (hXo : X.o = a.a.o)
    (hXblock : X.block = a.a.block) (hXk : X.k = a.a.nT)
    (hmw : g.mw = @cgMs RState T.I X) (hcw : cw = @cgCsWords RState T.I X)
    (hgr : groups = @cgGroups RState T.I X) (hnc : g.nc = @CGArgs.total RState T.I X)
    (hrt : g.rt.toNat = a.rt.toNat + 72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR
      + round8 (4 * a.a.nT) + round8 (4 * a.a.nC))
    (hsvl : Leaf.LiveL g.σ.store sv)
    (hplv : G4T.ParamLvlsAt g.σ.store (lps0 a) lvls) (hlvlw : (hi32 hdr 3).toNat = lvls) :
    Stands T a g.σ.store (zShapeAt T a groups recsL e sv large ip g.ns)
      (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))) g.mw cw g.rw g.rt := by
  letI : IndCtx RState := T.I
  have hargs := hfx.ent.1.2.2.1.1
  have hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block := hargs.2.2.2.2.1
  have hlive : RbLive a.σ.store a.a := hargs.2.2.2.2.2.2.2
  have hx : a.σ.store.Ext g.σ.store := hfx.ext
  have hx_pk := hfx.ext_pk
  have hsplit := RbCut.split_some hblk
  have hplen := RbCut.parts_len hblk
  have hcvl : (cvTs a).length = a.a.nT := hfx.tlen
  have hnsl : g.ns.length = a.a.nT := by
    rw [memberCounts_length T _ _ _ _ _ _ _ _ _ _ hfx.cnt, hcvl]
  have hgl : groups.length = a.a.nT := by rw [hgr, cgGroups, List.length_map, List.length_range, hXk]
  have hwf : (@IndCtx.store RState T.I a.σ).WF := by rw [T.store_eq]; exact hfx.rep.1.wf
  have hwf' : (@IndCtx.store RState T.I g.σ).WF := by rw [T.store_eq]; exact hfx.repG.1.wf
  have hty : ∀ r ∈ recs a, ((@IndCtx.store RState T.I a.σ).viewE? r.1.type).isSome := by
    intro r hr
    rw [T.store_eq]
    obtain ⟨d, hd, hdc, -⟩ := RbCut.mem_rec hblk hr
    have h := hlive.cv d hd
    rw [hdc] at h
    exact h.1.2
  have hrs := rs_out hfx hblk hwf hwf' hty hrecsL (p := zShapeAt T a groups recsL e sv large ip g.ns) rfl
  have hcvT : ∀ cv ∈ cvTs a, G2.CVLiveN a.σ.store cv := by
    intro cv hcv
    obtain ⟨c, hc, rfl⟩ := RbCut.mem_type hblk hcv
    exact hlive.cv c hc
  have hXctors : X.ctors = (ctors a).map fun c => (c.1, c.2.2) := by
    show cgCtors X.block = _
    rw [hXblock, cgCtors, hsplit]
  have hct : ∀ grp ∈ groups, ∀ c ∈ grp, G2.CVLiveN a.σ.store c.1 := by
    intro grp hgrp c hc
    rw [hgr, cgGroups, List.mem_map] at hgrp
    obtain ⟨m, -, rfl⟩ := hgrp
    have hc' := (List.mem_filter.mp hc).1
    rw [hXctors, List.mem_map] at hc'
    obtain ⟨d, hd, rfl⟩ := hc'
    obtain ⟨c', hc'b, hc'e⟩ := RbCut.mem_ctor hblk hd
    rw [← hc'e]
    exact hlive.cv c' hc'b
  have hmem : ∀ ms ∈ membersOf T a g.ns groups, G2.CVLiveN a.σ.store ms.cvT ∧ ms.declared = ms.cvT ∧
      ∀ c ∈ ms.ctors, G2.CVLiveN a.σ.store c.1 := by
    intro ms hms
    simp only [membersOf, List.mem_map] at hms
    obtain ⟨q, hq, rfl⟩ := hms
    exact ⟨hcvT _ (List.of_mem_zip (List.of_mem_zip hq).1).1, rfl, hct _ (List.of_mem_zip hq).2⟩
  have hmr := @mRecs_rules RState T.I (names a) (recs a) g.σ g.σ recsL hrecsL
  have hmc := @zmRecs_cvR RState T.I (names a) (recs a) g.σ g.σ recsL hrecsL
  have hrc : ∀ rc ∈ recsL, F7.LiveE a.σ.store rc.cvR.type ∧ ∀ ru ∈ rc.rules, F7.LiveE a.σ.store ru.rhs := by
    intro rc hrc
    have h1 : rc.cvR ∈ (recs a).map (·.1) := by rw [← hmc]; exact List.mem_map_of_mem hrc
    have h2 : rc.rules ∈ (recs a).map (·.2.2.2.2) := by rw [← hmr]; exact List.mem_map_of_mem hrc
    obtain ⟨r1, hr1, hr1e⟩ := List.mem_map.mp h1
    obtain ⟨r2, hr2, hr2e⟩ := List.mem_map.mp h2
    obtain ⟨d1, hd1, hd1c, -⟩ := RbCut.mem_rec hblk hr1
    obtain ⟨d2, hd2, -, hd2r⟩ := RbCut.mem_rec hblk hr2
    refine ⟨?_, fun ru hru => ?_⟩
    · have h := hlive.cv d1 hd1
      rw [hd1c, hr1e] at h
      exact h.1.2
    · have hru' : ru ∈ recRules d2 := by rw [hd2r, hr2e]; exact hru
      exact hlive.rhsLive d2 hd2 ru hru'
  have hlps : (zShapeAt T a groups recsL e sv large ip g.ns).lps = lps0 a :=
    lps_zip (by rw [hnsl, hcvl]) (by rw [hgl, hcvl]) _ _ _ _ _ _ _
  have hXnC : X.nC = a.a.nC := by
    show (X.bw.getD X.o 0).toNat / 2 ^ 16 % 2 ^ 16 = _
    rw [hXbw, hXo]; rfl
  refine ⟨?_, zG2ShapeIn T hfx hhdr hsort hgroups hrecsL X hXbw hXbb hXo hXblock hXk hmw hcw hgr hnc hrs.2,
    zDrvShapeIn T hfx hhdr hsort hgroups hrecsL X hXbw hXbb hXo hXblock hXk hmw hcw hgr hnc hrs.2, hrs.1, hrs.2,
    ⟨?_, ?_, ?_⟩, zGsh_blk T hfx hhdr, zGsh_lps T hhdr hlps, zGsh_ctor0 T hfx X hXbw hXo hXblock hXk hmw hgr,
    zGsh_mlps T hfx hgl, (zGsh_cs T hfx X hXbw hXbb hXo hXblock hXk hcw hgr).1,
    (zGsh_cs T hfx X hXbw hXbb hXo hXblock hXk hcw hgr).2,
    shNIdxRoom_of_tfx (p := zShapeAt T a groups recsL e sv large ip g.ns) hfx rfl,
    zGsh_plv T (by have := hhdr.len; omega) hplv hlvlw hlps, ?_⟩
  ·
    refine ⟨?_, ?_, ?_, ?_, hfx.ms.1, ?_, hfx.rs.1, hrt⟩
    · rw [hdrFin_length]; exact hhdr.len
    · show (hdrFin _ _).getD 6 0#64 = _
      rw [hdrFin_getD_ne (by omega)]; exact hhdr.ms
    · show (hdrFin _ _).getD 7 0#64 = _
      rw [hdrFin_getD_ne (by omega)]; exact hhdr.cs
    · show (hdrFin _ _).getD 8 0#64 = _
      rw [hdrFin_getD_ne (by omega)]; exact hhdr.rs
    · rw [hcw, cgCsWords_length]
      have := total_le_nC X
      rw [hXnC] at this
      omega
  ·
    refine ⟨fun ms hms => ?_, hsvl, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hmem ms hms
      rw [h2]
      exact ⟨G2.CVLiveN.ext hx h1, F7.LiveE.ext hx h1.1.2, fun c hc => G2.CVLiveN.ext hx (h3 c hc)⟩
    · rw [hlps]; exact lps0_live hfx
  ·
    refine ⟨fun ms hms => ?_, fun rc hrc1 => F7.LiveE.ext hx (hrc rc hrc1).1, hsvl⟩
    obtain ⟨h1, h2, h3⟩ := hmem ms hms
    rw [h2]
    exact ⟨F7.LiveE.ext hx h1.1.2, F7.LiveE.ext hx h1.1.2, fun c hc => F7.LiveE.ext hx (h3 c hc).1.2⟩
  ·
    intro rc hrc'
    exact RcLive.ext hx ⟨(hrc rc hrc').1, (hrc rc hrc').2⟩
  ·
    intro rc hrc'
    have h1 : rc.cvR ∈ (recs a).map (·.1) := by rw [← hmc]; exact List.mem_map_of_mem hrc'
    obtain ⟨r1, hr1, hr1e⟩ := List.mem_map.mp h1
    obtain ⟨d1, hd1, hd1c, -⟩ := RbCut.mem_rec hblk hr1
    have h := hlive.cv d1 hd1
    rw [hd1c, hr1e] at h
    exact G2.CVLiveN.ext hx h

end ConLecheX86.F2.Prove.F11.Blk.RbTail
