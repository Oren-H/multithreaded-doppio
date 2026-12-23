import ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81
import ConLecheX86.Prove.F11.Tbl.CheckTables151
import ConLecheX86.Prove.F11.G2.AbsSorts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Prove.F11.Tbl.CheckTables151
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

open_if_ns ConLecheX86.F2.Prove.F11.Tbl
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env.Halves (halves words_halves)
open ConLecheX86.Prove.F11.Tbl.CheckTablesAux (allM_cons_true allM_nil hlb_run halves_getD tq_split lo_putW and_ne)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesAux
open ConLecheX86.Prove.F11.Tbl.CheckTablesHdr (live_ent hdrD_of_ent bit8_toNat fld8_lt hi16_toNat fld16_lt hi16_eq_iff hi16_shr liveNm_ext)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesHdr
open ConLecheX86.Prove.F11.Tbl.CheckTables151 (TQes tqes_of Frame W frame7 wpS_ent ro_rd frame_weak any_frame any_absorb flag0 lo32_putW)
open ConLecheX86.Prove.F11.Tbl.CheckTablesTail81 (exitS_ent81 flag0_81 flag1_81 flag2_81 lo32_put81 u_eq81 sat81w_ge sat81w_inc sat81w_lt)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_body {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hlp : (allLPK T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hcr : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hhlb : (F2.Prove.F5.HasLooseBVar.hlbInKV T.V nd).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hef : (envFindK T nd).Meets 0 (Kraken.Labels.label! "env_find"))
    (het : (envFindTableK T nd).Meets 0 (Kraken.Labels.label! "env_find_table"))
    (es : List (Option ProjTableH))
    (hdr : List (BitVec 64)) (a : IArgs T CtA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (checkTablesC T nd).args a t.noMem) (hacc : (checkTablesC T nd).acc a t.noMem)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hes : TQes a.a.pa a.a.p a.a.ts a.a.q a.a.ws es) (hhdr : InRO a.a.R a.a.pa hdr)
    (hsh : ShapeHdr a.a.R a.a.b a.a.p hdr) (g : BG T) :
    (cuts T nd es hdr a R ra t).Region ((checkTablesC T nd).Outcome 0 a R ra t) (.body g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept⟩, hi12, hlt, hr13, ⟨hil, htb⟩, hwo, hob, hjn, hdone, hbd,
    hrep, hgeo, hka, hext, hφ, hext_pk⟩ := id hpre
  obtain ⟨hS, hB, ⟨hdi, hshape, hlive, hnames, htq, hbl⟩, hrep0, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka0, hra, ⟨hrR, hrQ⟩, harea⟩ := id hacc
  obtain ⟨hesl, hts, hwl, hqb, hw0, hent⟩ := id hes
  obtain ⟨hhl9, hK, hnP, -, -, hlps, hms⟩ := id hsh
  have hesi := hent g.i hil
  rw [htb] at hesi
  obtain ⟨hnm, hlpe, hnpe, o', hwo', hok, hol, htab⟩ := hesi
  have hlen : a.a.ws.length ≤ 2 ^ 61 := by omega
  have h2w : 2 ≤ tabWords g.t.numFields := by unfold tabWords; omega
  have hoo : o' = g.o := by
    rw [hwo] at hwo'
    have h := congrArg BitVec.toNat hwo'
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    have := a.a.q.isLt
    omega
  subst hoo
  obtain ⟨htwl, -, htnf, htnp, hsz, htbj⟩ := htab
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  replace harea : StackArea a.lo t.regs.rsp.toBitVec := harea
  replace hal : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    omega
  have hts56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  rw [hts56] at hsr hsw
  have hRh : RdOK s.regs.rbp.toBitVec (8 * hdr.length) := by rw [hrbp]; exact ro_rd hrR hhdr
  have hRt : RdOK s.regs.r13.toBitVec (4 * (halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).length) := by
    rw [ConLecheX86.Prove.Env.Halves.length_halves, List.length_take, List.length_drop, hr13]
    exact hrQ.sub (8 * g.o) _ (by omega)
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have hRa : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by
    rw [hB']; exact RdOK.of_wr hka.1.2.1
  have hhl : (halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).length =
      4 + 2 * ((g.t.numFields + 1) / 2) := by
    rw [ConLecheX86.Prove.Env.Halves.length_halves, htwl]; omega
  have hnf : g.t.numFields < 2 ^ 32 := by rw [← htnf]; exact (hi32 _ 0).isLt
  have hj64 : (BitVec.ofNat 64 g.j).toNat = g.j := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hnfw : (BitVec.setWidth 64 ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD 1 0#32)).toNat =
      g.t.numFields := by
    rw [BitVec.toNat_setWidth, halves_getD]
    show (hi32 _ 0).toNat % 2 ^ 64 = _
    rw [htnf]; omega
  have htmem : g.t ∈ a.a.ts := by
    rw [hts, List.mem_filterMap]; exact ⟨_, List.getElem_mem hil, htb⟩
  simp only [Frame, ConLecheX86.F2.Prove.F7.KCells, StoreCells2] at hmem ⊢
  rw [← hB'] at hmem ⊢
  xrun hk
  case ht.h.h =>
    rename_i heq _ _ _ _
    have hjN : g.j = g.t.numFields := by
      have := congrArg BitVec.toNat heq
      omega
    obtain ⟨me, hmeRO, hmel, hmname, -, -, -, -, -, -⟩ := hms g.i hlt
    have haddr : ConLecheX86.Prove.F11.G2.shMembers hdr + BitVec.ofNat 64 (40 * g.i) =
        hdr.getD 6 0#64 + s.regs.r12.toBitVec * 40#64 := by
      show hdr.getD 6 0#64 + BitVec.ofNat 64 (40 * g.i) = _
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi12]
      omega
    rw [haddr] at hmeRO
    have hmeRd : RdOK (hdr.getD 6 0#64 + s.regs.r12.toBitVec * 40#64) (8 * me.length) := ro_rd hrR hmeRO
    refine wpS_ent (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (ro_take hmeRO))))))))) ?_
    have hmemb : a.a.p.members.getD g.i default = a.a.p.members[g.i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hmemb] at hnm
    have hnameq : a.a.p.members[g.i].cvT.name = a.a.p.members[g.i].declared.name :=
      hnames _ (List.getElem_mem hlt)
    have hlnm0 : (a.σ.store.decodeN g.t.structName).isSome := by
      have h := (hlive.1 _ (List.getElem_mem hlt)).1.2.1
      rw [hnm, ← hnameq]; exact h
    have hlnm : (g.σ.store.decodeN g.t.structName).isSome := CheckTablesHdr.liveNm_ext hext hlnm0
    have hvname : (BitVec.setWidth 64 (BitVec.setWidth 32 (me.getD 0 0#64 >>> 0))).toNat = g.t.structName := by
      rw [BitVec.ushiftRight_zero]
      show (BitVec.setWidth 64 (lo32 me 0)).toNat = _
      rw [BitVec.toNat_setWidth, hnm, ← hnameq, ← hmname]
      have h5 := (lo32 me 0).isLt
      omega
    have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h := harea.below (n := 64) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by
        rw [htsp]; bv_omega] at h
    xrun hk
    refine F2.Prove.F7.wpS_callK (V := T.V) (F := ?F1) ?htgt hef
      (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨g.t.structName⟩⟩ : KArgs T.V N1)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case htgt => xtgt
    case hmem => rw [hB']; simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; xent
    case h14 => rw [h14]; exact hS
    case h15 => exact hB'
    case hregs => exact ⟨hvname, hlnm⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea8
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · xdropk hm'
    case hret =>
      intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      xrun hk
      case ht =>
        xend
        refine ConLecheX86.F2.Prove.F11.ibC.out_end T Exit.GiveUp.exhausted ?_ ?_ ?_ hkept ?_
        · exact h14
        · exact h15
        · first | rfl | exact hdf | assumption
        · xdropk (ConLecheX86.Prove.F11.Tbl.CheckTables151.any_frame hm)
      refine F2.Prove.F7.wpS_callK (V := T.V) (F := ?F2) ?htgt2 het
        (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨g.t.structName⟩⟩ : KArgs T.V N1)
        ?hmem2 ?h142 ?h152 ?hregs2 ?hrep2 ?hn2 ?htop2 ?hlo2 ?hneed2 ?hacc2 ?hxacc2 ?harea2 ?hal2 ?hdf2 ?hret2
        ?hend2
      case htgt2 => xtgt
      case hmem2 => simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; xent
      case h142 => rw [h14]; exact hS
      case h152 => exact hB'
      case hregs2 => exact ⟨hvname, CheckTablesHdr.liveNm_ext hext1 hlnm⟩
      case hrep2 => exact hrep1
      case hn2 => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case htop2 => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case hlo2 => exact hlim
      case hneed2 => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc2 => exact hka.of_geom hgeo1
      case hxacc2 => trivial
      case harea2 => exact harea8
      case hal2 => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf2 => first | rfl | exact hdf
      case hend2 =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · xdropk hm'
      case hret2 =>
        intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        xrun hk
        case ht =>
          xend
          refine ConLecheX86.F2.Prove.F11.ibC.out_end T Exit.GiveUp.reject ?_ ?_ ?_ hkept ?_
          · exact h14
          · exact h15
          · first | rfl | exact hdf | assumption
          · xdropk (ConLecheX86.Prove.F11.Tbl.CheckTables151.any_frame hm)
        have hnz1 : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
        have hz2 : s2.regs.rax.toBitVec = 0#64 := by assumption
        have hr1 : s1.regs.rax.toBitVec = 0#64 ↔ v = none := hres1
        have hr2 : s2.regs.rax.toBitVec = 0#64 ↔ v2 = none := hres2
        have hv1 : v ≠ none := fun h => by rw [hr1.2 h] at hnz1; simp at hnz1
        have hv2 : v2 = none := hr2.1 hz2
        have hf1 : @EnvV.find? RState T.I a.fe g.t.structName g.σ = .ok (v, σ1) := hM1
        have hf2 : @EnvV.findTable? RState T.I a.fe g.t.structName σ1 = .ok (v2, σ2) := hM2
        have hdrop : g.t.bodies.toList.drop g.j = [] :=
          List.drop_eq_nil_of_le (by rw [Array.length_toList, hsz]; omega)
        have hallm : g.t.bodies.toList.allM (@CtModel.bodyCheck RState T.I a.fe g.t) g.σi
            = .ok (true, g.σ) := hbd true g.σ (by rw [hdrop]; exact allM_nil)
        have htabok : @checkStructProjTableF2 RState T.I g.t a.fe g.σi = .ok ((), σ2) :=
          tab_ok hsz hallm hf1 hv1 hf2 hv2
        have hr13b : s.regs.r13.toBitVec = s.regs.rbx.toBitVec + BitVec.ofNat 64 (8 * g.o) := by
          rw [hrbx]; exact hr13
        xcut (.tab ⟨g.i + 1, σ2, x2, φ2⟩)
        · refine ⟨⟨htsp, hrbx, hrbp, h14, h15, ?_, hkept⟩, ?_, by omega, ?_, hrep2,
            ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2)),
            (hka.of_geom hgeo1).of_geom hgeo2, hext.trans (hext1.trans hext2),
            Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans hext2) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk))⟩
          · first | rfl | exact hdf | assumption
          · show (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1
            simp only [BitVec.toNat_add, hi12, BitVec.toNat_ofNat]
            omega
          · intro σ' h
            apply hdone
            rw [@CtModel.ctab_some RState T.I a.fe es g.i g.t hil htb, RM.bind_ok htabok]
            exact h
        · simp only [Frame, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [tq_split s.regs.rbx.toBitVec a.a.ws g.o (tabWords g.t.numFields) hol, ← hr13b]
          have hm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
          have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm1
          have hm3 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_right (sepConj_mono_left (ro_give hmeRO)))))))))) hm2
          first | xsep hm3 | (xnormt; xsep hm3)
        · show (a.a.p.members.length - (g.i + 1)) * W + (W - 1) <
            (a.a.p.members.length - g.i) * W + (g.t.numFields - g.j)
          unfold W; omega
  case h.h.h.hf =>
    rename_i hne
    have hjlt : g.j < g.t.numFields := by
      have h1 := beq_eq_false_iff_ne.1 hne
      have h2 : (BitVec.ofNat 64 g.j).toNat ≠ (BitVec.setWidth 64
          ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD 1 0#32)).toNat :=
        fun h => h1 (BitVec.eq_of_toNat_eq h)
      omega
    have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h := harea.below (n := 64) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by
        rw [htsp]; bv_omega] at h
    have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
    have hφT : g.φ ≤ fuelTop := Nat.le_trans hφ hφt
    have hjb : g.j < g.t.bodies.size := by omega
    have hbmem : g.t.bodies[g.j] ∈ g.t.bodies.toList := Array.getElem_mem_toList hjb
    have hlb : LiveE g.σ.store g.t.bodies[g.j] := (hbl g.t htmem _ hbmem).ext hext
    obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
    obtain ⟨hb1, hb2, hb32⟩ := live_bounds hrep.1 hvb
    replace hb2 := (fun (n : Nat) (h : n + 2 ≤ g.x.img.us.length) => h) g.t.bodies[g.j] hb2
    replace hb32 := (fun (n : Nat) (h : n < 2 ^ 32) => h) g.t.bodies[g.j] hb32
    have hbv : ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD (g.j + 4) 0#32).toNat =
        g.t.bodies[g.j] := by
      rw [halves_getD, Nat.add_comm]; exact htbj g.j hjb
    have hbv' : (BitVec.setWidth 64 ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD
        ((BitVec.ofNat 64 g.j).toNat + 4) 0#32)).toNat = g.t.bodies[g.j] := by
      rw [BitVec.toNat_setWidth, hj64, hbv]; omega
    xrun hk
    generalize hbw : BitVec.setWidth 64 ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD
        ((BitVec.ofNat 64 g.j).toNat + 4) 0#32) = bw
    have hbwn : bw.toNat = g.t.bodies[g.j] := by rw [← hbw]; exact hbv'
    have hbwl : bw.toNat < g.x.img.us.length := by omega
    xrun hk
    rw [hbwn, ← lo32_hdrAt_ct g.x.img.us g.t.bodies[g.j]]
    refine F2.Prove.F7.wpS_callK (V := T.V) (F := ?F1A) ?htgtA hlp
      (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
        ⟨a.a.R, hdr.getD 4 0#64, a.a.p.lps, g.t.bodies[g.j]⟩⟩ : KArgs T.V LpsE)
      ?hmemA ?h14A ?h15A ?hregsA ?hrepA ?hnA ?htopA ?hloA ?hneedA ?haccA ?hxaccA ?hareaA ?halA ?hdfA ?hretA ?hendA
    case htgtA => xtgt
    case hmemA => simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hB']; xent
    case h14A => exact hS'
    case h15A => exact hB'
    case hregsA => exact ⟨rfl, hbwn, hlb, hlps,
      AbsSorts.decNs_isSome _ (fun n hn => liveNm_ext hext (hlive.2.2 n hn))⟩
    case hrepA => exact hrep
    case hnA => exact hφT
    case htopA => exact hφT
    case hloA => exact hlim
    case hneedA => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case haccA => exact hka
    case hxaccA => exact hrR
    case hareaA => exact harea'
    case halA => exact hal'
    case hdfA => first | rfl | exact hdf
    case hendA =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · xdropk hm'
    case hretA =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      have hM1 : @allLevelParamsDefined RState T.I a.a.p.lps g.t.bodies[g.j] g.σ = .ok (v1, σ1) := hm1
      have hG1 : KGeom T.V g.x x1 := hgeo1
      have hX1 : g.σ.store.Ext σ1.store := hext1
      have hX1_pk := hext1_pk
      have hΦ1 : φ1 ≤ g.φ := hφ1
      have hr1 : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
      generalize hcb : (BitVec.setWidth 32 (ConLecheX86.Prove.Store.hdrAt g.x.img.us g.t.bodies[g.j]) &&& 256#32 == 0#32) = cb at *
      xrun hk
      refine F2.Prove.F7.wpS_callK (V := T.V) (F := ?F2A) ?htgtB hcr
        (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨g.t.bodies[g.j]⟩⟩ : KArgs T.V E1)
        ?hmemB ?h14B ?h15B ?hregsB ?hrepB ?hnB ?htopB ?hloB ?hneedB ?haccB ?hxaccB ?hareaB ?halB ?hdfB ?hretB
        ?hendB
      case htgtB => xtgt
      case hmemB => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
      case h14B => exact hS'
      case h15B => exact hB'
      case hregsB => exact ⟨hbwn, hlb.ext hX1⟩
      case hrepB => exact hrep1
      case hnB => exact Nat.le_trans hΦ1 hφT
      case htopB => exact Nat.le_trans hΦ1 hφT
      case hloB => exact hlim
      case hneedB => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case haccB => exact hka.of_geom hG1
      case hxaccB => trivial
      case hareaB => exact harea'
      case halB => exact hal'
      case hdfB => first | rfl | exact hdf
      case hendB =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · xdropk hm'
      case hretB =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        have hM2 : @constsResolveFFastF2 RState T.I a.fe g.t.bodies[g.j] σ1 = .ok (v2, σ2) := hm2
        have hG2 : KGeom T.V g.x x2 := hG1.trans hgeo2
        have hX2 : g.σ.store.Ext σ2.store := hX1.trans hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
        have hΦ2 : φ2 ≤ g.φ := Nat.le_trans hφ2 hΦ1
        have hr2 : s2.regs.rax.toBitVec.toNat = v2.toNat := hres2
        have hf1 : BitVec.setWidth 32 (putW ((0#64).replaceLow (BitVec.ofNat 8 cb.toNat)) 0 Width.W32
            (BitVec.setWidth 32 ((0#64).replaceLow (BitVec.ofNat 8 cb.toNat)) &&&
              BitVec.setWidth 32 s1.regs.rax.toBitVec)) ≠ 0#32 →
            (BitVec.setWidth 32 (ConLecheX86.Prove.Store.hdrAt g.x.img.us g.t.bodies[g.j]) &&& 256#32 == 0#32) = true ∧
              v1 = true := by
          intro h
          rw [lo32_putW] at h
          obtain ⟨h1, h2⟩ := and_ne h
          exact ⟨by rw [hcb]; exact flag0 h1, resB_true hr1 (beq_eq_false_iff_ne.mpr h2)⟩
        refine wpS_ent ?_ (CheckTablesTail81.tail T hk nd hhlb es hdr a R ra t hargs hacc hal hes hhdr hsh g s
          hpre hjlt hjb hlb bw hbwn v1 v2 σ1 σ2 x2 φ2 hM1 hM2 hrep2 hG2 hX2 hΦ2 hX2_pk _ hf1 _
          rfl rfl rfl rfl rfl rfl rfl rfl hkept hr2)
        simp only [Frame, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        xent

/-! ## The theorem -/

/-- **`ib_check_tables` meets `checkTablesC T nd`** on every host that holds the file's code, at every placement
`k`, whenever its five callees meet theirs. -/
theorem ct_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hlp : (allLPK T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hcr : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hhlb : (F2.Prove.F5.HasLooseBVar.hlbInKV T.V nd).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hef : (envFindK T nd).Meets 0 (Kraken.Labels.label! "env_find"))
    (het : (envFindTableK T nd).Meets 0 (Kraken.Labels.label! "env_find_table")) :
    (checkTablesC T nd).Meets 0 (Kraken.Labels.label! "ib_check_tables") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨-, -, ⟨-, hshape, -, -, htq, -⟩, -⟩ := id hargs
  obtain ⟨es, hes⟩ := tqes_of htq
  obtain ⟨hdr, hhdr, hsh⟩ := hshape
  exact (cuts T nd es hdr x R ra t).runs_label
    (fun | .entry => r_entry T hk nd es hdr x R ra t hes hhdr
         | .tab g => r_tab T hk nd es hdr x R ra t hargs hacc hes hhdr hsh g
         | .body g => r_body T hk nd hlp hcr hhlb hef het es hdr x R ra t hargs hacc hal hes hhdr hsh g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_check_tables_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_tables k) (nd : Nat)
    (hlp : (allLPK T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hcr : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hhl : (F2.Prove.F5.HasLooseBVar.hlbInKV T.V nd).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hef : (envFindK T nd).Meets 0 (Kraken.Labels.label! "env_find"))
    (het : (envFindTableK T nd).Meets 0 (Kraken.Labels.label! "env_find_table")) :
    (checkTablesC T nd).Meets 0 (Kraken.Labels.label! "ib_check_tables") :=
  ct_meets_code T (code_eq_text ▸ hk) nd hlp hcr hhl hef het

end ConLecheX86.F2.Prove.F11.Tbl.CheckTables151
