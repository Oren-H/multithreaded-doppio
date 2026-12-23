import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Prove.F11.Blk.TailFlags2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Blk.TailLpsBridge2
import ConLecheX86.F2.Prove.F11.Blk.TailLpsLive2
import ConLecheX86.F2.Prove.F11.Blk.TailSmall2
import ConLecheX86.F2.Prove.F11.Blk.TailZRun2
import ConLecheX86.F2.Prove.F11.Blk.TailZTail2
import ConLecheX86.F2.Prove.F11.Blk.TailZFxG2
import ConLecheX86.F2.Prove.F11.Blk.TailZRecs2
import ConLecheX86.Prove.F11.Leaf.FieldSortsModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE zx32)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo ipOf mSort mElim mRecs)

/-- `movl %eax, 28(%rbx)` keeps every word `HdrN` reads: it touches word 3 only, and `HdrN` reads words 0, 1,
4, 5, 6, 7, 8. -/
theorem zHdrN_set3 {T : TierI} {a : IArgs T RbA} {hdr : List (BitVec 64)} {nc : Nat} (v : BitVec 32)
    (h : HdrN a hdr nc) : HdrN a (hdr.set 3 (putW (hdr.getD 3 0#64) 4 .W32 v)) nc := by
  have e : ∀ j, j ≠ 3 → (hdr.set 3 (putW (hdr.getD 3 0#64) 4 .W32 v)).getD j 0#64 = hdr.getD j 0#64 :=
    fun _ hj => getD_set_ne hj.symm
  exact ⟨by rw [List.length_set]; exact h.len,
    by simp only [lo32, e 0 (by omega)]; exact h.k,
    by simp only [hi32, e 0 (by omega)]; exact h.nc,
    by simp only [lo32, e 1 (by omega)]; exact h.nr,
    by simp only [hi32, e 1 (by omega)]; exact h.np,
    by rw [e 5 (by omega)]; exact h.blk,
    by rw [e 6 (by omega)]; exact h.ms,
    by rw [e 7 (by omega)]; exact h.cs,
    by rw [e 8 (by omega)]; exact h.rs,
    by rw [e 4 (by omega)]; exact h.lps⟩

/-! ## What `ib_ctor_groups` asks (`CGOK`), from the tail cut's facts -/

/-- `ib_ctor_groups`' own reading of the block's constructors, through `TFx.split`. -/
theorem zCgCtors {T : TierI} {a : IArgs T RbA}
    (h : blockSplit a.a.block = some (cvTs a, ctors a, recs a)) :
    cgCtors a.a.block = (ctors a).map (fun c => (c.1, c.2.2)) := by
  simp only [cgCtors, h]

/-- **The eleven facts `ib_ctor_groups` asks of its ghosts**, from the header's reading (`HdrN`), the entry's
`RbA.regs` and the room's invariant. The header, MS words, names, state, image and room top are free, so the
caller gives the ones its cut has. -/
theorem zCGOK {T : TierI} {a : IArgs T RbA} {hdr mw : List (BitVec 64)} {nw : List (BitVec 32)}
    {nc : Nat} {st : RState} {img : StoreImg2} {rt : BitVec 64}
    (hh : HdrN a hdr nc) (hnT0 : a.a.nT ≠ 0) (harena : StoreImgOK2 st.store img)
    (hnm : nw.length = a.a.nT) (hms : mw.length = 5 * a.a.nT)
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block) (htopw : a.a.b.top ≤ a.a.b.bw.length)
    (htypes : ∀ c ∈ cgCtors a.a.block, (st.store.viewE? c.1.type).isSome)
    (hroom : IbRoomOK a.rb rt a.rl) :
    @CGOK RState T.I ⟨st, img, hA a, hdr, mw, nmA a, nw, a.a.b.bb, a.a.b.bw, a.a.b.top, a.a.o,
      a.a.block, a.rb, rt, a.rl, a.lo⟩ := by
  refine @CGOK.mk RState T.I _ ?_ hh.len ?_ ?_ ?_ hblk htopw ?_ hh.blk ?_ hroom
  · rw [T.store_eq]; exact ⟨harena.wf2, harena.arena⟩
  · show 1 ≤ (lo32 hdr 0).toNat
    rw [hh.k]; omega
  · show nw.length = (lo32 hdr 0).toNat
    rw [hnm, hh.k]
  · show mw.length = 5 * (lo32 hdr 0).toNat
    rw [hms, hh.k]
  · show (a.a.b.bw.getD a.a.o 0).toNat % 2 ^ 16 = (lo32 hdr 0).toNat
    rw [hh.k]; rfl
  · rw [T.store_eq]; exact htypes

/-- The one cut: the label `ib_read_block__z`. -/
inductive ZCut | z

section Lemma

variable [XHost] (T : TierI)

/-- The cut table of `rb23` .. `rb29`: one cut, at `ib_read_block__z`, with `Pz` and the tail's memory. -/
def zcuts (nd : Nat) (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (sv : Handle) :
    Cuts ZCut where
  lab | .z => "ib_read_block__z"
  pre | .z => fun s => Pz T nd a t s g sv
  mem | .z => fun s => SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
      (memRegion (s.regs.rsp.toBitVec + 32#64) 8) g)
  meas | .z => fun _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The region of the one cut: the whole of `rb23` .. `rb29`. -/
theorem r_z {k nd : Nat} (hk : XInfixAt RbCode.code k) (hnd : 64 ≤ nd)
    (hz : (Leaf.mkLZeroK T nd).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hlv : (lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hpl : (Leaf.paramLevelsG T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hcg : (@ctorGroupsC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_ctor_groups"))
    (hle : F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hlh : F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    (a : IArgs T RbA) (hrun : RunSpec T.I a.a.nPd a.a.block)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (sv : Handle) :
    (zcuts T nd a R ra t g sv).Region (Tgt T nd a R ra t) .z := by
  xenter hk
  have hfx := hpre.toTFx.toFx
  obtain ⟨hsp, h14s, h15s, hdfs, hkept, hent, halt, hnT0, hnR0, hfit, hroom, hrep0, hgeo0, hacck, hphit0⟩ :=
    id hfx
  obtain ⟨hargs0, hacc0⟩ := id hent
  obtain ⟨h14, h15, ⟨hregs0, -⟩, -, hphit, hlim, hneed0, hrok0⟩ := id hargs0
  obtain ⟨-, hracc0, hxacc, harea0⟩ := id hacc0
  obtain ⟨hrd936, hwr944, hrd952, hwrRoom⟩ := id hracc0
  obtain ⟨hbacc, hbbw⟩ := id hxacc
  have hrtrl : (rt5 a).toNat ≤ a.rl.toNat := hroom.le2
  have hrbrt : a.rb.toNat ≤ (rt5 a).toNat := hroom.le1
  have harea : StackArea a.lo t.regs.rsp.toBitVec := harea0
  have hneed : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed0
  have hsl := s.regs.rsp.toBitVec.isLt
  have htrl := t.regs.rsp.toBitVec.isLt
  have hsps : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 := by rw [hsp]; bv_omega
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by
    rw [hsps]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := rsp_al hfx
  have hwr32 : WrOK (s.regs.rsp.toBitVec + 32#64) 8 := by
    refine harea.2.2.within ?_
    have h1 := harea.1
    have h2 := harea.2.1
    have hlo := a.lo.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hwrLv : WrOK (a.rt + 28#64) 4 := hwrRoom.within (by
    rw [show (a.rt + 28#64 - a.rt) = 28#64 from X86WP.bv_add_sub_cancel_left _ _]
    simp only [BitVec.toNat_ofNat]; omega)
  have hwrEl : WrOK (a.rt + 16#64) 4 := hwrRoom.within (by
    rw [show (a.rt + 16#64 - a.rt) = 16#64 from X86WP.bv_add_sub_cancel_left _ _]
    simp only [BitVec.toNat_ofNat]; omega)
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := (stk_area hfx).1
  have hS : s.regs.r14.toBitVec = a.S := (congrArg (·.toBitVec) hpre.r14).trans h14
  have hB : s.regs.r15.toBitVec = a.B := (congrArg (·.toBitVec) hpre.r15).trans h15
  have hphig : g.φ ≤ a.φ := hpre.φleG
  have hrepg : KRep T.V a.fe g.x g.σ := hpre.repG
  have hkaccg : KAcc T.V a.S a.B g.x := hpre.kaccG
  have hextg : a.σ.store.Ext g.σ.store := hpre.ext
  have hextg_pk := hpre.ext_pk
  have hgeomg : ConLecheX86.F2.Prove.F11.IGeom T a.x g.x := hpre.geoG
  have hroomsg : IbRoomOK a.rb g.rt a.rl := hpre.rooms
  have hraccg : IbRoomAcc a.S g.rt a.rl := hpre.racc
  have hrtleg : (rt5 a).toNat ≤ g.rt.toNat := hpre.rtle
  have hbx : s.regs.rbx.toBitVec = hA a := hpre.rbx
  have hhdr : HdrN a g.hdr g.nc := hpre.hdr
  have hhlen : g.hdr.length = 9 := hhdr.len
  have hhl3 : 3 < g.hdr.length := by omega
  have hhl2 : 2 < g.hdr.length := by omega
  have hcsg : g.cs = memRegion (csA a) (24 * a.a.nC) := hpre.cs
  have hsortg : (hi32 g.hdr 2).toNat = sv := hpre.sort
  have hliveg : Leaf.LiveL g.σ.store sv := hpre.live
  have hbx' : s.regs.rbx = { toBitVec := hA a } := UInt64.toBitVec_inj.mp hbx
  simp only [TMem, Core, Frm]
  xrun hk
  xcallK hz with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, (⟨⟩ : Leaf.U0)⟩ : KArgs T.V Leaf.U0)
    (frame := F1)
  case hmem => simp only [KAt]; xent
  case h14 => exact hS
  case h15 => exact hB
  case hregs => trivial
  case hrep => exact hrepg
  case hn => show g.φ ≤ fuelTop; omega
  case htop => show g.φ ≤ fuelTop; omega
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hkaccg
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdfs
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ibC.out_end_of (T := T) hg' h14s h15s hkept
      (end_any hm' (by xent))))
  intro s1 z1 sg1 x1 phi1 hm1 hres1 hrep1 hgeo1 hext1 hphi1 hext1_pk
  simp only [KAt]
  have hz1 : (@zeroLevelF2 RState T.I) g.σ = .ok (z1, sg1) := hm1
  have hzr : s1.regs.rax.toBitVec.toNat = z1 := hres1.1
  have hzl : Leaf.LiveL sg1.store z1 := hres1.2
  have hrep1' : KRep T.V a.fe x1 sg1 := hrep1
  have hgeo1' : KGeom T.V g.x x1 := hgeo1
  have hext1' : g.σ.store.Ext sg1.store := hext1
  have hext1'_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store sg1.store g.x.img x1.img := hext1_pk
  have hphi1' : phi1 ≤ g.φ := hphi1
  xrun hk
  rw [hbx']
  xrun hk
  have hz32 : z1 < 2 ^ 32 := Leaf.FieldSorts.LiveL.lt32 hrep1'.1.wf hzl
  have hzd : (sg1.store.decodeL z1).isSome := Leaf.FieldSorts.LiveL.decodes hrep1'.1.wf hzl
  have hsvd : (sg1.store.decodeL sv).isSome :=
    Leaf.FieldSorts.LiveL.decodes hrep1'.1.wf (Leaf.LiveL.ext hext1' hliveg)
  have hdiq : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 2 0#64 >>> 32))).toNat = sv := by
    have hlt := (BitVec.setWidth 32 (g.hdr.getD 2 0#64 >>> 32)).isLt
    have h2 : (BitVec.setWidth 32 (g.hdr.getD 2 0#64 >>> 32)).toNat = sv := hsortg
    rw [BitVec.toNat_setWidth]; omega
  have hsiq : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = z1 :=
    zx32 hzr hz32
  xcallK hlv with (⟨a.S, a.B, a.fe, x1, sg1, phi1, false, a.lo, a.lim, (⟨sv, z1⟩ : LuArgs)⟩ :
    KArgs T.V LuArgs) (frame := F2)
  case hmem => simp only [KAt]; xent
  case h14 => exact hS
  case h15 => exact hB
  case hregs => exact ⟨hdiq, hsiq, hsvd, hzd⟩
  case hrep => exact hrep1'
  case hn => show phi1 ≤ fuelTop; omega
  case htop => show phi1 ≤ fuelTop; omega
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hkaccg.of_geom hgeo1'
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdfs
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ibC.out_end_of (T := T) hg' h14s h15s hkept
      (end_any hm' (by xent))))
  intro s2 eq2 sg2 x2 phi2 hm2 hres2 hrep2 hgeo2 hext2 hphi2 hext2_pk
  simp only [KAt]
  have heq2 : (@lvlEq? RState T.I sv z1) sg1 = .ok (eq2, sg2) := hm2
  have hres2' : (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = ob3K eq2 := hres2
  have hrep2' : KRep T.V a.fe x2 sg2 := hrep2
  have hgeo2' : KGeom T.V g.x x2 := hgeo1'.trans hgeo2
  have hext2' : g.σ.store.Ext sg2.store := hext1'.trans hext2
  have hext2'_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store sg2.store g.x.img x2.img := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2 hext1'_pk hext2_pk
  have hphi2' : phi2 ≤ g.φ := Nat.le_trans hphi2 hphi1'
  xrun hk
  have hbits : BitVec.setWidth 64 (if BitVec.setWidth 32 s2.regs.rax.toBitVec = 1#32 then 2#32 else 0#32)
      = BitVec.ofNat 64 (bitsOf false (ipOf eq2) false) := by
    cases eq2 with
    | none =>
      have h0 : BitVec.setWidth 32 s2.regs.rax.toBitVec ≠ 1#32 := by
        intro hh; rw [hh] at hres2'; simp [ob3K] at hres2'
      simp [h0, ipOf, bitsOf]
    | some b =>
      cases b with
      | true =>
        have h1 : BitVec.setWidth 32 s2.regs.rax.toBitVec = 1#32 := by
          rw [BitVec.toNat_eq]; simpa [ob3K] using hres2'
        simp [h1, ipOf, bitsOf]
      | false =>
        have h0 : BitVec.setWidth 32 s2.regs.rax.toBitVec ≠ 1#32 := by
          intro hh; rw [hh] at hres2'; simp [ob3K] at hres2'
        simp [h0, ipOf, bitsOf]
  rw [hbits]
  xrun hk
  have hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block := hregs0.2.2.2.2.1
  have htopw : a.a.b.top ≤ a.a.b.bw.length := hregs0.2.2.2.2.2.1
  have hlive : RbLive a.σ.store a.a := hregs0.2.2.2.2.2.2.2
  have hlps0 : ∀ n ∈ lps0 a, Leaf.LiveNm sg2.store n :=
    fun n hn => Leaf.LiveNm.ext hext2' (lps0_live hpre.toTFx n hn)
  xcallK hpl with (⟨a.S, a.B, a.fe, x2, sg2, phi2, false, a.lo, a.lim,
      (⟨[(a.a.b.bb, a.a.b.bw)], g.hdr.getD 4 0#64, lps0 a⟩ : Leaf.PLvA)⟩ : KArgs T.V Leaf.PLvA)
    (frame := F3)
  case hmem => simp only [KAt, rbSig, zROCells_blk]; xent
  case h14 => exact hS
  case h15 => exact hB
  case hregs => exact ⟨rfl, zLpsIn_of_LpsL a.a.b _ _ htopw hhdr.lps, hlps0⟩
  case hrep => exact hrep2'
  case hn => show phi2 ≤ fuelTop; omega
  case htop => show phi2 ≤ fuelTop; omega
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hkaccg.of_geom hgeo2'
  case hxacc => exact zROAcc_blk a.a.b hbacc
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdfs
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ibC.out_end_of (T := T) hg' h14s h15s hkept
      (end_any hm' (by xent))))
  intro s3 lvls3 sg3 x3 phi3 hm3 hres3 hrep3 hgeo3 hext3 hphi3 hext3_pk
  simp only [KAt]
  have hpl3 : (@paramLevelsMkF2 RState T.I (lps0 a)) sg2 = .ok (lvls3, sg3) := hm3
  have hlvr : s3.regs.rax.toBitVec.toNat = lvls3 := hres3.1
  have hlvl : Leaf.LiveLs sg3.store lvls3 := hres3.2
  have hplv3 : G4T.ParamLvlsAt sg3.store (lps0 a) lvls3 :=
    zGsh_plvRun T hrep2'.1.wf (fun n hn => Leaf.LiveNm.ext hext2' (lps0_live hpre.toTFx n hn)) hpl3
  have hrep3' : KRep T.V a.fe x3 sg3 := hrep3
  have hgeo3' : KGeom T.V g.x x3 := hgeo2'.trans hgeo3
  have hext3' : g.σ.store.Ext sg3.store := hext2'.trans hext3
  have hext3'_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store sg3.store g.x.img x3.img := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2' hext3 hext2'_pk hext3_pk
  have hphi3' : phi3 ≤ g.φ := Nat.le_trans hphi3 hphi2'
  have hlv32 : lvls3 < 2 ^ 32 := by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hlvl
    obtain ⟨hs, hv, -, -⟩ := ConLecheX86.Link.decodeLs_inv hu
    exact (handle_bounds hrep3'.1.wf (ConLecheX86.Link.node?_of_viewLs hv)).2
  have hrd16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := RdOK.within_wr harea.2.2 (by
    have h1 := harea.1
    have h2 := harea.2.1
    have hlo := a.lo.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  rw [zROCells_blk]
  xrun hk
  have hhdr3 : HdrN a (g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
      (BitVec.setWidth 32 s3.regs.rax.toBitVec))) g.nc := zHdrN_set3 _ hhdr
  have haS : a.a.S = a.S := hregs0.1.symm.trans h14
  have hmsl : g.mw.length = 5 * a.a.nT := hpre.ms.1
  have hnwl : g.nw.length = a.a.nT := hpre.nm.1
  have hrllt := a.rl.isLt
  have hrtlt := a.rt.isLt
  have hrt5lt := (rt5 a).isLt
  have hr8 : 4 * a.a.nT ≤ round8 (4 * a.a.nT) := by unfold round8; omega
  have hin : ∀ (d n : Nat), a.rt.toNat + d + n ≤ a.rl.toNat → WrOK (a.rt + BitVec.ofNat 64 d) n := by
    intro d n hdn
    refine hwrRoom.within ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    omega
  have hin0 : ∀ n : Nat, a.rt.toNat + n ≤ a.rl.toNat → WrOK a.rt n := by
    intro n hn
    refine hwrRoom.within ?_
    rw [BitVec.toNat_sub]
    omega
  have hinR : ∀ (d n : Nat), a.rt.toNat + d + n ≤ a.rl.toNat → RdOK (a.rt + BitVec.ofNat 64 d) n :=
    fun d n h => RdOK.of_wr (hin d n h)
  have hinR0 : ∀ n : Nat, a.rt.toNat + n ≤ a.rl.toNat → RdOK a.rt n := fun n h => RdOK.of_wr (hin0 n h)
  have htypes : ∀ c ∈ cgCtors a.a.block, (sg3.store.viewE? c.1.type).isSome := by
    intro c hc
    rw [zCgCtors hpre.split] at hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨e, he, hev⟩ := RbCut.mem_ctor hblk hd
    exact ConLecheX86.Prove.F7.LiveE.ext (hextg.trans hext3') (hev ▸ (hlive.cv e he).1.2)
  have hcgok := zCGOK (T := T) hhdr3 hnT0 hrep3'.1 hnwl hmsl hblk htopw htypes hroomsg
  have h064 : (0 : BitVec 64) = 0#64 := rfl
  have hbbw' : RdOK (a.S + 1112#64) 8 := haS ▸ hbbw
  have hrsp8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hrsp8b : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := hrsp8
  have hsplit8 : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - 8 - a.lo.toNat) :=
    memRegion_split_below (n := 8) (by omega)
  xcallHe hcg with (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
      (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
      a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState) (frame := F4)
  case hd => exact Nat.zero_le _
  case hmem =>
    simp only [ctorGroupsC, CGMem, G0.StackMem, CGArgs.msA, CGArgs.csA, CGArgs.nC, callEntry,
      MachineData.noMem, Reg64s.get64, Reg64s.set64, KCells, StoreCells2, rbSig, Blk.cells, h064,
      hhdr3.ms, hhdr3.cs, hcsg, haS, hS, hB, hrsp8, hrsp8b, memRegion_zero]
    rw [hsplit8]
    xent
  case hal => exact hal0
  case hdf => first | rfl | exact hdfs
  case hargs =>
    refine ⟨rfl, rfl, hcgok, ?_⟩
    show a.lo.toNat + 64 ≤ (s.regs.rsp.toBitVec - 8#64).toNat
    rw [hrsp8]; omega
  case hacc =>
    simp only [ctorGroupsC, G0.ArenaAcc, CGArgs.msA, CGArgs.csA, CGArgs.nC, callEntry,
      MachineData.noMem, Reg64s.get64, Reg64s.set64, h064, hhdr3.ms, hhdr3.cs, haS, hS, hB]
    refine ⟨RdOK.of_wr (hkaccg.of_geom hgeo3').1.2.1, hinR0 72 (by omega), hin0 8 (by omega),
      hinR 72 (8 * g.mw.length) (by omega), hin 72 (8 * g.mw.length) (by omega),
      hin (72 + 40 * a.a.nT) (24 * a.a.nC) (by omega),
      hinR (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR) (4 * g.nw.length) (by omega),
      hbbw', hbacc, hraccg, ?_⟩
    show StackArea a.lo (s.regs.rsp.toBitVec - 8#64)
    exact harea8
  case hstk => exact stk_at hfx (by omega)
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ibC.out_end_of (T := T) hg' h14s h15s hkept
      (end_any hm' (by xent))))
  case hret =>
    intro s4 hres4
    obtain ⟨hgrX, hroomX, hfitX⟩ := hres4
    have hXk : (lo32 (g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec))) 0).toNat = a.a.nT := hhdr3.k
    have hXnP : (hi32 (g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec))) 1).toNat = a.a.nPd := hhdr3.np
    have hXlvls : (hi32 (g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec))) 3).toNat = lvls3 := by
      rw [hi32_setW _ 3 _ hhl3, BitVec.toNat_setWidth, hlvr]
      exact Nat.mod_eq_of_lt hlv32
    have hXctors : cgCtors a.a.block = (ctors a).map (fun c => (c.1, c.2.2)) := zCgCtors hpre.split
    have hrtadd : (g.rt + BitVec.ofNat 64 (round8 (4 * a.a.nC))).toNat
        = g.rt.toNat + round8 (4 * a.a.nC) := cg_top_add (n := a.a.nC) hpre.rooms hfitX
    have hgrow : g.rt.toNat ≤ (g.rt + BitVec.ofNat 64 (round8 (4 * a.a.nC))).toNat := by
      rw [hrtadd]; omega
    letI : IndCtx RState := T.I
    have hXtot : (@CGArgs.total RState T.I (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState)) < 2 ^ 32 := by
      have h1 := @total_le_nC RState T.I (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState)
      have h2 : (@CGArgs.nC RState (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState)) < 2 ^ 16 := by
        simp only [CGArgs.nC]; omega
      omega
    have hraccX : IbRoomAcc a.S (g.rt + BitVec.ofNat 64 (round8 (4 * a.a.nC))) a.rl := by
      have hge : a.rt.toNat ≤ g.rt.toNat := by
        have := hfit; have := hrtleg; omega
      have hle : g.rt.toNat + round8 (4 * a.a.nC) ≤ a.rl.toNat := by
        rw [← hrtadd]; exact hroomX.le2
      refine ⟨hrd936, hwr944, hrd952, hwrRoom.within ?_⟩
      rw [BitVec.toNat_sub, hrtadd]
      have := a.rl.isLt; have := g.rt.isLt; have := a.rt.isLt
      omega
    have hfx4 := ZAfter.zFxGroups T nd (cs' := @CSOut RState T.I (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState))
      (zFxModel T nd
        (zFxScratch T nd hpre.toTFx rfl rfl rfl rfl (by first | rfl | exact hdfs)
          (by first | exact ⟨rfl, rfl, rfl, rfl⟩ | assumption))
        hrep3' (igeom_trans T hgeomg
          (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3'))
        (hkaccg.of_geom hgeo3') (Nat.le_trans hphi3' hphig) (hextg.trans hext3')
        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hextg hext3' hextg_pk hext3'_pk))
      (ZAfter.hdrN_cgHdr hhdr3 (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState) rfl hXtot) (ZAfter.msUpTo_cgMs hpre.ms (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState) rfl)
      (ZAfter.msNIdx_cgMs hpre.nidx (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState) rfl) hroomX hraccX hgrow
    obtain ⟨recsL, hrecsL⟩ := zRecsOk T nd
      (zFxModel T nd hpre.toTFx hrep3' (igeom_trans T hgeomg
        (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3'))
        (hkaccg.of_geom hgeo3') (Nat.le_trans hphi3' hphig) (hextg.trans hext3')
        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hextg hext3' hextg_pk hext3'_pk)) hblk hlive
    have hsvlt : sv < 2 ^ 32 := Leaf.FieldSorts.LiveL.lt32 hrepg.1.wf hliveg
    have hsvl4 : Leaf.LiveL sg3.store sv := Leaf.LiveL.ext hext3' hliveg
    have hrt4 : (g.rt + BitVec.ofNat 64 (round8 (4 * a.a.nC))).toNat
        = a.rt.toNat + 72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR + round8 (4 * a.a.nT)
          + round8 (4 * a.a.nC) := by
      rw [hrtadd, hpre.rt, hfit]
    have hgroups4 : (@blockGroups RState T.I (names a) lvls3 a.a.nPd a.a.nT
        ((ctors a).map fun c => (c.1, c.2.2))) sg3 = .ok (@cgGroups RState T.I (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState), sg3) := by
      have h := hgrX
      simp only [CGArgs.names, CGArgs.lvls, CGArgs.nP, CGArgs.k, CGArgs.ctors] at h
      rw [ZAfter.nm_names hpre.nm hpre.tlen, hXlvls, hXnP, hXk, hXctors] at h
      exact h
    have hlvlw4' : (hi32 (cgHdr (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState)) 3).toNat = lvls3 :=
      (congrArg BitVec.toNat (ZAfter.hi32_cgHdr_ne (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState) 3 (by decide))).trans hXlvls
    intro m hm
    refine (z_after_groups T hk hnd hle hlh han hrun ?hpost
      (zFxScratch T nd hfx4 ?hsp ?hbx ?h14 ?h15 ?hdf ?hkept)
      ?hsort4 ?hlvlw4 hpre.run hz1 heq2 hpl3 hsvl4 ?hgroups4 hrecsL ?hcsw4 ?hstandsS ?hstandsL
      (R := R) (ra := ra)
      (groups := @cgGroups RState T.I (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState))
      (cw := @cgCsWords RState T.I (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState))) m ?hmem
    case hpost => first | exact fun st h => Or.inl h | (intro st h; exact Or.inl h)
    case hsp => rfl
    case hbx => first | rfl | (rw [← hpre.toTFx.rbx]; rfl) | (rw [← hpre.toTFx.rbx])
    case h14 => rfl
    case h15 => rfl
    case hdf => first | rfl | exact hdfs
    case hkept => first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact hkept
    case hsort4 =>
      rw [ZAfter.hi32_cgHdr_ne (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState) 2 (by decide)]
      show (hi32 (g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec))) 2).toNat = sv
      have h2 : (g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
          (BitVec.setWidth 32 s3.regs.rax.toBitVec))).getD 2 0#64 = g.hdr.getD 2 0#64 :=
        X86WP.Heap.getD_set_ne _ _ _ (by decide)
      simp only [hi32, h2]
      exact hsortg
    case hlvlw4 =>
      rw [ZAfter.hi32_cgHdr_ne (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState) 3 (by decide)]
      exact hXlvls
    case hcsw4 =>
      refine (ZAfter.csOut_cw (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState) rfl).trans ?_
      simp only [CGArgs.csA, h064, hhdr3.cs, CGArgs.nC, RbA.nC, RbA.hw]
    case hgroups4 => exact hgroups4
    case hstandsS =>
      exact zStandsSet T nd hfx4 hsvlt hgroups4 hrecsL (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState) rfl rfl rfl rfl hXk rfl rfl rfl rfl hrt4
        hsvl4 hplv3 hlvlw4' false (ipOf eq2)
    case hstandsL =>
      exact zStandsSet T nd hfx4 hsvlt hgroups4 hrecsL (⟨sg3, x3.img, hA a, g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 4 .W32
        (BitVec.setWidth 32 s3.regs.rax.toBitVec)), g.mw, nmA a, g.nw, a.a.b.bb, a.a.b.bw, a.a.b.top,
        a.a.o, a.a.block, a.rb, g.rt, a.rl, a.lo⟩ : CGArgs RState) rfl rfl rfl rfl hXk rfl rfl rfl rfl hrt4
        hsvl4 hplv3 hlvlw4' true (ipOf eq2)
    case hmem =>
      refine SepProp.Satisfies.mono ?_ hm
      simp only [ctorGroupsC, CGMem, CSOut, G0.StackMem, callEntry, afterCall, MachineData.noMem,
        Reg64s.get64, Reg64s.set64, TMem, Core, Frm, KCells, StoreCells2, Blk.cells, rbSig,
        CGArgs.msA, CGArgs.csA, CGArgs.nC, memRegion_zero, h064, hhdr3.ms, hhdr3.cs, hcsg, haS, hS, hB,
        hrsp8, hrsp8b,
        RbA.nC, RbA.hw]
      rw [hrtadd, show g.rt.toNat + round8 (4 * a.a.nC) - (rt5 a).toNat
          = (g.rt.toNat - (rt5 a).toNat) + round8 (4 * a.a.nC) by have := hpre.rtle; omega,
        memRegion_split (rt5 a) (g.rt.toNat - (rt5 a).toNat) (round8 (4 * a.a.nC)) (by
          have := hpre.rtle; have := g.rt.isLt; omega),
        show rt5 a + BitVec.ofNat 64 (g.rt.toNat - (rt5 a).toNat) = g.rt by
          have := hpre.rtle; have := (rt5 a).isLt; have := g.rt.isLt; bv_omega,
        hsplit8]
      simp only [RbA.nC, RbA.hw]
      xnormt
      first
        | xent
        | xentU

theorem z_runs {k nd : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k) (hnd : 64 ≤ nd)
    (hz : (Leaf.mkLZeroK T nd).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hlv : (lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hpl : (Leaf.paramLevelsG T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hcg : (@ctorGroupsC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_ctor_groups"))
    (hle : F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hlh : F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    {a : IArgs T RbA} (hrun : RunSpec T.I a.a.nPd a.a.block)
    {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T} {sv : Handle}
    (hpre : Pz T nd a t s g sv)
    (hmem : SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
      (memRegion (s.regs.rsp.toBitVec + 32#64) 8) g) s.dmem) :
    Runs (Kraken.Labels.label! "ib_read_block__z") s (Tgt T nd a R ra t) :=
  (zcuts T nd a R ra t g sv).runs_label
    (fun | .z => r_z T (by rw [RbCode.code_eq_text]; exact hk) hnd hz hlv hpl hcg hle hlh han a hrun R ra t g sv)
    .z rfl hpre hmem

end Lemma

end ConLecheX86.F2.Prove.F11.Blk.RbTail
