import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockStandsExt2
import ConLecheX86.F2.Prove.F11.Blk.TailFlags2
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Heap.FldSimp
import ConLecheX86.Prove.F1.ApplyLN
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE FuelCell LimitCell TowerCell)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo mSort mElim mRecs ipOf
  parts_len)

namespace SmallAux

private theorem putW_halves (x : BitVec 64) (n : Nat) (_hn : n < 2 ^ 32) :
    putW x 0 Width.W32 (BitVec.ofNat 32 n) = halves n (BitVec.setWidth 32 (x >>> 32)).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW x 0 Width.W32 _ (by decide)]
  simp only [halves, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show Width.bytes Width.W32 = 4 from rfl,
    show Width.bits Width.W32 = 32 from rfl, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one,
    Nat.zero_add, Nat.reduceMul]
  have hx := x.isLt
  omega

/-- The low half of `halves lo hi` is `lo`. -/
private theorem lo_halves (lo hi : Nat) (h : lo < 2 ^ 32) :
    (BitVec.setWidth 32 (halves lo hi)).toNat = lo := by
  simp only [halves, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The high half of `halves lo hi` is `hi`. -/
private theorem hi_halves (lo hi : Nat) (h : hi < 2 ^ 32) :
    (BitVec.setWidth 32 (halves lo hi >>> 32)).toNat = hi := by
  simp only [halves, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-- The one cut of this block: the state at its label. -/
inductive SCut | here

section Region

variable [XHost] (T : TierI) (nd : Nat)

/-- The one-cut table of the block at `ib_read_block__small`. -/
def scuts (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (cv : CValH)
    (sv lvls : Handle) (eq : Option Bool) (groups : List (List (CValH × Nat))) (recsL : List RecShape)
    (cw : List (BitVec 64)) : Cuts SCut where
  lab | .here => "ib_read_block__small"
  pre | .here => fun s => Psmall T nd a t s g cv sv lvls eq groups recsL cw
  mem | .here => fun s => SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (bitsOf false (ipOf eq) false)) g)
  meas | .here => fun _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem region {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k) (hnd : 64 ≤ nd)
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    {a : IArgs T RbA} (hrun : RunSpec T.I a.a.nPd a.a.block)
    {R : SepProp} {ra : Int64} {t : MachineData} {g : G T} {cv : CValH}
    {sv lvls : Handle} {eq : Option Bool} {groups : List (List (CValH × Nat))} {recsL : List RecShape}
    {cw : List (BitVec 64)} :
    (scuts T nd a R ra t g cv sv lvls eq groups recsL cw).Region (Tgt T nd a R ra t) .here := by
  have hc : XInfixAt RbCode.code k := RbCode.code_eq_text ▸ hk
  xenter hc
  have hfx : Fx T nd a t s a.x a.φ := hpre.toTFx.toFx
  obtain ⟨hargs0, hacc0⟩ := hpre.ent
  simp only [readBlockIC, ibC] at hargs0 hacc0
  obtain ⟨hS0, hB0, ⟨hregs0, -⟩, hrep0, hphit, hlim, hneed0, hroomOK⟩ := hargs0
  obtain ⟨hkacc0, hracc0, hxacc0, harea0⟩ := hacc0
  simp only [rbSig] at hneed0
  have hspn : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
    rw [hpre.sp]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hslt := s.regs.rsp.toBitVec.isLt
  have htlt := t.regs.rsp.toBitVec.isLt
  xrun hc
  xcallK han with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, (⟨⟩ : Leaf.U0)⟩ : KArgs T.V Leaf.U0)
    (frame := F1)
  case hmem =>
    simp only [TMem, Frm, Core, KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact (congrArg (·.toBitVec) hpre.r14).trans hS0
  case h15 => exact (congrArg (·.toBitVec) hpre.r15).trans hB0
  case hregs => trivial
  case hrep => exact hpre.repG
  case hn => exact Nat.le_trans hpre.φleG hphit
  case htop => exact Nat.le_trans hpre.φleG hphit
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hpre.kaccG
  case hxacc => trivial
  case harea => exact (stk_area hfx).1
  case hal => exact rsp_al hfx
  case hdf => exact hpre.df
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' hpre.r14 hpre.r15 hpre.kept
      (end_any hm' (by xent))))
  intro s1 v1 sigma1 x1 phi1 hm1 hres1 hrep1 hgeo1 hext1 hphi1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  obtain ⟨hrax, hlv⟩ := hres1
  have hM : (@internNNodeF2 RState T.I .anonymous) g.σ = .ok (v1, sigma1) := hm1
  have hv32 : v1 < 2 ^ 32 :=
    let ⟨_, hv⟩ := ConLecheX86.Prove.F1.Apply.live_of_decodeN hlv; (handle_bounds hrep1.1.wf hv).2
  have hhl : 2 < g.hdr.length := by rw [hpre.hdr.len]; omega
  have hwr : WrOK (s.regs.rbx.toBitVec + 16#64) 4 := by
    refine (hracc0.2.2.2).within ?_
    have h1 := hpre.fit
    have h2 := hpre.room.le2
    have h3 : (s.regs.rbx.toBitVec + 16#64 - a.rt).toNat = 16 := by
      rw [hpre.rbx]; show (a.rt + 16#64 - a.rt).toNat = 16
      rw [X86WP.bv_add_sub_cancel_left]; rfl
    rw [h3]
    omega
  rw [← hpre.rbx]
  xrun hc stops ["ib_read_block__flags"]
  refine X86WP.Loop.exit_runs (fun m hm => ?_)
  have hsv32 : sv < 2 ^ 32 := by rw [← hpre.sort]; exact (hi32 g.hdr 2).isLt
  have hraxw : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 v1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show s1.regs.rax.toBitVec.toNat = v1 from hrax, Nat.mod_eq_of_lt hv32]
  have hw2 : putW (g.hdr.getD 2 0#64) 0 Width.W32 (BitVec.setWidth 32 s1.regs.rax.toBitVec)
      = halves v1 sv := by
    rw [hraxw, putW_halves _ _ hv32, ← hpre.sort]
  rw [hw2, hpre.rbx] at hm
  have hgd : ∀ j : Nat, 2 ≠ j → (g.hdr.set 2 (halves v1 sv)).getD j 0#64 = g.hdr.getD j 0#64 :=
    fun j hj => X86WP.Heap.getD_set_ne g.hdr _ _ hj
  have hgs : (g.hdr.set 2 (halves v1 sv)).getD 2 0#64 = halves v1 sv :=
    ConLecheX86.Prove.Walk.getD_set_same g.hdr _ _ hhl
  have hhdr : RbTail.HdrN a (g.hdr.set 2 (halves v1 sv)) g.nc := by
    refine { len := ?_, k := ?_, nc := ?_, nr := ?_, np := ?_, blk := ?_, ms := ?_, cs := ?_,
             rs := ?_, lps := ?_ }
    · rw [List.length_set]; exact hpre.hdr.len
    · rw [lo32, hgd 0 (by decide)]; exact hpre.hdr.k
    · rw [hi32, hgd 0 (by decide)]; exact hpre.hdr.nc
    · rw [lo32, hgd 1 (by decide)]; exact hpre.hdr.nr
    · rw [hi32, hgd 1 (by decide)]; exact hpre.hdr.np
    · rw [hgd 5 (by decide)]; exact hpre.hdr.blk
    · rw [hgd 6 (by decide)]; exact hpre.hdr.ms
    · rw [hgd 7 (by decide)]; exact hpre.hdr.cs
    · rw [hgd 8 (by decide)]; exact hpre.hdr.rs
    · rw [hgd 4 (by decide)]; exact hpre.hdr.lps
  have hclen : (ctors a).length = a.a.nC := (parts_len hregs0.2.2.2.2.1).2.1
  obtain ⟨cv0, cvTs', hT0⟩ : ∃ c cs', cvTs a = c :: cs' := by
    rcases hc0 : cvTs a with _ | ⟨c, cs'⟩
    · exact absurd (show a.a.nT = 0 by rw [← hpre.tlen, hc0]; rfl) hpre.nT0
    · exact ⟨c, cs', rfl⟩
  have hcv : cv0 = cv := by
    have h0 := hpre.ty0
    rw [hT0, List.getElem?_cons_zero] at h0
    exact Option.some.inj h0
  rw [hcv] at hT0
  obtain ⟨r0, rs', hR0⟩ : ∃ r rs', recs a = r :: rs' := by
    rcases hr0 : recs a with _ | ⟨r, rs'⟩
    · exact absurd (show a.a.nR = 0 by rw [← hpre.rlen, hr0]; rfl) hpre.nR0
    · exact ⟨r, rs', rfl⟩
  have hlps : lps0 a = cv.levelParams := by
    simp only [lps0, hT0, List.head?_cons, Option.map_some, Option.getD_some]
  have htakeT : (cvTs a).take a.a.nT = cvTs a := by
    rw [← hpre.tlen]; exact List.take_length
  have htakeC : (ctors a).take a.a.nC = ctors a := by
    rw [← hclen]; exact List.take_length
  refine Runs.mono (flags_runs T hk (nd := nd) (a := a) (R := R) (ra := ra) (t := t)
      (g := { g with hdr := g.hdr.set 2 (halves v1 sv), σ := sigma1, x := x1, φ := phi1 })
      (p := ⟨membersOf T a g.ns groups, recsL, a.a.nPd, v1, sv, false, ipOf eq,
        blockFlagsOf a.a.block⟩)
      (bits := bitsOf false (ipOf eq) false) (rt' := g.rt) (cw := cw) ?hpf ?hmf)
    (fun st h => Or.inl h)
  case hmf =>
    simp only [TMem, Frm, Core, KnotWords, LimitCell, FuelCell, TowerCell]
    xsep hm
  case hpf =>
    refine
      { sp := hpre.sp, r14 := hpre.r14, r15 := hpre.r15, df := by first | rfl | exact hpre.df
        kept := hpre.kept, ent := hpre.ent, al := hpre.al, nT0 := hpre.nT0, nR0 := hpre.nR0
        fit := hpre.fit, room := hpre.room
        rep := hpre.rep, geo := hpre.geo, kacc := hpre.kacc, φle := hpre.φle, φle_pk := hpre.φle_pk
        repG := hrep1
        geoG := igeom_trans T hpre.geoG
          (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)
        kaccG := hpre.kaccG.of_geom hgeo1, φleG := Nat.le_trans hphi1 hpre.φleG
        split := hpre.split, tlen := hpre.tlen, rlen := hpre.rlen
        rbx := hpre.rbx, hdr := hhdr, ms := hpre.ms, nidx := hpre.nidx, nm := hpre.nm
        rs := hpre.rs, cnt := hpre.cnt, tl := hpre.tl, cp := hpre.cp, cl := hpre.cl
        ext := hpre.ext.trans hext1
        ext_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hpre.ext hext1 hpre.ext_pk hext1_pk
        rooms := hpre.rooms, racc := hpre.racc, rtle := hpre.rtle
        bits := rfl, rtq := rfl, run := ?_, elim := ?_, sortw := ?_
        stands := (hpre.stands v1).ext hext1
        csw := hpre.csw }
    · obtain ⟨s1', s2', s3', z, hms, hz, hlq, hpl⟩ := hpre.run.mid
      refine hrun cv cvTs' (ctors a) r0 rs' ?_ g.ns a.σ s1' s2' s3' g.σ sigma1 sv z lvls eq groups recsL
        ⟨membersOf T a g.ns groups, recsL, a.a.nPd, v1, sv, false, ipOf eq, none⟩
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [← hT0, ← hR0]; exact hpre.split
      · rw [← hT0, ← hR0, hpre.tlen, hclen]; exact hpre.cnt
      · rw [← hT0, ← hlps]
        have h := hpre.tl
        simp only [TlUpTo] at h
        rwa [htakeT] at h
      · have h := hpre.cp
        simp only [CpUpTo] at h
        rwa [htakeC] at h
      · rw [← hlps]
        have h := hpre.cl
        simp only [ClUpTo] at h
        rwa [htakeC] at h
      · exact hms
      · exact hz
      · exact hlq
      · exact hpl
      · rw [← hT0, hpre.tlen]; exact hpre.run.groups
      · rw [← hT0, ← hR0]; exact hpre.run.recsL
      ·
        have hs0 := hpre.small r0 (by rw [hR0, List.getElem?_cons_zero])
        rw [← hT0]
        rcases hlp : r0.1.levelParams with _ | ⟨el, relps⟩
        · simp only [mElim, bind, StateT.bind, hM, Pure.pure, StateT.pure, Except.bind,
            Except.pure, membersOf]
        · simp only [hlp] at hs0
          have hcond : (relps == cv.levelParams && !cv.levelParams.contains el) = false := by
            cases hx : (relps == cv.levelParams && !cv.levelParams.contains el) with
            | false => rfl
            | true =>
              rw [if_pos hx] at hs0
              exact absurd hs0 (Option.some_ne_none el)
          simp only [mElim, hcond]
          first
            | rw [if_neg (show ¬(false = true) by decide)]
            | skip
          simp only [bind, StateT.bind, hM, Pure.pure, StateT.pure, Except.bind, Except.pure,
            membersOf]
    · show (lo32 (g.hdr.set 2 (halves v1 sv)) 2).toNat = v1
      rw [lo32, hgs]
      exact lo_halves v1 sv hv32
    · show (hi32 (g.hdr.set 2 (halves v1 sv)) 2).toNat = sv
      rw [hi32, hgs]
      exact hi_halves v1 sv hsv32

end Region

end SmallAux

section Lemma

variable [XHost] (T : TierI)

theorem small_runs {k nd : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k) (hnd : 64 ≤ nd)
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    {a : IArgs T RbA} (hrun : RunSpec T.I a.a.nPd a.a.block)
    {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T} {cv : CValH}
    {sv lvls : Handle} {eq : Option Bool} {groups : List (List (CValH × Nat))} {recsL : List RecShape}
    {cw : List (BitVec 64)}
    (hpre : Psmall T nd a t s g cv sv lvls eq groups recsL cw)
    (hmem : SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (bitsOf false (ipOf eq) false)) g) s.dmem) :
    Runs (Kraken.Labels.label! "ib_read_block__small") s (Tgt T nd a R ra t) :=
  (SmallAux.scuts T nd a R ra t g cv sv lvls eq groups recsL cw).runs_label
    (fun | .here => SmallAux.region T nd hk hnd han hrun) .here rfl hpre hmem

end Lemma

end ConLecheX86.F2.Prove.F11.Blk.RbTail
