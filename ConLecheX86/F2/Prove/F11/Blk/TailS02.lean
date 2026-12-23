import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Prove.F11.Blk.TailZ2
import ConLecheX86.Prove.F11.Leaf.FieldSortsModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo)

section Table

variable [XHost] (T : TierI)

inductive S0Cut (T : TierI)
  | s0
  | z (g : G T) (sv : Handle)

def s0Cuts (nd : Nat) (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (g0 : G T) :
    Cuts (S0Cut T) where
  lab
    | .s0 => "ib_read_block__s0"
    | .z _ _ => "ib_read_block__z"
  pre
    | .s0 => fun s => Ps0 T nd a t s g0
    | .z g sv => fun s => Pz T nd a t s g sv
  mem
    | .s0 => fun s m => SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
        (memRegion (s.regs.rsp.toBitVec + 32#64) 8) g0) m
    | .z g _ => fun s m => SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
        (memRegion (s.regs.rsp.toBitVec + 32#64) 8) g) m
  meas
    | .s0 => fun _ => 1
    | .z _ _ => fun _ => 0

end Table

section Lemma

variable [XHost] (T : TierI)

theorem z_region {k nd : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k) (hnd : 64 ≤ nd)
    (hz : (Leaf.mkLZeroK T nd).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hlv : (lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hpl : (Leaf.paramLevelsG T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hcg : (@ctorGroupsC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_ctor_groups"))
    (hle : F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hlh : F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    (a : IArgs T RbA) (hrun : RunSpec T.I a.a.nPd a.a.block)
    (R : SepProp) (ra : Int64) (t : MachineData) (g0 : G T) (g : G T) (sv : Handle) :
    (s0Cuts T nd a R ra t g0).Region (Tgt T nd a R ra t) (.z g sv) := by
  intro s hpre m hmem
  simp only [s0Cuts, Cuts.addr] at hpre hmem ⊢
  exact runs_trans (z_runs T hk hnd hz hlv hpl hcg hle hlh han hrun
      (s := { s with dmem := m }) { hpre with } hmem)
    (fun _ h => Runs.done (Or.inl h))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem s0_region {k : Nat} (hk : XInfixAt RbCode.code k) (nd : Nat) (hnd : 64 ≤ nd)
    (hz : (Leaf.mkLZeroK T nd).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (s0Cuts T nd a R ra t g).Region (Tgt T nd a R ra t) .s0 := by
  xenter hk
  obtain ⟨hargs, hacc⟩ := hpre.ent
  have hneed : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.1
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hacc.2.1.2.2.2
  have hfit := hpre.fit
  have hrl := hpre.room.le2
  have hhl : g.hdr.length = 9 := hpre.hdr.len
  have hwbx : WrOK s.regs.rbx.toBitVec 72 := by
    rw [hpre.rbx]
    exact hwr.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  have hmod : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
    rw [hpre.sp]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have hsn : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 72 := by
    have := s.regs.rsp.toBitVec.isLt
    have := a.lo.isLt
    omega
  have h8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := s.regs.rsp.toBitVec.isLt
    omega
  obtain ⟨hσe, hrte⟩ := hpre.same
  simp only [TMem, Frm, Core]
  xrun hk
  xcallK hz with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, (⟨⟩ : Leaf.U0)⟩ :
    KArgs T.V Leaf.U0) (frame := F)
  case hmem => simp only [KAt]; xent
  case h14 => show s.regs.r14.toBitVec = a.S
              rw [hpre.r14]; exact hargs.1
  case h15 => show s.regs.r15.toBitVec = a.B
              rw [hpre.r15]; exact hargs.2.1
  case hregs => trivial
  case hrep => exact hpre.repG
  case hn => show g.φ ≤ fuelTop; exact Nat.le_trans hpre.φleG hargs.2.2.2.2.1
  case htop => show g.φ ≤ fuelTop; exact Nat.le_trans hpre.φleG hargs.2.2.2.2.1
  case hlo => exact hargs.2.2.2.2.2.1
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
                omega
  case hacc => exact hpre.kaccG
  case hxacc => trivial
  case harea => exact (stk_area hpre.toFx).1
  case hal => exact rsp_al hpre.toFx
  case hdf => exact hpre.df
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' hpre.r14 hpre.r15 hpre.kept
      (end_any hm' (by xent))))
  case hret =>
    intro s4 sv σ3 x3 φ3 hm4 hres4 hrep3 hgeo3 hext3 hφ3 hext3_pk
    simp only [KAt]
    have hsvl : Leaf.LiveL σ3.store sv := hres4.2
    have hsv32 : sv < 2 ^ 32 := Leaf.FieldSorts.LiveL.lt32 hrep3.1.wf hsvl
    have hrax : s4.regs.rax.toBitVec.toNat = sv := hres4.1
    have hmodel : (@zeroLevelF2 RState T.I) a.σ = .ok (sv, σ3) := by rw [← hσe]; exact hm4
    have hbx : (afterCall s s4).regs.rbx.toBitVec = hA a := hpre.rbx
    have hwbx' : WrOK (afterCall s s4).regs.rbx.toBitVec 72 := hwbx
    rw [← hbx]
    xrun hk
    xcut (.z { g with hdr := g.hdr.set 2 (putW (g.hdr.getD 2 0#64) 4 Width.W32
      (BitVec.setWidth 32 s4.regs.rax.toBitVec)), σ := σ3, x := x3, φ := φ3 } sv)
    · exact {
        hpre.toTFx with
        df := rfl
        repG := hrep3
        geoG := by
          exact igeom_trans T hpre.geoG
            (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3)
        φleG := Nat.le_trans hφ3 hpre.φleG
        kaccG := ConLecheX86.F2.Prove.F7.KAcc.of_geom hpre.kaccG hgeo3
        ext := by rw [← hσe]; exact hext3
        ext_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hpre.ext hext3 hpre.ext_pk hext3_pk
        hdr := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [List.length_set, ConLecheX86.Prove.Walk.getD_set_ne _ _ _ (by decide : (2 : Nat) ≠ 0),
              ConLecheX86.Prove.Walk.getD_set_ne _ _ _ (by decide : (2 : Nat) ≠ 1),
              ConLecheX86.Prove.Walk.getD_set_ne _ _ _ (by decide : (2 : Nat) ≠ 4),
              ConLecheX86.Prove.Walk.getD_set_ne _ _ _ (by decide : (2 : Nat) ≠ 5),
              ConLecheX86.Prove.Walk.getD_set_ne _ _ _ (by decide : (2 : Nat) ≠ 6),
              ConLecheX86.Prove.Walk.getD_set_ne _ _ _ (by decide : (2 : Nat) ≠ 7),
              ConLecheX86.Prove.Walk.getD_set_ne _ _ _ (by decide : (2 : Nat) ≠ 8), lo32, hi32] <;>
            first
              | exact hpre.hdr.len | exact hpre.hdr.k | exact hpre.hdr.nc | exact hpre.hdr.nr
              | exact hpre.hdr.np | exact hpre.hdr.blk | exact hpre.hdr.ms | exact hpre.hdr.cs
              | exact hpre.hdr.rs | exact hpre.hdr.lps
        nc0 := hpre.nc0
        cs := hpre.cs
        sort := by
          show (hi32 (g.hdr.set 2 _) 2).toNat = sv
          rw [hi32, ConLecheX86.Prove.Walk.getD_set_same _ _ _ (by omega),
            ConLecheX86.Prove.Walk.hi_putW4, BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt hsv32]
        run := fun cv hcv => hpre.nosort cv hcv sv σ3 hmodel
        live := hsvl
        rt := hpre.same.2 }
    · rw [hpre.rbx] at hm
      simp only [TMem, Frm, Core]
      xsep hm

theorem s0_runs {k nd : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k) (hnd : 64 ≤ nd)
    (hz : (Leaf.mkLZeroK T nd).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hlv : (lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hpl : (Leaf.paramLevelsG T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hcg : (@ctorGroupsC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_ctor_groups"))
    (hle : F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hlh : F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    {a : IArgs T RbA} (hrun : RunSpec T.I a.a.nPd a.a.block)
    {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T}
    (hpre : Ps0 T nd a t s g)
    (hmem : SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
      (memRegion (s.regs.rsp.toBitVec + 32#64) 8) g) s.dmem) :
    Runs (Kraken.Labels.label! "ib_read_block__s0") s (Tgt T nd a R ra t) := by
  have hkc : XInfixAt RbCode.code k := by rw [RbCode.code_eq_text]; exact hk
  exact (s0Cuts T nd a R ra t g).runs_label
    (fun
      | .s0 => s0_region T hkc nd hnd hz a R ra t g
      | .z g' sv => z_region T hk hnd hz hlv hpl hcg hle hlh han a hrun R ra t g g' sv)
    .s0 rfl hpre hmem

end Lemma

end ConLecheX86.F2.Prove.F11.Blk.RbTail
