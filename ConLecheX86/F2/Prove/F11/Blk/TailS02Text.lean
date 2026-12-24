import ConLecheX86.F2.Prove.F11.Blk.TailS02
import ConLecheX86.F2.Prove.F11.Blk.TailZ2Text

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
