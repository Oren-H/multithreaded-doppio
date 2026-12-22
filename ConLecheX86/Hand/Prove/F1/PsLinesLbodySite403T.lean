import ConLecheX86.Hand.Prove.F1.PsLinesLbodySite403
import ConLecheX86.F2.Prove.F10.TwinC
import ConLecheX86.Hand.Prove.F1.PsLinesMkInline

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.F2.Prove.Twin (applyCT)
open ConLecheX86.Prove.Twin (IdKeep)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines
open ConLecheX86.Hand.Prove.F1.PsLinesPiSite (GenH EndH aI endH_at exit_gen)
variable {V : Tables2} {W : RestView} [XHost]

/-- A run from `ps_lines__next` of line `j + 1`, with `IdKeep` from the loop's entry image to the next image,
reaches `T`. -/
def LbNextHT (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (T : MachineState → Prop) : Prop :=
  ∀ (p' : PState) (q' : PImg V W) (s : MachineData), LoopRegs room dc x t (j + 1) p' q' s →
    IdKeep x.q.ids q'.ids →
    Satisfies (LoopMem dc x R ra t q' s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "ps_lines__next") s T

set_option maxHeartbeats 4000000 in
/-- After `}}` at the twin loop invariant: the LF, then `pa_lam`'s body in place on
`(index, .lam name bi type body)`; to the next line (with `IdKeep` from the loop's entry image), to `gen` or to a
give-up. -/
theorem r_lb_sep4T {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (hV : TablesKeep2 V)
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hidk : IdKeep x.q.ids q.ids) (hgen : GenH room dc x R ra t j p q T)
    (hE : EndH R t T) (hnext : LbNextHT room dc x R ra t j T) (sI : List UInt8) (i : Nat) (bi : BinderInfoRec)
    (sB : List UInt8) (v1 : Nat) (sN : List UInt8) (v2 : Nat) (sT : List UInt8) (v3 : Nat) :
    (lbcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.sep4 sI i bi sB v1 sN v2 sT v3) := by
  xenter hk
  obtain ⟨hF, wP4, hB, hN, hT, h8, hax, hdx⟩ := hpre
  have hL0 := hF.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hF.1
  have hj := hF.2.1
  have hI := hF.2.2.1
  have hi := hF.2.2.2.1
  have h10 := hF.2.2.2.2
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have hl4 : (lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName ++ sN ++ kType ++ sT ++ kEnd2).length =
      (lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8 + sT.length + 2 := by
    simp only [List.length_append, show (kBody.drop 1).length = 8 from rfl, show kName.length = 8 from rfl,
      show kType.length = 8 from rfl, show kEnd2.length = 2 from rfl]
  have hJ4l : (lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8 + sT.length + 2 ≤ x.ls[j].length := by
    have := win_prefix hLA hj (lb_nlf4 hI bi hB hN hT) wP4; omega
  have hb4 := in_bytes hLA hj hJ4l (show 8 ≤ 64 by omega)
  simp only [LoopMem]
  refine wpS_rd (a := x.base) (L := x.L)
    (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8) + sT.length + 2) .W8
    (addr := s.regs.rdx.toBitVec + 2#64) (by xent) (by simp only [Width.bytes]; omega)
    (by rw [hdx, ofNat_add3]) (fun r1 => ?_)
  have k1 : X86WP.RdOK (s.regs.rdx.toBitVec + 2#64) 1 :=
    rd_at_off hrL (o := off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8) + sT.length + 2)
      (by omega) hLlt (by rw [hdx, ofNat_add3])
  xrun hk stops ["ps_lines__gen", "ps_lines__next", "ps_lines__lam_mk"]
  · refine exit_gen hgen ?_ ?_
    · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    · simp only [LoopMem]; xent
  rename_i hc4
  have wLF : Win (bytesU x.L)
      (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8) + sT.length + 2) [10] :=
    win_cmp (w := .W8) (n := 1) (by omega) rfl rfl hc4 (by decide)
  have wLine : Win (bytesU x.L) (off x.ls j) (lamLine sI bi sB sN sT ++ [10]) := by
    rw [lamLine_eq_lb]
    exact win_app' wP4 wLF (by rw [hl4]; omega)
  have nL : (10 : UInt8) ∉ lamLine sI bi sB sN sT := by
    rw [lamLine_eq_lb]; exact lb_nlf4 hI bi hB hN hT
  have hline : x.ls[j] = lamLine sI bi sB sN sT := win_line hLA hj nL wLine
  have hll : x.ls[j].length = (lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8 + sT.length + 2 := by
    rw [hline, lamLine_eq_lb, hl4]
  have hst : lineStep room p x.ls[j] = exprEntryF2 p i (.lam v2 bi v3 v1) := by
    rw [hline]; exact lineStep_expr (lamLine_record hI hB.2.1 hN.2.1 hT.2.1 bi)
  have h64 : (10 : Nat) ^ 19 < 2 ^ 64 := by decide
  refine exit_end fun m hm => ?_
  refine ConLecheX86.Hand.Prove.F1.PsLinesMkInline.lamMk_runs hk room dc hV hmkl x R ra t j p q hE
    (fun p' q' s' hL' hk' hm' => hnext p' q' s' hL' (IdKeep.trans' hidk hk') hm') i bi v1 v2 v3 hL0 hj hst
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdf, ?_, ?_, ?_, ?_⟩ ?_
  · show s.regs.rdx.toBitVec + 3#64 = _
    rw [hdx, ofNat_add3, off_succ hj, hll]
    congr 2
    omega
  · show s.regs.r10.toBitVec.toNat = i
    rw [h10, BitVec.toNat_ofNat]; omega
  · show s.regs.rax.toBitVec.toNat = v3
    rw [hax, BitVec.toNat_ofNat]; have := hT.2.2; omega
  · show s.regs.r8.toBitVec.toNat = v1
    rw [h8, BitVec.toNat_ofNat]; have := hB.2.2; omega
  · simp only [LoopMem]; xsep hm

/-- **From the head of the `lam` path every run reaches `T`** at the twin loop invariant, given `IdKeep` from the
loop's entry image to `q` and what runs from `gen`, from a give-up and from the next line's head do. -/
theorem lbody_runsT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (hV : TablesKeep2 V)
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hidk : IdKeep x.q.ids q.ids) (hgen : GenH room dc x R ra t j p q T)
    (hE : EndH R t T) (hnext : LbNextHT room dc x R ra t j T) (sI : List UInt8) (i : Nat) (bi : BinderInfoRec)
    {s : MachineData} (hpre : (lbcuts room dc x R ra t j p q).pre (.head sI i bi) s)
    (hm : Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_lines__lbody") s T := by
  have hreg : ∀ c, (lbcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) c
    | .head sI i bi => r_lb_head hk room dc x R ra t j p q hgen sI i bi
    | .lbm sI i bi => r_lb_lbm hk room dc x R ra t j p q hE sI i bi
    | .ret2 sI i bi => r_lb_ret2 hk room dc x R ra t j p q hgen sI i bi
    | .sep2 sI i bi sB v1 => r_lb_sep2 hk room dc x R ra t j p q hE sI i bi sB v1
    | .ret3 sI i bi sB v1 => r_lb_ret3 hk room dc x R ra t j p q hgen sI i bi sB v1
    | .sep3 sI i bi sB v1 sN v2 => r_lb_sep3 hk room dc x R ra t j p q hE sI i bi sB v1 sN v2
    | .ret4 sI i bi sB v1 sN v2 => r_lb_ret4 hk room dc x R ra t j p q hgen sI i bi sB v1 sN v2
    | .sep4 sI i bi sB v1 sN v2 sT v3 =>
      r_lb_sep4T hk room dc hV hmkl x R ra t j p q hidk hgen hE hnext sI i bi sB v1 sN v2 sT v3
  exact runs_trans ((lbcuts room dc x R ra t j p q).runs_label hreg (.head sI i bi) rfl hpre hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines
