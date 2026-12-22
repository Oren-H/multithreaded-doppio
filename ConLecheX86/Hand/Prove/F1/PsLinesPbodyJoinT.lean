import ConLecheX86.F2.Prove.F1.PsLinesPbody
import ConLecheX86.F2.Prove.F10.TwinC
import ConLecheX86.F2.Prove.F1.PsLinesFast
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PaPi
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PsLinesPiSite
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
open ConLecheX86.Prove.Twin (IdKeep)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines
open ConLecheX86.Hand.Prove.F1.PsLinesPiSite (PCut pcuts GenH EndH NextH NumsF MissF JoinF IdxRes aI endH_at
  exit_gen exit_next numOrHit_close)
variable {V : Tables2} {W : RestView} [XHost]

/-- A run from `ps_lines__next` of line `j + 1`, with `IdKeep` from the loop's entry image to the next image,
reaches `T`. -/
def NextHT (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (T : MachineState → Prop) : Prop :=
  ∀ (p' : PState) (q' : PImg V W) (s : MachineData), LoopRegs room dc x t (j + 1) p' q' s →
    IdKeep x.q.ids q'.ids →
    Satisfies (LoopMem dc x R ra t q' s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "ps_lines__next") s T

set_option maxHeartbeats 4000000 in
/-- The join at the twin loop invariant: `}` and the LF after the index, then `pa_pi`'s body in place on
`(index, .forallE name bi type body)`; to the next line (with `IdKeep` from the loop's entry image), to `gen` or to a
give-up. -/
theorem r_pbody_joinT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (hV : TablesKeep2 V)
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hidk : IdKeep x.q.ids q.ids) (hgen : GenH room dc x R ra t j p q T)
    (hE : EndH R t T) (hnext : NextHT room dc x R ra t j T) (bi : BinderInfoRec) (sB sN sT : List UInt8)
    (v1 v2 v3 J4 : Nat) :
    (pcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.join bi sB sN sT v1 v2 v3 J4) := by
  xenter hk
  obtain ⟨⟨hL, hj, wD, hlD, nB, nN, nT, hB, hN, hT, hv1, hv2, hv3, h8, h9, h10⟩, hI⟩ := hpre
  have hL0 := hL
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  have hJ4 : J4 ≤ x.ls[j].length := by
    have := win_prefix hLA hj (piPre4_nlf nB nN nT) wD
    rwa [hlD] at this
  simp only [LoopMem]
  rcases hI with ⟨n4, v4, hdx4, hax4, hv4, hn4, hno4, hX⟩ | hdx4
  rotate_left
  ·
    refine wpS_rd (a := PfNat.nilAddr) (L := nilBytes) 0 .W16 (addr := s.regs.rdx.toBitVec) (by xent)
      (by decide) (by rw [hdx4]; simp) (fun r1 => ?_)
    have k1 : X86WP.RdOK s.regs.rdx.toBitVec 2 :=
      rd_at_off hrN (o := 0) (by omega) (by omega) (by rw [hdx4]; simp)
    have hne : wordOfBytes Width.W16 (List.take 2 (List.drop 0 nilBytes)) ≠ 2685#16 := by decide
    xrun hk stops ["ps_lines__gen", "ps_lines__next"]
    refine exit_gen hgen ?_ ?_
    · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    · simp only [LoopMem]; xent
  have hdx4' : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J4 + n4) :=
    (hdx4 : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J4) + BitVec.ofNat 64 n4).trans
      (ofNat_add3 _ _ _)
  have hn4' : n4 ≤ (x.L.drop (off x.ls j + J4)).length := hn4
  have hno4' : 0x0A#8 ∉ (x.L.drop (off x.ls j + J4)).take n4 := hno4
  have hJ4n := nat_in_line hLA hj hJ4 hn4' hno4'
  refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + J4 + n4) .W16 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx4' (fun r1 => ?_)
  have k1 : X86WP.RdOK s.regs.rdx.toBitVec 2 := rd_at_off hrL (o := off x.ls j + J4 + n4) (by omega) hLlt hdx4'
  xrun hk stops ["ps_lines__gen", "ps_lines__next", "ps_lines__pi_mk"]
  · refine exit_gen hgen ?_ ?_
    · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    · simp only [LoopMem]; xent
  rename_i hc5
  have wE : Win (bytesU x.L) (off x.ls j + J4 + n4) (kEnd1 ++ [10]) :=
    win_cmp' (w := .W16) (n := 2) (by omega) rfl rfl rfl hc5 (by decide)
  have hp4 : ConLeche.Json.parseNumber (line (x.L.drop (off x.ls j + J4))) =
      some ((v4 : Int), (line (x.L.drop (off x.ls j + J4))).drop n4) :=
    numOrHit_close (cs := [10]) hX wE
  have hI : ConLeche.Json.NumberText (bytesU ((x.L.drop (off x.ls j + J4)).take n4)) (v4 : Int) :=
    nat_text hn4' hno4' hp4
  have nI : (10 : UInt8) ∉ bytesU ((x.L.drop (off x.ls j + J4)).take n4) := nlf_bytesU hno4'
  have hlI := bytesU_take_length hn4'
  have wF := win_app' (win_app' wD (win_lend hn4') (by rw [hlD])) wE
    (by simp only [List.length_append, hlD, hlI]; omega)
  have wLine : Win (bytesU x.L) (off x.ls j) (piLine bi sB sN sT
      (bytesU ((x.L.drop (off x.ls j + J4)).take n4)) ++ [10]) := by
    rw [piLine_split_pb]; exact wF
  have hline : x.ls[j] = piLine bi sB sN sT (bytesU ((x.L.drop (off x.ls j + J4)).take n4)) :=
    win_line hLA hj (piLine_nlf_pb nB nN nT nI) wLine
  have hlj : x.ls[j].length + 1 = J4 + n4 + 2 := by
    have e := congrArg List.length (piLine_split_pb bi sB sN sT (bytesU ((x.L.drop (off x.ls j + J4)).take n4)))
    rw [← hline] at e
    simp only [List.length_append, List.length_singleton, hlI, show kEnd1.length = 1 from rfl] at e hlD
    omega
  have hst : lineStep room p x.ls[j] = exprEntryF2 p v4 (.forallE v2 bi v3 v1) := by
    rw [hline]; exact lineStep_expr (piLine_record hI hB hN hT bi)
  have h64 : (10 : Nat) ^ 19 < 2 ^ 64 := by decide
  refine exit_end fun m hm => ?_
  refine ConLecheX86.Hand.Prove.F1.PsLinesMkInline.piMk_runs hk room dc hV hmkp x R ra t j p q hE
    (fun p' q' s' hL' hk' hm' => hnext p' q' s' hL' (IdKeep.trans' hidk hk') hm') v4 bi v1 v2 v3 hL0 hj hst
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdf, ?_, ?_, ?_, ?_⟩ ?_
  · show s.regs.rdx.toBitVec + 2#64 = _
    rw [hdx4', ofNat_add3, off_succ hj]
    congr 2
    omega
  · show s.regs.rax.toBitVec.toNat = v4
    rw [hax4, BitVec.toNat_ofNat]; omega
  · show s.regs.r10.toBitVec.toNat = v3
    rw [h10, BitVec.toNat_ofNat]; omega
  · show s.regs.r8.toBitVec.toNat = v1
    rw [h8, BitVec.toNat_ofNat]; omega
  · simp only [LoopMem]; xsep hm

/-- **From the head of the `forallE` path every run reaches `T`** at the twin loop invariant, given `IdKeep` from
the loop's entry image to `q` and what runs from `gen`, from a give-up and from the next line's head do. -/
theorem pbody_runsT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat")) (hV : TablesKeep2 V)
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hidk : IdKeep x.q.ids q.ids) (hgen : GenH room dc x R ra t j p q T)
    (hE : EndH R t T) (hnext : NextHT room dc x R ra t j T) (bi : BinderInfoRec) {s : MachineData}
    (hpre : (pcuts room dc x R ra t j p q).pre (.head bi) s)
    (hm : Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_lines__pbody") s T :=
  pbody_runs_of hk room dc hpf x R ra t j p q hgen hE
    (fun bi sB sN sT v1 v2 v3 J4 =>
      r_pbody_joinT hk room dc hV hmkp x R ra t j p q hidk hgen hE hnext bi sB sN sT v1 v2 v3 J4)
    bi hpre hm

end ConLecheX86.F2.Prove.F1.PsLines
