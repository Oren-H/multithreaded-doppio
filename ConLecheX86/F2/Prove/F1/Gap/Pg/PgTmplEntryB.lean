import ConLecheX86.Hand.Prove.F1.PgTmplEntryB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplHeadB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplTailDefsB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- The six templates' regions of `zcuts`, for every end target `T` with its `lend`, give-ups and applier calls. -/
def TmplH (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ∀ (T : MachineState → Prop), LendH V cap pre dc x R ra t T → EndH R t T →
    CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 1) cNStr T →
    CallH V cap pre dc x R ra t (AcPre3 V cap pre dc x t 2) cNNum T →
    CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 9) cConst T → ∀ (wi : GImg) (w16 w24 : BitVec 64),
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tin wi w16 w24) ∧
    (∀ i n, (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tnum wi w16 w24 i n)) ∧
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tconst wi w16 w24) ∧
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tthm wi w16 w24) ∧
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tdef wi w16 w24) ∧
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tie wi w16 w24)

/-- Every region of the head's table. -/
theorem head_regions {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (htm : TmplH (V := V) (cap := cap) (pre := pre) room dc x R ra t)
    (hmemb : MemH V cap pre dc x R ra t T) (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T)
    (hcs : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 1) cNStr T)
    (hcn : CallH V cap pre dc x R ra t (AcPre3 V cap pre dc x t 2) cNNum T)
    (hcc : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 9) cConst T) :
    ∀ i, (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) i
  | .zero b wi w16 w24 => r_zero hk room dc x R ra t b wi w16 w24
  | .gen wi w16 w24 => r_gen hk room dc hws x R ra t hmemb hend wi w16 w24
  | .tin wi w16 w24 => (htm T hlend hend hcs hcn hcc wi w16 w24).1
  | .tnum wi w16 w24 i n => (htm T hlend hend hcs hcn hcc wi w16 w24).2.1 i n
  | .tconst wi w16 w24 => (htm T hlend hend hcs hcn hcc wi w16 w24).2.2.1
  | .tthm wi w16 w24 => (htm T hlend hend hcs hcn hcc wi w16 w24).2.2.2.1
  | .tdef wi w16 w24 => (htm T hlend hend hcs hcn hcc wi w16 w24).2.2.2.2.1
  | .tie wi w16 w24 => (htm T hlend hend hcs hcn hcc wi w16 w24).2.2.2.2.2
  | .rzf wi w16 w24 f0 => r_rzf hk room dc x R ra t wi w16 w24 f0
  | .rz wi w16 w24 => r_rz hk room dc x R ra t wi w16 w24

theorem zero_runs {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (htm : TmplH (V := V) (cap := cap) (pre := pre) room dc x R ra t)
    (hmemb : MemH V cap pre dc x R ra t T) (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T)
    (hcs : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 1) cNStr T)
    (hcn : CallH V cap pre dc x R ra t (AcPre3 V cap pre dc x t 2) cNNum T)
    (hcc : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 9) cConst T)
    (w16 w24 : BitVec 64) {s : MachineData}
    (hpre : (zcuts V cap pre room dc x R ra t).pre (.zero false ⟨x.q.wi, x.q.ids⟩ w16 w24) s)
    (hmem : (zcuts V cap pre room dc x R ra t).mem (.zero false ⟨x.q.wi, x.q.ids⟩ w16 w24) s s.dmem) :
    Runs (Kraken.Labels.label! "pg_line__zero") s T :=
  runs_trans ((zcuts V cap pre room dc x R ra t).runs_label
    (head_regions hk room dc hws x R ra t htm hmemb hlend hend hcs hcn hcc) (.zero false ⟨x.q.wi, x.q.ids⟩ w16 w24) rfl hpre hmem)
    (fun _ h => h)

theorem qw_self_en (x : RArgs V cap pre) : qw V cap pre x ⟨x.q.wi, x.q.ids⟩ = x.q := rfl

theorem pm_le_en {x : RArgs V cap pre} {a b ra rb : Nat} (hab : a ≤ b) (hr : ra < rb) :
    pm V cap pre x b ra < pm V cap pre x a rb := by
  unfold pm
  have h1 : (x.L.length + 1 - b) * K V cap pre x ≤ (x.L.length + 1 - a) * K V cap pre x :=
    Nat.mul_le_mul_right _ (by lia)
  lia
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LCellsC LImg LKeepC LKeepC.refl LOKc)
open ConLecheX86.Prove.F1.PsView (LineAt)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

theorem pre_en' (room : Room) (x : RArgs V cap pre) (t : MachineData) :
    (pgLineRT V cap pre room).pre x t.noMem = ((x.base ↦ᵣ x.L) ∗ (W cap pre).ro ∗
      PCells V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q) := rfl

set_option maxHeartbeats 4000000 in
theorem r_entry' {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (htm : TmplH (V := V) (cap := cap) (pre := pre) room dc x R ra t)
    (hcs : ∀ n, 5 < n → CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 1) cNStr
      ((cutsT V cap pre room dc x R ra t).Tgt ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) n))
    (hcn : ∀ n, 5 < n → CallH V cap pre dc x R ra t (AcPre3 V cap pre dc x t 2) cNNum
      ((cutsT V cap pre room dc x R ra t).Tgt ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) n))
    (hcc : ∀ n, 5 < n → CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 9) cConst
      ((cutsT V cap pre room dc x R ra t).Tgt ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) n)) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hLA, hpok, hin⟩, ⟨hrL, hpacc⟩, hstk, hdc⟩ := hpre
  have hsaved' := hsaved
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved'
  have hstk' := hstk
  obtain ⟨hsr, hsw⟩ := hstk'
  rw [pre_en']
  xnormt
  xrun hk stops ["pg_line__zero"]
  refine exit_runs (fun m hm => ?_)
  rw [frame_en' s.regs.rsp.toBitVec dc hdc, memRegion_eight (s.regs.rsp.toBitVec - 48#64),
    memRegion_eight (s.regs.rsp.toBitVec - 56#64)] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm
  obtain ⟨a, hm⟩ := sat_ex_en hm
  obtain ⟨b, hm⟩ := sat_ex_en hm
  have hmemb : MemH V cap pre dc x R ra t ((cutsT V cap pre room dc x R ra t).Tgt
      ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) (pm V cap pre x 0 (2 * K V cap pre x))) :=
    fun g s1 hp hm1 => Runs.done (Or.inr ⟨.member g, rfl, ⟨hp, hm1⟩,
      pm_le_en (Nat.zero_le _) (by unfold K; lia)⟩)
  have hlend : LendH V cap pre dc x R ra t ((cutsT V cap pre room dc x R ra t).Tgt
      ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) (pm V cap pre x 0 (2 * K V cap pre x))) :=
    fun g c1 s1 hp hm1 => Runs.done (Or.inr ⟨.lend g c1, rfl, ⟨hp, hm1⟩,
      pm_le_en (Nat.zero_le _) (by unfold K; lia)⟩)
  have hend : EndH R t ((cutsT V cap pre room dc x R ra t).Tgt
      ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) (pm V cap pre x 0 (2 * K V cap pre x))) :=
    fun a1 s1 hg hm1 => Runs.done (Or.inl (Or.inr ⟨hg, hm1⟩))
  have hpre0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 + 72#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hal0 : (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr12 : BitVec.setWidth 64 ((BitVec.setWidth 32 s.regs.rsi.toBitVec &&& 1#32) <<< 8) =
      BitVec.ofNat 64 (256 * x.fl) := by
    rw [hsi]; unfold RArgs.fl; cases x.first <;> rfl
  have hst : StackAt (dc + 80) t.regs.rsp.toBitVec := by rw [← hsp]; exact hstk
  have hpacc' : PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (qw V cap pre x ⟨x.q.wi, x.q.ids⟩) := by
    rw [← h14, ← h15]; exact hpacc
  have h5 : 5 < pm V cap pre x 0 (2 * K V cap pre x) := by
    unfold pm
    have : 5 < 2 * K V cap pre x := by unfold K; lia
    exact Nat.lt_of_lt_of_le this (Nat.le_add_left _ _)
  refine zero_runs hk room dc hws x R ra t htm hmemb hlend hend (hcs _ h5) (hcn _ h5) (hcc _ h5) a b
    ⟨⟨hpre0, hal0, h14, h15, hdf, hkept, hLA, hrL, hst, hdc⟩, ⟨hpok, hpacc', LKeepCB.refl _, IdSame.refl _, hin⟩, hdi, hr12, rfl,
      fun h => nomatch h⟩ ?_
  simp only [zcuts, FMem, qw_self_en]
  xnormt
  rw [← hbx, ← hbp, ← h12, ← h13]
  xsep hm

end ConLecheX86.F2.Prove.F1.Gap.PgL
