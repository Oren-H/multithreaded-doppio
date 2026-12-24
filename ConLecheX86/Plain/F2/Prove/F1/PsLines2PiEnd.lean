import ConLecheX86.Plain.F2.Prove.F1.PsLines2LamEnd
import ConLecheX86.Plain.F2.Prove.F1.PsLines2PiHead

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off win_line)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

inductive PECut where
  | entry

/-- The cut table of the call, from one state `s0`. -/
def pecuts (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W)) (g : Rd)
    (s0 : MachineData) : Cuts PECut where
  lab
    | .entry => "ps_plain__pi_mk"
  pre
    | .entry => fun s => s = s0
  mem
    | .entry => fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 1

set_option maxHeartbeats 4000000 in
theorem pe_entry {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkPiRC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (x : LsArgs V (withTab W)) (tk : Nat) (htk : tk ≤ 20) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hE : GiveH R t T) (hmade : MadeH LG room dc x R ra t j p q T)
    (g : Rd) (n : Nat) (bi : BinderInfoRec) (v1 v3 : Nat) (s0 : MachineData) (hlt : j < x.ls.length) (hcnt : LoopCnt x j q g tk)
    (hcore : LoopCore LG room dc x t j p q g s0) (hpred : MidSt p.exprs.size s0.regs.r13.toBitVec g.off g.ie g.fn)
    (hst : ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.forallE n bi v3 v1))
    (hlen : 58 ≤ (x.ls[j]'hlt).length + 1 ∧ (x.ls[j]'hlt).length + 1 ≤ 192) (hv1 : v1 < p.exprs.size) (hv3 : v3 < p.exprs.size)
    (hsi : s0.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64) (hdi : s0.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64)
    (hbx : s0.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1))) :
    (pecuts dc x R ra t q g s0).Region (fun st => Runs st.pc st.data T) .entry := by
  xenter hk
  have hs0 : s = s0 := hpre
  subst hs0
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hstt⟩ := id hcore
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  have hti : (toW q).img = q.img := rfl
  simp only [LoopMem, PCells, hti]
  rw [← h14, ← h15]
  xstep 1
  xcallHe hmk with (⟨p.st, q.img, p.exprs[v3], p.exprs[v1]⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
    (frame := F4)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkPiRC, ConLecheX86.F2.Prove.Store.binRC, ConLecheX86.F2.Prove.Store.binC, callEntry,
      MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hacc => exact hsa
  case hstk => exact stk_call2 hsp hstk hdc
  case hargs =>
    refine ⟨hio.st, hio.exDec _ (Array.getElem_mem hv3), hio.exDec _ (Array.getElem_mem hv1), ?_, ?_⟩
    · show s.regs.rdi.toBitVec.toNat = p.exprs[v3]
      rw [hdi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (exAt q.ids v3).isLt; omega)]
      exact hio.ex.cell v3 hv3
    · show s.regs.rsi.toBitVec.toNat = p.exprs[v1]
      rw [hsi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (exAt q.ids v1).isLt; omega)]
      exact hio.ex.cell v1 hv1
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hE a' s' ⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14,
      hends.2.2.2.1.trans h15, hends.2.2.2.2.1, Kept.trans' hkept hends.2.2.2.2.2⟩ (by xdrop_s hm')))
  case hret =>
    intro s4 _
    refine ConLecheX86.Prove.F1.Apply.wpS_open2 (fun st' img' hφ => ?_)
    obtain ⟨hmk2, hok', hgr', hkeep⟩ := hφ
    simp only [afterCall] at hmk2
    obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 (hio.exDec _ (Array.getElem_mem hv3))
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 (hio.exDec _ (Array.getElem_mem hv1))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkForallE2_spec hio.st.wf hef hea hmk2
    have hdec' : (st'.decodeE s4.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have hentry : p.exprs.size < q.ids.cap → exprEntryF2 p p.exprs.size (.forallE n bi v3 v1) =
        .ok { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat } := fun hc =>
      ConLecheX86.F2.Prove.F1.PaPi.exprEntry_forallE (n := n) (bi := bi) rfl (by omega) hv3 hv1 hmk2
    have hM : MadeOK room x t.regs.r14.toBitVec j p q (.forallE n bi v3 v1) s4.regs.rax.toBitVec.toNat
        { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat } ⟨img', q.vi, q.ids, q.wi⟩ :=
      { lt := hlt, step := hst, entry := hentry, exprs := rfl, names := rfl, levels := rfl, img := hok'
        vok := hV.pi hmk2 hio.st hok' hgr' hok.2.1, vacc := hacc.2.1, dec := hdec', ids := rfl, wi := rfl, grow := hgr' }
    have hcore' := hcore.made (p' := { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat }) hLG
      (l := x.ls[j]'hlt) (fun hc => (hst hlt).trans (hentry hc))
    have htop := intern2_top (show p.st.intern2 (.e (.forallE p.exprs[v3] p.exprs[v1])) = some (s4.regs.rax.toBitVec.toNat, st') from hmk2)
    have hu : (Node.e (.forallE p.exprs[v3] p.exprs[v1])).units = 3 := rfl
    have hcnt' := CntOK.made (p := p) (p' := { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat })
      (q' := ⟨img', q.vi, q.ids, q.wi⟩) hcnt hLA hlt (by have := hlen.1; have := htk; omega) hio.st hok'
      (fun _ => ⟨hlen.2, by show st'.top ≤ _; omega, htop.2, hkeep.1, by show img'.tapp.count ≤ _; rw [hkeep.2]; exact Nat.le_add_right _ _⟩)
    xrun hk stops ["ps_plain__made"]
    refine exit_end fun m hm => hmade g _ _ _ ⟨img', q.vi, q.ids, q.wi⟩ _ ?_ hM hbx rfl hpred hcnt' ?_
    · exact hcore'.same rfl rfl rfl hdf.symm ⟨rfl, rfl, rfl, rfl⟩ rfl
    · simp only [LoopMem, PCells, toW]; rw [← h14, ← h15]; simp only [toW] at hm; xsep hm

/-- A run from `ps_plain__pi_mk`: the line is read, the two handles are in `rdi` and `rsi`. -/
def PiEndH (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (n : Nat) (bi : BinderInfoRec) (v1 v3 : Nat) (s : MachineData), LoopCore LG room dc x t j p q g s →
    MidSt p.exprs.size s.regs.r13.toBitVec g.off g.ie g.fn → LoopCnt x j q g tk →
    (∃ hj : j < x.ls.length, 58 ≤ (x.ls[j]'hj).length + 1 ∧ (x.ls[j]'hj).length + 1 ≤ 192) →
    (∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.forallE n bi v3 v1)) →
    v1 < p.exprs.size → v3 < p.exprs.size → s.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64 →
    s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 → s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) →
    Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_plain__pi_mk") s T

/-- **From `ps_plain__pi_mk` to `ps_plain__made`.** -/
theorem piEnd_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkPiRC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (x : LsArgs V (withTab W)) (tk : Nat) (htk : tk ≤ 20) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hE : GiveH R t T) (hmade : MadeH LG room dc x R ra t j p q T) :
    PiEndH LG room dc x tk R ra t j p q T := by
  intro g n bi v1 v3 s hcore hpred hcnt ⟨hj, hlen⟩ hst hv1 hv3 hsi hdi hbx hm
  have hR : ∀ c, (pecuts dc x R ra t q g s).Region (fun st => Runs st.pc st.data T) c
    | .entry => pe_entry hk LG hLG room dc hV hmk x tk htk R ra t j p q hE hmade g n bi v1 v3 s hj hcnt hcore hpred hst hlen hv1 hv3 hsi hdi hbx
  exact runs_trans ((pecuts dc x R ra t q g s).runs_label hR .entry rfl rfl hm) fun _ h => h

/-- **An arrow line that is read to its end is con-leche's arrow of the next id**, and the next line begins behind it. -/
theorem piStep {x : LsArgs V (withTab W)} {j : Nat} (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length) {room : Room} {p : PState}
    {P : List UInt8} {bi : BinderInfoRec} {v1 v3 : Nat} (hT : TypeOK HdPi P bi v1 v3) (hnl : (10 : UInt8) ∉ P) {sI : List UInt8}
    (hI : NumTx sI p.exprs.size) (hw : Win (bytesU x.L) (off x.ls j) ((P ++ kIe ++ sI ++ kEnd1) ++ [10])) :
    (∃ n, ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.forallE n bi v3 v1)) ∧
      off x.ls (j + 1) = off x.ls j + P.length + 7 + sI.length + 2 ∧
      (∃ hj : j < x.ls.length, 58 ≤ (x.ls[j]'hj).length + 1 ∧ (x.ls[j]'hj).length + 1 ≤ 192) := by
  have hnL : (10 : UInt8) ∉ P ++ kIe ++ sI ++ kEnd1 := by
    simp only [List.mem_append, not_or]; exact ⟨⟨⟨hnl, by decide⟩, hI.1⟩, by decide⟩
  have hline := win_line hLA hj hnL hw
  have hoff : off x.ls (j + 1) = off x.ls j + P.length + 7 + sI.length + 2 := by
    rw [off_succ hj, hline]
    simp only [List.length_append, show kIe.length = 7 from rfl, show kEnd1.length = 1 from rfl]; omega
  obtain ⟨P2, sT, ⟨P1, sN, v2, ⟨P0, sB, hP0, rfl, hB⟩, rfl, hN⟩, rfl, hTT⟩ := hT
  refine ⟨⟨v2, fun hj => ?_⟩, hoff, hj, ?_⟩
  rotate_left
  · have h1 := hI.2.2
    have h2 := hB.2.2
    have h3 := hN.2.2
    have h4 := hTT.2.2
    have hbi : 7 ≤ (biText bi).length ∧ (biText bi).length ≤ 14 := by cases bi <;> decide
    have hP0' : P0.length = 26 + ((biText bi).length + 1) := by
      rw [hP0, List.length_append, List.length_append]; rfl
    rw [hline]
    simp only [List.length_append, hP0', show (kBody.drop 1).length = 8 from rfl, show kName.length = 8 from rfl,
      show kType.length = 8 from rfl, show kIe.length = 7 from rfl, show kEnd1.length = 1 from rfl]
    omega
  have e : P0 ++ kBody.drop 1 ++ sB ++ kName ++ sN ++ kType ++ sT ++ kIe ++ sI ++ kEnd1 = piLine bi sB sN sT sI := by
    rw [hP0]; simp only [piLine, kBody, List.append_assoc, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  rw [hline, e]
  exact ConLecheX86.F2.Prove.F1.PsLines.lineStep_expr (piLine_record hI.2.1 hB.2.1 hN.2.1 hTT.2.1 bi)

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
