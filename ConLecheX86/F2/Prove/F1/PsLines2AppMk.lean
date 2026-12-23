import ConLecheX86.F2.Prove.F1.PsLines2AppH
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.ApplySteps2F104
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.F2.Prove.Store.AppRoomBin
import ConLecheX86.F2.Prove.F1.PsLines2Cnt
import ConLecheX86.Prove.F1.PsLinesLbody
import ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
import ConLecheX86.Prove.F1.PsLinesApp
import ConLecheX86.Prove.F1.PsLinesPi
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PsLinesPredict
import ConLecheX86.F2.Prove.F1.PaLam
import ConLecheX86.F2.Prove.F1.PaPi
import ConLecheX86.Prove.F10.PartTwinC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off win_line lamLine_eq_lb)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- `ps_lines__app_mk`: the whole line is read as the application of the next id, `rbx` is the next line. -/
def AppMkH (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (a f : Nat) (s : MachineData), LoopCore LG room dc x t j p q g s → ∀ hj : j < x.ls.length,
    lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.app f a) → (12 ≤ x.ls[j].length + 1 ∧ x.ls[j].length + 1 ≤ 192) →
    a < p.exprs.size → f < p.exprs.size → s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 → s.regs.rdi.toBitVec = (exAt q.ids f).setWidth 64 →
    s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) → MidSt p.exprs.size s.regs.r13.toBitVec g.off g.ie g.fn →
    LoopCnt x j q g → Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__app_mk") s T

inductive AMCut where
  | entry

/-- The cut table of the call, from one state `s0`. -/
def amcuts (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W)) (g : Rd)
    (s0 : MachineData) : Cuts AMCut where
  lab
    | .entry => "ps_lines__app_mk"
  pre
    | .entry => fun s => s = s0
  mem
    | .entry => fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 1

set_option maxHeartbeats 1000000 in
theorem am_entry {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hE : GiveH R t T) (hmade : MadeH LG room dc x R ra t j p q T)
    (g : Rd) (v1 v3 : Nat) (s0 : MachineData) (hcore : LoopCore LG room dc x t j p q g s0) (hj : j < x.ls.length)
    (hst : lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.app v3 v1))
    (hlen : 12 ≤ x.ls[j].length + 1 ∧ x.ls[j].length + 1 ≤ 192) (hv1 : v1 < p.exprs.size) (hv3 : v3 < p.exprs.size)
    (hsi : s0.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64) (hdi : s0.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64)
    (hbx : s0.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1))) (hpred : MidSt p.exprs.size s0.regs.r13.toBitVec g.off g.ie g.fn)
    (hcnt : LoopCnt x j q g) :
    (amcuts dc x R ra t q g s0).Region (fun st => Runs st.pc st.data T) .entry := by
  xenter hk
  have hs0 : s = s0 := hpre
  subst hs0
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hstt⟩ := id hcore
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hti : (toW q).img = q.img := rfl
  simp only [LoopMem, PCells, hti]
  rw [← h14, ← h15]
  xstep 1
  xcallHe hmk with (⟨p.st, q.img, p.exprs[v3], p.exprs[v1]⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
    (frame := F4)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppRC, ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry,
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
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hio.st.wf hef hea hmk2
    have hdec' : (st'.decodeE s4.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have hentry : p.exprs.size < q.ids.cap → exprEntryF2 p p.exprs.size (.app v3 v1) =
        .ok { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat } := fun hc =>
      ConLecheX86.F2.Prove.F1.Apply.exprEntryF2_app rfl (by omega) hv3 hv1 hmk2
    have hM : MadeOK room x t.regs.r14.toBitVec j p q (.app v3 v1) s4.regs.rax.toBitVec.toNat
        { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat } ⟨img', q.vi, q.ids, q.wi⟩ :=
      { lt := hj, step := fun _ => hst, entry := hentry, exprs := rfl, names := rfl, levels := rfl, img := hok'
        vok := hV.app hmk2 hio.st hok' hgr' hok.2.1, vacc := hacc.2.1, dec := hdec', ids := rfl, wi := rfl, grow := hgr' }
    have hcore' := hcore.made (p' := { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat }) hLG
      (l := x.ls[j]) (fun hc => hst.trans (hentry hc))
    have htop := intern2_top (show p.st.intern2 (.e (.app p.exprs[v3] p.exprs[v1])) = some (s4.regs.rax.toBitVec.toNat, st') from hmk2)
    have hu : (Node.e (.app p.exprs[v3] p.exprs[v1])).units = 3 := rfl
    have hcnt' := CntOK.made (p := p) (p' := { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat })
      (q' := ⟨img', q.vi, q.ids, q.wi⟩) hcnt hLA hj hlen.1 hio.st hok'
      (fun _ => ⟨hlen.2, by show st'.top ≤ _; omega, htop.2, hkeep.1, Nat.le_trans hkeep.2 (Nat.add_le_add_left (by decide) _)⟩)
    xrun hk stops ["ps_lines__made"]
    refine exit_end fun m hm => hmade g _ _ _ ⟨img', q.vi, q.ids, q.wi⟩ _ ?_ hM hbx rfl hpred hcnt' ?_
    · exact hcore'.same rfl rfl rfl hdf.symm ⟨rfl, rfl, rfl, rfl⟩ rfl
    · show m ⊨ LoopMem dc x R ra t ⟨img', q.vi, q.ids, q.wi⟩ g s.regs.rsp.toBitVec
      simp only [LoopMem, PCells, toW]; rw [← h14, ← h15]; simp only [toW, callEntry, Reg64s.get64, Reg64s.set64, show (8 : BitVec 64) = 8#64 from rfl] at hm; xsep hm

/-- **The call of `st_mk_app`.** -/
theorem appMk_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hE : GiveH R t T) (hmade : MadeH LG room dc x R ra t j p q T) :
    AppMkH LG room dc x R ra t j p q T := by
  intro g a f s hC hj hst hlen ha hf hsi hdi hbx hmid hcnt hm
  have hR : ∀ c, (amcuts dc x R ra t q g s).Region (fun st => Runs st.pc st.data T) c
    | .entry => am_entry hk LG hLG room dc hV hmk x R ra t j p q hE hmade g a f s hC hj hst hlen ha hf hsi hdi hbx hmid hcnt
  exact runs_trans ((amcuts dc x R ra t q g s).runs_label hR .entry rfl rfl hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2
