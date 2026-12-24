import ConLecheX86.Plain.F2.Prove.F1.PsLines2LamTy
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.ApplySteps2F104
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.F2.Prove.Store.AppRoomBin
import ConLecheX86.Plain.F2.Prove.F1.PsLines2Cnt
import ConLecheX86.Prove.F1.PsLinesLbody
import ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
import ConLecheX86.Prove.F1.PaLam
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.F1.PaPi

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
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off win_line lamLine_eq_lb)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- A run from `ps_plain__made` with what stands there. -/
def MadeH (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W)) (s : MachineData),
    LoopCore (fun _ t v n => p.exprs.size < q.ids.cap → LG p' t v n) room dc x t j p q g s → MadeOK room x t.regs.r14.toBitVec j p q e h p' q' →
    s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) → s.regs.rax.toBitVec.toNat = h →
    MidSt p.exprs.size s.regs.r13.toBitVec g.off g.ie g.fn →
    CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) q.ids.cap (g.cnt - 3#64) →
    Satisfies (LoopMem dc x R ra t q' g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_plain__made") s T

def GiveH (R : SepProp) (t : MachineData) (T : MachineState → Prop) : Prop :=
  ∀ (a : Int64) (s : MachineData), GiveUpAt t a s → s.dmem ⊨ anyHeap ∗ R → Runs a s T

/-- The state behind the maker, for the table of level lists: true once the map has room. -/
theorem LoopCore.made {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} (hLG : LGKeep LG) {room : Room} {dc : Nat}
    {x : LsArgs V (withTab W)} {t : MachineData} {k : Nat} {p p' : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}
    (h : LoopCore LG room dc x t k p q g s) {l : List UInt8} (hs : p.exprs.size < q.ids.cap → lineStep room p l = .ok p') :
    LoopCore (fun _ t v n => p.exprs.size < q.ids.cap → LG p' t v n) room dc x t k p q g s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono fun t v n ht hc => hLG (POK.inv h10) (hs hc) t v n ht, h20.lim, h20.bare⟩⟩

inductive LECut where
  | entry

/-- The cut table of the call, from one state `s0`. -/
def lecuts (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W)) (g : Rd)
    (s0 : MachineData) : Cuts LECut where
  lab
    | .entry => "ps_plain__lam_end"
  pre
    | .entry => fun s => s = s0
  mem
    | .entry => fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 1

set_option maxHeartbeats 4000000 in
theorem le_entry {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (x : LsArgs V (withTab W)) (tk : Nat) (htk : tk ≤ 20) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hE : GiveH R t T) (hmade : MadeH LG room dc x R ra t j p q T)
    (g : Rd) (P : List UInt8) (n : Nat) (bi : BinderInfoRec) (v1 v3 : Nat) (s0 : MachineData) (hF : Ln LG room dc x t j p q g P s0 tk)
    (hst : ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.lam n bi v3 v1))
    (hlen : 58 ≤ (x.ls[j]'hF.lt).length + 1 ∧ (x.ls[j]'hF.lt).length + 1 ≤ 192) (hv1 : v1 < p.exprs.size) (hv3 : v3 < p.exprs.size)
    (hsi : s0.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64) (hdi : s0.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64)
    (hbx : s0.regs.rdx.toBitVec + 3#64 = x.base + BitVec.ofNat 64 (off x.ls (j + 1))) :
    (lecuts dc x R ra t q g s0).Region (fun st => Runs st.pc st.data T) .entry := by
  xenter hk
  have hs0 : s = s0 := hpre
  subst hs0
  have hcore := hF.regs.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hstt⟩ := hF.regs.1
  have hpred := hF.regs.2.2.2.mid
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  have hti : (toW q).img = q.img := rfl
  simp only [LoopMem, PCells, hti]
  rw [← h14, ← h15]
  xstep 2
  xcallHe hmk with (⟨p.st, q.img, p.exprs[v3], p.exprs[v1]⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
    (frame := F4)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLamRC, ConLecheX86.F2.Prove.Store.binRC, ConLecheX86.F2.Prove.Store.binC, callEntry,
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
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLam2_spec hio.st.wf hef hea hmk2
    have hdec' : (st'.decodeE s4.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have hentry : p.exprs.size < q.ids.cap → exprEntryF2 p p.exprs.size (.lam n bi v3 v1) =
        .ok { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat } := fun hc =>
      ConLecheX86.F2.Prove.F1.Apply.exprEntryF2_lam (n := n) (bi := bi) rfl (by omega) hv3 hv1 hmk2
    have hM : MadeOK room x t.regs.r14.toBitVec j p q (.lam n bi v3 v1) s4.regs.rax.toBitVec.toNat
        { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat } ⟨img', q.vi, q.ids, q.wi⟩ :=
      { lt := hF.lt, step := hst, entry := hentry, exprs := rfl, names := rfl, levels := rfl, img := hok'
        vok := hV.lam hmk2 hio.st hok' hgr' hok.2.1, vacc := hacc.2.1, dec := hdec', ids := rfl, wi := rfl, grow := hgr' }
    have hcore' := hcore.made (p' := { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat }) hLG
      (l := x.ls[j]'hF.lt) (fun hc => (hst hF.lt).trans (hentry hc))
    have htop := intern2_top (show p.st.intern2 (.e (.lam p.exprs[v3] p.exprs[v1])) = some (s4.regs.rax.toBitVec.toNat, st') from hmk2)
    have hu : (Node.e (.lam p.exprs[v3] p.exprs[v1])).units = 3 := rfl
    have hcnt' := CntOK.made (p := p) (p' := { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat })
      (q' := ⟨img', q.vi, q.ids, q.wi⟩) hF.cnt hLA hF.lt (by have := hlen.1; have := htk; omega) hio.st hok'
      (fun _ => ⟨hlen.2, by show st'.top ≤ _; omega, htop.2, hkeep.1, by show img'.tapp.count ≤ _; rw [hkeep.2]; exact Nat.le_add_right _ _⟩)
    xrun hk stops ["ps_plain__made"]
    refine exit_end fun m hm => hmade g _ _ _ ⟨img', q.vi, q.ids, q.wi⟩ _ ?_ hM hbx rfl hpred hcnt' ?_
    · exact hcore'.same rfl rfl rfl hdf.symm ⟨rfl, rfl, rfl, rfl⟩ rfl
    · simp only [LoopMem, PCells, toW]; rw [← h14, ← h15]; simp only [toW] at hm; xsep hm

/-- The head of a lambda line whose own id is the next one. -/
def HdLam (p : PState) (P : List UInt8) (bi : BinderInfoRec) : Prop := ∃ sI, P = lamPre sI bi ∧ NumTx sI p.exprs.size

/-- **From `ps_plain__lam_end` to `ps_plain__made`.** -/
theorem lamEnd_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (x : LsArgs V (withTab W)) (tk : Nat) (htk : tk ≤ 20) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hE : GiveH R t T) (hmade : MadeH LG room dc x R ra t j p q T) :
    LamEndH (HdLam p) LG room dc x tk R ra t j p q T := by
  intro g P bi v1 v3 s hF hT hv1 hv3 hsi hdi hdx hw hm
  have hPl : P.length + 2 = (P ++ kEnd2).length := by rw [List.length_append]; rfl
  have hwL : Win (bytesU x.L) (off x.ls j) ((P ++ kEnd2) ++ [10]) := by
    rw [List.append_assoc]; exact win_app' hF.win hw rfl
  have hnL : (10 : UInt8) ∉ P ++ kEnd2 := by
    simp only [List.mem_append, not_or]; exact ⟨hF.nlf, by decide⟩
  have hline := win_line hF.lines hF.lt hnL hwL
  obtain ⟨P2, sT, ⟨P1, sN, v2, ⟨P0, sB, ⟨sI, rfl, hI⟩, rfl, hB⟩, rfl, hN⟩, rfl, hTT⟩ := hT
  have hst : ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.lam v2 bi v3 v1) := by
    intro hj
    rw [hline, ← lamLine_eq_lb]
    exact ConLecheX86.F2.Prove.F1.PsLines.lineStep_expr (lamLine_record hI.2.1 hB.2.1 hN.2.1 hTT.2.1 bi)
  have hlen : 58 ≤ (x.ls[j]'hF.lt).length + 1 ∧ (x.ls[j]'hF.lt).length + 1 ≤ 192 := by
    have h1 := hI.2.2
    have h2 := hB.2.2
    have h3 := hN.2.2
    have h4 := hTT.2.2
    have hbi : 7 ≤ (biText bi).length ∧ (biText bi).length ≤ 14 := by cases bi <;> decide
    rw [hline]
    simp only [List.length_append, lamPre_length_ie, show (kBody.drop 1).length = 8 from rfl, show kName.length = 8 from rfl,
      show kType.length = 8 from rfl, show kEnd2.length = 2 from rfl]
    omega
  have hbx : s.regs.rdx.toBitVec + 3#64 = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) := by
    rw [hdx, off_succ hF.lt, hline, ← hPl, BitVec.add_assoc, show (3#64) = BitVec.ofNat 64 3 from rfl, BitVec.ofNat_add_ofNat]
    congr 2
  have hR : ∀ c, (lecuts dc x R ra t q g s).Region (fun st => Runs st.pc st.data T) c
    | .entry => le_entry hk LG hLG room dc hV hmk x tk htk R ra t j p q hE hmade g _ v2 bi v1 v3 s hF hst hlen hv1 hv3 hsi hdi hbx
  exact runs_trans ((lecuts dc x R ra t q g s).runs_label hR .entry rfl rfl hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
