import ConLecheX86.Plain.F2.Prove.F1.PsLines2Fld
import ConLecheX86.Prove.F1.PsLinesPi

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsNat (entry_n)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The head of an arrow line: up to the closing quote of the binder info. -/
def HdPi (P : List UInt8) (bi : BinderInfoRec) : Prop := P = kPi0 ++ (biText bi ++ [0x22])

omit [XHost] in
theorem nlf_piPre (bi : BinderInfoRec) : (10 : UInt8) ∉ kPi0 ++ (biText bi ++ [0x22]) := by cases bi <;> decide

inductive PHCut where
  | head

/-- The cut table of the head. -/
def phcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) : Cuts PHCut where
  lab
    | .head => "ps_plain__pi_old"
  pre
    | .head => fun s => Ln LG room dc x t j p q g (kPi0.take 6) s tk
  mem _ := fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .head => fun _ => 1

/-- A run from `ps_plain__pi_body` with the line read up to the binder info's closing quote. -/
def PiBodyH (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (T : MachineState → Prop) : Prop :=
  ∀ (P : List UInt8) (bi : BinderInfoRec) (s : MachineData), Ln LG room dc x t j p q g P s tk → HdPi P bi →
    s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length) →
    Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_plain__pi_body") s T

set_option maxHeartbeats 4000000 in
theorem ph_head {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T)
    (hbody : PiBodyH LG room dc x tk R ra t j p q g T) :
    (phcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) .head := by
  xenter hk
  obtain ⟨hL, hj, w0, -, -, hcnt⟩ := hpre
  have hL0 := hL
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hpred⟩ := hL
  clear hacc hst
  have hLlt := hLA.2.2.2
  have hb1 := in_bytes hLA hj (Nat.zero_le _) (show 64 ≤ 64 by omega)
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hQ : ∀ c : Nat, s.regs.rbx.toBitVec + BitVec.ofNat 64 c = x.base + BitVec.ofNat 64 (off x.ls j + c) := by
    intro c; rw [hbx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hR : ∀ (bi : BinderInfoRec) (c : Nat), c = (biText bi).length + 27 → s.regs.rbx.toBitVec + BitVec.ofNat 64 c =
      x.base + BitVec.ofNat 64 (off x.ls j + (kPi0 ++ (biText bi ++ [0x22])).length) := by
    intro bi c hc
    rw [hQ, List.length_append, List.length_append, List.length_singleton, show kPi0.length = 26 from rfl]; congr 2; omega
  have mk : ∀ (c : Nat) (w : Width), c + w.bytes ≤ 41 →
      X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (s.regs.rbx.toBitVec + BitVec.ofNat 64 c) w
        (wordOfBytes w ((x.L.drop (off x.ls j + c)).take w.bytes)) ∧
      X86WP.RdOK (s.regs.rbx.toBitVec + BitVec.ofNat 64 c) w.bytes := fun c w hc =>
    ⟨rd_at (off x.ls j + c) w (by simp only [LoopMem]; xent) (by omega) (hQ c),
      rd_at_off hrL (o := off x.ls j + c) (by omega) hLlt (hQ c)⟩
  have ⟨r6, k6⟩ := mk 6 .W32 (by decide)
  have ⟨r14, k14⟩ := mk 10 .W64 (by decide)
  have ⟨r18, k18⟩ := mk 18 .W64 (by decide)
  have ⟨r22, k22⟩ := mk 26 .W64 (by decide)
  have ⟨r30b, k30b⟩ := mk 34 .W8 (by decide)
  have ⟨r30, k30⟩ := mk 34 .W32 (by decide)
  have ⟨r34b, k34b⟩ := mk 38 .W8 (by decide)
  have ⟨r33, k33⟩ := mk 37 .W32 (by decide)
  clear mk
  have wKof : wordOfBytes .W32 (List.take 4 (List.drop (off x.ls j + 6) x.L)) = 574975084#32 →
      wordOfBytes .W64 (List.take 8 (List.drop (off x.ls j + 10) x.L)) = 7306085894398835514#64 →
      wordOfBytes .W64 (List.take 8 (List.drop (off x.ls j + 18) x.L)) = 2466321607793985906#64 → Win (bytesU x.L) (off x.ls j) kPi0 := by
    intro hA hB hC
    have a : Win (bytesU x.L) (off x.ls j + 6) ((kPi0.drop 6).take 4) := win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hA (by decide)
    have b : Win (bytesU x.L) (off x.ls j + 10) ((kPi0.drop 10).take 8) := win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hB (by decide)
    have c : Win (bytesU x.L) (off x.ls j + 18) (kPi0.drop 18) := win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hC (by decide)
    have a1 : Win (bytesU x.L) (off x.ls j) (kPi0.take 10) := win_ovl_ie w0 a (i := 6) (by decide) (by omega) (by decide)
    have a2 : Win (bytesU x.L) (off x.ls j) (kPi0.take 18) := win_ovl_ie a1 b (i := 10) (by decide) (by omega) (by decide)
    exact win_ovl_ie a2 c (i := 18) (by decide) (by omega) (by decide)
  simp only [LoopMem] at r6 r14 r18 r22 r30b r30 r34b r33 ⊢
  xrun hk stops ["ps_plain__gen", "ps_plain__pi_body"]
  all_goals first
    | (exact exit_end fun m hm => hgen g _ (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) (by simp only [LoopMem]; exact hm))
    | skip
  ·
    rename_i hA hB hC hD
    have wK := wKof hA hB hC
    have wB : Win (bytesU x.L) (off x.ls j + 26) (biText .default ++ [0x22]) :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hD (by decide)
    exact exit_end fun m hm => hbody (kPi0 ++ (biText .default ++ [0x22])) .default _
      ⟨LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, win_app' wK wB rfl, nlf_piPre _, rfl, hcnt⟩ rfl (hR .default 34 rfl) (by simp only [LoopMem]; exact hm)
  ·
    rename_i hA hB hC _ hD hE
    have e1 : Win (bytesU x.L) (off x.ls j + 26) (biText .implicit) :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hD (by decide)
    have e2 : Win (bytesU x.L) (off x.ls j + 34) [0x22] :=
      win_cmp (w := .W8) (n := 1) (by omega) rfl rfl hE (by decide)
    have wK := wKof hA hB hC
    have wB : Win (bytesU x.L) (off x.ls j + 26) (biText .implicit ++ [0x22]) :=
      win_ovl_ie e1 e2 (i := 8) (by decide) (by omega) (by decide)
    exact exit_end fun m hm => hbody (kPi0 ++ (biText .implicit ++ [0x22])) .implicit _
      ⟨LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, win_app' wK wB rfl, nlf_piPre _, rfl, hcnt⟩ rfl (hR .implicit 35 rfl) (by simp only [LoopMem]; exact hm)
  ·
    rename_i hA hB hC _ _ hD hE hF
    have e1 : Win (bytesU x.L) (off x.ls j + 26) ((biText .instImplicit).take 8) :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hD (by decide)
    have e2 : Win (bytesU x.L) (off x.ls j + 34) ((biText .instImplicit).drop 8) :=
      win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hE (by decide)
    have e3 : Win (bytesU x.L) (off x.ls j + 38) [0x22] :=
      win_cmp (w := .W8) (n := 1) (by omega) rfl rfl hF (by decide)
    have e12 : Win (bytesU x.L) (off x.ls j + 26) (biText .instImplicit) :=
      win_ovl_ie e1 e2 (i := 8) (by decide) (by omega) (by decide)
    have wK := wKof hA hB hC
    have wB : Win (bytesU x.L) (off x.ls j + 26) (biText .instImplicit ++ [0x22]) :=
      win_ovl_ie e12 e3 (i := 12) (by decide) (by omega) (by decide)
    exact exit_end fun m hm => hbody (kPi0 ++ (biText .instImplicit ++ [0x22])) .instImplicit _
      ⟨LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, win_app' wK wB rfl, nlf_piPre _, rfl, hcnt⟩ rfl (hR .instImplicit 39 rfl) (by simp only [LoopMem]; exact hm)
  ·
    rename_i hA hB hC _ _ _ hD hE hF
    have e1 : Win (bytesU x.L) (off x.ls j + 26) ((biText .strictImplicit).take 8) :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hD (by decide)
    have e2 : Win (bytesU x.L) (off x.ls j + 34) (((biText .strictImplicit).drop 8).take 4) :=
      win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hE (by decide)
    have e3 : Win (bytesU x.L) (off x.ls j + 37) ((biText .strictImplicit).drop 11 ++ [0x22]) :=
      win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hF (by decide)
    have e12 : Win (bytesU x.L) (off x.ls j + 26) ((biText .strictImplicit).take 12) :=
      win_ovl_ie e1 e2 (i := 8) (by decide) (by omega) (by decide)
    have wK := wKof hA hB hC
    have wB : Win (bytesU x.L) (off x.ls j + 26) (biText .strictImplicit ++ [0x22]) :=
      win_ovl_ie e12 e3 (i := 11) (by decide) (by omega) (by decide)
    exact exit_end fun m hm => hbody (kPi0 ++ (biText .strictImplicit ++ [0x22])) .strictImplicit _
      ⟨LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, win_app' wK wB rfl, nlf_piPre _, rfl, hcnt⟩ rfl (hR .strictImplicit 41 rfl) (by simp only [LoopMem]; exact hm)

/-- **From `ps_plain__pi_old` to the body's field.** -/
theorem piHead_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T)
    (hbody : PiBodyH LG room dc x tk R ra t j p q g T) {s : MachineData} (hF : Ln LG room dc x t j p q g (kPi0.take 6) s tk)
    (hm : Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_plain__pi_old") s T := by
  have hR : ∀ i, (phcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) i := fun
    | .head => ph_head hk LG room dc x tk R ra t j p q g hgen hbody
  exact runs_trans ((phcuts LG room dc x tk R ra t j p q g).runs_label hR .head rfl hF hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
