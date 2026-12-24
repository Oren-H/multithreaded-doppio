import ConLecheX86.Plain.F2.Prove.F1.PsLines2LamTy
import ConLecheX86.Plain.F2.Prove.F1.PsLines2PiEnd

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

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- `},"ie":` from the two compares of the code. -/
theorem kIe_of {L : List (BitVec 8)} {o : Nat} (hL : o + 7 ≤ L.length)
    (h1 : wordOfBytes Width.W32 (List.take 4 (List.drop o L)) = 1763847293#32)
    (h2 : wordOfBytes Width.W32 (List.take 4 (List.drop (o + 3) L)) = 975332713#32) : Win (bytesU L) o kIe := by
  have a : Win (bytesU L) o (kIe.take 4) := win_cmp (w := .W32) (n := 4) (by omega) rfl rfl h1 (by decide)
  have b : Win (bytesU L) (o + 3) (kIe.drop 3) := win_cmp (w := .W32) (n := 4) (by omega) rfl rfl h2 (by decide)
  have a3 : Win (bytesU L) o (kIe.take 3) := ConLecheX86.Prove.F1.PsLines.win_sub a 0 _ (by decide) (by decide)
  have e := win_app' (o' := o + 3) a3 b rfl
  rwa [List.take_append_drop] at e

/-- What stands behind the type's id: `rdx` at its end, the two handles in `rsi` and `rdi`. `b`: `},"ie":` is known to follow. -/
def IeF (b : Bool) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat)
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g0 g : Rd) (P3 : List UInt8) (bi : BinderInfoRec) (v1 v3 : Nat)
    (s : MachineData) : Prop :=
  Ln LG room dc x t j p q g P3 s tk ∧ TypeOK HdPi P3 bi v1 v3 ∧ v1 < p.exprs.size ∧ v3 < p.exprs.size ∧
    s.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64 ∧ s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 ∧
    s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P3.length) ∧
    (Win (bytesU x.L) (off x.ls j + P3.length) kIe ∨ ∃ P d, b = false ∧ g = g0 ∧ NameOK HdPi P bi v1 ∧
      Win (bytesU x.L) (off x.ls j) P ∧ (10 : UInt8) ∉ P ∧ P3.length = P.length + d ∧ 1 ≤ d ∧ d ≤ 8)

/-- What stands when the whole line is read; `r8` holds the type's handle. -/
def PiL (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat)
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (n : Nat) (bi : BinderInfoRec) (v1 v3 : Nat)
    (s : MachineData) : Prop :=
  LoopCore LG room dc x t j p q g s ∧ LoopCnt x j q g tk ∧
    (∃ hj : j < x.ls.length, 58 ≤ (x.ls[j]'hj).length + 1 ∧ (x.ls[j]'hj).length + 1 ≤ 192) ∧
    (∀ hj : j < x.ls.length, ConLecheX86.F2.Prove.F1.Lines.lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.forallE n bi v3 v1)) ∧
    v1 < p.exprs.size ∧ v3 < p.exprs.size ∧ s.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64 ∧
    s.regs.r8.toBitVec = (exAt q.ids v3).setWidth 64 ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1))

inductive PTCut where
  | tab (P : List UInt8) (bi : BinderInfoRec) (v1 : Nat)
  | miss (P : List UInt8) (bi : BinderInfoRec) (v1 o : Nat)
  | trdv (P : List UInt8) (bi : BinderInfoRec) (v1 : Nat)
  | put (g : Rd) (P : List UInt8) (bi : BinderInfoRec) (v1 v3 : Nat)
  | redo (P : List UInt8) (bi : BinderInfoRec) (v1 d : Nat)
  | ie (b : Bool) (g : Rd) (P3 : List UInt8) (bi : BinderInfoRec) (v1 v3 : Nat)
  | ieread (b : Bool) (g : Rd) (P3 : List UInt8) (bi : BinderInfoRec) (v1 v3 : Nat)
  | ierdv (g : Rd) (P3 : List UInt8) (bi : BinderInfoRec) (v1 v3 : Nat)
  | learnt (g : Rd) (n : Nat) (bi : BinderInfoRec) (v1 v3 : Nat)
  | dead (g : Rd) (n : Nat) (bi : BinderInfoRec) (v1 v3 : Nat)

/-- The cut table of the type's field and the line's own id. -/
def ptcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) :
    Cuts PTCut where
  lab
    | .tab .. => "ps_plain__pi_ty_tab"
    | .miss .. => "ps_plain__pi_ty_miss"
    | .trdv .. => "ps_plain__pi_ty_rd_val"
    | .put .. => "ps_plain__pi_ty_put"
    | .redo .. => "ps_plain__pi_ty_redo"
    | .ie .. => "ps_plain__pi_ie"
    | .ieread .. => "ps_plain__pi_ieread"
    | .ierdv .. => "ps_plain__pi_ierd_val"
    | .learnt .. => "ps_plain__pi_learnt"
    | .dead .. => "ps_plain__pi_dead"
  pre
    | .tab P bi v1 => fun s => TyF HdPi LG room dc x tk t j p q g P bi v1 s ∧ s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length)
    | .miss P bi v1 o => fun s => TyF HdPi LG room dc x tk t j p q g P bi v1 s ∧ s.regs.rdi.toBitVec = (fldA x j o).p ∧ o ≤ P.length ∧
        (o < P.length → ∀ hlt : off x.ls j + o < x.L.length, ¬ IsD (x.L[off x.ls j + o]'hlt)) ∧
        s.regs.r9.toBitVec.toNat = slot 12 (win x.L (off x.ls j + o))
    | .trdv P bi v1 => fun s => TyF HdPi LG room dc x tk t j p q g P bi v1 s ∧ s.regs.rdi.toBitVec = (fldA x j P.length).p ∧
        s.regs.r9.toBitVec.toNat = slot 12 (win x.L (off x.ls j + P.length)) ∧
        NumRes (fldA x j P.length) s.regs.rax.toBitVec s.regs.rdx.toBitVec
    | .put g P bi v1 v3 => fun s => Ln LG room dc x t j p q g P s tk ∧ TypeOK HdPi P bi v1 v3 ∧ v1 < p.exprs.size ∧ v3 < p.exprs.size ∧
        s.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64 ∧ s.regs.r8.toBitVec = (exAt q.ids v3).setWidth 64 ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length) ∧ Win (bytesU x.L) (off x.ls j + P.length) kIe
    | .redo P bi v1 d => fun s => TyF HdPi LG room dc x tk t j p q g P bi v1 s ∧ 1 ≤ d ∧ d ≤ 8 ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length + d)
    | .ie b g' P3 bi v1 v3 => IeF b LG room dc x tk t j p q g g' P3 bi v1 v3
    | .ieread b g' P3 bi v1 v3 => IeF b LG room dc x tk t j p q g g' P3 bi v1 v3
    | .ierdv g' P3 bi v1 v3 => fun s => Ln LG room dc x t j p q g' (P3 ++ kIe) s tk ∧ TypeOK HdPi P3 bi v1 v3 ∧ v1 < p.exprs.size ∧
        v3 < p.exprs.size ∧ s.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64 ∧ s.regs.r8.toBitVec = (exAt q.ids v3).setWidth 64 ∧
        s.regs.rdi.toBitVec = (fldA x j (P3 ++ kIe).length).p ∧
        NumRes (fldA x j (P3 ++ kIe).length) s.regs.rax.toBitVec s.regs.rdx.toBitVec
    | .learnt g' n bi v1 v3 => fun s => PiL LG room dc x tk t j p q g' n bi v1 v3 s ∧
        MidSt p.exprs.size s.regs.r13.toBitVec g'.off g'.ie g'.fn
    | .dead g' n bi v1 v3 => fun s => PiL LG room dc x tk t j p q g' n bi v1 v3 s ∧ ∃ d1 d2, g'.ie = ieW d1 ∧ g'.fn = fnW d1 d2
  mem
    | .put g .. | .ie _ g .. | .ieread _ g .. | .ierdv g .. | .learnt g .. | .dead g .. =>
        fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
    | _ => fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .tab .. => fun _ => 13
    | .ie false .. => fun _ => 12
    | .ieread false .. => fun _ => 11
    | .redo .. => fun _ => 10
    | .miss .. => fun _ => 8
    | .trdv .. => fun _ => 7
    | .put .. => fun _ => 6
    | .ie true .. => fun _ => 5
    | .ieread true .. => fun _ => 4
    | .ierdv .. => fun _ => 3
    | .dead .. => fun _ => 2
    | .learnt .. => fun _ => 1

set_option maxHeartbeats 4000000 in
theorem pt_tab {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop}
    (P : List UInt8) (bi : BinderInfoRec) (v1 : Nat) :
    (ptcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.tab P bi v1) := by
  xenter hk
  obtain ⟨⟨hF, hN, hv1, hsi⟩, hdi⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, -, hacc, -, -, -, -, -, -, -, -, hst⟩ := hF.regs.1
  have hrm := hF.inb (c := 64) (by omega)
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) s.regs.rdi.toBitVec .W64 (win x.L (off x.ls j + P.length)) :=
    hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hdi
  have k0 := hF.rdok 0 8 (by decide) hdi
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  have hkn := hst.num.lk
  have hvn := hst.num.lv
  have hs := slot12 (win x.L (off x.ls j + P.length))
  have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + P.length))
  xstep 5
  have hs' := hs
  change ((11400714819323198485#64 * win x.L (off x.ls j + P.length)) >>> 52).toNat = _ at hs'
  generalize (11400714819323198485#64 * win x.L (off x.ls j + P.length)) >>> 52 = r9v at hs' ⊢
  have b1 : r9v.toNat < g.kn.length := by rw [hkn]; omega
  have b2 : 2 * r9v.toNat + 1 < g.vn.length := by rw [hvn]; omega
  have b3 : 2 * r9v.toNat < g.vn.length := by omega
  clear hs
  have hnum := hst.num
  clear hacc hst
  have hle2 : 8 ≤ (List.drop (off x.ls j + P.length) x.L).length := by rw [List.length_drop]; omega
  have a1 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 8#64 + 2097152#64) 8 := X86WP.RdOK.of_wr (tab_wrok hTA 2097152 8 (by omega) (by omega))
  have m1 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + r9v * 8#64 + 2097152#64) .W64
      (g.kn.getD r9v.toNat 0#64) :=
    num_key_rd rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; rw [← h14]; xent) b1
  xstep 2
  clear a1 m1
  ·
    xcut (.miss P bi v1 P.length)
    · exact ⟨⟨hF.same, hN, hv1, hsi⟩, hdi, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), hs'⟩
    · exact hm
  · rename_i hkey
    have hk1 : g.kn[slot 12 (win x.L (off x.ls j + P.length))]? = some (win x.L (off x.ls j + P.length)) := by
      rw [← hs', List.getElem?_eq_getElem b1]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b1, Option.getD_some] at hkey
      rw [hkey]
    have hk2 : g.vn[2 * slot 12 (win x.L (off x.ls j + P.length))]? = some (g.vn.getD (2 * r9v.toNat) 0#32) := by
      rw [← hs', List.getElem?_eq_getElem b3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b3, Option.getD_some]
    have hk3 : g.vn[2 * slot 12 (win x.L (off x.ls j + P.length)) + 1]? = some (g.vn.getD (2 * r9v.toNat + 1) 0#32) := by
      rw [← hs', List.getElem?_eq_getElem b2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b2, Option.getD_some]
    obtain ⟨d, i, hd8, hlenv, hNA, hi, hval⟩ := (hnum.look hk1 hk2 hk3).at (by omega)
    have a2 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 8#64 + 2129924#64) 4 := X86WP.RdOK.of_wr (tab_wrok hTA 2129924 4 (by omega) (by omega))
    have m2 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + r9v * 8#64 + 2129924#64) .W32
        (g.vn.getD (2 * r9v.toNat + 1) 0#32) :=
      num_len_rd rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; rw [← h14]; xent) b2
    xstep 1
    clear a2 m2
    xstep 1
    have a3 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 8#64 + 2129920#64) 4 := X86WP.RdOK.of_wr (tab_wrok hTA 2129920 4 (by omega) (by omega))
    have m3 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + r9v * 8#64 + 2129920#64) .W32
        (g.vn.getD (2 * r9v.toNat) 0#32) :=
      num_val_rd rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; rw [← h14]; xent) b3
    xstep 1
    clear a3 m3 hTA
    generalize g.vn.getD (2 * r9v.toNat) 0#32 = va at hk2 hval ⊢
    generalize g.vn.getD (2 * r9v.toNat + 1) 0#32 = le at hk3 hlenv ⊢
    subst hlenv hval
    have hdp := hNA.pos
    obtain ⟨sT, hl, hT, hF2⟩ := hF.num hNA (by omega)
    have hA : s.regs.rdi.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 d) = x.base + BitVec.ofNat 64 (off x.ls j + (P ++ sT).length) := by
      have e : BitVec.setWidth 64 (BitVec.ofNat 32 d) = BitVec.ofNat 64 d := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [e, hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2; rw [List.length_append, hl]; omega
    xrun hk
    xcut (.ie false g (P ++ sT) bi v1 i)
    · refine ⟨hF2.same, ⟨P, sT, hN, rfl, hT⟩, hv1, hi, hsi, rfl, hA, Or.inr ⟨P, d, rfl, rfl, hN, hF.win, hF.nlf, ?_, hdp, hd8⟩⟩
      rw [List.length_append, hl]
    · exact hm

set_option maxHeartbeats 4000000 in
theorem pt_redo {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (P : List UInt8) (bi : BinderInfoRec) (v1 d : Nat) :
    (ptcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.redo P bi v1 d) := by
  xenter hk
  obtain ⟨⟨hF, hN, hv1, hsi⟩, h1, h8, hdx⟩ := hpre
  have hrm := hF.inb (c := 64) (by omega)
  have h8P : 8 ≤ P.length := by
    obtain ⟨P1, sN, v2, -, rfl, -⟩ := hN
    rw [List.length_append]; exact Nat.le_add_left _ _
  have hA : s.regs.rdx.toBitVec - 8#64 = x.base + BitVec.ofNat 64 (off x.ls j + (P.length + d - 8)) := by
    rw [hdx, show off x.ls j + P.length + d = off x.ls j + (P.length + d - 8) + 8 by omega, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (s.regs.rdx.toBitVec - 8#64) .W64
      (win x.L (off x.ls j + (P.length + d - 8))) :=
    rd_at (off x.ls j + (P.length + d - 8)) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hA
  have k0 : X86WP.RdOK (s.regs.rdx.toBitVec - 8#64) 8 := rd_at_off hF.rdL (o := off x.ls j + (P.length + d - 8)) (by omega) hF.lines.2.2.2 hA
  xrun hk
  xcut (.miss P bi v1 (P.length + d - 8))
  · refine ⟨⟨hF.same, hN, hv1, hsi⟩, hA, by omega, fun hlt hl' => ?_, slot12 _⟩
    exact (hN.back hF.win h1 (by omega) (by omega)).2 hl'
  · exact hm

set_option maxHeartbeats 4000000 in
theorem pt_miss {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (P : List UInt8) (bi : BinderInfoRec) (v1 o : Nat) :
    (ptcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.miss P bi v1 o) := by
  obtain ⟨k', hk'⟩ := pi_ty_rd_at hk
  xenter hk
  obtain ⟨⟨hF, hN, hv1, hsi⟩, hdi, hoP, hback, h9⟩ := hpre
  have hrm := hF.inb (c := 64) (by omega)
  have hle := hF.le
  have hinv : LineInv (fldA x j o).L := lineInv_in hF.lines hF.lt (by omega)
  have hrA : X86WP.RdOK (fldA x j o).p (fldA x j o).L.length := ConLecheX86.Prove.F1.PsLines.rd_sub hF.rdL (by omega) hF.lines.2.2.2
  have hres : ∀ s' : MachineData, TyF HdPi LG room dc x tk t j p q g P bi v1 s' ∧ s'.regs.rdi.toBitVec = (fldA x j o).p ∧
      s'.regs.r9.toBitVec.toNat = slot 12 (win x.L (off x.ls j + o)) → NumRes (fldA x j o) s'.regs.rax.toBitVec s'.regs.rdx.toBitVec →
      (ptcuts LG room dc x tk R ra t j p q g).pre (.trdv P bi v1) s' := by
    intro s' ⟨h1, h2, h3⟩ hNR
    have ho : o = P.length := by
      rcases Nat.lt_or_ge o P.length with h | h
      · exfalso
        obtain ⟨n, v, -, -, -, -, hNA⟩ := hNR
        have hlt : off x.ls j + o < x.L.length := by omega
        have hd := hNA.isD0 (by simp only [fldA, List.length_drop]; omega)
        simp only [fldA, List.getElem_drop, Nat.add_zero] at hd
        exact hback h hlt hd
      · omega
    subst ho
    exact ⟨h1, h2, h3, hNR⟩
  have H : ReadH (.of "pi_ty_rd") (fldA x j o) (fun s' => TyF HdPi LG room dc x tk t j p q g P bi v1 s' ∧ s'.regs.rdi.toBitVec = (fldA x j o).p ∧
      s'.regs.r9.toBitVec.toNat = slot 12 (win x.L (off x.ls j + o))) (LoopMem dc x R ra t q g)
      ((ptcuts LG room dc x tk R ra t j p q g).Tgt (fun st => Runs st.pc st.data T) 8) :=
    { fr := fun s1 s2 ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩ hf => by
        have hf' := hf
        obtain ⟨-, -, -, f4, f5, -, f7, -⟩ := hf'
        exact ⟨⟨a1.fr hf, a2, a3, by rw [f4]; exact a4⟩, by rw [f5]; exact a5, by rw [f7]; exact a6⟩
      rd := fun r i w addr hi ha => rd_fld r i w hi ha
      ret := fun s h hN hm => runs_cut (C := ptcuts LG room dc x tk R ra t j p q g) (.trdv P bi v1) rfl (hres s h hN) hm (show 7 < 8 by decide)
      gen := fun s h hm => Runs.done (Or.inl (hgen g s h.1.1.regs hm)) }
  have hC := read_runs (.of "pi_ty_rd") [] hk' _ _ _ H (rr_eight _ hk' _ _ _ H)
  xstep 1
  refine read_head (rest := []) (.of "pi_ty_rd") _ H hC ⟨⟨hF, hN, hv1, hsi⟩, hdi, h9⟩ hdi hinv hrA ?_
  intro s' hf hB hNR
  xrun hk stops ["ps_plain__gen"]
  xcut (.trdv P bi v1)
  · have h := hres s' hB hNR
    exact ⟨⟨h.1.1.same, h.1.2⟩, h.2⟩
  · show SepProp.Satisfies (LoopMem dc x R ra t q g s'.regs.rsp.toBitVec) m
    rw [hf.2.1]; exact hm

set_option maxHeartbeats 4000000 in
theorem pt_put {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (g' : Rd) (P : List UInt8) (bi : BinderInfoRec) (v1 v3 : Nat) :
    (ptcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.put g' P bi v1 v3) := by
  xenter hk
  obtain ⟨hF, hT, hv1, hv3, hsi, h8, hdx, hw⟩ := hpre
  xrun hk
  xcut (.ie true g' P bi v1 v3)
  · refine ⟨hF.same, hT, hv1, hv3, hsi, ?_, hdx, Or.inl hw⟩
    show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec) = _
    rw [h8]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  · exact hm

set_option maxHeartbeats 4000000 in
theorem pt_trdv {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (P : List UInt8) (bi : BinderInfoRec) (v1 : Nat) :
    (ptcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.trdv P bi v1) := by
  xenter hk
  obtain ⟨⟨hF, hN, hv1, hsi⟩, hdi, h9, n, v, hdx, hax, hv, hnl, hNA⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, hst⟩ := hF.regs.1
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  have hS := hsa.state
  have hEx := hacc.2.2.1.2.2.1
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  clear hsa hacc
  have hids : (toW q).ids = q.ids := rfl
  obtain ⟨sT, hl, hT, hF2⟩ := hF.num hNA (hNA.le19 hv)
  have hrm := hF.inb (c := 64) (by omega)
  have hrm2 := hF2.inb (c := 64) (by omega)
  have hA : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + (P ++ sT).length) := by
    rw [hdx]; simp only [fldA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2; rw [List.length_append, hl]; omega
  have hA2 : s.regs.rdx.toBitVec + 3#64 = x.base + BitVec.ofNat 64 (off x.ls j + (P ++ sT).length + 3) := by
    rw [hA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have q0 := hF2.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W32 (by decide) hA
  have qk0 := hF2.rdok 0 4 (by decide) hA
  have q2 := hF2.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 3 .W32 (by decide) hA2
  have qk2 := hF2.rdok 3 4 (by decide) hA2
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) s.regs.rdi.toBitVec .W64 (win x.L (off x.ls j + P.length)) :=
    hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hdi
  have k0 := hF.rdok 0 8 (by decide) hdi
  have hlim := rdTab_rd hTA 2424888 8 (by decide) (by decide)
  simp only [LoopMem, PCells, IdCells, RdCells, hids, hsz] at q0 q2 r0 ⊢
  rw [← h14, ← h15] at q0 q2 r0 ⊢
  xrun hk stops ["ps_plain__gen"]
  · exact exit_end fun m hm => hgen g _ (hF.same).regs
      (by simp only [LoopMem, PCells, IdCells, RdCells, hids, hsz]; rw [← h14, ← h15]; exact hm)
  · rename_i hlt
    have hv' : v < p.exprs.size := by
      simp only [hax, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
      have h1 : v < 10000000000000000000 := hv
      omega
    have hrt : s.regs.rax.toBitVec.toNat = v := by rw [hax, BitVec.toNat_ofNat]; omega
    have hr8 : q.ids.ex.cells.getD (BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4) 0#32 = exAt q.ids v := by
      rw [show BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4 = v by
        rw [BitVec.toNat_mul, hrt, BitVec.toNat_ofNat]; omega]
    have hrc : s.regs.rdx.toBitVec - s.regs.rdi.toBitVec = BitVec.ofNat 64 n := by
      rw [hdx, hdi]; exact X86WP.bv_add_sub_cancel_left _ _
    have hn64 : n < 2 ^ 64 := by
      have := hF.lines.2.2.2; simp only [fldA, List.length_drop] at hnl; omega
    have hW := kIe_of (L := x.L) (o := off x.ls j + (P ++ sT).length) (by omega)
    xrun hk stops ["ps_plain__gen"]
    · exact exit_end fun m hm => hgen g _ (hF.same).regs
        (by simp only [LoopMem, PCells, IdCells, RdCells, hids, hsz]; rw [← h14, ← h15]; exact hm)
    · exact exit_end fun m hm => hgen g _ (hF.same).regs
        (by simp only [LoopMem, PCells, IdCells, RdCells, hids, hsz]; rw [← h14, ← h15]; exact hm)
    ·
      rename_i hc1 hc2 _
      xcut (.put g (P ++ sT) bi v1 v)
      · refine ⟨hF2.same, ⟨P, sT, hN, rfl, hT⟩, hv1, hv', hsi, ?_, hA, hW hc1 hc2⟩
        show BitVec.setWidth 64 (q.ids.ex.cells.getD (BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4) 0#32) = _
        rw [hr8]
      · simp only [LoopMem, PCells, IdCells, RdCells, hids, hsz]; rw [← h14, ← h15]; exact hm
    · rename_i hc1 hc2 hlm
      rw [hrc] at hlm ⊢
      rw [hr8]
      have hnl8 : n ≤ g.lim.toNat := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt, Nat.mod_eq_of_lt hn64] at hlm
        exact hlm
      have hlim8 : g.lim = 8#64 := by
        rcases hst.lim with h | h
        · rw [h] at hnl8; have := hNA.pos; simp at hnl8; omega
        · exact h
      have hn8 : n ≤ 8 := by rw [hlim8] at hnl8; exact hnl8
      have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + P.length))
      have hkn := hst.num.lk
      have hvn := hst.num.lv
      have b1 : s.regs.r9.toBitVec.toNat < g.kn.length := by rw [hkn]; omega
      have b2 : 2 * s.regs.r9.toBitVec.toNat + 1 < g.vn.length := by rw [hvn]; omega
      have b3 : 2 * s.regs.r9.toBitVec.toNat < g.vn.length := by omega
      clear hlim
      refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec))
        (fun m hm => by simp only [LoopMem, PCells, IdCells, RdCells, hids, hsz]; rw [← h14, ← h15]; exact hm) ?_
      have w1 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2097152#64) 8 := tab_wrok hTA 2097152 8 (by omega) (by omega)
      have m1 := num_put_key (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec)
        (idx := s.regs.r9.toBitVec) (S := s.regs.r14.toBitVec) (by rw [h14]) (win x.L (off x.ls j + P.length)) b1
      xstep 1
      clear w1 m1
      have w2 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2129920#64) 4 := tab_wrok hTA 2129920 4 (by omega) (by omega)
      have m2 := num_put_val (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q)
        (g := { g with kn := g.kn.set s.regs.r9.toBitVec.toNat (win x.L (off x.ls j + P.length)) }) (r := s.regs.rsp.toBitVec)
        (idx := s.regs.r9.toBitVec) (S := s.regs.r14.toBitVec) (by rw [h14]) (exAt q.ids v) b3
      xstep 1
      clear w2 m2
      have w3 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2129924#64) 4 := tab_wrok hTA 2129924 4 (by omega) (by omega)
      have m3 := num_put_len (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q)
        (g := { g with kn := g.kn.set s.regs.r9.toBitVec.toNat (win x.L (off x.ls j + P.length)),
                       vn := g.vn.set (2 * s.regs.r9.toBitVec.toNat) (exAt q.ids v) }) (r := s.regs.rsp.toBitVec)
        (idx := s.regs.r9.toBitVec) (S := s.regs.r14.toBitVec) (by rw [h14]) (BitVec.setWidth 32 (BitVec.ofNat 64 n))
        (by rw [List.length_set]; exact b2)
      xrun hk
      clear w3 m3
      have hgood := NumAt.good (c := p.exprs.size) (m := exAt q.ids) (L := x.L) (o := off x.ls j + P.length) (by omega) hn8 hNA hv'
      have hst' := hst.putNum (g := g) hgood.2 hgood.1 (by rw [hlim8]; decide)
      rw [← h9] at hst'
      xcut (.put { g with kn := g.kn.set s.regs.r9.toBitVec.toNat (win x.L (off x.ls j + P.length)),
                          vn := (g.vn.set (2 * s.regs.r9.toBitVec.toNat) (exAt q.ids v)).set (2 * s.regs.r9.toBitVec.toNat + 1)
                            (BitVec.ofNat 32 n) } (P ++ sT) bi v1 v)
      · exact ⟨(hF2.setRd hst' rfl rfl rfl rfl).same, ⟨P, sT, hN, rfl, hT⟩, hv1, hv', hsi, rfl, hA, hW hc1 hc2⟩
      · rw [show BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n from by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega] at hm
        exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
