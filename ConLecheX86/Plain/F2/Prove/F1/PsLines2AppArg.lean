import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppH
import ConLecheX86.Plain.F2.Prove.F1.PsLines2LamTy

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_app' rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The state inside a line whose first bytes are `P ++ P'` is the state inside a line whose first bytes are `P`. -/
theorem Ln.pre {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {P P' : List UInt8} {s : MachineData}
    (h : Ln LG room dc x t j p q g (P ++ P') s) : Ln LG room dc x t j p q g P s := by
  refine ⟨h.regs, h.lt, ?_, fun h0 => h.nlf (List.mem_append_left _ h0), h.r10, h.cnt⟩
  have hw := h.win
  unfold Win at hw ⊢
  have e := congrArg (List.take P.length) hw
  rw [List.take_take, List.length_append, Nat.min_eq_left (Nat.le_add_right _ _), List.take_left] at e
  exact e

/-- What stands through the argument's field: the line is read up to `{"app":{"arg":`, `rdi` is at the first digit. -/
def ArgF (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (t : MachineData)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (s : MachineData) : Prop :=
  Ln LG room dc x t j p q g kApp0 s ∧ s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + kApp0.length)

inductive ARCut where
  | redo | miss | rdv
  | put (g : Rd) (P : List UInt8) (a : Nat)

/-- The cut table of the argument read by its digits. -/
def arcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) : Cuts ARCut where
  lab
    | .redo => "ps_plain__arg_redo"
    | .miss => "ps_plain__arg_miss"
    | .rdv => "ps_plain__arg_rd_val"
    | .put .. => "ps_plain__arg_put"
  pre
    | .redo => fun s => ArgF LG room dc x t j p q g s
    | .miss => fun s => ArgF LG room dc x t j p q g s ∧ s.regs.r9.toBitVec.toNat = slot 12 (win x.L (off x.ls j + kApp0.length))
    | .rdv => fun s => ArgF LG room dc x t j p q g s ∧ s.regs.r9.toBitVec.toNat = slot 12 (win x.L (off x.ls j + kApp0.length)) ∧
        NumRes (fldA x j kApp0.length) s.regs.rax.toBitVec s.regs.rdx.toBitVec
    | .put g P a => fun s => Ln LG room dc x t j p q g P s ∧ ArgOK P a ∧ a < p.exprs.size ∧
        s.regs.r8.toBitVec = (exAt q.ids a).setWidth 64 ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length) ∧
        s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + kApp0.length) ∧ Win (bytesU x.L) (off x.ls j + P.length) kApp1
  mem
    | .put g .. => fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
    | _ => fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .redo => fun _ => 5
    | .miss => fun _ => 4
    | .rdv => fun _ => 3
    | .put .. => fun _ => 2

section
variable {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
  (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  {T : MachineState → Prop}
include hk

set_option maxHeartbeats 4000000 in
theorem ar_redo : (arcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .redo := by
  xenter hk
  obtain ⟨hF, hdi⟩ := hpre
  have r0 := hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hdi
  have k0 := hF.rdok 0 8 (by decide) hdi
  xrun hk
  xcut .miss
  · exact ⟨⟨hF.same, hdi⟩, slot12 _⟩
  · exact hm

set_option maxHeartbeats 4000000 in
theorem ar_miss (hgen : GenH LG room dc x R ra t j p q T) :
    (arcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .miss := by
  obtain ⟨k', hk'⟩ := arg_rd_at hk
  xenter hk
  obtain ⟨⟨hF, hdi⟩, h9⟩ := hpre
  have H : ReadH (.of "arg_rd") (fldA x j kApp0.length) (fun s' => ArgF LG room dc x t j p q g s' ∧
      s'.regs.r9.toBitVec.toNat = slot 12 (win x.L (off x.ls j + kApp0.length))) (LoopMem dc x R ra t q g)
      ((arcuts LG room dc x R ra t j p q g).Tgt (fun st => Runs st.pc st.data T) 4) :=
    { fr := fun s1 s2 ⟨⟨a1, a5⟩, a6⟩ hf => by
        have hf' := hf
        obtain ⟨-, -, -, f4, f5, -, f7, -⟩ := hf'
        exact ⟨⟨a1.fr hf, by rw [f5]; exact a5⟩, by rw [f7]; exact a6⟩
      rd := fun r i w addr hi ha => rd_fld r i w hi ha
      ret := fun s h hN hm => runs_cut (C := arcuts LG room dc x R ra t j p q g) .rdv rfl ⟨h.1, h.2, hN⟩ hm (show 3 < 4 by decide)
      gen := fun s h hm => Runs.done (Or.inl (hgen g s h.1.1.regs hm)) }
  have hC := read_runs (.of "arg_rd") _ hk' _ _ _ H (rr_eight_comma _ hk' _ _ _ H)
  xstep 1
  refine read_head (rest := []) (.of "arg_rd") _ H hC ⟨⟨hF, hdi⟩, h9⟩ hdi hF.fld.1 hF.fld.2 ?_
  intro s' hf hB hNR
  xrun hk stops ["ps_plain__gen"]
  xcut .rdv
  · exact ⟨⟨hB.1.1.same, hB.1.2⟩, hB.2, hNR⟩
  · show SepProp.Satisfies (LoopMem dc x R ra t q g s'.regs.rsp.toBitVec) m
    rw [hf.2.1]; exact hm

set_option maxHeartbeats 4000000 in
theorem ar_put (hfn : FnH LG room dc x R ra t j p q T true) (g' : Rd) (P : List UInt8) (a : Nat) :
    (arcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.put g' P a) := by
  xenter hk
  obtain ⟨hF, hA, ha, h8, hdx, hdi, hw⟩ := hpre
  xrun hk stops ["ps_plain__fn"]
  refine exit_end fun m hm => hfn g' P a _ hF.same hA ha ?_ hdx hdi (fun _ => hw) hm
  show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec) = _
  rw [h8]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega

set_option maxHeartbeats 4000000 in
theorem ar_rdv (hgen : GenH LG room dc x R ra t j p q T) :
    (arcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .rdv := by
  xenter hk
  obtain ⟨⟨hF, hdi⟩, h9, n, v, hdx, hax, hv, hnl, hNA⟩ := hpre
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
  have hA : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + (kApp0 ++ sT).length) := by
    rw [hdx]; simp only [fldA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2; rw [List.length_append, hl]; omega
  have hA2 : s.regs.rdx.toBitVec + 4#64 = x.base + BitVec.ofNat 64 (off x.ls j + (kApp0 ++ sT).length + 4) := by
    rw [hA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have q0 := hF2.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W32 (by decide) hA
  have qk0 := hF2.rdok 0 4 (by decide) hA
  have q2 := hF2.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 4 .W16 (by decide) hA2
  have qk2 := hF2.rdok 4 2 (by decide) hA2
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) s.regs.rdi.toBitVec .W64 (win x.L (off x.ls j + kApp0.length)) :=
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
    have hW : wordOfBytes Width.W32 (List.take 4 (List.drop (off x.ls j + (kApp0 ++ sT).length) x.L)) = 1852187180#32 →
        wordOfBytes Width.W16 (List.take 2 (List.drop (off x.ls j + (kApp0 ++ sT).length + 4) x.L)) = 14882#16 →
        Win (bytesU x.L) (off x.ls j + (kApp0 ++ sT).length) kApp1 := fun hc1 hc2 =>
      win_join kApp1 4 (by decide) (win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hc1 (by decide))
        (win_cmp (w := .W16) (n := 2) (by omega) rfl rfl hc2 (by decide))
    xrun hk stops ["ps_plain__gen"]
    · exact exit_end fun m hm => hgen g _ (hF.same).regs
        (by simp only [LoopMem, PCells, IdCells, RdCells, hids, hsz]; rw [← h14, ← h15]; exact hm)
    · exact exit_end fun m hm => hgen g _ (hF.same).regs
        (by simp only [LoopMem, PCells, IdCells, RdCells, hids, hsz]; rw [← h14, ← h15]; exact hm)
    ·
      rename_i hc1 hc2 _
      xcut (.put g (kApp0 ++ sT) v)
      · refine ⟨hF2.same, ⟨sT, rfl, hT⟩, hv', ?_, hA, hdi, hW hc1 hc2⟩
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
      have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + kApp0.length))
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
        (idx := s.regs.r9.toBitVec) (S := s.regs.r14.toBitVec) (by rw [h14]) (win x.L (off x.ls j + kApp0.length)) b1
      xstep 1
      clear w1 m1
      have w2 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2129920#64) 4 := tab_wrok hTA 2129920 4 (by omega) (by omega)
      have m2 := num_put_val (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q)
        (g := { g with kn := g.kn.set s.regs.r9.toBitVec.toNat (win x.L (off x.ls j + kApp0.length)) }) (r := s.regs.rsp.toBitVec)
        (idx := s.regs.r9.toBitVec) (S := s.regs.r14.toBitVec) (by rw [h14]) (exAt q.ids v) b3
      xstep 1
      clear w2 m2
      have w3 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2129924#64) 4 := tab_wrok hTA 2129924 4 (by omega) (by omega)
      have m3 := num_put_len (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q)
        (g := { g with kn := g.kn.set s.regs.r9.toBitVec.toNat (win x.L (off x.ls j + kApp0.length)),
                       vn := g.vn.set (2 * s.regs.r9.toBitVec.toNat) (exAt q.ids v) }) (r := s.regs.rsp.toBitVec)
        (idx := s.regs.r9.toBitVec) (S := s.regs.r14.toBitVec) (by rw [h14]) (BitVec.setWidth 32 (BitVec.ofNat 64 n))
        (by rw [List.length_set]; exact b2)
      xrun hk
      clear w3 m3
      have hgood := NumAt.good (c := p.exprs.size) (m := exAt q.ids) (L := x.L) (o := off x.ls j + kApp0.length) (by omega) hn8 hNA hv'
      have hst' := hst.putNum (g := g) hgood.2 hgood.1 (by rw [hlim8]; decide)
      rw [← h9] at hst'
      xcut (.put { g with kn := g.kn.set s.regs.r9.toBitVec.toNat (win x.L (off x.ls j + kApp0.length)),
                          vn := (g.vn.set (2 * s.regs.r9.toBitVec.toNat) (exAt q.ids v)).set (2 * s.regs.r9.toBitVec.toNat + 1)
                            (BitVec.ofNat 32 n) } (kApp0 ++ sT) v)
      · exact ⟨(hF2.setRd hst' rfl rfl rfl rfl).same, ⟨sT, rfl, hT⟩, hv', rfl, hA, hdi, hW hc1 hc2⟩
      · rw [show BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n from by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega] at hm
        exact hm

theorem ar_regions (hgen : GenH LG room dc x R ra t j p q T) (hfn : FnH LG room dc x R ra t j p q T true) :
    ∀ i, (arcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) i := fun
  | .redo => ar_redo hk LG room dc x R ra t j p q g
  | .miss => ar_miss hk LG room dc x R ra t j p q g hgen
  | .rdv => ar_rdv hk LG room dc x R ra t j p q g hgen
  | .put g' P a => ar_put hk LG room dc x R ra t j p q g hfn g' P a

omit g in
/-- **The argument read anew by its digits.** -/
theorem redo_runs (hgen : GenH LG room dc x R ra t j p q T) (hfn : FnH LG room dc x R ra t j p q T true) :
    RedoH LG room dc x R ra t j p q T := by
  intro g P a s hF hA hdi hm
  obtain ⟨sA, rfl, -⟩ := hA
  exact runs_trans ((arcuts LG room dc x R ra t j p q g).runs_label (ar_regions hk LG room dc x R ra t j p q g hgen hfn) .redo rfl
    ⟨hF.pre, hdi⟩ hm) fun _ h => h

/-- From `ps_plain__arg_miss`. -/
theorem miss_runs (hgen : GenH LG room dc x R ra t j p q T) (hfn : FnH LG room dc x R ra t j p q T true) (s : MachineData)
    (hF : ArgF LG room dc x t j p q g s) (h9 : s.regs.r9.toBitVec.toNat = slot 12 (win x.L (off x.ls j + kApp0.length)))
    (hm : Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem) : Runs (Kraken.Labels.label! "ps_plain__arg_miss") s T :=
  runs_trans ((arcuts LG room dc x R ra t j p q g).runs_label (ar_regions hk LG room dc x R ra t j p q g hgen hfn) .miss rfl
    ⟨hF, h9⟩ hm) fun _ h => h

end

inductive AOCut where
  | on | tab

/-- The cut table of the argument met by its image or by the table. -/
def aocuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) : Cuts AOCut where
  lab
    | .on => "ps_plain__app_on"
    | .tab => "ps_plain__arg_tab"
  pre
    | .on => fun s => Ln LG room dc x t j p q g kApp6 s
    | .tab => fun s => ArgF LG room dc x t j p q g s
  mem _ := fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .on => fun _ => 2
    | .tab => fun _ => 1

section
variable {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
  (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  {T : MachineState → Prop}
include hk

set_option maxHeartbeats 4000000 in
theorem ao_tab (hgen : GenH LG room dc x R ra t j p q T) (hfn0 : FnH LG room dc x R ra t j p q T false)
    (hfn1 : FnH LG room dc x R ra t j p q T true) :
    (aocuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .tab := by
  have hmiss := miss_runs hk LG room dc x R ra t j p q g hgen hfn1
  xenter hk
  obtain ⟨hF, hdi⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, -, hacc, -, -, -, -, -, -, -, -, hst⟩ := hF.regs.1
  have hrm := hF.inb (c := 64) (by omega)
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) s.regs.rdi.toBitVec .W64 (win x.L (off x.ls j + kApp0.length)) :=
    hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hdi
  have k0 := hF.rdok 0 8 (by decide) hdi
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  have hkn := hst.num.lk
  have hvn := hst.num.lv
  have hs := slot12 (win x.L (off x.ls j + kApp0.length))
  have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + kApp0.length))
  xstep 5
  have hs' := hs
  change ((11400714819323198485#64 * win x.L (off x.ls j + kApp0.length)) >>> 52).toNat = _ at hs'
  generalize (11400714819323198485#64 * win x.L (off x.ls j + kApp0.length)) >>> 52 = r9v at hs' ⊢
  have b1 : r9v.toNat < g.kn.length := by rw [hkn]; omega
  have b2 : 2 * r9v.toNat + 1 < g.vn.length := by rw [hvn]; omega
  have b3 : 2 * r9v.toNat < g.vn.length := by omega
  clear hs
  have hnum := hst.num
  clear hacc hst
  have hle2 : 8 ≤ (List.drop (off x.ls j + kApp0.length) x.L).length := by rw [List.length_drop]; omega
  have a1 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 8#64 + 2097152#64) 8 := X86WP.RdOK.of_wr (tab_wrok hTA 2097152 8 (by omega) (by omega))
  have m1 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + r9v * 8#64 + 2097152#64) .W64
      (g.kn.getD r9v.toNat 0#64) :=
    num_key_rd rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; rw [← h14]; xent) b1
  xstep 2
  clear a1 m1
  ·
    exact exit_end fun m hm => hmiss _ ⟨hF.same, hdi⟩ hs' hm
  · rename_i hkey
    have hk1 : g.kn[slot 12 (win x.L (off x.ls j + kApp0.length))]? = some (win x.L (off x.ls j + kApp0.length)) := by
      rw [← hs', List.getElem?_eq_getElem b1]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b1, Option.getD_some] at hkey
      rw [hkey]
    have hk2 : g.vn[2 * slot 12 (win x.L (off x.ls j + kApp0.length))]? = some (g.vn.getD (2 * r9v.toNat) 0#32) := by
      rw [← hs', List.getElem?_eq_getElem b3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b3, Option.getD_some]
    have hk3 : g.vn[2 * slot 12 (win x.L (off x.ls j + kApp0.length)) + 1]? = some (g.vn.getD (2 * r9v.toNat + 1) 0#32) := by
      rw [← hs', List.getElem?_eq_getElem b2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b2, Option.getD_some]
    obtain ⟨d, i, hd8, hlenv, hNA, hi, hval⟩ := (hnum.look hk1 hk2 hk3).at (by omega)
    have a2 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 8#64 + 2129924#64) 4 := X86WP.RdOK.of_wr (tab_wrok hTA 2129924 4 (by omega) (by omega))
    have m2 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + r9v * 8#64 + 2129924#64) .W32
        (g.vn.getD (2 * r9v.toNat + 1) 0#32) :=
      num_len_rd rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; rw [← h14]; xent) b2
    xstep 1
    clear a2 m2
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
    have hA : s.regs.rdi.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 d) = x.base + BitVec.ofNat 64 (off x.ls j + (kApp0 ++ sT).length) := by
      have e : BitVec.setWidth 64 (BitVec.ofNat 32 d) = BitVec.ofNat 64 d := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [e, hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2; rw [List.length_append, hl]; omega
    xrun hk stops ["ps_plain__fn"]
    refine exit_end fun m hm => hfn0 g (kApp0 ++ sT) i _ hF2.same ⟨sT, rfl, hT⟩ hi rfl hA hdi
      (fun h => absurd h (by decide)) hm

set_option maxHeartbeats 4000000 in
theorem ao_on (hgen : GenH LG room dc x R ra t j p q T) (hfn0 : FnH LG room dc x R ra t j p q T false) :
    (aocuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .on := by
  xenter hk
  have hF : Ln LG room dc x t j p q g kApp6 s := hpre
  have hbx := hF.regs.2.1
  have hpred := hF.regs.2.2.2
  have h11 := hF.regs.2.2.1
  obtain ⟨hsp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstk, -, -⟩ := hF.regs.1
  obtain ⟨n, d1, d2, hn3, hn9, hoff, hie, hfn, hsound⟩ := hpred.sound
  have h10 := hF.r10
  have hrm := hF.inb (c := 64) (by omega)
  have h6 : kApp6.length = 6 := rfl
  have hB : s.regs.rbx.toBitVec + 6#64 = x.base + BitVec.ofNat 64 (off x.ls j + kApp6.length) := by
    rw [hbx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rfl
  have r0 := hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hB
  have k0 := hF.rdok 0 8 (by decide) hB
  have hdi : s.regs.rbx.toBitVec + 14#64 = x.base + BitVec.ofNat 64 (off x.ls j + kApp0.length) := by
    rw [hbx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rfl
  have hA : s.regs.rbx.toBitVec + 14#64 + s.regs.r10.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + kApp6.length + n) := by
    have e : 14#64 + (BitVec.ofNat 64 n - 8#64) = BitVec.ofNat 64 (6 + n) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [h10, hoff, sext_off hn3 hn9, hbx, BitVec.add_assoc, e, BitVec.add_assoc, BitVec.ofNat_add_ofNat, h6, Nat.add_assoc]
  have r1 := hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec n .W64 (by simp only [Width.bytes]; omega) hA
  have k1 := hF.rdok n 8 (by omega) hA
  have hdi8 : s.regs.rbx.toBitVec + 14#64 = x.base + BitVec.ofNat 64 (off x.ls j + kApp6.length + 8) := hdi
  have r2 := hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 8 .W8 (by decide) hdi8
  have k2 := hF.rdok 8 1 (by decide) hdi8
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have wB : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + kApp6.length + 0) x.L)) = 4189024344361564986#64 →
      Win (bytesU x.L) (off x.ls j + kApp6.length) (kApp0.drop 6) := fun h =>
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl h (by decide)
  have hF0 : Win (bytesU x.L) (off x.ls j + kApp6.length) (kApp0.drop 6) → Ln LG room dc x t j p q g kApp0 s := fun h =>
    hF.app h (by decide)
  simp only [LoopMem, hie, ie_cells8] at r0 r1 r2 ⊢
  xrun hk stops ["ps_plain__gen", "ps_plain__fn"]
  · exact exit_end fun m hm => hgen g _ (hF.same).regs (by simpa only [LoopMem, hie, ie_cells8] using hm)
  · rename_i hc _
    xcut .tab
    · exact ⟨(hF0 (wB hc)).same, hdi⟩
    · simpa only [LoopMem, hie, ie_cells8] using hm
  · rename_i hc _ _
    xcut .tab
    · exact ⟨(hF0 (wB hc)).same, hdi⟩
    · simpa only [LoopMem, hie, ie_cells8] using hm
  ·
    rename_i hc hw hb
    have hF1 := hF0 (wB hc)
    have h0 : kApp0.length = 14 := rfl
    have ho : off x.ls j + kApp6.length + 8 = off x.ls j + kApp0.length := rfl
    have hcol : x.L[off x.ls j + kApp0.length - 1]'(by omega) = 0x3A#8 := win_byte (i := 7) (wB hc) (by decide) (by omega)
    have hd1 : x.L[off x.ls j + kApp0.length]'(by omega) = d1 := byte_of_w8 (by omega) hb
    have hwn : off x.ls j + kApp0.length + n - 8 = off x.ls j + kApp6.length + n := by omega
    have hhit := (hsound x.L (off x.ls j + kApp0.length) (by omega) (by omega) hcol hd1).2 (by rw [hwn]; exact hw)
    have hN := hhit.2.numAtPlain
    have hne : s.regs.r12.toBitVec ≠ 0#64 := by
      have h := hN.win_ne (by omega) (by omega)
      rw [hwn] at h
      intro e; exact h (hw.trans e)
    obtain ⟨hpos, he11⟩ := h11 hne
    obtain ⟨sA, hl, hT, hF2⟩ := hF1.num (n := n) (v := p.exprs.size - 1) hN (by omega)
    refine exit_end fun m hm => hfn0 g (kApp0 ++ sA) (p.exprs.size - 1) _ hF2.same ⟨sA, rfl, hT⟩ (by omega) ?_ ?_ hdi
      (fun h => absurd h (by decide)) (by simpa only [LoopMem, hie, ie_cells8] using hm)
    · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec) = _
      rw [he11]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
    · show s.regs.rbx.toBitVec + 14#64 + s.regs.r10.toBitVec + 8#64 = _
      rw [hA, BitVec.add_assoc, show (8#64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]
      congr 2; rw [List.length_append, hl]; omega

omit g in
/-- **The argument of an application line.** -/
theorem arg_runs (hgen : GenH LG room dc x R ra t j p q T) (hfn0 : FnH LG room dc x R ra t j p q T false)
    (hfn1 : FnH LG room dc x R ra t j p q T true) : OnH LG room dc x R ra t j p q T := by
  intro g s hF hm
  have hR : ∀ i, (aocuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) i := fun
    | .on => ao_on hk LG room dc x R ra t j p q g hgen hfn0
    | .tab => ao_tab hk LG room dc x R ra t j p q g hgen hfn0 hfn1
  exact runs_trans ((aocuts LG room dc x R ra t j p q g).runs_label hR .on rfl hF hm) fun _ h => h

end

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
