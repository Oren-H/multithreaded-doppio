import ConLecheX86.F2.Prove.F1.PsLines2AppH
import ConLecheX86.F2.Prove.F1.PsLines2MaskLn

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_app' rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The state inside a line whose first bytes are `P ++ P'` is the state inside a line whose first bytes are `P`. -/
theorem Ln.pre {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {P P' : List UInt8} {s : MachineData}
    (h : Ln LG room dc x t j p q g (P ++ P') s) : Ln LG room dc x t j p q g P s := by
  refine ⟨h.regs, h.lt, ?_, fun h0 => h.nlf (List.mem_append_left _ h0), h.r10, h.cnt⟩
  have hw := h.win
  unfold Win at hw ⊢
  have e := congrArg (List.take P.length) hw
  rw [List.take_take, List.length_append, Nat.min_eq_left (Nat.le_add_right _ _), List.take_left] at e
  exact e

/-- What stands through the argument's field: the line is read up to `{"app":{"arg":`, `rdi` is at the first digit. -/
def ArgF (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (t : MachineData)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (s : MachineData) : Prop :=
  Ln LG room dc x t j p q g kApp0 s ∧ s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + kApp0.length)

inductive ARCut where
  | redo | miss | rdv
  | xm (n v : Nat)
  | put (g : Rd) (P : List UInt8) (a : Nat)

/-- The cut table of the argument read by its digits. -/
def arcuts (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) : Cuts ARCut where
  lab
    | .redo => "ps_lines__arg_redo"
    | .miss => "ps_lines__arg_miss"
    | .rdv => "ps_lines__arg_rd_val"
    | .xm .. => "ps_lines__xmask7"
    | .put .. => "ps_lines__arg_put"
  pre
    | .redo => fun s => ArgF LG room dc x t j p q g s
    | .miss => fun s => ArgF LG room dc x t j p q g s ∧ s.regs.r9.toBitVec.toNat = slot 12 (win x.L (off x.ls j + kApp0.length))
    | .rdv => fun s => ArgF LG room dc x t j p q g s ∧ s.regs.r9.toBitVec.toNat = slot 12 (win x.L (off x.ls j + kApp0.length)) ∧
        NumRes (fldA x j kApp0.length) s.regs.rax.toBitVec s.regs.rdx.toBitVec
    | .xm n v => fun s => ArgF LG room dc x t j p q g s ∧ s.regs.r9.toBitVec.toNat = slot 12 (win x.L (off x.ls j + kApp0.length)) ∧
        s.regs.rdx.toBitVec = (fldA x j kApp0.length).p + BitVec.ofNat 64 n ∧ v < 10 ^ 19 ∧ n ≤ (fldA x j kApp0.length).L.length ∧
        NumAt (fldA x j kApp0.length).L n v ∧ v < p.exprs.size ∧ s.regs.r8.toBitVec = (exAt q.ids v).setWidth 64 ∧
        s.regs.rcx.toBitVec = (maskAt q.ids v).setWidth 64
    | .put g P a => fun s => Ln LG room dc x t j p q g P s ∧ ArgOK P a ∧ a < p.exprs.size ∧
        s.regs.r8.toBitVec = (exAt q.ids a).setWidth 64 ∧ MCov q.ids p.st g.macc (exAt q.ids a).toNat ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length) ∧
        s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + kApp0.length) ∧ Win (bytesU x.L) (off x.ls j + P.length) kApp1
  mem
    | .put g .. => fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
    | _ => fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .redo => fun _ => 6
    | .miss => fun _ => 5
    | .rdv => fun _ => 4
    | .xm .. => fun _ => 3
    | .put .. => fun _ => 2

section
variable [NoteOut] {k : Nat} (hk : XInfixAt code k) (LG : LGT) (room : Room) (dc : Nat)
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
      ((arcuts LG room dc x R ra t j p q g).Tgt (fun st => Runs st.pc st.data T) 5) :=
    { fr := fun s1 s2 ⟨⟨a1, a5⟩, a6⟩ hf => by
        have hf' := hf
        obtain ⟨-, -, -, f4, f5, -, f7, -⟩ := hf'
        exact ⟨⟨a1.fr hf, by rw [f5]; exact a5⟩, by rw [f7]; exact a6⟩
      rd := fun r i w addr hi ha => rd_fld r i w hi ha
      ret := fun s h hN hm => runs_cut (C := arcuts LG room dc x R ra t j p q g) .rdv rfl ⟨h.1, h.2, hN⟩ hm (show 4 < 5 by decide)
      gen := fun s h hm => Runs.done (Or.inl (hgen g s h.1.1.regs hm)) }
  have hC := read_runs (.of "arg_rd") _ hk' _ _ _ H (rr_eight_comma _ hk' _ _ _ H)
  xstep 1
  refine read_head (rest := []) (.of "arg_rd") _ H hC ⟨⟨hF, hdi⟩, h9⟩ hdi hF.fld.1 hF.fld.2 ?_
  intro s' hf hB hNR
  xrun hk stops ["ps_lines__gen"]
  xcut .rdv
  · exact ⟨⟨hB.1.1.same, hB.1.2⟩, hB.2, hNR⟩
  · show SepProp.Satisfies (LoopMem dc x R ra t q g s'.regs.rsp.toBitVec) m
    rw [hf.2.1]; exact hm

set_option maxHeartbeats 4000000 in
theorem ar_put (hfn : FnH LG room dc x R ra t j p q T true) (g' : Rd) (P : List UInt8) (a : Nat) :
    (arcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.put g' P a) := by
  xenter hk
  obtain ⟨hF, hA, ha, h8, hcv, hdx, hdi, hw⟩ := hpre
  xrun hk stops ["ps_lines__fn"]
  refine exit_end fun m hm => hfn g' P a _ hF.same hA ha ?_ hcv hdx hdi (fun _ => hw) hm
  show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec) = _
  rw [h8]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega

set_option maxHeartbeats 4000000 in
theorem ar_rdv (hgen : GenH LG room dc x R ra t j p q T) :
    (arcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .rdv := by
  xenter hk
  obtain ⟨⟨hF, hdi⟩, h9, n, v, hdx, hax, hv, hnl, hNA⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := hF.regs.1
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  have hS := hsa.state
  have hEx := acc_ex hacc
  have hXA := acc_xm hacc
  clear hsa hacc
  have hids : (toW q).ids = q.ids := rfl
  simp only [LoopMem, PCells, IdCells, rdCells_mk, hids, hsz]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__gen"]
  · exact exit_end fun m hm => hgen g _ (hF.same).regs
      (by simp only [LoopMem, PCells, IdCells, rdCells_mk, hids, hsz]; rw [← h14, ← h15]; exact hm)
  · rename_i hlt
    have hv' : v < p.exprs.size := by
      simp only [hax, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
      have h1 : v < 10000000000000000000 := hv
      omega
    have hrt : s.regs.rax.toBitVec.toNat = v := by rw [hax, BitVec.toNat_ofNat]; omega
    have hr8 : q.ids.ex.cells.getD (BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4) 0#32 = exAt q.ids v := by
      rw [show BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4 = v by
        rw [BitVec.toNat_mul, hrt, BitVec.toNat_ofNat]; omega]
    have hxl := xlen2 hio
    refine wpS_get (xl_rd (S := s.regs.r14.toBitVec) (by xent)) fun rx => ?_
    xstep 2
    clear rx
    refine wpS_jae_out (l' := "ps_lines__xmask7") rfl (maskAt q.ids v) (fun h hge => ?_) (fun h hlt => ?_) ?_
    · have hge' : q.ids.xl ≤ v := ult_ge hrt hxl.2 hge
      rw [maskAt_ge hio hge'] at h
      obtain ⟨_, hn⟩ := (inferInstance : NoteOut).here
      xrun hn stops ["ps_lines__xmask7"]
      exact h
    · have hlt' : v < q.ids.xl := ult_lt hrt hxl.2 hlt
      have k2 := X86WP.RdOK.of_wr (xm_ok (idx := s.regs.rax.toBitVec) hXA hxl.2 (by omega))
      refine wpS_get (xm_rd (S := s.regs.r14.toBitVec) (e := q.ids.ex.base) (idx := s.regs.rax.toBitVec) (by xent) hxl (by omega)) fun r1 => ?_
      xrun hk stops ["ps_lines__xmask7"]
      rw [maskAt_lt hio hlt'] at h
      rw [hrt]; exact h
    xcut (.xm n v)
    · refine ⟨⟨hF.same, hdi⟩, h9, hdx, hv, hnl, hNA, hv', ?_, rfl⟩
      show BitVec.setWidth 64 (q.ids.ex.cells.getD (BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4) 0#32) = _
      rw [hr8]
    · simp only [LoopMem, PCells, IdCells, rdCells_mk, hids, hsz]; rw [← h14, ← h15]; exact hm

set_option maxHeartbeats 4000000 in
/-- The argument's mask in the line's word, and the argument put into the table with its mask beside it. -/
theorem ar_xm (hgen : GenH LG room dc x R ra t j p q T) (n v : Nat) :
    (arcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.xm n v) := by
  xenter hk
  obtain ⟨⟨hF, hdi⟩, h9, hdx, hv, hnl, hNA, hv', h8, hcx⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := hF.regs.1
  have hc : BitVec.setWidth 32 s.regs.rcx.toBitVec = maskAt q.ids v := by
    rw [hcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hcv0 := mcov_at hok.1 hv'
  rw [← hc] at hcv0
  have hS14 : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [h14]
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.state
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  clear hok hacc hcx hc
  have a1 := macc_ok hS
  refine wpS_get (lm_acc_rd hS14) fun r1 => ?_
  refine wpS_put (lm_acc_wr hS14 (g.macc ||| BitVec.setWidth 32 s.regs.rcx.toBitVec)) fun w1 => ?_
  xstep 2
  clear a1 r1 w1
  have hF1 := hF.setAcc (g.macc ||| BitVec.setWidth 32 s.regs.rcx.toBitVec)
  have hcv1 : MCov q.ids p.st { g with macc := g.macc ||| BitVec.setWidth 32 s.regs.rcx.toBitVec }.macc (exAt q.ids v).toNat := hcv0.right _
  generalize { g with macc := g.macc ||| BitVec.setWidth 32 s.regs.rcx.toBitVec } = g1 at hF1 hcv1 ⊢
  obtain ⟨K, hK⟩ : ∃ K, K = MkC4 t.regs.r14.toBitVec g1.macc (BitVec.setWidth 32 s.regs.rcx.toBitVec) g1.mn g1.ml := ⟨_, rfl⟩
  have a2 : X86WP.WrOK (s.regs.r14.toBitVec + 4044#64) 4 := hS.within (by rw [show s.regs.r14.toBitVec + 4044#64 - s.regs.r14.toBitVec = 4044#64 by bv_omega]; decide)
  have w2 : X86WP.MemWr (Satisfies (LoopMem dc x R ra t q g1 s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + 4044#64) .W32 (BitVec.setWidth 32 s.regs.rcx.toBitVec)
      (Satisfies (LoopMemK dc x R ra t q g1 K s.regs.rsp.toBitVec)) := by
    rw [hS14, loopMem_K, hK]; exact K_wr fun F => mk4_wr (entails_refl _)
  xstep 1
  clear a2 w2
  have hout : ∀ m, Satisfies (LoopMemK dc x R ra t q g1 K s.regs.rsp.toBitVec) m → Satisfies (LoopMem dc x R ra t q g1 s.regs.rsp.toBitVec) m := fun m hm => by
    rw [hK] at hm; exact Satisfies.mono (loopMemK_out mk4_close) hm
  have hst : RdSt LG p q.ids g1 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hF1.regs.1; exact h
  obtain ⟨sT, hl, hT, hF2⟩ := hF1.num hNA (hNA.le19 hv)
  have hrm := hF.inb (c := 64) (by omega)
  have hrm2 := hF2.inb (c := 64) (by omega)
  have hA : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + (kApp0 ++ sT).length) := by
    rw [hdx]; simp only [fldA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2; rw [List.length_append, hl]; omega
  have hA2 : s.regs.rdx.toBitVec + 4#64 = x.base + BitVec.ofNat 64 (off x.ls j + (kApp0 ++ sT).length + 4) := by
    rw [hA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hrc : s.regs.rdx.toBitVec - s.regs.rdi.toBitVec = BitVec.ofNat 64 n := by
    rw [hdx, hdi]; exact X86WP.bv_add_sub_cancel_left _ _
  have hn64 : n < 2 ^ 64 := by
    have := hF.lines.2.2.2; simp only [fldA, List.length_drop] at hnl; omega
  have hW : wordOfBytes Width.W32 (List.take 4 (List.drop (off x.ls j + (kApp0 ++ sT).length) x.L)) = 1852187180#32 →
      wordOfBytes Width.W16 (List.take 2 (List.drop (off x.ls j + (kApp0 ++ sT).length + 4) x.L)) = 14882#16 →
      Win (bytesU x.L) (off x.ls j + (kApp0 ++ sT).length) kApp1 := fun hc1 hc2 =>
    win_join kApp1 4 (by decide) (win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hc1 (by decide))
      (win_cmp (w := .W16) (n := 2) (by omega) rfl rfl hc2 (by decide))
  have q0 : X86WP.MemRd (Satisfies (LoopMemK dc x R ra t q g1 K s.regs.rsp.toBitVec)) s.regs.rdx.toBitVec .W32 _ :=
    fun m hm => hF2.rd (R := R) (ra := ra) (g' := g1) s.regs.rsp.toBitVec 0 .W32 (by decide) hA m (hout m hm)
  have qk0 := hF2.rdok 0 4 (by decide) hA
  xstep 2
  · exact exit_end fun m hm => hgen g1 _ (hF1.same).regs (hout m hm)
  rename_i hc1
  clear q0 qk0
  have q2 : X86WP.MemRd (Satisfies (LoopMemK dc x R ra t q g1 K s.regs.rsp.toBitVec)) (s.regs.rdx.toBitVec + 4#64) .W16 _ :=
    fun m hm => hF2.rd (R := R) (ra := ra) (g' := g1) s.regs.rsp.toBitVec 4 .W16 (by decide) hA2 m (hout m hm)
  have qk2 := hF2.rdok 4 2 (by decide) hA2
  xstep 2
  · exact exit_end fun m hm => hgen g1 _ (hF1.same).regs (hout m hm)
  rename_i hc2
  clear q2 qk2
  have hlim : X86WP.MemRd (Satisfies (LoopMemK dc x R ra t q g1 K s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + 2424888#64) .W64 g1.lim :=
    fun m hm => X86WP.Heap.MemRd.of_pts64 (P := LoopMem dc x R ra t q g1 s.regs.rsp.toBitVec) (F := _) (by simp only [LoopMem, RdCells]; rw [← hS14]; xent) m (hout m hm)
  have klim := rdTab_rd hTA 2424888 8 (by decide) (by decide)
  xstep 4
  ·
    xcut (.put g1 (kApp0 ++ sT) v)
    · exact ⟨hF2.same, ⟨sT, rfl, hT⟩, hv', h8, hcv1, hA, hdi, hW hc1 hc2⟩
    · exact hout _ hm
  rename_i hlm
  clear hlim klim
  have r0 : X86WP.MemRd (Satisfies (LoopMemK dc x R ra t q g1 K s.regs.rsp.toBitVec)) s.regs.rdi.toBitVec .W64 (win x.L (off x.ls j + kApp0.length)) :=
    fun m hm => hF.rd (R := R) (ra := ra) (g' := g1) s.regs.rsp.toBitVec 0 .W64 (by decide) hdi m (hout m hm)
  have k0 := hF.rdok 0 8 (by decide) hdi
  xstep 1
  clear r0 k0
  rw [hrc] at hlm ⊢
  have hnl8 : n ≤ g1.lim.toNat := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt, Nat.mod_eq_of_lt hn64] at hlm
    exact hlm
  have hlim8 : g1.lim = 8#64 := by
    rcases hst.lim with h | h
    · rw [h] at hnl8; have := hNA.pos; simp at hnl8; omega
    · exact h
  have hn8 : n ≤ 8 := by rw [hlim8] at hnl8; exact hnl8
  have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + kApp0.length))
  have hkn := hst.num.lk
  have hvn := hst.num.lv
  have hmn := hst.num.lm
  have b1 : s.regs.r9.toBitVec.toNat < g1.kn.length := by rw [hkn]; omega
  have b2 : 2 * s.regs.r9.toBitVec.toNat + 1 < g1.vn.length := by rw [hvn]; omega
  have b3 : 2 * s.regs.r9.toBitVec.toNat < g1.vn.length := by omega
  have w1 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2097152#64) 8 := tab_wrok hTA 2097152 8 (by omega) (by omega)
  have m1 := numK_key (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g1) (K := K) (r := s.regs.rsp.toBitVec)
    (idx := s.regs.r9.toBitVec) hS14 (win x.L (off x.ls j + kApp0.length)) b1
  xstep 1
  clear w1 m1
  have w2 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2129920#64) 4 := tab_wrok hTA 2129920 4 (by omega) (by omega)
  have m2 := numK_val (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (K := K)
    (g := { g1 with kn := g1.kn.set s.regs.r9.toBitVec.toNat (win x.L (off x.ls j + kApp0.length)) }) (r := s.regs.rsp.toBitVec)
    (idx := s.regs.r9.toBitVec) hS14 (BitVec.setWidth 32 s.regs.r8.toBitVec) b3
  xstep 1
  clear w2 m2
  have w3 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2129924#64) 4 := tab_wrok hTA 2129924 4 (by omega) (by omega)
  have m3 := numK_len (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (K := K)
    (g := { g1 with kn := g1.kn.set s.regs.r9.toBitVec.toNat (win x.L (off x.ls j + kApp0.length)),
                    vn := g1.vn.set (2 * s.regs.r9.toBitVec.toNat) (BitVec.setWidth 32 s.regs.r8.toBitVec) }) (r := s.regs.rsp.toBitVec)
    (idx := s.regs.r9.toBitVec) hS14 (BitVec.setWidth 32 (BitVec.ofNat 64 n))
    (by rw [List.length_set]; exact b2)
  xstep 1
  clear w3 m3
  have a4 : X86WP.RdOK (s.regs.r14.toBitVec + 4044#64) 4 := X86WP.RdOK.of_wr (hS.within (by rw [show s.regs.r14.toBitVec + 4044#64 - s.regs.r14.toBitVec = 4044#64 by bv_omega]; decide))
  have m4 : X86WP.MemRd (Satisfies (LoopMemK dc x R ra t q
      { g1 with kn := g1.kn.set s.regs.r9.toBitVec.toNat (win x.L (off x.ls j + kApp0.length)),
                vn := (g1.vn.set (2 * s.regs.r9.toBitVec.toNat) (BitVec.setWidth 32 s.regs.r8.toBitVec)).set (2 * s.regs.r9.toBitVec.toNat + 1)
                  (BitVec.setWidth 32 (BitVec.ofNat 64 n)) } K s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + 4044#64) .W32 (BitVec.setWidth 32 s.regs.rcx.toBitVec) := by
    rw [hS14, hK]; exact K_rd fun F => mk4_rd (entails_refl _)
  xstep 1
  clear a4 m4
  have a5 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 4#64 + 3112960#64) 4 := nmask_ok hTA (by omega)
  have m5 : X86WP.MemWr (Satisfies (LoopMemK dc x R ra t q
      { g1 with kn := g1.kn.set s.regs.r9.toBitVec.toNat (win x.L (off x.ls j + kApp0.length)),
                vn := (g1.vn.set (2 * s.regs.r9.toBitVec.toNat) (BitVec.setWidth 32 s.regs.r8.toBitVec)).set (2 * s.regs.r9.toBitVec.toNat + 1)
                  (BitVec.setWidth 32 (BitVec.ofNat 64 n)) } K s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 4#64 + 3112960#64) .W32
      (BitVec.setWidth 32 s.regs.rcx.toBitVec)
      (Satisfies (LoopMemK dc x R ra t q
        { g1 with kn := g1.kn.set s.regs.r9.toBitVec.toNat (win x.L (off x.ls j + kApp0.length)),
                  vn := (g1.vn.set (2 * s.regs.r9.toBitVec.toNat) (BitVec.setWidth 32 s.regs.r8.toBitVec)).set (2 * s.regs.r9.toBitVec.toNat + 1)
                    (BitVec.setWidth 32 (BitVec.ofNat 64 n)) }
        (MkC4 t.regs.r14.toBitVec g1.macc (BitVec.setWidth 32 s.regs.rcx.toBitVec)
          (g1.mn.set s.regs.r9.toBitVec.toNat (BitVec.setWidth 32 s.regs.rcx.toBitVec)) g1.ml) s.regs.rsp.toBitVec)) := by
    rw [hS14, hK]; exact K_wr fun F => mk4_num_wr (entails_refl _) hmn (by omega)
  xstep 1
  clear a5 m5
  xrun hk
  have hv8 : BitVec.setWidth 32 s.regs.r8.toBitVec = exAt q.ids v := by
    rw [h8]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hn32 : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hgood := NumAt.good (c := p.exprs.size) (m := exAt q.ids) (L := x.L) (o := off x.ls j + kApp0.length) (by omega) hn8 hNA hv'
  have hst' := hst.putNum (g := g1) hgood.2 ⟨hgood.1, hcv0⟩ (by rw [hlim8]; decide)
  rw [← h9, ← hv8, ← hn32] at hst'
  have hF3 := hF2.setRd hst' rfl rfl rfl rfl
  xcut (.put { g1 with
      kn := g1.kn.set s.regs.r9.toBitVec.toNat (win x.L (off x.ls j + kApp0.length)),
      vn := (g1.vn.set (2 * s.regs.r9.toBitVec.toNat) (BitVec.setWidth 32 s.regs.r8.toBitVec)).set (2 * s.regs.r9.toBitVec.toNat + 1)
        (BitVec.setWidth 32 (BitVec.ofNat 64 n)),
      mn := g1.mn.set s.regs.r9.toBitVec.toNat (BitVec.setWidth 32 s.regs.rcx.toBitVec) } (kApp0 ++ sT) v)
  · exact ⟨hF3.same, ⟨sT, rfl, hT⟩, hv', h8, hcv1, hA, hdi, hW hc1 hc2⟩
  · have h := Satisfies.mono (loopMemK_out (mk4_close (S := t.regs.r14.toBitVec))) hm
    exact h

theorem ar_regions (hgen : GenH LG room dc x R ra t j p q T) (hfn : FnH LG room dc x R ra t j p q T true) :
    ∀ i, (arcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) i := fun
  | .redo => ar_redo hk LG room dc x R ra t j p q g
  | .miss => ar_miss hk LG room dc x R ra t j p q g hgen
  | .rdv => ar_rdv hk LG room dc x R ra t j p q g hgen
  | .xm n v => ar_xm hk LG room dc x R ra t j p q g hgen n v
  | .put g' P a => ar_put hk LG room dc x R ra t j p q g hfn g' P a

omit g in
/-- **The argument read anew by its digits.** -/
theorem redo_runs (hgen : GenH LG room dc x R ra t j p q T) (hfn : FnH LG room dc x R ra t j p q T true) :
    RedoH LG room dc x R ra t j p q T := by
  intro g P a s hF hA hdi hm
  obtain ⟨sA, rfl, -⟩ := hA
  exact runs_trans ((arcuts LG room dc x R ra t j p q g).runs_label (ar_regions hk LG room dc x R ra t j p q g hgen hfn) .redo rfl
    ⟨hF.pre, hdi⟩ hm) fun _ h => h

/-- From `ps_lines__arg_miss`. -/
theorem miss_runs (hgen : GenH LG room dc x R ra t j p q T) (hfn : FnH LG room dc x R ra t j p q T true) (s : MachineData)
    (hF : ArgF LG room dc x t j p q g s) (h9 : s.regs.r9.toBitVec.toNat = slot 12 (win x.L (off x.ls j + kApp0.length)))
    (hm : Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem) : Runs (Kraken.Labels.label! "ps_lines__arg_miss") s T :=
  runs_trans ((arcuts LG room dc x R ra t j p q g).runs_label (ar_regions hk LG room dc x R ra t j p q g hgen hfn) .miss rfl
    ⟨hF, h9⟩ hm) fun _ h => h

end

inductive AOCut where
  | on | tab

/-- The cut table of the argument met by its image or by the table. -/
def aocuts (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) : Cuts AOCut where
  lab
    | .on => "ps_lines__app_on"
    | .tab => "ps_lines__arg_tab"
  pre
    | .on => fun s => Ln LG room dc x t j p q g kApp6 s
    | .tab => fun s => ArgF LG room dc x t j p q g s
  mem _ := fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .on => fun _ => 2
    | .tab => fun _ => 1

section
variable [NoteOut] {k : Nat} (hk : XInfixAt code k) (LG : LGT) (room : Room) (dc : Nat)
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
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  have hkn := hst.num.lk
  have hvn := hst.num.lv
  have hmn := hst.num.lm
  have hs := slot12 (win x.L (off x.ls j + kApp0.length))
  have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + kApp0.length))
  xstep 5
  have hs' := hs
  change ((11400714819323198485#64 * win x.L (off x.ls j + kApp0.length)) >>> 52).toNat = _ at hs'
  generalize (11400714819323198485#64 * win x.L (off x.ls j + kApp0.length)) >>> 52 = r9v at hs' ⊢
  have b1 : r9v.toNat < g.kn.length := by rw [hkn]; omega
  have b2 : 2 * r9v.toNat + 1 < g.vn.length := by rw [hvn]; omega
  have b3 : 2 * r9v.toNat < g.vn.length := by omega
  have b4 : r9v.toNat < g.mn.length := by rw [hmn]; omega
  clear hs
  have hnum := hst.num
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.state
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
    have hk4 : g.mn[slot 12 (win x.L (off x.ls j + kApp0.length))]? = some (g.mn.getD r9v.toNat 0#32) := by
      rw [← hs', List.getElem?_eq_getElem b4, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b4, Option.getD_some]
    obtain ⟨hG, hcv⟩ := hnum.look hk1 hk2 hk3 hk4
    obtain ⟨d, i, hd8, hlenv, hNA, hi, hval⟩ := hG.at (by omega)
    clear hG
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
    clear a3 m3
    have a4 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 4#64 + 3112960#64) 4 := X86WP.RdOK.of_wr (nmask_ok hTA (by omega))
    have m4 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + r9v * 4#64 + 3112960#64) .W32
        (g.mn.getD r9v.toNat 0#32) := lm_num_rd (by rw [h14]) hmn (by omega)
    xstep 1
    clear a4 m4 hTA
    generalize g.vn.getD (2 * r9v.toNat) 0#32 = va at hk2 hval hcv ⊢
    generalize g.vn.getD (2 * r9v.toNat + 1) 0#32 = le at hk3 hlenv ⊢
    generalize g.mn.getD r9v.toNat 0#32 = c at hk4 hcv ⊢
    have a5 := macc_ok hS
    refine wpS_get (lm_acc_rd (S := s.regs.r14.toBitVec) (by rw [h14])) fun r1 => ?_
    refine wpS_put (lm_acc_wr (S := s.regs.r14.toBitVec) (by rw [h14]) (g.macc ||| c)) fun w1 => ?_
    xstep 1
    clear a5 r1 w1
    subst hlenv hval
    have hdp := hNA.pos
    obtain ⟨sT, hl, hT, hF2⟩ := hF.num hNA (by omega)
    have hA : s.regs.rdi.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 d) = x.base + BitVec.ofNat 64 (off x.ls j + (kApp0 ++ sT).length) := by
      have e : BitVec.setWidth 64 (BitVec.ofNat 32 d) = BitVec.ofNat 64 d := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [e, hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2; rw [List.length_append, hl]; omega
    xrun hk stops ["ps_lines__fn"]
    refine exit_end fun m hm => hfn0 { g with macc := g.macc ||| c } (kApp0 ++ sT) i _ (hF2.setAcc _).same ⟨sT, rfl, hT⟩ hi rfl (MCov.right hcv _) hA hdi
      (fun h => absurd h (by decide)) hm

set_option maxHeartbeats 4000000 in
theorem ao_on (hgen : GenH LG room dc x R ra t j p q T) (hfn0 : FnH LG room dc x R ra t j p q T false) :
    (aocuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .on := by
  xenter hk
  have hF : Ln LG room dc x t j p q g kApp6 s := hpre
  have hbx := hF.regs.2.1
  have hpred := hF.regs.2.2.2
  have h11 := hF.regs.2.2.1
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := hF.regs.1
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
  xrun hk stops ["ps_lines__gen", "ps_lines__fn"]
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
    have hN := hhit.2.numAt
    have hne : s.regs.r12.toBitVec ≠ 0#64 := by
      have h := hN.win_ne (by omega) (by omega)
      rw [hwn] at h
      intro e; exact h (hw.trans e)
    obtain ⟨hpos, he11⟩ := h11 hne
    obtain ⟨sA, hl, hT, hF2⟩ := hF1.num (n := n) (v := p.exprs.size - 1) hN (by omega)
    have hio := hok.1
    have hsz := hio.ex.size
    have hle := hio.ex.le
    have hcap := hio.cap
    have hXA := acc_xm hacc
    have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.state
    have hne64 : (BitVec.ofNat 64 q.ids.ne).toNat = q.ids.ne := by rw [BitVec.toNat_ofNat]; omega
    clear r0 r1 r2 k0 k1 k2 hsound hhit
    simp only [PCells, IdCells, rdCells_mk, toW]
    rw [← h14, ← h15]
    have hxl := xlen2 hio
    refine wpS_get (xl_rd (S := s.regs.r14.toBitVec) (by xent)) fun rx => ?_
    xstep 2
    clear rx
    refine wpS_jae_out (l' := "ps_lines__xmask3") rfl (maskPrev q.ids) (fun h hge => ?_) (fun h hlt => ?_) ?_
    · have hge' : q.ids.xl ≤ q.ids.ne := ult_ge hne64 hxl.2 hge
      rw [maskPrev_ge hge'] at h
      obtain ⟨_, hn⟩ := (inferInstance : NoteOut).here
      xrun hn stops ["ps_lines__xmask3"]
      exact h
    · have hlt' : q.ids.ne < q.ids.xl := ult_lt hne64 hxl.2 hlt
      have k2 := X86WP.RdOK.of_wr (xm_prev_ok (idx := BitVec.ofNat 64 q.ids.ne) hXA hxl.2 (by omega) (by omega))
      refine wpS_get (xm_prev_rd (S := s.regs.r14.toBitVec) (e := q.ids.ex.base) (idx := BitVec.ofNat 64 q.ids.ne) (by xent) hxl (by omega) (by omega)) fun r1 => ?_
      xrun hk stops ["ps_lines__xmask3"]
      rw [maskPrev_lt hlt'] at h
      rw [hne64]; exact h
    clear hXA
    simp only [MkCells]
    xrun hk stops ["ps_lines__fn"]
    refine exit_end fun m hm => hfn0 { g with macc := g.macc ||| maskPrev q.ids } (kApp0 ++ sA) (p.exprs.size - 1) _ (hF2.setAcc _).same ⟨sA, rfl, hT⟩ (by omega) ?_
      ((mcov_prev hio hpos).right _) ?_ hdi (fun h => absurd h (by decide))
      (by simp only [LoopMem, PCells, IdCells, rdCells_mk, MkCells, rdTs_acc, toW]; simp only [hie, ie_cells8]; rw [← h14, ← h15]; xsep hm)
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
