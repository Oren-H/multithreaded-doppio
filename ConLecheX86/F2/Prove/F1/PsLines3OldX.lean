import ConLecheX86.F2.Prove.F1.PsLines3Node

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)
open ConLecheX86.F2.Prove.Store.MkApp (NotApp NotBehind Before u64At_key_iff notApp_of_ne64 next_lt wrap1_toNat zext_toNat
  slot_ne_of_beq hit_facts hdr3_fold hdrApp5 hdrApp5_ok hdrApp5_fvr room_sub1 sw32_ofNat n_mk put_base put_lg put_count put_limit put_slots)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The cut table of the look-up. -/
def xcuts_n (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (nd j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (a f c0 : Nat) : Cuts ORCut where
  lab
    | .old => "ps_lines__x_nold"
    | .beh => "ps_lines__x_nbeh"
    | .tab => "ps_lines__x_ntab"
    | .same _ => "ps_lines__x_nsame"
    | .miss _ => "ps_lines__x_nmiss"
  pre
    | .old => fun s => LnF LG room dc x t nd j p q g a f s ∧ s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ∧
        max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ≠ q.img.top ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size
    | .beh => fun s => LnF LG room dc x t nd j p q g a f s ∧ s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ∧
        max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ≠ q.img.top ∧ s.regs.r9.toBitVec = (runX p q a f).k ∧
        (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 + 1) 0#32 = BitVec.ofNat 32 (exAt q.ids f).toNat ∧
          q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 + 2) 0#32 = BitVec.ofNat 32 (exAt q.ids a).toNat)
    | .tab => fun s => LnF LG room dc x t nd j p q g a f s ∧ s.regs.r9.toBitVec = (runX p q a f).k ∧ NotBehind (runX p q a f)
    | .same d => fun s => LnF LG room dc x t nd j p q g a f s ∧ ProbeF p q a f d s ∧
        s.regs.rax.toBitVec.toNat = q.img.tapp.slot ((runX p q a f).slotAt d) ∧ q.img.tapp.slot ((runX p q a f).slotAt d) ≠ 0
    | .miss d => fun s => LnF LG room dc x t nd j p q g a f s ∧ ProbeF p q a f d s ∧ q.img.tapp.slot ((runX p q a f).slotAt d) = 0
  mem
    | .old => fun s => Satisfies (LoopMem dc x R ra t (qNe q c0) g s.regs.rsp.toBitVec)
    | _ => fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .old => fun _ => 2 ^ 64 + 3
    | .beh => fun _ => 2 ^ 64 + 2
    | .tab => fun _ => 2 ^ 64 + 1
    | .same d => fun _ => q.img.tapp.n - d
    | .miss _ => fun _ => 0

section
variable {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG) (room : Room) (dc : Nat)
  (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (nd j : Nat) (p : PState) (q : PImg V (withTab W))
  (g : Rd) (a f c0 : Nat) {T : MachineState → Prop} (hrun : NMadeH LG room dc x R ra t nd j p q T "ps_lines__x_nmade")
include hk

set_option maxHeartbeats 4000000 in
theorem xn_old : (xcuts_n LG room dc x R ra t nd j p q g a f c0).Region (fun st => Runs st.pc st.data T) .old := by
  xenter hk
  obtain ⟨hF, hax, hne, h9⟩ := hpre
  have hsz := hF.img.ex.size
  rw [← hsz] at h9
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hf32 := (exAt q.ids f).isLt
  have ha32 := (exAt q.ids a).isLt
  have hkey := key_regs hF.di hF.si hf32 ha32
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hrd := Behind.behind_read hok hF.fd hF.ad hne
  have hb64 : s.regs.rax.toBitVec.toNat + 1 + 1 < q.img.us.length := by rw [hax]; omega
  have hb0 : s.regs.rax.toBitVec.toNat < q.img.us.length := by omega
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xstep 2
  rw [h9]
  xstep 3
  generalize s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = K at hkey ⊢
  xrun hk
  ·
    rename_i hz
    rw [hkey] at hz
    obtain ⟨h1, h2⟩ := (u64At_key_iff (a := (exAt q.ids a).toNat) hf32).1 hz
    rw [hax] at h1 h2
    xcut .beh
    · exact ⟨hF.same, hax, hne, hkey, h1, h2⟩
    · simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hz
    have hna := notApp_of_ne64 hkey hf32 hz
    rw [hax] at hna
    xcut .tab
    · exact ⟨hF.same, hkey, Behind.behind_miss hok hF.fd hF.ad (fun h => hna h.2.2)⟩
    · simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm

set_option maxHeartbeats 4000000 in
include hLG hV hrun in
theorem xn_beh : (xcuts_n LG room dc x R ra t nd j p q g a f c0).Region (fun st => Runs st.pc st.data T) .beh := by
  xenter hk
  obtain ⟨hF, hax, hne, hr9, h1, h2⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hf32 := (exAt q.ids f).isLt
  have ha32 := (exAt q.ids a).isLt
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hrd := Behind.behind_read hok hF.fd hF.ad hne
  have hiM : (s.regs.rax.toBitVec * 4#64 - 12#64).toNat / 4 = max (exAt q.ids f).toNat (exAt q.ids a).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, hax]; omega
  have hb0 : s.regs.rax.toBitVec.toNat < q.img.us.length := by omega
  have hb3 : 3 ≤ s.regs.rax.toBitVec.toNat := by omega
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__x_nmade"]
  ·
    rename_i hr
    rw [Behind.tag_range, hiM] at hr
    have hno : ¬ (5 ≤ (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat) 0#32).toNat % 256 ∧
        (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat) 0#32).toNat % 256 ≤ 7) := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hr
    xcut .tab
    · exact ⟨hF.same, hr9, Behind.behind_miss hok hF.fd hF.ad (fun h => hno h.1)⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hr
    rw [hax] at hr
    have hno : ¬ (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3) 0).toNat % 256 = 5 := fun h => by
      rw [beq_eq_false_iff_ne] at hr
      exact hr (Behind.tag_five.mpr h)
    xcut .tab
    · exact ⟨hF.same, hr9, Behind.behind_miss hok hF.fd hF.ad (fun h => hno h.2.1)⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hr hr5
    rw [Behind.tag_range, hiM] at hr
    rw [hax] at hr5
    have hr7 : 5 ≤ (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat) 0#32).toNat % 256 ∧
        (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat) 0#32).toNat % 256 ≤ 7 := by
      simpa only [Bool.not_eq_false', decide_eq_true_eq] using hr
    have hmk := Behind.behind_hit hok hF.fd hF.ad hne hr7 (Behind.tag_five.mp hr5) h1 h2
    refine exit_end fun m hm => hF.made hV hLG hrun hmk hok (Grow2.refl _) (Nat.le_add_right _ _) rfl (Nat.sub_le _ _) rfl rfl rfl rfl
      ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl hax ?_
    show Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) m
    simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm

set_option maxHeartbeats 4000000 in
theorem xn_tab : (xcuts_n LG room dc x R ra t nd j p q g a f c0).Region (fun st => Runs st.pc st.data T) .tab := by
  xenter hk
  obtain ⟨hF, hr9, hnb⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xstep 5
  have hh := ConLecheX86.Hand.Prove.Store.HomeRange.home_rdx_limit q.img.tapp (runX p q a f).k (Nat.le_of_lt hok.tapp.limit_lt) hok.tapp.lg_le
  rw [← hr9] at hh
  generalize BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
    (BitVec.ofNat 64 q.img.tapp.limit).unsigned) >>> 64) = r at hh ⊢
  have hdx : r.toNat = (runX p q a f).slotAt 0 := by
    rw [hh, hr9]
    simp only [ConLecheX86.F2.Prove.Store.MkApp.Args.slotAt, HotImg.walk, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (HotImg.home_lt _ _ hok.tapp.lg_pos hok.tapp.lg_le)]
  clear hh
  have hwl : (runX p q a f).slotAt 0 < q.img.tapp.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : q.img.tapp.slots.length = q.img.tapp.n := hok.tapp.len
  have hidx : (r * 4#64).toNat / 4 = (runX p q a f).slotAt 0 := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  generalize hv : q.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32 = v
  have hslot : q.img.tapp.slot ((runX p q a f).slotAt 0) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hidx]; rfl
  xstep 1
  rw [hv]
  xrun hk
  ·
    rename_i hnz
    xcut (.same 0)
    · exact ⟨hF.same, ⟨hr9, rfl, hdx, Nat.two_pow_pos _, fun e he => absurd he (Nat.not_lt_zero e), hnb⟩, hslot.symm,
        by rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
    · show q.img.tapp.n - 0 < 2 ^ 64 + 1
      omega
  ·
    rename_i hz
    xcut (.miss 0)
    · exact ⟨hF.same, ⟨hr9, rfl, hdx, Nat.two_pow_pos _, fun e he => absurd he (Nat.not_lt_zero e), hnb⟩, by rw [hslot, hz]; rfl⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm

set_option maxHeartbeats 4000000 in
include hLG hV hrun in
theorem xn_same (d : Nat) : (xcuts_n LG room dc x R ra t nd j p q g a f c0).Region (fun st => Runs st.pc st.data T) (.same d) := by
  xenter hk
  obtain ⟨hF, ⟨hr9, hr8, hdx0, hd, hb, hnb⟩, hax, hnz⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hf32 := (exAt q.ids f).isLt
  have ha32 := (exAt q.ids a).isLt
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hrdf := MkApp.kid_facts2 hok hF.fd
  have hsl := MkApp.slot_facts2 hok (by omega)
  have hwT : WrOK s.regs.r8.toBitVec (4 * q.img.tapp.n) := by rw [hr8]; exact hwA
  have h3 : s.regs.rax.toBitVec.toNat + 3 ≤ q.img.us.length := by rw [hax]; exact hsl _ (Nat.mod_lt _ (Nat.two_pow_pos _))
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ← hr8]
  xstep 3
  ·
    rename_i hu
    rw [hr9] at hu
    obtain ⟨h1, h2⟩ := (u64At_key_iff (a := (exAt q.ids a).toNat) hf32).1 hu
    rw [hax] at h1 h2
    have hmk := hit_facts (x := runX p q a f) hok (Nat.mod_lt _ (Nat.two_pow_pos _)) hrdf.1 hf32 ha32 h1 h2
    refine exit_end fun m hm => hF.made hV hLG hrun hmk hok (Grow2.refl _) (Nat.le_add_right _ _) rfl (Nat.sub_le _ _) rfl rfl rfl rfl
      ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl hax ?_
    show Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) m
    rw [hr8] at hm
    simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hne
    have hb1 : Before (runX p q a f) (d + 1) := by
      intro e he
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact hb e he
      · refine ⟨hnz, ?_⟩
        rw [← hax]
        exact notApp_of_ne64 hr9 hf32 hne
    have hd1 : d + 1 < q.img.tapp.n := next_lt hok.tapp (fun e he => (hb1 e he).1)
    xstep 2
    have hdx : ((s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (q.img.tapp.n - 1)).toNat = (runX p q a f).slotAt (d + 1) := by
      show ((s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (2 ^ q.img.tapp.lg - 1)).toNat = _
      rw [wrap1_toNat hdx0 (Nat.mod_lt _ (Nat.two_pow_pos _)) hok.tapp.lg_le]
      simp only [ConLecheX86.F2.Prove.Store.MkApp.Args.slotAt, HotImg.walk]
      show ((q.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey q.img.tapp (runX p q a f).k) + d) % q.img.tapp.n + 1) % q.img.tapp.n = _
      rw [Nat.mod_add_mod, Nat.add_assoc]
    generalize (s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (q.img.tapp.n - 1) = r at hdx ⊢
    have hwl : (runX p q a f).slotAt (d + 1) < q.img.tapp.n := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hlen : q.img.tapp.slots.length = q.img.tapp.n := hok.tapp.len
    have hidx : (r * 4#64).toNat / 4 = (runX p q a f).slotAt (d + 1) := by
      rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
      omega
    generalize hv : q.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32 = v
    have hslot : q.img.tapp.slot ((runX p q a f).slotAt (d + 1)) = (BitVec.setWidth 64 v).toNat := by
      rw [zext_toNat, ← hv, hidx]; rfl
    xstep 1
    rw [hv]
    xrun hk
    · rename_i hnz1
      xcut (.same (d + 1))
      · exact ⟨hF.same, ⟨hr9, hr8, hdx, hd1, hb1, hnb⟩, hslot.symm, by rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz1⟩
      · rw [hr8] at hm
        simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
      · show q.img.tapp.n - (d + 1) < q.img.tapp.n - d
        omega
    ·
      rename_i hz
      xcut (.miss (d + 1))
      · exact ⟨hF.same, ⟨hr9, hr8, hdx, hd1, hb1, hnb⟩, by rw [hslot, hz]; rfl⟩
      · rw [hr8] at hm
        simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
      · show 0 < q.img.tapp.n - d
        omega

set_option maxHeartbeats 4000000 in
include hLG hV hrun in
theorem xn_miss (d : Nat) : (xcuts_n LG room dc x R ra t nd j p q g a f c0).Region (fun st => Runs st.pc st.data T) (.miss d) := by
  xenter hk
  obtain ⟨hF, ⟨hr9, hr8, hdx, hd, hprev, hnb⟩, hz⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hlim := hF.slot
  have harena := hF.arena
  obtain ⟨hf2, hfw, hf32⟩ := MkApp.kid_facts2 hok hF.fd
  obtain ⟨ha2, haw, ha32⟩ := MkApp.kid_facts2 hok hF.ad
  have hdi := hF.di
  have hsi := hF.si
  have hwT : WrOK s.regs.r8.toBitVec (4 * q.img.tapp.n) := by rw [hr8]; exact hwA
  have hwl : (runX p q a f).slotAt d < q.img.tapp.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : q.img.tapp.slots.length = q.img.tapp.n := hok.tapp.len
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hidx : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = (runX p q a f).slotAt d := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  have hl := hok.tapp.limit_lt
  have hlimw : q.img.limit = q.img.us.length := hok.limit.trans hok.arena.len.symm
  have htop3 : q.img.top + 3 ≤ q.img.us.length := by omega
  have htop2 : 2 ≤ q.img.top := by have h2 := hok.wf2.top_two; have ht := hok.top; omega
  have htopN : (BitVec.ofNat 64 q.img.top).toNat = q.img.top := by
    rw [BitVec.toNat_ofNat]; omega
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ← hr8]
  simp only [n_mk]
  xrun hk stops ["ps_lines__x_nmade"]
  have hmiss := ConLecheX86.Prove.Store.HotOKx.miss_app2 hok.wf hok.arena hok.tapp hf32 ha32 hnb hd hz (fun e he => (hprev e he).2)
  have hroom' : p.st.top + 3 ≤ p.st.cap := by
    rw [← hok.top, ← hok.arena.len]; exact htop3
  obtain ⟨st', hmk, hok'⟩ := hok.miss_app hF.fd hF.ad hmiss hroom' hd hz (fun e he => (hprev e he).1) hlim
    (hdrApp5_ok hok.arena hF.fd hF.ad) (hdrApp5_fvr _ _ _)
  refine exit_end fun m hm => hF.made hV hLG hrun hmk hok' (Grow2.miss _ _ _ _ _) (Nat.le_refl _) rfl
    (by show _ ≤ q.img.tapp.limit - (q.img.tapp.count + 1); omega) rfl rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (by show (BitVec.ofNat 64 q.img.top).toNat = _; rw [htopN, hok.top]) ?_
  show Satisfies (LoopMem dc x R ra t (⟨_, q.vi, q.ids, q.wi⟩ : PImg V (withTab W)) g s.regs.rsp.toBitVec) m
  rw [hr9, pack_loU, pack_hiU hf32, hdi, hsi, htopN, hdr3_fold, hidx, sw32_ofNat (by omega),
    ofNat_add_ofNat, hr8, room_sub1 hlim (by omega)] at hm
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, HotCells, missImg2, HotImg.put_n, put_base, put_lg, put_count,
    put_limit, put_slots, n_mk]
  rw [← h14, ← h15]
  xsep hm

omit g a f c0 in
include hLG hV hrun in
/-- **The look-up of a node in the loop**, from `ps_lines__x_nold`. -/
theorem xn_runs (g : Rd) (a f c0 : Nat) (s : MachineData) (hF : LnF LG room dc x t nd j p q g a f s) (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size)
    (hax : s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3) (hne : s.regs.rax.toBitVec.toNat ≠ q.img.top)
    (hm : Satisfies (LoopMem dc x R ra t (qNe q c0) g s.regs.rsp.toBitVec) s.dmem) : Runs (Kraken.Labels.label! "ps_lines__x_nold") s T := by
  have hR : ∀ i, (xcuts_n LG room dc x R ra t nd j p q g a f c0).Region (fun st => Runs st.pc st.data T) i := fun
    | .old => xn_old hk LG room dc x R ra t nd j p q g a f c0
    | .beh => xn_beh hk LG hLG room dc hV x R ra t nd j p q g a f c0 hrun
    | .tab => xn_tab hk LG room dc x R ra t nd j p q g a f c0
    | .same d => xn_same hk LG hLG room dc hV x R ra t nd j p q g a f c0 hrun d
    | .miss d => xn_miss hk LG hLG room dc hV x R ra t nd j p q g a f c0 hrun d
  exact runs_trans ((xcuts_n LG room dc x R ra t nd j p q g a f c0).runs_label hR .old rfl ⟨hF, hax, fun h => hne (hax.trans h), h9⟩ hm) fun _ h => h

end

end ConLecheX86.F2.Prove.F1.PsLines2
