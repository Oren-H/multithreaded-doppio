import ConLecheX86.F2.Prove.F1.PsLines3Found
import ConLecheX86.F2.Prove.F1.PsLines6Node
import ConLecheX86.F2.Prove.F1.PsLines3Code
import ConLecheX86.F2.Prove.F1.PsLines3Exit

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
open ConLecheX86.Hand.Prove.Store.HotSeq (slotSeq_lt seqLen4 left4 left4_succ left4_zero runKey4)
open ConLecheX86.F2.Prove.Store.MkApp (NotApp NotBehind Before Walk u64At_key_iff notApp_of_ne64 zext_toNat
  slot_ne_of_beq hit_facts hdr3_fold hdrApp5 hdrApp5_ok hdrApp5_fvr room_sub1 sw32_ofNat put_base put_count put_limit put_near put_slots
  step_on step_ring step_key step_near step_far)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The places of the look-up; `l` the last node's handle in `20(%rsp)`. -/
inductive XNCut where
  | old | beh | tab | first
  | same (d : Nat) (l : BitVec 32) | far (d : Nat) (l : BitVec 32) | look (d : Nat) (l : BitVec 32) | miss (d : Nat) (l : BitVec 32)
  | found (l : BitVec 32)

/-- The cut table of the look-up. -/
def xcuts_n (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (nd j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (a f c0 t0 : Nat) : Cuts XNCut where
  lab
    | .old => "ps_lines__x_nold"
    | .beh => "ps_lines__x_nbeh"
    | .tab => "ps_lines__x_ntab"
    | .first => "ps_lines__x_nfirst"
    | .same _ _ => "ps_lines__x_nsame"
    | .far _ _ => "ps_lines__x_nfar"
    | .look _ _ => "ps_lines__x_nlook"
    | .miss _ _ => "ps_lines__x_nmiss"
    | .found _ => "ps_lines__x_found"
  pre
    | .old => fun s => LnF LG room dc x t nd j p q kApp0 g a f s ∧ s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ∧
        max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ≠ q.img.top ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size ∧ s.regs.r11.toBitVec.toNat + 3 = q.img.top
    | .beh => fun s => LnF LG room dc x t nd j p q kApp0 g a f s ∧ s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ∧
        max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ≠ q.img.top ∧ s.regs.r9.toBitVec = (runX p q a f).k ∧ s.regs.r11.toBitVec.toNat + 3 = q.img.top ∧
        (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 + 1) 0#32 = BitVec.ofNat 32 (exAt q.ids f).toNat ∧
          q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 + 2) 0#32 = BitVec.ofNat 32 (exAt q.ids a).toNat)
    | .tab => fun s => LnF LG room dc x t nd j p q kApp0 g a f s ∧ s.regs.r9.toBitVec = (runX p q a f).k ∧ NotBehind (runX p q a f) ∧ s.regs.r11.toBitVec.toNat + 3 = q.img.top
    | .first => fun s => LnF LG room dc x t nd j p q kApp0 g a f s ∧ ProbeF p q a f 0 s ∧
        s.regs.rax.toBitVec.toNat = q.img.tapp.slot ((runX p q a f).slotAt 0) ∧ q.img.tapp.slot ((runX p q a f).slotAt 0) ≠ 0 ∧ s.regs.r11.toBitVec.toNat + 3 = q.img.top
    | .same d l => fun s => LnF LG room dc x t nd j p q kApp0 g a f s ∧ ProbeF p q a f d s ∧ Walk (runX p q a f) d s ∧
        s.regs.rax.toBitVec.toNat = q.img.tapp.slot ((runX p q a f).slotAt d) ∧ q.img.tapp.slot ((runX p q a f).slotAt d) ≠ 0 ∧ l.toNat + 3 = q.img.top
    | .far d l => fun s => LnF LG room dc x t nd j p q kApp0 g a f s ∧ ProbeF p q a f d s ∧ d + 1 < seqLen4 q.img.tapp ∧ Before (runX p q a f) (d + 1) ∧
        BitVec.setWidth 8 (left4 (d + 1)) &&& 3#8 = 0#8 ∧ s.regs.r11.toBitVec = runKey4 (runX p q a f).k d ∧ BitVec.setWidth 32 s.regs.rcx.toBitVec = left4 (d + 1) ∧
        l.toNat + 3 = q.img.top
    | .look d l => fun s => LnF LG room dc x t nd j p q kApp0 g a f s ∧ ProbeF p q a f d s ∧ Walk (runX p q a f) d s ∧ l.toNat + 3 = q.img.top
    | .miss d _ => fun s => LnF LG room dc x t nd j p q kApp0 g a f s ∧ ProbeF p q a f d s ∧ q.img.tapp.slot ((runX p q a f).slotAt d) = 0 ∧ s.regs.r11.toBitVec.toNat + 3 = q.img.top
    | .found l => fun s => LnF LG room dc x t nd j p q kApp0 g a f s ∧
        p.st.mkApp2 (exAt q.ids f).toNat (exAt q.ids a).toNat = some (s.regs.rax.toBitVec.toNat, p.st) ∧ l.toNat + 3 = q.img.top
  mem
    | .old => fun s => Satisfies (LoopMem dc x R ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
    | .beh | .tab | .first => fun s => Satisfies (LoopMem dc x R ra t (qSt q q.ids.ne t0) g s.regs.rsp.toBitVec)
    | .same _ l | .far _ l | .look _ l | .miss _ l | .found l => fun s => Satisfies (LoopMem dc x R ra t (qSt q q.ids.ne t0) { g with w20 := l } s.regs.rsp.toBitVec)
  meas
    | .old => fun _ => 2 ^ 64 + 3
    | .beh => fun _ => 2 ^ 64 + 2
    | .tab => fun _ => 2 ^ 64 + 1
    | .first => fun _ => 2 ^ 64
    | .same d _ => fun _ => 3 * (seqLen4 q.img.tapp - d) + 1
    | .far d _ => fun _ => 3 * (seqLen4 q.img.tapp - d)
    | .look d _ => fun _ => 3 * (seqLen4 q.img.tapp - d) + 2
    | .miss _ _ => fun _ => 0
    | .found _ => fun _ => 0

section
variable {k : Nat} (hk : XInfixAt lcode k) (LG : LGT) (hLG : LGKeep LG) (room : Room) (dc : Nat)
  (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (nd j : Nat) (p : PState) (q : PImg V (withTab W))
  (g : Rd) (a f c0 t0 : Nat) {T : MachineState → Prop} (hrun : NMadeH LG room dc x R ra t nd j p q T "ps_lines__x_nmade")
  (hnd : 3 ≤ nd ∧ nd ≤ 9) (hstep : ∀ p' q', StepH LG room dc x R ra t (j + 1) T p' q')
include hk

set_option maxHeartbeats 4000000 in
theorem xn_old : (xcuts_n LG room dc x R ra t nd j p q g a f c0 t0).Region (fun st => Runs st.pc st.data T) .old := by
  xenter hk
  obtain ⟨hF, hax, hne, h9, ht11⟩ := hpre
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
  have hb64 : s.regs.rax.toBitVec.toNat + 1 + 1 < q.img.us.length := by rw [hax]; lia
  have hb0 : s.regs.rax.toBitVec.toNat < q.img.us.length := by lia
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2]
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
    · exact ⟨hF.same, hax, hne, hkey, ht11, h1, h2⟩
    · simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hz
    have hna := notApp_of_ne64 hkey hf32 hz
    rw [hax] at hna
    xcut .tab
    · exact ⟨hF.same, hkey, Behind.behind_miss hok hF.fd hF.ad (fun h => hna h.2.2), ht11⟩
    · simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm

set_option maxHeartbeats 4000000 in
theorem xn_beh : (xcuts_n LG room dc x R ra t nd j p q g a f c0 t0).Region (fun st => Runs st.pc st.data T) .beh := by
  xenter hk
  obtain ⟨hF, hax, hne, hr9, ht11, h1, h2⟩ := hpre
  have ⟨hsr, hsw⟩ := hF.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hF.core.1] at hsr hsw
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hf32 := (exAt q.ids f).isLt
  have ha32 := (exAt q.ids a).isLt
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hrd := Behind.behind_read hok hF.fd hF.ad hne
  have hiM : (s.regs.rax.toBitVec * 4#64 - 12#64).toNat / 4 = max (exAt q.ids f).toNat (exAt q.ids a).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, hax]; lia
  have hb0 : s.regs.rax.toBitVec.toNat < q.img.us.length := by lia
  have hb3 : 3 ≤ s.regs.rax.toBitVec.toNat := by lia
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15]
  xrun hk
  ·
    rename_i hr
    rw [Behind.tag_range, hiM] at hr
    have hno : ¬ (5 ≤ (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat) 0#32).toNat % 256 ∧
        (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat) 0#32).toNat % 256 ≤ 7) := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hr
    xcut .tab
    · exact ⟨hF.same, hr9, Behind.behind_miss hok hF.fd hF.ad (fun h => hno h.1), ht11⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hr
    rw [hax] at hr
    have hno : ¬ (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3) 0).toNat % 256 = 5 := fun h => by
      rw [beq_eq_false_iff_ne] at hr
      exact hr (Behind.tag_five.mpr h)
    xcut .tab
    · exact ⟨hF.same, hr9, Behind.behind_miss hok hF.fd hF.ad (fun h => hno h.2.1), ht11⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hr hr5
    rw [Behind.tag_range, hiM] at hr
    rw [hax] at hr5
    have hr7 : 5 ≤ (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat) 0#32).toNat % 256 ∧
        (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat) 0#32).toNat % 256 ≤ 7 := by
      simpa only [Bool.not_eq_false', decide_eq_true_eq] using hr
    have hmk := Behind.behind_hit hok hF.fd hF.ad hne hr7 (Behind.tag_five.mp hr5) h1 h2
    xcut (.found (BitVec.setWidth 32 s.regs.r11.toBitVec))
    · exact ⟨hF.same, by rw [hmk]; exact congrArg (fun n => some (n, p.st)) hax.symm, hF.last32 ht11⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, rdCells_loc]; rw [← h14, ← h15]; xsep hm

set_option maxHeartbeats 4000000 in
theorem xn_tab : (xcuts_n LG room dc x R ra t nd j p q g a f c0 t0).Region (fun st => Runs st.pc st.data T) .tab := by
  xenter hk
  obtain ⟨hF, hr9, hnb, ht11⟩ := hpre
  have ⟨hsr, hsw⟩ := hF.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hF.core.1] at hsr hsw
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15]
  xstep 5
  have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * s.regs.r9.toBitVec) * (BitVec.ofNat 64 q.img.tapp.limit).unsigned) >>> 64)).toNat =
      (runX p q a f).slotAt 0 := by rw [hr9]; exact hok.tapp.first_step _
  obtain ⟨r, hr⟩ : ∃ r, BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * s.regs.r9.toBitVec) * (BitVec.ofNat 64 q.img.tapp.limit).unsigned) >>> 64) = r := ⟨_, rfl⟩
  rw [hr] at hdx ⊢
  clear hr
  have hwl : (runX p q a f).slotAt 0 < q.img.tapp.n := slotSeq_lt _ _ _
  have hlen : q.img.tapp.slots.length = q.img.tapp.n := hok.tapp.len
  have hidx : (r * 4#64).toNat / 4 = (runX p q a f).slotAt 0 := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    lia
  generalize hv : q.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32 = v
  have hslot : q.img.tapp.slot ((runX p q a f).slotAt 0) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hidx]; rfl
  xstep 1
  rw [hv]
  xrun hk
  ·
    rename_i hnz
    xcut .first
    · exact ⟨hF.same, ⟨hr9, rfl, hdx, by unfold seqLen4; lia, fun e he => absurd he (Nat.not_lt_zero e), hnb⟩, hslot.symm,
        by rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz, ht11⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hz
    xcut (.miss 0 g.w20)
    · exact ⟨hF.same, ⟨hr9, rfl, hdx, by unfold seqLen4; lia, fun e he => absurd he (Nat.not_lt_zero e), hnb⟩, by rw [hslot, hz]; rfl, ht11⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm

set_option maxHeartbeats 4000000 in
theorem xn_first : (xcuts_n LG room dc x R ra t nd j p q g a f c0 t0).Region (fun st => Runs st.pc st.data T) .first := by
  xenter hk
  obtain ⟨hF, ⟨hr9, hr8, hdx, hd, hb, hnb⟩, hax, hnz, ht11⟩ := hpre
  have ⟨hsr, hsw⟩ := hF.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hF.core.1] at hsr hsw
  have hok := hF.img.st
  simp only [LoopMem, PCells]
  xrun hk
  xcut (.same 0 (BitVec.setWidth 32 s.regs.r11.toBitVec))
  · exact ⟨hF.same, ⟨hr9, hr8, hdx, hd, hb, hnb⟩, ⟨hr9, left4_zero.symm⟩, hax, hnz, hF.last32 ht11⟩
  · simp only [LoopMem, PCells, rdCells_loc]; xsep hm
  · show 3 * (seqLen4 q.img.tapp - 0) + 1 < 2 ^ 64
    have := hok.tapp.seqLen_lt
    lia

set_option maxHeartbeats 4000000 in
theorem xn_same (d : Nat) (l : BitVec 32) : (xcuts_n LG room dc x R ra t nd j p q g a f c0 t0).Region (fun st => Runs st.pc st.data T) (.same d l) := by
  xenter hk
  obtain ⟨hF, ⟨hr9, hr8, hdx0, hd, hb, hnb⟩, ⟨h11, hcx⟩, hax, hnz, hl⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hf32 := (exAt q.ids f).isLt
  have ha32 := (exAt q.ids a).isLt
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hrdf := MkApp.kid_facts2 hok hF.fd
  have hsl := MkApp.slot_facts2 hok (by lia)
  have hwT : WrOK s.regs.r8.toBitVec (4 * q.img.tapp.n) := by rw [hr8]; exact hwA
  have h3 : s.regs.rax.toBitVec.toNat + 3 ≤ q.img.us.length := by rw [hax]; exact hsl _ (slotSeq_lt _ _ _)
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15, ← hr8]
  xstep 3
  ·
    rename_i hu
    rw [hr9] at hu
    obtain ⟨h1, h2⟩ := (u64At_key_iff (a := (exAt q.ids a).toNat) hf32).1 hu
    rw [hax] at h1 h2
    have hmk := hit_facts (x := runX p q a f) hok (slotSeq_lt _ _ _) hrdf.1 hf32 ha32 h1 h2
    xcut (.found l)
    · exact ⟨hF.same, by rw [hmk]; exact congrArg (fun n => some (n, p.st)) hax.symm, hl⟩
    · rw [hr8] at hm
      simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
    · show 0 < 3 * (seqLen4 q.img.tapp - d) + 1
      lia
  ·
    rename_i hne
    have hb1 : Before (runX p q a f) (d + 1) := by
      intro e he
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact hb e he
      · refine ⟨hnz, ?_⟩
        rw [← hax]
        exact notApp_of_ne64 hr9 hf32 hne
    have hd1 : d + 1 < seqLen4 q.img.tapp := hok.tapp.next_lt (fun e he => (hb1 e he).1)
    have h32 := hok.tapp.seqLen_lt
    have hc : BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32 = left4 (d + 1) := by rw [hcx]; exact left4_succ d
    xstep 1
    rw [hc]
    have F := fun (_ : Unit) => h11
    clear hc hcx h11
    xrun hk
    ·
      have h4 : BitVec.setWidth 8 (left4 (d + 1)) &&& 3#8 = 0#8 := by with_reducible assumption
      xcut (.far d l)
      · exact ⟨hF.same, ⟨hr9, hr8, hdx0, hd, hb, hnb⟩, hd1, hb1, h4, F (), rfl, hl⟩
      · rw [hr8] at hm
        simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
      · show 3 * (seqLen4 q.img.tapp - d) < 3 * (seqLen4 q.img.tapp - d) + 1
        lia
    ·
      have h4 : (BitVec.setWidth 8 (left4 (d + 1)) &&& 3#8 == 0#8) = false := by with_reducible assumption
      obtain ⟨hX, hY⟩ := step_on hok.tapp (k := (runX p q a f).k) hdx0 h4
      xcut (.look (d + 1) l)
      · exact ⟨hF.same, ⟨hr9, hr8, hX, hd1, hb1, hnb⟩, ⟨(F ()).trans hY, low32_zext _⟩, hl⟩
      · rw [hr8] at hm
        simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
      · show 3 * (seqLen4 q.img.tapp - (d + 1)) + 2 < 3 * (seqLen4 q.img.tapp - d) + 1
        lia

set_option maxHeartbeats 4000000 in
/-- Where a place ends: the key's next place, one of the places 1 to 3 or a further one, or behind the last one the ring. -/
theorem xn_far (d : Nat) (l : BitVec 32) : (xcuts_n LG room dc x R ra t nd j p q g a f c0 t0).Region (fun st => Runs st.pc st.data T) (.far d l) := by
  xenter hk
  obtain ⟨hF, ⟨hr9, hr8, hdx0, hd, hb, hnb⟩, hd1, hb1, h4, h11, hcx, hl⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have h32 := hok.tapp.seqLen_lt
  have h1n : d + 1 < 2 ^ 32 := by lia
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15]
  xstep 2
  rw [hcx]
  have F := fun (_ : Unit) => (⟨h11, hr9, hr8, hcx⟩ : _ ∧ _ ∧ _ ∧ _)
  clear hcx h11 hr9 hr8
  xstep 1
  ·
    have ha : (256#32).ult (left4 (d + 1)) = true := by with_reducible assumption
    xrun hk
    obtain ⟨h11, hr9, hr8, hcx⟩ := F ()
    obtain ⟨hX, hY⟩ := step_ring hok.tapp (k := (runX p q a f).k) hdx0 h1n h4 ha
    xcut (.look (d + 1) l)
    · exact ⟨hF.same, ⟨hr9, hr8, hX, hd1, hb1, hnb⟩, ⟨h11.trans hY, hcx⟩, hl⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
    · show 3 * (seqLen4 q.img.tapp - (d + 1)) + 2 < 3 * (seqLen4 q.img.tapp - d)
      lia
  ·
    have ha : (256#32).ult (left4 (d + 1)) = false := by with_reducible assumption
    have hr := step_key (F ()).1 h1n h4 ha
    xstep 2
    obtain ⟨K, hK⟩ : ∃ K, s.regs.r11.toBitVec * 11400714819323198485#64 = K := ⟨_, rfl⟩
    rw [hK] at hr ⊢
    clear hK
    xstep 3
    ·
      have hb' : (left4 (d + 1)).ult 248#32 = true := by rw [← (F ()).2.2.2]; with_reducible assumption
      have hdx := step_far hok.tapp hr h1n h4 ha hb'
      have G := fun (_ : Unit) => hr
      clear hr
      xrun hk
      obtain ⟨-, hr9, hr8, hcx⟩ := F ()
      xcut (.look (d + 1) l)
      · exact ⟨hF.same, ⟨hr9, hr8, hdx, hd1, hb1, hnb⟩, ⟨G (), hcx⟩, hl⟩
      · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
      · show 3 * (seqLen4 q.img.tapp - (d + 1)) + 2 < 3 * (seqLen4 q.img.tapp - d)
        lia
    ·
      have hb' : (left4 (d + 1)).ult 248#32 = false := by rw [← (F ()).2.2.2]; with_reducible assumption
      have hdx := step_near hok.tapp hr h1n h4 ha hb'
      have G := fun (_ : Unit) => hr
      clear hr
      xrun hk
      obtain ⟨-, hr9, hr8, hcx⟩ := F ()
      xcut (.look (d + 1) l)
      · exact ⟨hF.same, ⟨hr9, hr8, hdx, hd1, hb1, hnb⟩, ⟨G (), hcx⟩, hl⟩
      · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
      · show 3 * (seqLen4 q.img.tapp - (d + 1)) + 2 < 3 * (seqLen4 q.img.tapp - d)
        lia

set_option maxHeartbeats 4000000 in
/-- The look at the `d`-th place: a node there, or none. -/
theorem xn_look (d : Nat) (l : BitVec 32) : (xcuts_n LG room dc x R ra t nd j p q g a f c0 t0).Region (fun st => Runs st.pc st.data T) (.look d l) := by
  xenter hk
  obtain ⟨hF, ⟨hr9, hr8, hdx, hd, hb, hnb⟩, hwk, hl⟩ := hpre
  have ⟨hsr, hsw⟩ := hF.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hF.core.1] at hsr hsw
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hwT : WrOK s.regs.r8.toBitVec (4 * q.img.tapp.n) := by rw [hr8]; exact hwA
  have hwl : (runX p q a f).slotAt d < q.img.tapp.n := slotSeq_lt _ _ _
  have hlen : q.img.tapp.slots.length = q.img.tapp.n := hok.tapp.len
  have hidx : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = (runX p q a f).slotAt d := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    lia
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15, ← hr8]
  obtain ⟨v, hv⟩ : ∃ v, q.img.tapp.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32 = v := ⟨_, rfl⟩
  have hslot : q.img.tapp.slot ((runX p q a f).slotAt d) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hidx]; rfl
  xstep 2
  rw [hv]
  xrun hk
  · rename_i hnz1
    xcut (.same d l)
    · exact ⟨hF.same, ⟨hr9, hr8, hdx, hd, hb, hnb⟩, hwk, hslot.symm, by rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz1, hl⟩
    · rw [hr8] at hm
      simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
    · show 3 * (seqLen4 q.img.tapp - d) + 1 < 3 * (seqLen4 q.img.tapp - d) + 2
      lia
  ·
    rename_i hz
    xcut (.miss d l)
    · exact ⟨hF.same, ⟨hr9, hr8, hdx, hd, hb, hnb⟩, by rw [hslot, hz]; rfl, by show (BitVec.setWidth 64 l).toNat + 3 = _; rw [zext_toNat]; exact hl⟩
    · rw [hr8] at hm
      simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
    · show 0 < 3 * (seqLen4 q.img.tapp - d) + 2
      lia

set_option maxHeartbeats 4000000 in
include hLG hV hrun in
theorem xn_miss (d : Nat) (l : BitVec 32) : (xcuts_n LG room dc x R ra t nd j p q g a f c0 t0).Region (fun st => Runs st.pc st.data T) (.miss d l) := by
  xenter hk
  obtain ⟨hF, ⟨hr9, hr8, hdx, hd, hprev, hnb⟩, hz, ht11⟩ := hpre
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
  have hwl : (runX p q a f).slotAt d < q.img.tapp.n := slotSeq_lt _ _ _
  have hlen : q.img.tapp.slots.length = q.img.tapp.n := hok.tapp.len
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hidx : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = (runX p q a f).slotAt d := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    lia
  have hl := hok.tapp.limit_lt
  have hlimw : q.img.limit = q.img.us.length := hok.limit.trans hok.arena.len.symm
  have htop3 : q.img.top + 3 ≤ q.img.us.length := by lia
  have htop2 : 2 ≤ q.img.top := by have h2 := hok.wf2.top_two; have ht := hok.top; lia
  have htopN : (BitVec.ofNat 64 q.img.top).toNat = q.img.top := by
    rw [BitVec.toNat_ofNat]; lia
  have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 q.img.top * 4#64) (4 * (q.img.us.length - q.img.top)) := hwP.2.unit htopN hok.floor (by lia) hws
  have hTW4 : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 q.img.top * 4#64 + 4#64) 8 := WrOK.sub hTW 4 8 (by lia)
  have hTW0 : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 q.img.top * 4#64) 4 := wr_less hTW (by lia)
  have h11 := top_w ht11
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15, ← hr8]
  xstep 2
  rw [h11]
  xrun hk stops ["ps_lines__x_nmade"]
  rename_i v hv
  subst hv
  have hmiss := ConLecheX86.Prove.Store.HotOKs.miss_app2 hok.wf hok.arena hok.tapp hf32 ha32 hnb hz (fun e he => (hprev e he).2)
  have hroom' : p.st.top + 3 ≤ p.st.cap := by
    rw [← hok.top, ← hok.arena.len]; exact htop3
  obtain ⟨st', hmk, hok'⟩ := hok.miss_app hF.fd hF.ad hmiss hroom' hz (fun e he => (hprev e he).1) hlim
    (hdrApp5_ok hok.arena hF.fd hF.ad) (hdrApp5_fvr _ _ _)
  refine exit_end fun m hm => (hF.scr l).made hV hLG hrun hmk hok' (Grow2.miss _ _ _ _ _) (Nat.le_refl _) (by rw [← hok.top]; rfl) rfl
    (by show _ ≤ q.img.tapp.limit - (q.img.tapp.count + 1); lia) rfl rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (by show (BitVec.ofNat 64 q.img.top).toNat = _; rw [htopN, hok.top]) (t0 := t0) ?_
  show Satisfies (LoopMem dc x R ra t (qSt (⟨_, q.vi, q.ids, q.wi⟩ : PImg V (withTab W)) q.ids.ne t0) { g with w20 := l } s.regs.rsp.toBitVec) m
  have hkf := kid_below_top hok hF.fd
  have hka := kid_below_top hok hF.ad
  have hg : ∀ (A B : BitVec 32) (i : Nat), i < q.img.top → ((q.img.us.set (q.img.top + 1) A).set (q.img.top + 1 + 1) B).getD i 0#32 = q.img.us.getD i 0#32 :=
    fun A B i hi => by rw [X86WP.Heap.getD_set_ne _ _ _ (by lia), X86WP.Heap.getD_set_ne _ _ _ (by lia)]
  rw [hr9, pack_loU, pack_hiU hf32, hdi, hsi, htopN] at hm
  simp only [hsi, htopN, hg _ _ _ (show (exAt q.ids f).toNat < q.img.top by lia), hg _ _ _ (show (exAt q.ids a).toNat < q.img.top by lia)] at hm
  rw [hdr3_fold, hidx, sw32_ofNat (by lia), hr8, room_sub1 hlim (by lia), List.set_comm _ _ (by lia : q.img.top + 1 + 1 ≠ q.img.top),
    List.set_comm _ _ (by lia : q.img.top + 1 ≠ q.img.top)] at hm
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, missImg2, HotImg.put_n, put_base, put_count,
    put_limit, put_near, put_slots]
  rw [← h14, ← h15]
  xsep hm

set_option maxHeartbeats 4000000 in
include hLG hV hnd hstep in
/-- **The node stood already**: the top and the count go back, the handle behind the id map, and on with the first form. -/
theorem xn_found (l : BitVec 32) : (xcuts_n LG room dc x R ra t nd j p q g a f c0 t0).Region (fun st => Runs st.pc st.data T) (.found l) := by
  xenter hk
  obtain ⟨hF, hmk, hl⟩ := hpre
  have hio := hF.img
  have hsz := hio.ex.size
  have hlen := hio.ex.len
  have hcap := hio.cap
  have hid := hF.id
  have ⟨hsr, hsw⟩ := hF.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hF.core.1] at hsr hsw
  have h14 := hF.r14
  have h15 := hF.r15
  have hacc := hF.core.2.2.2.2.2.2.2.2.2.2.1
  have hS := hacc.1.state
  rw [← h14] at hS
  have hEx := acc_ex hacc
  have hix : (q.ids.ex.base + BitVec.ofNat 64 q.ids.ne * 4#64 - q.ids.ex.base).toNat = 4 * q.ids.ne := by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have k1 : WrOK (q.ids.ex.base + BitVec.ofNat 64 q.ids.ne * 4#64) 4 := hEx.within (by rw [hix]; lia)
  have i4 : (BitVec.ofNat 64 q.ids.ne * 4#64).toNat / 4 = q.ids.ne := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have i1 : BitVec.ofNat 64 q.ids.ne + 1#64 = BitVec.ofNat 64 (q.ids.ne + 1) := by rw [BitVec.ofNat_add]
  have hax32 : s.regs.rax.toBitVec.toNat < 2 ^ 32 := by
    obtain ⟨-, hM, -⟩ := hF.stands hLG hV hmk hio.st (Grow2.refl _)
    exact (ConLecheX86.Prove.Store.kid_facts2 hM.img hM.dec).2.2
  have hv : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = s.regs.rax.toBitVec.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hax32]
  have htw : BitVec.setWidth 64 l + 3#64 = BitVec.ofNat 64 q.img.top := top_w (by rw [zext_toNat]; exact hl)
  clear hacc hEx hix
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2]
  rw [← h14, ← h15]
  xstep 3
  rw [htw]
  xrun hk stops ["ps_lines__step"]
  have hS' := fun (s' : MachineData) => (hF.scr l).found hLG hV hnd.1 hnd.2 (v := BitVec.setWidth 32 s.regs.rax.toBitVec) (by rw [hv]; exact hmk) (s' := s')
  refine exit_end fun m hm => hstep _ (exPush q (BitVec.setWidth 32 s.regs.rax.toBitVec) (lpM p q)) { g with w20 := l } _
    (hS' _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) ((hF.scr l).found_cnt _ _) ?_
  · have he : q.ids.exm.set q.ids.ne (lpM p q) = q.ids.exm := by rw [lpM, ← hsz]; exact ConLecheX86.F2.Prove.F1.Masks.set_getD_self _ _
    rw [i4, i1] at hm
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, he]
    rw [← h14, ← h15]; xsep hm

omit g a f c0 t0 in
include hLG hV hrun hnd hstep in
theorem xn_all (g : Rd) (a f c0 t0 : Nat) : ∀ i, (xcuts_n LG room dc x R ra t nd j p q g a f c0 t0).Region (fun st => Runs st.pc st.data T) i := fun
    | .old => xn_old hk LG room dc x R ra t nd j p q g a f c0 t0
    | .beh => xn_beh hk LG room dc x R ra t nd j p q g a f c0 t0
    | .tab => xn_tab hk LG room dc x R ra t nd j p q g a f c0 t0
    | .first => xn_first hk LG room dc x R ra t nd j p q g a f c0 t0
    | .same d l => xn_same hk LG room dc x R ra t nd j p q g a f c0 t0 d l
    | .far d l => xn_far hk LG room dc x R ra t nd j p q g a f c0 t0 d l
    | .look d l => xn_look hk LG room dc x R ra t nd j p q g a f c0 t0 d l
    | .miss d l => xn_miss hk LG hLG room dc hV x R ra t nd j p q g a f c0 t0 hrun d l
    | .found l => xn_found hk LG hLG room dc hV x R ra t nd j p q g a f c0 t0 hnd hstep l

omit g a f c0 t0 in
include hLG hV hrun hnd hstep in
/-- **The look-up of a node in the loop**, from `ps_lines__x_nold`. -/
theorem xn_runs (g : Rd) (a f c0 t0 : Nat) (s : MachineData) (hF : LnF LG room dc x t nd j p q kApp0 g a f s) (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size)
    (hax : s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3) (hne : s.regs.rax.toBitVec.toNat ≠ q.img.top)
    (h11 : s.regs.r11.toBitVec.toNat + 3 = q.img.top)
    (hm : Satisfies (LoopMem dc x R ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) s.dmem) : Runs (Kraken.Labels.label! "ps_lines__x_nold") s T := by
  exact runs_trans ((xcuts_n LG room dc x R ra t nd j p q g a f c0 t0).runs_label (xn_all hk LG hLG room dc hV x R ra t nd j p q hrun hnd hstep g a f c0 t0) .old rfl ⟨hF, hax, fun h => hne (hax.trans h), h9, h11⟩ hm) fun _ h => h

omit g a f c0 t0 in
include hLG hV hrun hnd hstep in
theorem xn_runs_first (g : Rd) (a f t0 : Nat) (s : MachineData) (hF : LnF LG room dc x t nd j p q kApp0 g a f s) (hP : ProbeF p q a f 0 s)
    (hax : s.regs.rax.toBitVec.toNat = q.img.tapp.slot ((runX p q a f).slotAt 0)) (hnz : q.img.tapp.slot ((runX p q a f).slotAt 0) ≠ 0)
    (h11 : s.regs.r11.toBitVec.toNat + 3 = q.img.top)
    (hm : Satisfies (LoopMem dc x R ra t (qSt q q.ids.ne t0) g s.regs.rsp.toBitVec) s.dmem) : Runs (Kraken.Labels.label! "ps_lines__x_nfirst") s T := by
  exact runs_trans ((xcuts_n LG room dc x R ra t nd j p q g a f 0 t0).runs_label (xn_all hk LG hLG room dc hV x R ra t nd j p q hrun hnd hstep g a f 0 t0) .first rfl
    ⟨hF, hP, hax, hnz, h11⟩ hm) fun _ h => h

end

end ConLecheX86.F2.Prove.F1.PsLines2
