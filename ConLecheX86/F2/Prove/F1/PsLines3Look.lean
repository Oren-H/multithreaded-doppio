import ConLecheX86.F2.Prove.F1.PsLines3LookLem
import ConLecheX86.F2.Prove.F1.PsLines3OldZ
import ConLecheX86.F2.Prove.F1.PsLines3Exit
import ConLecheX86.F2.Prove.F1.PsLines3ExitZ
import ConLecheX86.F2.Prove.F1.PsLines3Any
import ConLecheX86.F2.Prove.F1.PsLines3MoreCode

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
open ConLecheX86.Hand.Prove.Store.HotSeq (slotSeq_lt seqLen4)
open ConLecheX86.F2.Prove.Store.MkApp (NotBehind Before notApp_of_ne64 zext_toNat slot_ne_of_beq)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
theorem x_look {k : Nat} (hk : XInfixAt lcode k) [LinesMore] (LG : LGT) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop} (hWd : X86WP.RdOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat)
    (hst : ∀ p' q', StepH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t (j + 1) T p' q') :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.look j p q g c0 t0 a f) := by
  obtain ⟨_, hmore⟩ := LinesMore.here
  xenter hmore
  obtain ⟨hL, hax, hne⟩ := hpre
  have hF := hL.lnF
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  have h9 := hL.r9
  have w1 := lp_rdok (o := 2425096) hWd (congrArg _ h14) (by decide) (by decide)
  have w2 := lp_rdok (o := 2425104) hWd (congrArg _ h14) (by decide) (by decide)
  have ⟨hsr, hsw⟩ := hF.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hF.core.1] at hsr hsw
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hf32 := (exAt q.ids f).isLt
  have ha32 := (exAt q.ids a).isLt
  have hkey := key_regs hF.di hF.si hf32 ha32
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hne' : max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ≠ q.img.top := fun h => hne (by rw [hax]; exact h)
  have hrd := Behind.behind_read hok hF.fd hF.ad hne'
  have hb64 : s.regs.rax.toBitVec.toNat + 4 + 1 < q.img.us.length := by rw [hax]; lia
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15]
  xstep 4
  generalize s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = K at hkey ⊢
  xstep 2
  ·
    xrun hmore stops ["ps_lines__x_nold"]
    xcut (.nold j p q g c0 t0 a f)
    · refine ⟨⟨hL.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hL.step, hL.len, hL.next, hL.a_lt, hL.f_lt, hL.cov, hL.rsi, hL.rdi, hL.rbx, hL.r8, hL.r9, hL.r10, hL.r11, hL.top,
        hL.due, hL.low, hL.cnt⟩, ?_, ?_⟩
      · show (s.regs.rax.toBitVec + 3#64).toNat = _
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]; lia
      · show (s.regs.rax.toBitVec + 3#64).toNat ≠ _
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]; lia
    · simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
    · exact Nat.add_lt_add_left (by decide) _
  ·
    rename_i hz
    rw [hax] at hz
    have hna := notApp_of_ne64 (us := q.img.us) (h := max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3) (a := (exAt q.ids a).toNat) hkey hf32 hz
    have hnb : NotBehind (runX p q a f) := Behind.behind_miss hok hF.fd hF.ad (fun h => hna h.2.2)
    xstep 4
    have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * K) * (BitVec.ofNat 64 q.img.tapp.limit).unsigned) >>> 64)).toNat =
        (runX p q a f).slotAt 0 := by rw [hkey]; exact hok.tapp.first_step _
    obtain ⟨r, hr⟩ : ∃ r, BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * K) * (BitVec.ofNat 64 q.img.tapp.limit).unsigned) >>> 64) = r := ⟨_, rfl⟩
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
    xstep 2
    ·
      rename_i hnz
      xrun hmore stops ["ps_lines__x_nfirst"]
      refine exit_runs fun m hm => ?_
      refine xn_runs_first hk LG hLG room dc hV x (LpCells t.regs.r14.toBitVec n ∗ R) ra t n j p q
        (T := (xcuts LG room dc x R ra t n).Tgt (fun st => Runs st.pc st.data T) ((2 ^ 33 + 40) * (x.ls.length - j) + 11))
        (fun g' t1 e h p' q' s' b1 b2 bc b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 hm' =>
          Runs.done (Or.inr ⟨.nmade j p q g' t1 e h p' q', rfl, ⟨⟨b1, b2, bc, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩, by
            show Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q' q'.ids.ne t1) g' s'.regs.rsp.toBitVec) s'.dmem
            rw [b2.ids]; exact hm'⟩, by
            show (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2 < (2 ^ 33 + 40) * (x.ls.length - j) + 11; lia⟩))
        (by lia) (fun p' q' g' s' h1 h2 hm' => Runs.done (Or.inl (hst p' q' g' s' h1 h2 (lp_mem h6 h8 hm'))))
        g a f t0 _ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hF.same
      · exact ⟨hkey, rfl, hdx, by unfold seqLen4; lia, fun e he => absurd he (Nat.not_lt_zero e), hnb⟩
      · exact hslot.symm
      · rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      · exact hL.top
      · have hsz := hF.img.ex.size
        rw [h9, ← hsz] at hm
        simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
    ·
      rename_i hnz
      refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) ?_ ?_
      · intro m hm
        simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
      change wpS (c_lkmk ++ (c_ltail ++ (_ :: _ :: _ :: _ :: _ :: _ :: _ :: []))) _ _ _ _
      refine lkmiss_wpS (nd := n) hLG hV (hF.same) (by lia) hL.r8 hL.r9 hL.top hkey rfl hdx (by rw [hslot, hnz]; rfl) hnb w1 ?_
      clear w1
      intro s' p' q' hrsp hr14 hon hwr
      replace hrsp : s'.regs.rsp = s.regs.rsp := hrsp
      replace hr14 : s'.regs.r14 = s.regs.r14 := hr14
      rw [← hr14] at w2
      have hrd2 : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))
          (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
        rw [hr14, h14]
        exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
      have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
          Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec) m →
          Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qSt q' c0 t0) g r) m := by
        intro r m e hm; subst e; exact hm
      have hjn := hL.next.1
      xrun hmore stops ["ps_lines__x_on", "ps_lines__x_wrap"]
      · rename_i hu
        have hon := hon hu
        xcut (.on (j + 1) p' q' g c0 t0)
        · exact hon.same
        · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
        · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 22 < (2 ^ 33 + 40) * (x.ls.length - j) + 11
          lia
      · rename_i hu
        obtain ⟨⟨a1, a2⟩, b1⟩ := hwr hu
        xcut (.wrap (j + 1) p' q' g c0 t0)
        · exact ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1⟩
        · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
        · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 24 < (2 ^ 33 + 40) * (x.ls.length - j) + 11
          lia

set_option maxHeartbeats 4000000 in
theorem z_look {k : Nat} (hk : XInfixAt lcode k) [LinesMore] (LG : LGT) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v)
    {T : MachineState → Prop} (hWd : X86WP.RdOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat)
    (hst : ∀ p' q', StepH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t (j + 1) T p' q') :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.look j p q g c0 t0 a f) := by
  obtain ⟨_, hmore⟩ := LinesMore.here
  xenter hmore
  obtain ⟨hL, hax, hne⟩ := hpre
  have hF := hL.lnF
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  have h9 := hL.r9
  have w1 := lp_rdok (o := 2425096) hWd (congrArg _ h14) (by decide) (by decide)
  have w2 := lp_rdok (o := 2425104) hWd (congrArg _ h14) (by decide) (by decide)
  have ⟨hsr, hsw⟩ := hF.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hF.core.1] at hsr hsw
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hf32 := (exAt q.ids f).isLt
  have ha32 := (exAt q.ids a).isLt
  have hkey := key_regs hF.di hF.si hf32 ha32
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hne' : max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ≠ q.img.top := fun h => hne (by rw [hax]; exact h)
  have hrd := Behind.behind_read hok hF.fd hF.ad hne'
  have hb64 : s.regs.rax.toBitVec.toNat + 4 + 1 < q.img.us.length := by rw [hax]; lia
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15]
  xstep 4
  generalize s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = K at hkey ⊢
  xstep 2
  ·
    xrun hmore stops ["ps_lines__z_nold"]
    xcut (.nold j p q g c0 t0 a f)
    · refine ⟨⟨hL.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hL.step, hL.len, hL.next, hL.a_lt, hL.f_lt, hL.cov, hL.rsi, hL.rdi, hL.rbx, hL.r8, hL.r9, hL.r10, hL.r11, hL.top,
        hL.due, hL.low, hL.cnt⟩, ?_, ?_⟩
      · show (s.regs.rax.toBitVec + 3#64).toNat = _
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]; lia
      · show (s.regs.rax.toBitVec + 3#64).toNat ≠ _
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]; lia
    · simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
    · exact Nat.add_lt_add_left (by decide) _
  ·
    rename_i hz
    rw [hax] at hz
    have hna := notApp_of_ne64 (us := q.img.us) (h := max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3) (a := (exAt q.ids a).toNat) hkey hf32 hz
    have hnb : NotBehind (runX p q a f) := Behind.behind_miss hok hF.fd hF.ad (fun h => hna h.2.2)
    xstep 4
    have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * K) * (BitVec.ofNat 64 q.img.tapp.limit).unsigned) >>> 64)).toNat =
        (runX p q a f).slotAt 0 := by rw [hkey]; exact hok.tapp.first_step _
    obtain ⟨r, hr⟩ : ∃ r, BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * K) * (BitVec.ofNat 64 q.img.tapp.limit).unsigned) >>> 64) = r := ⟨_, rfl⟩
    rw [hr] at hdx ⊢
    clear hr
    have hwl : (runX p q a f).slotAt 0 < q.img.tapp.n := slotSeq_lt _ _ _
    have hlen : q.img.tapp.slots.length = q.img.tapp.n := hok.tapp.len
    have hidx : (r * 4#64).toNat / 4 = (runX p q a f).slotAt 0 := by
      rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
      lia
    generalize hv : q.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32 = u
    have hslot : q.img.tapp.slot ((runX p q a f).slotAt 0) = (BitVec.setWidth 64 u).toNat := by
      rw [zext_toNat, ← hv, hidx]; rfl
    xstep 1
    rw [hv]
    xstep 2
    ·
      rename_i hnz
      xrun hmore stops ["ps_lines__z_nfirst"]
      refine exit_runs fun m hm => ?_
      refine zn_runs_first hk LG hLG room dc hV x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t 9 j p q
        (T := (zcuts LG room dc x R ra t w v).Tgt (fun st => Runs st.pc st.data T) ((2 ^ 33 + 40) * (x.ls.length - j) + 11))
        (fun g' t1 e h p' q' s' b1 b2 bc b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 hm' =>
          Runs.done (Or.inr ⟨.nmade j p q g' t1 e h p' q', rfl, ⟨⟨b1, b2, bc, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩, by
            show Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' q'.ids.ne t1) g' s'.regs.rsp.toBitVec) s'.dmem
            rw [b2.ids]; exact hm'⟩, by
            show (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2 < (2 ^ 33 + 40) * (x.ls.length - j) + 11; lia⟩))
        (by lia) (fun p' q' g' s' h1 h2 hm' => Runs.done (Or.inl (hst p' q' g' s' h1 h2 (lp_memw hwv hm'))))
        g a f t0 _ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hF.same
      · exact ⟨hkey, rfl, hdx, by unfold seqLen4; lia, fun e he => absurd he (Nat.not_lt_zero e), hnb⟩
      · exact hslot.symm
      · rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      · exact hL.top
      · have hsz := hF.img.ex.size
        rw [h9, ← hsz] at hm
        simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
    ·
      rename_i hnz
      refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) ?_ ?_
      · intro m hm
        simp only [LoopMem, PCells, IdCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
      change wpS (c_lkmk ++ (c_ltail ++ (_ :: _ :: _ :: _ :: _ :: _ :: _ :: []))) _ _ _ _
      refine lkmiss_wpS (nd := 9) hLG hV (hF.same) (by lia) hL.r8 hL.r9 hL.top hkey rfl hdx (by rw [hslot, hnz]; rfl) hnb w1 ?_
      clear w1
      intro s' p' q' hrsp hr14 hon hwr
      replace hrsp : s'.regs.rsp = s.regs.rsp := hrsp
      replace hr14 : s'.regs.r14 = s.regs.r14 := hr14
      rw [← hr14] at w2
      have hrd2 : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))
          (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
        rw [hr14, h14]
        exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
      have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
          Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec) m →
          Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' c0 t0) g r) m := by
        intro r m e hm; subst e; exact hm
      have hjn := hL.next.1
      xrun hmore stops ["ps_lines__z_on", "ps_lines__z_wrap"]
      · rename_i hu
        have hon := hon hu
        xcut (.on (j + 1) p' q' g c0 t0)
        · exact hon.same
        · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
        · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 22 < (2 ^ 33 + 40) * (x.ls.length - j) + 11
          lia
      · rename_i hu
        obtain ⟨⟨a1, a2⟩, b1⟩ := hwr hu
        xcut (.wrap (j + 1) p' q' g c0 t0)
        · exact ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1⟩
        · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
        · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 24 < (2 ^ 33 + 40) * (x.ls.length - j) + 11
          lia

end ConLecheX86.F2.Prove.F1.PsLines2
