import ConLecheX86.F2.Prove.Head.RProjOpenPv

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.POpen

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

attribute [local xside] Area.Wf.setR

omit [XHost] in
/-- A turn of the walk in the walk's rest. -/
theorem from_to {P : WmP} {s : MS} {A' : Area} {S x z z' : Handle} {i e e' : Nat} {σ σ' : RState}
    (h : followVar P s.A x s.e z e σ = followVar P A' x s.e z' e' σ') :
    openFrom P s S i x z e σ = openFrom P { s with A := A' } S i x z' e' σ' := by
  show (followVar P s.A x s.e z e σ).bind _ = (followVar P A' x s.e z' e' σ').bind _
  rw [h]

omit [XHost] in
theorem meas_po {a c hi : Nat} (h : a < c) : 2 ^ 45 + (a * 2 ^ 16 + 2 ^ 15) < 2 ^ 45 + (c * 2 ^ 16 + hi) := by omega

set_option maxHeartbeats 8000000 in
theorem r_pv {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {lr : EnvV → Handle → Handle → Array Handle → RM Handle} (hc : Callees11 K C wm lr n y) {post : MachineState → Prop} (hpost : EndsAt t R post) (S : Handle) (i : Nat) (x : Handle)
    {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) (g' : G W) (z : Handle) (e hi : Nat) :
    (ocuts L K C wm n y R ra t b S i x g).Region post (.pv g' z e hi) := by
  xenter hk
  obtain ⟨ho, hdi, hsi, hhi, hz, hvt⟩ := hpre
  obtain ⟨h14, h15, hB, hS, hA, hA2, hacc⟩ := ho.regs h
  have hok := ho.fway.rep.1
  have hlz : LiveE g'.σ.store z := by obtain ⟨_, _, _, hd, _⟩ := hz; exact live_of_dec hd
  obtain ⟨vz, hvz⟩ := Option.isSome_iff_exists.mp hlz
  obtain ⟨-, hz3, -, hzl, hz32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok hlz
  have hdn : s.regs.rdi.toBitVec.toNat = z := by rw [hdi, BitVec.toNat_ofNat]; omega
  obtain rfl := ho.fway.rbp
  simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC] at hmem ⊢
  rw [← h15] at hmem ⊢
  xstep 3
  case ht =>
    rename_i h1
    have ht := ConLecheX86.F2.Prove.F7.ReduceProj.tag8_not hok.arena hvz (c := 1) (by decide) (by rw [← hdn]; exact h1)
    have hnv : ∀ j, vz ≠ .bvar j := by rintro j rfl; exact ht rfl
    xcut (.pe g' z e)
    · exact ⟨ho.at' (from_end (fv_other hvz hnv)) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, hdi, hsi, hlz⟩
    · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
      rw [← h15]; exact hm
    · have := lvLeft_le g'.s.A
      omega
  case h.hf =>
    rename_i h1
    have ht := ConLecheX86.F2.Prove.F7.ReduceProj.tag8_is hok.arena hvz (c := 1) (by decide) (by rw [← hdn]; exact h1)
    obtain ⟨j, rfl⟩ : ∃ j, vz = .bvar j := by cases vz <;> simp [tagOf] at ht; exact ⟨_, rfl⟩
    obtain ⟨hw, hz4⟩ := bvar_words hok hvz
    obtain ⟨hje, hslot, hans⟩ := hz.var hvz
    clear h1
    have hwf := ho.wf
    have hs1 : e - 1 - j < 1024 := hslot
    have hpx : BitVec.setWidth 64 (BitVec.ofNat 32 (g'.s.A.p (e - 1 - j))) = BitVec.ofNat 64 (g'.s.A.p (e - 1 - j)) := zx (p_lt _ _)
    xstep 3
    have haddr : s.regs.rsi.toBitVec + -u64At g'.x.img.us (s.regs.rdi.toBitVec.toNat + 2) * 4#64 - 4#64 = slotAt s.regs.rbp.toBitVec (e - 1 - j) := by
      rw [hdn, hw, hsi]; exact var_addr _ hje
    rw [haddr]
    clear haddr
    have hac : AreaAcc s.regs.rbp.toBitVec := ⟨hA, hA2⟩
    obtain ⟨p, hp⟩ : ∃ p, p = slotAt s.regs.rbp.toBitVec (e - 1 - j) := ⟨_, rfl⟩
    have p1 : IsSlot p s.regs.rbp.toBitVec (e - 1 - j) := ⟨hp⟩
    have p2 : IsSlot2 (p + 4096#64) s.regs.rbp.toBitVec (e - 1 - j) := ⟨by rw [hp]⟩
    have a1 := RdOK.of_wr (slot_wr hac hs1 p1)
    have a2 := RdOK.of_wr (slot2_wr hac hs1 p2)
    rw [← hp]
    clear hp
    xstep 4
    case ht =>
      rename_i hz1
      have h0 := u32nz hz1
      have hly : Node0 g'.σ.store (g'.s.A.h (e - 1 - j)) := by cases hans <;> first | assumption | exact absurd ‹_› h0
      xcut (.pq g' (g'.s.A.h (e - 1 - j)))
      · exact ⟨ho.at' (from_node (fv_h hvz h0)) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, zx (h_lt _ _), hly⟩
      · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
        rw [← h15]; exact hm
      · have := lvLeft_le g'.s.A
        omega
    rename_i hz1
    have h0' := u32z (h_lt _ _) hz1
    rw [hpx]
    clear p1 p2 a1 a2 hz1
    obtain ⟨hm, hlt⟩ : g'.s.A.Made (g'.s.A.p (e - 1 - j)) ∧ g'.s.A.p (e - 1 - j) < hi := by
      cases hans with
      | node h0 _ => exact absurd h0' h0
      | built _ h1 h2 _ _ => exact ⟨h1, h2⟩
      | term _ _ h1 h2 _ _ _ _ => exact ⟨h1, h2⟩
      | lv _ h1 h2 _ _ _ => exact ⟨h1, h2⟩
    have hrec := RecIn.of_made hwf hm
    have r2 : IsRec (s.regs.rbp.toBitVec + BitVec.ofNat 64 (g'.s.A.p (e - 1 - j)) + 8#64) s.regs.rbp.toBitVec (g'.s.A.p (e - 1 - j)) 2 := rec_at _ _ 2 rfl
    have r3 : IsRec (s.regs.rbp.toBitVec + BitVec.ofNat 64 (g'.s.A.p (e - 1 - j)) + 12#64) s.regs.rbp.toBitVec (g'.s.A.p (e - 1 - j)) 3 := rec_at _ _ 3 rfl
    have r0 : IsRec (s.regs.rbp.toBitVec + BitVec.ofNat 64 (g'.s.A.p (e - 1 - j))) s.regs.rbp.toBitVec (g'.s.A.p (e - 1 - j)) 0 := rec_at0 _ _
    have r1 : IsRec (s.regs.rbp.toBitVec + BitVec.ofNat 64 (g'.s.A.p (e - 1 - j)) + 4#64) s.regs.rbp.toBitVec (g'.s.A.p (e - 1 - j)) 1 := rec_at _ _ 1 rfl
    have d0 := rec_wr hac hrec (by decide) r0
    have c0 := RdOK.of_wr d0
    have c1 := RdOK.of_wr (rec_wr hac hrec (by decide) r1)
    have c2 := RdOK.of_wr (rec_wr hac hrec (by decide) r2)
    have d3 := rec_wr hac hrec (by decide) r3
    have c3 := RdOK.of_wr d3
    xrun hk
    case ht =>
      rename_i hz2
      have hh : g'.s.A.rh (g'.s.A.p (e - 1 - j)) ≠ 0 := u32nz hz2
      have hly : Node0 g'.σ.store (g'.s.A.rh (g'.s.A.p (e - 1 - j))) := by
        cases hans with
        | node h0 _ => exact absurd h0' h0
        | built _ _ _ _ h3 => exact h3
        | term _ _ _ _ h3 _ _ _ => exact absurd h3 hh
        | lv _ _ _ h3 _ _ => exact absurd h3 hh
      xcut (.pq g' (g'.s.A.rh (g'.s.A.p (e - 1 - j))))
      · exact ⟨ho.at' (from_node (fv_rh hvz h0' hh)) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, zx (r_lt _ _ _), hly⟩
      · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
        rw [← h15]; exact hm
      · have := lvLeft_le g'.s.A
        omega
    case ht.h.h.h.h =>
      rename_i hz2 hz3
      have hh : g'.s.A.rh (g'.s.A.p (e - 1 - j)) = 0 := u32z (r_lt _ _ _) hz2
      have hl : g'.s.A.rl (g'.s.A.p (e - 1 - j)) ≠ 0 := u32nz hz3
      obtain ⟨T, T', hT, hTb, hTT⟩ : ∃ T T', g'.σ.store.decodeE (g'.s.A.rt (g'.s.A.p (e - 1 - j))) = some T ∧
          g'.σ.store.lbr (g'.s.A.rt (g'.s.A.p (e - 1 - j))) < satLbr ∧ LvS y.fe g'.σ.store (g'.s.A.rl (g'.s.A.p (e - 1 - j))) T T' := by
        cases hans with
        | node h0 _ => exact absurd h0' h0
        | built _ _ _ h3 _ => exact absurd hh h3
        | term _ _ _ _ _ h3 _ _ => exact absurd h3 hl
        | lv _ _ _ _ _ h3 => exact h3
      obtain ⟨o, ho'⟩ : ∃ o, o = g'.s.A.p (e - 1 - j) := ⟨_, rfl⟩
      have h0o : g'.s.A.h (e - 1 - j) = 0 := h0'
      have hlvp := @fv_lv (runP K C n y) g'.s.A x g'.s.e e z g'.σ j hvz
      rw [← ho'] at hm hlt d0 d3 r0 r3 hh hl hT hTb hTT hrec hlvp ⊢
      rw [zx (r_lt g'.s.A o 0), zx (r_lt g'.s.A o 3)]
      clear hans c0 c1 c2 c3 r1 r2 hz2 hz3 hpx
      have hr0 := r_lt g'.s.A o 0
      have hr3 := r_lt g'.s.A o 3
      have hφ : g'.φ ≤ n := Nat.le_trans ho.fway.fuel (h.le_n ho.fway.nr.1)
      have hφt : g'.φ ≤ fuelTop := Nat.le_trans (Nat.le_trans ho.fway.fuel h.fuel) h.run.top
      obtain ⟨hal, hlo, harea⟩ := h.stk ho.fway.rsp (u := 48) (by decide)
      xcallKF2 hc.lv with { y with x := g'.x, σ := g'.σ, φ := g'.φ, a := (⟨g'.s.A.rt o, g'.s.A.rl o⟩ : LvArg) } (frame := F)
      case F => exact (HwC s.regs.rbp.toBitVec { g'.w with nt := 0#64, w96 := BitVec.ofNat 64 o } ∗ AreaC s.regs.rbp.toBitVec g'.s.A) ∗ (WFrame ra t ∗ R)
      case hmem => simp only [KAt, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]; rw [← h15, ho.fway.rsp]; xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs =>
        constructor
        · show (BitVec.ofNat 64 (g'.s.A.r o 0)).toNat = g'.s.A.r o 0
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        · show (BitVec.ofNat 64 (g'.s.A.r o 3)).toNat = g'.s.A.r o 3
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      case hxi => trivial
      case hxf => exact ⟨T, T', hT, hl, hTT⟩
      case hrep => exact ho.fway.rep
      case hn => exact hφ
      case htop => exact hφt
      case hlo => exact h.run.slack
      case hneed => exact hlo
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact harea
      case hal => exact hal
      case hdf => exact ho.fway.df
      case hend =>
        intro ra' a' s' hg hm'
        exact Runs.done (Or.inl (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg ho.fway.r14 ho.fway.r15 Kept.intro) (any_absorb (any_absorb hm'))))
      case hret =>
        intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
        obtain ⟨hax, hlv⟩ := h2
        obtain ⟨-, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h3.1 hlv
        obtain ⟨hvd, hvb⟩ := hc.lvR h1 hok.wf (tabOK_of_rep ho.fway.rep) hT hTb hl hTT
        have hax' : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = v := by
          have hax' : s'.regs.rax.toBitVec.toNat = v := hax
          rw [BitVec.toNat_setWidth, hax']; exact Nat.mod_eq_of_lt hv32
        simp only [KAt, HwC]
        xrun hk
        have P : LvPut y.fe g'.σ.store σ'.store g'.s.A o v := ⟨hwf, hm, h5, hv32, T, T', hT, hTT, hvd, hvb⟩
        have hle := lvLeft_put hwf hm hl hv32
        xcut (.po ⟨{ g'.s with A := lvPut g'.s.A o v }, σ', x', φ', { g'.w with nt := 0#64, w96 := BitVec.ofNat 64 o }⟩)
        · refine ⟨?_, h5.viewE? hvt⟩
          exact
            { fway := way_call ho.fway (from_to (hlvp h0o hh hl h1)) h3 h4 h5 h6 h7 _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
              rbx := ho.rbx
              r13 := ho.r13
              r12 := ho.r12
              view := ⟨x, h5.viewE? hvt⟩
              hw := ⟨ho.hw.d, ho.hw.want, ho.hw.sn, ho.hw.i, ho.hw.mode, ho.hw.rk, ho.hw.sb, ho.hw.nx, ho.hw.c, ho.hw.u, ho.hw.l⟩
              wf := lvPut_wf hwf
              c := ho.c
              env := P.hd ho.env
              note := NoteOK.zero }
        · have hm9 := hm
          rw [hax'] at hm9
          simp only [Mem, HwC, lvPut]
          rw [← ho.fway.rsp]
          refine Satisfies.mono ?_ hm9
          xent
        · exact meas_po hle
    · rename_i hz2 hz3
      have hh : g'.s.A.rh (g'.s.A.p (e - 1 - j)) = 0 := u32z (r_lt _ _ _) hz2
      have hl : g'.s.A.rl (g'.s.A.p (e - 1 - j)) = 0 := u32z (r_lt _ _ _) hz3
      obtain ⟨e', hr, hd⟩ : ∃ e', g'.s.A.rtop (g'.s.A.p (e - 1 - j)) = Area.off e' ∧
          HdS y.fe g'.σ.store g'.s.A g'.s.sb (g'.s.A.p (e - 1 - j)) (g'.s.A.rt (g'.s.A.p (e - 1 - j))) e' := by
        cases hans with
        | node h0 _ => exact absurd h0' h0
        | built _ _ _ h3 _ => exact absurd hh h3
        | term e' _ _ _ _ _ h4 h5 => exact ⟨e', h4, h5⟩
        | lv _ _ _ _ h3 _ => exact absurd hl h3
      xcut (.pv g' (g'.s.A.rt (g'.s.A.p (e - 1 - j))) e' (g'.s.A.p (e - 1 - j)))
      · refine ⟨ho.at' ?_ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, zx (r_lt _ _ _), ?_, by omega, hd, hvt⟩
        · have he := fv_rec (P := runP K C n y) (s₀ := x) (e₀ := g'.s.e) hvz h0' hh hl
          rw [hr, Area.ix_off] at he
          exact from_to he
        · show s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (g'.s.A.r (g'.s.A.p (e - 1 - j)) 1)) = _
          rw [zx (r_lt _ _ _)]; show _ + BitVec.ofNat 64 (g'.s.A.rtop _) = _; rw [hr]; rfl
      · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
        rw [← h15]; exact hm
      · omega

end ConLecheX86.F2.Prove.Head.POpen
