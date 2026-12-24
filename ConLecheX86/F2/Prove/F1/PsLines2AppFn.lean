import ConLecheX86.F2.Prove.F1.PsLines2FnH

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsNat (entry_n)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

inductive AFCut where
  | fn (P : List UInt8) (a : Nat)
  | fnread (P : List UInt8) (a : Nat)
  | fnnum (P : List UInt8) (a : Nat)
  | frdv (P : List UInt8) (a : Nat)

/-- The cut table of the function's field. -/
def afcuts (chk : Bool) (LG : LGT) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) :
    Cuts AFCut where
  lab
    | .fn .. => "ps_lines__fn"
    | .fnread .. => "ps_lines__fnread"
    | .fnnum .. => "ps_lines__fnnum"
    | .frdv .. => "ps_lines__fn_rd_val"
  pre
    | .fn P a => ArF chk LG room dc x t j p q g P a
    | .fnread P a => fun s => ArF chk LG room dc x t j p q g P a s ∧ s.regs.rax.toBitVec = win x.L (off x.ls j + P.length)
    | .fnnum P a => fun s => Ln LG room dc x t j p q g (P ++ kApp1) s ∧ ArgOK P a ∧ a < p.exprs.size ∧
        s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧ MCov q.ids p.st g.macc (exAt q.ids a).toNat ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length)
    | .frdv P a => fun s => Ln LG room dc x t j p q g (P ++ kApp1) s ∧ ArgOK P a ∧ a < p.exprs.size ∧
        s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧ MCov q.ids p.st g.macc (exAt q.ids a).toNat ∧
        NumRes (fldA x j (P ++ kApp1).length) s.regs.rax.toBitVec s.regs.rdx.toBitVec
  mem _ := fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .fn .. => fun _ => 7
    | .fnread .. => fun _ => 6
    | .fnnum .. => fun _ => 5
    | .frdv .. => fun _ => 4

variable [NoteOut]

set_option maxHeartbeats 4000000 in
theorem af_fn {k : Nat} (hk : XInfixAt code k) (chk : Bool) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hie : IeH LG room dc x R ra t j p q T) (P : List UInt8) (a : Nat) :
    (afcuts chk LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.fn P a) := by
  xenter hk
  have hA0 : ArF chk LG room dc x t j p q g P a s := hpre
  obtain ⟨hF, hA, ha, hsi, hcv, hdx, hdi, hchk⟩ := hpre
  have h11 := hF.regs.2.2.1
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := hF.regs.1
  obtain ⟨n, d1, d2, hn3, hn9, hoff, hiev, hfn, hsound⟩ := hF.regs.2.2.2.sound
  have h10 := hF.r10
  have hrm := hF.inb (c := 64) (by omega)
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) s.regs.rdx.toBitVec .W64 (win x.L (off x.ls j + P.length)) :=
    hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hdx
  have k0 := hF.rdok 0 8 (by decide) hdx
  have hS6 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 6#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length + (n - 2)) := by
    rw [h10, hoff, sext_off hn3 hn9, hdx]
    have e1 : ∀ y : BitVec 64, y + (BitVec.ofNat 64 n - 8#64) + 6#64 = y + (BitVec.ofNat 64 n - 2#64) := by
      intro y; generalize BitVec.ofNat 64 n = N; bv_omega
    have e2 : BitVec.ofNat 64 n - 2#64 = BitVec.ofNat 64 (n - 2) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e1, e2, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have r1 := hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec (n - 2) .W64 (by simp only [Width.bytes]; omega) hS6
  have k1 := hF.rdok (n - 2) 8 (by omega) hS6
  simp only [LoopMem] at r0 r1 ⊢
  xstep 4
  · xcut (.fnread P a)
    · exact ⟨hA0.same hF.same rfl rfl rfl, rfl⟩
    · simp only [LoopMem]; exact hm
  xstep 2
  all_goals
    rename_i hw _
    have hw' : win x.L (off x.ls j + P.length) = fnW d1 d2 := by
      exact hw.trans hfn
    have hK : Win (bytesU x.L) (off x.ls j + P.length) kApp1 := (kApp1_of (by omega) (d1 := d1) (d2 := d2)).1 (by rw [hw', BitVec.xor_self]; rfl)
    have hF1 := hF.app hK (by decide)
  ·
    xcut (.fnnum P a)
    · exact ⟨hF1.same, hA, ha, hsi, hcv, hdx⟩
    · simp only [LoopMem]; exact hm
  ·
    rename_i hw12
    have hPl : (P ++ kApp1).length = P.length + 6 := by rw [List.length_append]; rfl
    have ho : off x.ls j + (P ++ kApp1).length = off x.ls j + P.length + 6 := by rw [hPl]; omega
    have hcol : x.L[off x.ls j + P.length + 6 - 1]'(by omega) = 0x3A#8 := win_byte (i := 5) hK (by decide) (by omega)
    have hd1 := fn_d1 (L := x.L) (o := off x.ls j + P.length) (by omega) hw'
    have hhit := (hsound x.L (off x.ls j + P.length + 6) (by omega) (by omega) hcol hd1).2 (by
      rw [show off x.ls j + P.length + 6 + n - 8 = off x.ls j + P.length + (n - 2) by omega]; exact hw12)
    have hN := hhit.2.numAt
    have hne : s.regs.r12.toBitVec ≠ 0#64 := by
      have h := hN.win_ne (by omega) (by omega)
      rw [show off x.ls j + P.length + 6 + n - 8 = off x.ls j + P.length + (n - 2) by omega] at h
      intro e; exact h (hw12.trans e)
    obtain ⟨hpos, he11⟩ := h11 hne
    obtain ⟨sF, hl, hT, hF2⟩ := hF1.num (n := n) (v := p.exprs.size - 1) (by rw [ho]; exact hN) (by omega)
    obtain ⟨sA, rfl, hsA⟩ := hA
    have hio := hok.1
    have hsz := hio.ex.size
    have hle := hio.ex.le
    have hcap := hio.cap
    have hXA := acc_xm hacc
    have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.state
    have hne64 : (BitVec.ofNat 64 q.ids.ne).toNat = q.ids.ne := by rw [BitVec.toNat_ofNat]; omega
    clear r0 r1 k0 k1 hsound hhit
    simp only [PCells, IdCells, rdCells_mk, toW]
    rw [← h14, ← h15]
    have hxl := xlen2 hio
    refine wpS_get (xl_rd (S := s.regs.r14.toBitVec) (by xent)) fun rx => ?_
    xstep 2
    clear rx
    refine wpS_jae_out (l' := "ps_lines__xmask4") rfl (maskPrev q.ids) (fun h hge => ?_) (fun h hlt => ?_) ?_
    · have hge' : q.ids.xl ≤ q.ids.ne := ult_ge hne64 hxl.2 hge
      rw [maskPrev_ge hge'] at h
      obtain ⟨_, hn⟩ := (inferInstance : NoteOut).here
      xrun hn stops ["ps_lines__xmask4"]
      exact h
    · have hlt' : q.ids.ne < q.ids.xl := ult_lt hne64 hxl.2 hlt
      have k2 := X86WP.RdOK.of_wr (xm_prev_ok (idx := BitVec.ofNat 64 q.ids.ne) hXA hxl.2 (by omega) (by omega))
      refine wpS_get (xm_prev_rd (S := s.regs.r14.toBitVec) (e := q.ids.ex.base) (idx := BitVec.ofNat 64 q.ids.ne) (by xent) hxl (by omega) (by omega)) fun r1 => ?_
      xrun hk stops ["ps_lines__xmask4"]
      rw [maskPrev_lt hlt'] at h
      rw [hne64]; exact h
    clear hXA
    simp only [MkCells]
    xrun hk stops ["ps_lines__app_ie"]
    refine exit_end fun m hm => hie { g with macc := g.macc ||| maskPrev q.ids } _ a (p.exprs.size - 1) _ (hF2.setAcc _).same ⟨sA, sF, rfl, hsA, hT⟩ ha (by omega) hsi ?_
      ⟨hcv.left _, (mcov_prev hio hpos).right _⟩ ?_ (by simp only [LoopMem, PCells, IdCells, rdCells_mk, MkCells, rdTs_acc, toW]; rw [← h14, ← h15]; xsep hm)
    · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec) = _
      rw [he11]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
    · show s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 14#64 = _
      rw [show (14#64) = 6#64 + 8#64 from rfl, ← BitVec.add_assoc, hS6, BitVec.add_assoc,
        show (8#64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]
      congr 2; rw [List.length_append (bs := sF), hPl, hl]; omega

set_option maxHeartbeats 4000000 in
theorem af_fnread {k : Nat} (hk : XInfixAt code k) (chk : Bool) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hredo : chk = false → RedoH LG room dc x R ra t j p q T) (P : List UInt8) (a : Nat) :
    (afcuts chk LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.fnread P a) := by
  xenter hk
  obtain ⟨hA0, hrax⟩ := hpre
  have hA1 := hA0
  obtain ⟨hF, hA, ha, hsi, hcv, hdx, hdi, hchk⟩ := hA1
  obtain ⟨hsp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstk, -, -⟩ := hF.regs.1
  obtain ⟨n, d1, d2, -, -, -, -, hfn, -⟩ := hF.regs.2.2.2.sound
  have hrm := hF.inb (c := 64) (by omega)
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hiff := kApp1_of (L := x.L) (o := off x.ls j + P.length) (by omega) (d1 := d1) (d2 := d2)
  rw [← hrax, ← hfn] at hiff
  simp only [LoopMem]
  xrun hk stops ["ps_lines__arg_redo"]
  · rename_i hz
    have hnk : ¬ Win (bytesU x.L) (off x.ls j + P.length) kApp1 := fun h => by
      rw [hiff.2 h] at hz; exact absurd hz (by decide)
    have hc : chk = false := by
      cases hh : chk
      · rfl
      · exact absurd (hchk hh) hnk
    exact exit_end fun m hm => hredo hc g P a _ hF.same hA hdi (by simp only [LoopMem]; exact hm)
  · rename_i hz
    xcut (.fnnum P a)
    · exact ⟨(hF.app (hiff.1 hz) (by decide)).same, hA, ha, hsi, hcv, hdx⟩
    · simp only [LoopMem]; exact hm

set_option maxHeartbeats 4000000 in
theorem af_fnnum {k : Nat} (hk : XInfixAt code k) (chk : Bool) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (P : List UInt8) (a : Nat) :
    (afcuts chk LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.fnnum P a) := by
  obtain ⟨k', hk'⟩ := fn_rd_at hk
  xenter hk
  obtain ⟨hF, hA, ha, hsi, hcv, hdx⟩ := hpre
  have hPl : (P ++ kApp1).length = P.length + 6 := by rw [List.length_append]; rfl
  have H : ReadH (.of "fn_rd") (fldA x j (P ++ kApp1).length) (fun s' => Ln LG room dc x t j p q g (P ++ kApp1) s' ∧
      s'.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64) (LoopMem dc x R ra t q g)
      ((afcuts chk LG room dc x R ra t j p q g).Tgt (fun st => Runs st.pc st.data T) 5) :=
    { fr := fun s1 s2 ⟨a1, a2⟩ hf => by
        have hf' := hf
        obtain ⟨-, -, -, f4, -⟩ := hf'
        exact ⟨a1.fr hf, by rw [f4]; exact a2⟩
      rd := fun r i w addr hi ha => rd_fld r i w hi ha
      ret := fun s h hN hm => runs_cut (C := afcuts chk LG room dc x R ra t j p q g) (.frdv P a) rfl ⟨h.1, hA, ha, h.2, hcv, hN⟩ hm (show 4 < 5 by decide)
      gen := fun s h hm => Runs.done (Or.inl (hgen g s h.1.regs hm)) }
  have hC := read_runs (.of "fn_rd") (rBrace (.of "fn_rd")) hk' _ _ _ H (rr_eight_brace _ hk' _ _ _ H)
  have hdi : s.regs.rdx.toBitVec + 6#64 = (fldA x j (P ++ kApp1).length).p := by
    show s.regs.rdx.toBitVec + BitVec.ofNat 64 6 = x.base + BitVec.ofNat 64 (off x.ls j + _)
    rw [hdx, hPl, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rfl
  xstep 2
  refine read_head (rest := []) (.of "fn_rd") _ H hC ⟨hF.same, hsi⟩ hdi hF.fld.1 hF.fld.2 ?_
  intro s' hf hB hN
  xrun hk stops ["ps_lines__gen"]
  xcut (.frdv P a)
  · exact ⟨hB.1.same, hA, ha, hB.2, hcv, hN⟩
  · show SepProp.Satisfies (LoopMem dc x R ra t q g s'.regs.rsp.toBitVec) m
    rw [hf.2.1]; exact hm

set_option maxHeartbeats 4000000 in
theorem af_frdv {k : Nat} (hk : XInfixAt code k) (chk : Bool) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hie : IeH LG room dc x R ra t j p q T) (P : List UInt8) (a : Nat) :
    (afcuts chk LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.frdv P a) := by
  xenter hk
  obtain ⟨hF, hA, ha, hsi, hcv, n, v, hdx, hax, hv, hnl, hN⟩ := hpre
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
  xrun hk stops ["ps_lines__gen", "ps_lines__app_ie"]
  · exact exit_end fun m hm => hgen g _ (hF.same).regs
      (by simp only [LoopMem, PCells, IdCells, rdCells_mk, hids, hsz]; rw [← h14, ← h15]; exact hm)
  · rename_i hlt
    have hv' : v < p.exprs.size := by
      simp only [hax, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
      have h1 : v < 10000000000000000000 := hv
      omega
    have hrt : s.regs.rax.toBitVec.toNat = v := by rw [hax, BitVec.toNat_ofNat]; omega
    obtain ⟨sF, hl, hT, hF2⟩ := hF.num (n := n) (v := v) hN (hN.le19 hv)
    obtain ⟨sA, rfl, hsA⟩ := hA
    have hix4 : BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4 = v := by rw [BitVec.toNat_mul, hrt, BitVec.toNat_ofNat]; omega
    have hxl := xlen2 hio
    refine wpS_get (xl_rd (S := s.regs.r14.toBitVec) (by xent)) fun rx => ?_
    xstep 2
    clear rx
    refine wpS_jae_out (l' := "ps_lines__xmask8") rfl (maskAt q.ids v) (fun h hge => ?_) (fun h hlt => ?_) ?_
    · have hge' : q.ids.xl ≤ v := ult_ge hrt hxl.2 hge
      rw [maskAt_ge hio hge'] at h
      obtain ⟨_, hn⟩ := (inferInstance : NoteOut).here
      xrun hn stops ["ps_lines__xmask8"]
      exact h
    · have hlt' : v < q.ids.xl := ult_lt hrt hxl.2 hlt
      have k2 := X86WP.RdOK.of_wr (xm_ok (idx := s.regs.rax.toBitVec) hXA hxl.2 (by omega))
      refine wpS_get (xm_rd (S := s.regs.r14.toBitVec) (e := q.ids.ex.base) (idx := s.regs.rax.toBitVec) (by xent) hxl (by omega)) fun r1 => ?_
      xrun hk stops ["ps_lines__xmask8"]
      rw [maskAt_lt hio hlt'] at h
      rw [hrt]; exact h
    clear hXA
    simp only [MkCells]
    xrun hk stops ["ps_lines__gen", "ps_lines__app_ie"]
    refine exit_end fun m hm => hie { g with macc := g.macc ||| maskAt q.ids v } _ a v _ (hF2.setAcc _).same ⟨sA, sF, rfl, hsA, hT⟩ ha hv' hsi ?_
      ⟨hcv.left _, (mcov_at hio hv').right _⟩ ?_ (by simp only [LoopMem, PCells, IdCells, rdCells_mk, MkCells, rdTs_acc, hids, hsz]; rw [← h14, ← h15]; xsep hm)
    · show BitVec.setWidth 64 (q.ids.ex.cells.getD (BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4) 0#32) = _
      rw [show BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4 = v by
        rw [BitVec.toNat_mul, hrt, BitVec.toNat_ofNat]; omega]
    · show s.regs.rdx.toBitVec = _
      rw [hdx]; simp only [fldA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2; rw [List.length_append (bs := sF), hl]; omega

/-- **The function's field**, whatever is known of the bytes behind the argument. -/
theorem fnChk_runs {k : Nat} (hk : XInfixAt code k) (chk : Bool) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hie : IeH LG room dc x R ra t j p q T)
    (hredo : chk = false → RedoH LG room dc x R ra t j p q T) : FnH LG room dc x R ra t j p q T chk := by
  intro g P a s hF hA ha hsi hcv hdx hdi hchk hm
  have hR : ∀ i, (afcuts chk LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) i := fun
    | .fn P a => af_fn hk chk LG room dc x R ra t j p q g hie P a
    | .fnread P a => af_fnread hk chk LG room dc x R ra t j p q g hredo P a
    | .fnnum P a => af_fnnum hk chk LG room dc x R ra t j p q g hgen P a
    | .frdv P a => af_frdv hk chk LG room dc x R ra t j p q g hgen hie P a
  exact runs_trans ((afcuts chk LG room dc x R ra t j p q g).runs_label hR (.fn P a) rfl ⟨hF, hA, ha, hsi, hcv, hdx, hdi, hchk⟩ hm) fun _ h => h

/-- **The function's field behind an argument by its image or by the table.** -/
theorem fn_runs {k : Nat} (hk : XInfixAt code k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hie : IeH LG room dc x R ra t j p q T)
    (hredo : RedoH LG room dc x R ra t j p q T) : FnH LG room dc x R ra t j p q T false :=
  fnChk_runs hk false LG room dc x R ra t j p q hgen hie fun _ => hredo

/-- **The function's field behind an argument read by its digits**: `,"fn":` was seen, so there is no way back. -/
theorem fn_runs_k {k : Nat} (hk : XInfixAt code k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hie : IeH LG room dc x R ra t j p q T) :
    FnH LG room dc x R ra t j p q T true :=
  fnChk_runs hk true LG room dc x R ra t j p q hgen hie fun h => Bool.noConfusion h

end ConLecheX86.F2.Prove.F1.PsLines2
