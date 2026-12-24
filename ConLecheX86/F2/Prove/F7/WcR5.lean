import ConLecheX86.F2.Prove.F7.WcR5Aux
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.Hand.Prove.Env.FindInline
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.F2.Store.GivenRecs

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7
open ConLecheX86.Prove.F7.WhnfCore hiding end_any hs_size numArgsS_le pk_toNat sat_swap stack_rd stack_sub toNat_add_of_lt toNat_sub_of_le
open ConLecheX86.Prove.F7.WhnfCore.R5Aux hiding NT
open ConLecheX86.F2.Prove.F7.WhnfCore.R5Aux

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

set_option maxHeartbeats 8000000 in
/-- The non-λ spine: `spine_len` of `v`, `env_find`, the one ι test, `mk_app_n`, buffer B, `spine_fill`, `iota_rec`. -/
theorem r_nl {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32)) (v : Nat)
    (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.nl σ x φ m P cur ws v) := by
  intro s hpre mm hmem
  simp only [cuts] at hpre hmem
  obtain ⟨l, hl16, hl24, hl32, hm⟩ := hmem
  have hb := nl_infix hk
  refine X86WP.Loop.region_enter_at hb (X86WP.Loop.label_head hb rfl) (X86WP.Loop.fall_key c16 _) hm ?_
  obtain ⟨f, hC0, hbx, hlcur, hφm, hdi, h13, hws1, hlv, hlws, vv, hvv, hnl⟩ := hpre
  have hC := hC0
  obtain ⟨hS, hB, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hspk, hP120,
    rfl, hφn, hφ1, -, hmod, hrep, hgeo, hext, hacc, hPl, hcP⟩ := hC
  have hwf : σ.store.WF := hrep.1.wf
  have hwf2 : σ.store.WF2 := hrep.1.wf2
  have hlive' : ∀ a ∈ (hs ws).toList, LiveE' σ.store a := by
    intro a ha
    simp only [hs, List.toList_toArray, List.mem_map] at ha
    obtain ⟨w, hw, rfl⟩ := ha
    exact hlws w hw
  have hpkN := pk_toNat hP120
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hslk : cStackSlack = 331776 := rfl
  have hsA : s.regs.rsp.toBitVec.toNat = (pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat := by rw [hsp]
  have hA : s.regs.rsp.toBitVec.toNat + bufSz ws.length = (pk t P).toNat := by
    have hb64 : bufSz ws.length < 2 ^ 64 := hl24 ▸ l.w24.isLt
    have key : (pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat =
        (2 ^ 64 - bufSz ws.length + (pk t P).toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64]
    have := (pk t P).isLt
    rw [hsA, key]; rw [key] at hspk; omega
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15']; exact hacc.1.2.1
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hacc.1.1
  obtain ⟨hfr, hfw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard (by omega)
  have hfw' : WrOK s.regs.rbp.toBitVec 128 := by rw [hbp]; exact hfw
  have hfr' : RdOK s.regs.rbp.toBitVec 128 := by rw [hbp]; exact hfr
  clear hfw hfr
  have hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
  rw [← hsp] at hal hlim hspk
  rw [← hsp]
  simp only [Fr, LocCells]
  rw [← hbp]
  xrun hk
  refine wpS_callSpineLen (KView.withEnv W) (F := ?F1) (by xtgt) H.sl y x σ φ emp v ?hmem h14' h15' hdi hlv hrep hacc harea8 hlo8 hal hdf ?hret
  case hmem =>
    simp only [KAt]
    xent
  case hret =>
    intro s1 hsl
    obtain ⟨nv, hH, hnv, hHf, hax1, hdx1, hlH⟩ := hsl
    obtain ⟨vH, hvH⟩ := Option.isSome_iff_exists.1 hlH
    obtain ⟨htagH, hfH, hH1, hH2, hH32⟩ := live_facts2 hrep.1 hvH
    have hax1' : s1.regs.rax.toBitVec.toNat = nv := hax1
    have hdx1' : s1.regs.rdx.toBitVec.toNat = hH := hdx1
    have hup := Node.units_pos (Node.e vH)
    have hHl : s1.regs.rdx.toBitVec.toNat < x.img.us.length := by omega
    have hBr : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hBw
    simp only [KAt, KCells, StoreCells2]
    rw [← h15', ← h14']
    have hft : fuelTop = 4611686018427387904 := rfl
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hBr (fun hU0 => ?_)
    obtain ⟨rd0, ra0⟩ := hU0.tag s1.regs.rdx.toBitVec hHl
    xstep 4
    all_goals clear rd0 ra0 hU0
    ·
      rename_i hne
      rw [hdx1'] at hne
      have hnc : tagOf (.e vH) ≠ 4 := tag8u_ne htagH (by decide) hne
      refine acc_exit W K L hk H y R ra t σ x φ m P cur ws v f s hC0 hbx hlcur h13 hlv hlws
        (nl_acc hwf2 hvv hnl hlive' ?_) φ (Nat.le_refl _) l hl16 hl24 hl32 _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by exact hkept) _ ?_
      · intro H' cn us _ _ _ _ _ _ hA hc _ _ _ _ _
        rw [hHf] at hA; cases hA; rw [hvH] at hc; cases hc; exact hnc rfl
      · intro mm2 hmm2
        rw [← hsp]
        simp only [Fr, LocCells, KCells, StoreCells2]
        rw [← hbp, ← h15', ← h14']
        xsep hmm2
    ·
      rename_i heq
      rw [hdx1'] at heq
      have hc4 := tag8u_eq htagH (by decide) heq
      obtain ⟨cn, us, rfl⟩ := const_of_tag hc4
      have hpk : u64At x.img.us (hH + 2) = pack cn us := hfH
      obtain ⟨nmv, hnmv⟩ := const_name' hwf hvH
      obtain ⟨Lu, hL⟩ := const_us hwf hvH
      have hcn32 : cn < 2 ^ 32 := (handle_bounds hwf hnmv).2
      obtain ⟨hLw, hLl, hus32⟩ := ls_word hrep.1 hL
      obtain ⟨hpk0, hpk1⟩ := u64At_pack hpk hcn32 hus32
      have hu8 : (Node.e (NodeE.const cn us)).units = 8 := by simp [Node.units, Node.small, Node.words]
      have hHl3 : s1.regs.rdx.toBitVec.toNat + 3 < x.img.us.length := by omega
      have hHl2 : s1.regs.rdx.toBitVec.toNat + 2 < x.img.us.length := by omega
      have hrdi1 : (BitVec.setWidth 64 (x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = cn := by
        rw [hdx1']; exact unit_val hpk0 hcn32
      have hcn4 : (BitVec.setWidth 64 (x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat + 4 <
          x.img.us.length := by
        have := ConLecheX86.F2.Prove.Env.name_word_lt_nat hrep.1 hnmv
        rw [hrdi1]; omega
      have henv : EnvOKW y.fe σ.store x.img x.env := hrep.2.2.1
      have heacc : EnvAcc x.env := hacc.2.2.1
      let l1 : Loc := ⟨l.w16, l.w24, l.w32, l.w40, l.w48, s1.regs.rax.toBitVec, s1.regs.rdx.toBitVec, l.w72⟩
      have hefb : ∀ (s4 : MachineData) (φ4 : Nat) (c : CInfoH), φ4 ≤ φ → y.fe.findV σ.store cn = some c →
          CRecAt x.env c s4.regs.rax.toBitVec s4.regs.rdx.toBitVec →
          s4.regs.rbx = s.regs.rbx → s4.regs.rsp = s.regs.rsp → s4.regs.rbp = s.regs.rbp → s4.regs.r12 = s.regs.r12 →
          s4.regs.r13 = s.regs.r13 → s4.regs.r14 = s.regs.r14 → s4.regs.r15 = s.regs.r15 → s4.df = false →
          ExitS (fun a s' => Runs a s' ((cuts W K L (f + 1) y R ra t).Tgt
              ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t)
              ((cuts W K L (f + 1) y R ra t).meas (.nl σ x φ m P cur ws v) s)))
            (Kraken.Labels.label! "whnf_core__ef_b_k") s4
            (SepProp.Satisfies (KAt (KView.withEnv W) y x φ4 emp s.regs.rsp.toBitVec
              (Fr L.r ra t y.a.d y.a.f l1 P ∗ Buf s.regs.rsp.toBitVec ws (bufSz ws.length) ∗ R))) := by
        intro s4 φ4 c hφ4 hfv hfa hbx4 hsp4 hbp4 h124 h134 h144 h154 hdf4
        refine exit_runs (fun m0 hm0 => ?_)
        xgoto hk hm0
        refine wpS_subst (afterCall s s4)
          (by unfold afterCall; rw [← hbx4, ← hsp4, ← hbp4, ← h124, ← h134, ← h144, ← h154, ← hdf4]) ?_
        simp only [KAt, KCells, StoreCells2, Fr, LocCells, l1]
        rw [← hbp, ← h15', ← h14']
        obtain ⟨base, ews, lim, o, ob, Rest, hrax, hob, hrdx, hcok, hlimw, hgeo', hrdb, hsplit⟩ :=
          crec_split3 s.regs.r14.toBitVec henv.rep heacc hfa
        refine wpS_set_rax_rdx hrax hrdx ?_
        have hEC : (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.env =
            ((base ↦₆₄* ews) ∗ Rest) := hsplit
        rw [hEC]
        have ho6 : o + 6 ≤ lim := hcok.1
        have hobn : ob.toNat = o := hob
        have hob61 : o < 2 ^ 61 := by omega
        have hobi := ConLecheX86.Prove.F7.WhnfCore.R5Aux.idx8 hobn hob61
        have hid := fun (_ : Unit) => (⟨H, hd, hl16, hl24, hl32, hm, hbx, hlcur, hφm, h13, hws1, hlv, hlws, hvv,
          hnl, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hspk, hP120,
          hbelow, hC0, hφn, hφ1, hrep, hacc, hPl, hcP, hwf, hwf2, hlive', hpkN, h14', h15', hslk, hsA, hA, hlo8,
          harea8, hnv, hHf, hax1, hdx1, hH32, hax1', hft, heq, hvH, hup, hnmv, hL, hcn32, hLw, hLl, hus32, hpk1,
          henv, hφ4, hfv, hfa, hdf4, hrax, hrdx, hcok, hEC⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
        clear H hd hl16 hl24 hl32 hm hb hbx hlcur hφm hdi h13 hws1 hlv hlws hvv hnl hS hB hal8 harea hslack hlimt
          hφtop hsp hbp h12 h14 h15 hdf hkept hal hlim hspk hP120 hbelow hC0 hφn hφ1 hmod hrep hgeo hext hacc hPl
          hcP hwf hwf2 hlive' hpkN h14' h15' hslk hsA hA hlo8 harea8 hnv hHf hax1 hdx1 hlH hH32 hax1' hft heq hvH
          htagH hfH hup hc4 hpk hnmv hL hcn32 hLw hLl hus32 hpk0 hpk1 hu8 henv heacc hφ4 hfv hfa hbx4 hsp4 hbp4 h124
          h134 h144 h154 hdf4 hm0 hrax hob hrdx hcok hsplit hEC
        xstep 4
        all_goals (refine match hid () with
          | ⟨H, hd, hl16, hl24, hl32, hm, hbx, hlcur, hφm, h13, hws1, hlv, hlws, hvv, hnl, hal8, harea, hslack,
            hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hspk, hP120, hbelow, hC0, hφn, hφ1, hrep,
            hacc, hPl, hcP, hwf, hwf2, hlive', hpkN, h14', h15', hslk, hsA, hA, hlo8, harea8, hnv, hHf, hax1, hdx1,
            hH32, hax1', hft, heq, hvH, hup, hnmv, hL, hcn32, hLw, hLl, hus32, hpk1, henv, hφ4, hfv, hfa, hdf4,
            hrax, hrdx, hcok, hEC⟩ => ?_; clear hid)
        ·
          rename_i hk6
          rw [hobi] at hk6
          refine acc_exit W K L hk H y R ra t σ x φ m P cur ws v f s hC0 hbx hlcur h13 hlv hlws
            (nl_acc hwf2 hvv hnl hlive' ?_) φ4 hφ4 l1 hl16 hl24 hl32 _ (by rfl) (by rfl) (by rfl) (by rfl)
            (by rfl) (by rfl) (by rfl) (by rfl) (by exact hkept) _ ?_
          · intro H' cn' us' _ _ _ _ _ _ hA hc hf _ _ _ _
            rw [hHf] at hA; cases hA; rw [hvH] at hc; cases hc; rw [hfv] at hf; cases hf
            exact byte_ne (by decide) hk6 hcok.2.2.2.2.1
          · intro mm2 hmm2
            rw [← hsp]
            simp only [Fr, LocCells, KCells, StoreCells2, l1]
            rw [← hbp, ← h15', ← h14', hEC]
            xsep hmm2
        ·
          rename_i hk6
          rw [hobi] at hk6
          have hk6' := byte_eq (by decide) hk6
          obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := kind_rec hcok hk6'
          have hname : cv.name = cn := findV_name henv.rep hfv
          obtain ⟨-, -, hLA, -, hKd⟩ := hcok
          obtain ⟨-, -, hmI, -, -⟩ := hKd
          obtain ⟨hpl, hp0, -⟩ := hLA
          have hLlen := ls_len_lt hwf hL
          obtain ⟨ub, hub⟩ : ∃ ub : BitVec 64, BitVec.ofNat 64 us = ub := ⟨_, rfl⟩
          have hubn : ub.toNat = us := by
            rw [← hub, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
          have hub1 : ub.toNat + 8 / 4 + 1 < x.img.us.length := by
            have := hLl; simp only [Handle] at this; rw [hubn]; omega
          have hpk1' : x.img.us.getD (hH + 3) 0 = BitVec.ofNat 32 us := hpk1
          xnorm
          refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hBr (fun hU1 => ?_)
          obtain ⟨rd1, ra1⟩ := hU1.unit s1.regs.rdx.toBitVec 12 3 rfl (by rw [hdx1']; omega)
          xstep 1
          clear rd1 ra1
          refine ConLecheX86.F2.Store.Given.wpS_recHi (base) (ob) (ews) 12 1 (by xent) hrdb hgeo' rfl (by omega) rfl (fun rd2 ra2 => ?_)
          xstep 1
          clear rd2 ra2
          refine wpS_set_rcx (a := ub) ?_ ?_
          · show BitVec.setWidth 64 (x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) = _
            apply BitVec.eq_of_toNat_eq
            rw [hdx1', hubn]; exact unit_val hpk1' hus32
          obtain ⟨p, hpdef⟩ : ∃ p, fld (ews.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
          obtain ⟨pb, hpb⟩ : ∃ pb : BitVec 64, BitVec.ofNat 64 p = pb := ⟨_, rfl⟩
          have hp32 : p < 2 ^ 32 := hpdef ▸ ConLecheX86.Prove.F7.WhnfCore.R5Aux.fld_lt _ _ _
          have hpbn : pb.toNat = p := by rw [← hpb, BitVec.toNat_ofNat]; omega
          rw [hpdef] at hpl hp0
          have hp1 : p + 1 ≤ lim := by unfold listWords at hpl; omega
          refine wpS_set_rsi (a := pb) ?_ ?_
          · show BitVec.setWidth 64 (BitVec.setWidth 32 (ews.getD (ob.toNat + 1) 0#64 >>> 32)) = _
            rw [hobn, hi32_fld, ← hpb, ← hpdef]; rfl
          refine ConLecheX86.F2.Store.Given.wpS_rec0 .W32 (base) (pb) (ews) (v := BitVec.setWidth 32 (ews.getD (BitVec.toNat (pb * 8#64) / 8) 0#64)) (by xent) hrdb hgeo' (by omega) (by rw [ConLecheX86.Prove.F7.WhnfCore.R5Aux.idx8 hpbn (by omega), hpbn]) (fun rd3 ra3 => ?_)
          xstep 1
          clear rd3 ra3
          have hp0' : fld (ews.getD p 0#64) 0 32 = cv.lps.length := hp0
          refine wpS_set_rsi (a := BitVec.ofNat 64 cv.lps.length) ?_ ?_
          · show BitVec.setWidth 64 (BitVec.setWidth 32 (ews.getD (BitVec.toNat (pb * 8#64) / 8) 0#64)) = _
            rw [ConLecheX86.Prove.F7.WhnfCore.R5Aux.idx8 hpbn (by omega), lo32_fld, hp0']
          have hLw' : u64At x.img.us (ub.toNat + 2) = BitVec.ofNat 64 Lu.length := by rw [hubn]; exact hLw
          have hLw2 : x.img.us.getD (ub.toNat + 2 + 1) 0#32 ++ x.img.us.getD (ub.toNat + 2) 0#32 =
              BitVec.ofNat 64 Lu.length := hLw'
          obtain ⟨rd4, ra4⟩ := hU1.pair ub 8 2 rfl hub1
          have hid := fun (_ : Unit) => (⟨H, hd, hl16, hl24, hl32, hm, hbx, hlcur, hφm, h13, hws1, hlv, hlws, hvv,
            hnl, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hspk, hP120,
            hbelow, hC0, hφn, hφ1, hrep, hacc, hPl, hcP, hwf2, hlive', hpkN, h14', h15', hslk, hsA, hA, hlo8,
            harea8, hnv, hHf, hax1, hdx1, hH32, hax1', hft, heq, hvH, hup, hnmv, hL, hcn32, hLl, hus32, henv, hφ4,
            hdf4, hrax, hrdx, hlimw, hgeo', hrdb, hEC, ho6, hobn, hob61, hobi, hfv, hfa, hname, hmI, hLlen, hp0,
            hpl, hp32, hpbn, hp1, hp0', hLw', hLw2⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
            _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
            _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
            _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
          clear H hd hl16 hl24 hl32 hm hbx hlcur hφm h13 hws1 hlv hlws hvv hnl hal8 harea hslack hlimt hφtop hsp hbp
            h12 h14 h15 hdf hkept hal hlim hspk hP120 hbelow hC0 hφn hφ1 hrep hacc hPl hcP hwf hwf2 hlive' hpkN h14'
            h15' hslk hsA hA hlo8 harea8 hnv hHf hax1 hdx1 hH32 hax1' hft heq hvH hup hnmv hL hcn32 hLw hLl hus32
            hpk1 henv hφ4 hdf4 hrax hrdx hlimw hgeo' hrdb hEC ho6 hobn hob61 hobi hk6 hk6' hfv hfa hname hmI hLlen
            hub hpk1' hp0 hpl hpdef hpb hp32 hpbn hp1 hp0' hLw' hLw2
          xstep 2
          all_goals (refine match hid () with
            | ⟨H, hd, hl16, hl24, hl32, hm, hbx, hlcur, hφm, h13, hws1, hlv, hlws, hvv, hnl, hal8, harea, hslack,
              hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hspk, hP120, hbelow, hC0, hφn, hφ1,
              hrep, hacc, hPl, hcP, hwf2, hlive', hpkN, h14', h15', hslk, hsA, hA, hlo8, harea8, hnv, hHf, hax1,
              hdx1, hH32, hax1', hft, heq, hvH, hup, hnmv, hL, hcn32, hLl, hus32, henv, hφ4, hdf4, hrax, hrdx,
              hlimw, hgeo', hrdb, hEC, ho6, hobn, hob61, hobi, hfv, hfa, hname, hmI, hLlen, hp0, hpl, hp32, hpbn,
              hp1, hp0', hLw', hLw2⟩ => ?_; clear hid)
          ·
            rename_i hne
            first | rw [hLw'] at hne | rw [hLw2] at hne
            refine acc_exit W K L hk H y R ra t σ x φ m P cur ws v f s hC0 hbx hlcur h13 hlv hlws
              (nl_acc hwf2 hvv hnl hlive' ?_) φ4 hφ4 l1 hl16 hl24 hl32 _ (by rfl) (by rfl) (by rfl) (by rfl)
              (by rfl) (by rfl) (by rfl) (by rfl) (by exact hkept) _ ?_
            · intro H' cn' us' _ _ _ _ _ _ hA hc hf hus _ _ _
              rw [hHf] at hA; cases hA; rw [hvH] at hc; cases hc; rw [hfv] at hf; cases hf
              simp only [Store.lsLen?, hL, Option.map_some, Option.some.injEq] at hus
              rw [hus] at hne; simp at hne
            · intro mm2 hmm2
              rw [← hsp]
              simp only [Fr, LocCells, KCells, StoreCells2, l1]
              rw [← hbp, ← h15', ← h14', hEC]
              xsep hmm2
          · rename_i heq2
            first | rw [hLw'] at heq2 | rw [hLw2] at heq2
            have hlps32 : cv.lps.length < 2 ^ 32 := hp0' ▸ ConLecheX86.Prove.F7.WhnfCore.R5Aux.fld_lt _ _ _
            have hlen : Lu.length = cv.lps.length := by
              have h1 := congrArg BitVec.toNat heq2
              simp only [BitVec.toNat_ofNat] at h1; omega
            have hus' : σ.store.lsLen? us = some cv.lps.length := by
              simp only [Store.lsLen?, hL, Option.map_some, hlen]
            clear rd4 ra4
            have hix3 : (ob * 8#64 + 24#64).toNat / 8 = o + 3 := by
              rw [BitVec.toNat_add, BitVec.toNat_mul, hobn, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
            refine ConLecheX86.F2.Store.Given.wpS_recLo (base) (ob) (ews) 24 3 (v := BitVec.setWidth 32 (ews.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64)) (by xent) hrdb hgeo' rfl (by omega) (by rw [hix3, hobn]) (fun rd5 ra5 => ?_)
            xstep 1
            clear rd5 ra5
            have hmI' : fld (ews.getD (o + 3) 0#64) 0 32 = mI := hmI
            have hmI32 : mI < 2 ^ 32 := hmI' ▸ ConLecheX86.Prove.F7.WhnfCore.R5Aux.fld_lt _ _ _
            obtain ⟨mb, hmb⟩ : ∃ mb : BitVec 64, BitVec.ofNat 64 mI = mb := ⟨_, rfl⟩
            have hmbn : mb.toNat = mI := by
              rw [← hmb, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hmI32 (by decide))
            refine wpS_set_rsi (a := mb) ?_ ?_
            · show BitVec.setWidth 64 (BitVec.setWidth 32 (ews.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64)) = _
              rw [hix3, lo32_fld, hmI', hmb]
            xstep 2
            ·
              rename_i hlt
              have hlt' : mI < nv := by
                have : mb.toNat < s1.regs.rax.toBitVec.toNat := by simpa [BitVec.ult] using hlt
                omega
              refine acc_exit W K L hk H y R ra t σ x φ m P cur ws v f s hC0 hbx hlcur h13 hlv hlws
                (nl_acc hwf2 hvv hnl hlive' ?_) φ4 hφ4 l1 hl16 hl24 hl32 _ (by rfl) (by rfl) (by rfl) (by rfl)
                (by rfl) (by rfl) (by rfl) (by rfl) (by exact hkept) _ ?_
              · intro H' cn' us' _ _ _ _ _ _ hA hc hf _ hnv' hle _
                rw [hHf] at hA; cases hA; rw [hvH] at hc; cases hc; rw [hfv] at hf; cases hf
                rw [hnv] at hnv'; cases hnv'; omega
              · intro mm2 hmm2
                rw [← hsp]
                simp only [Fr, LocCells, KCells, StoreCells2, l1]
                rw [← hbp, ← h15', ← h14', hEC]
                xsep hmm2
            · rename_i hge
              have hge' : nv ≤ mI := by
                have : ¬ mb.toNat < s1.regs.rax.toBitVec.toNat := by simpa [BitVec.ult] using hge
                omega
              obtain ⟨jb, hjb⟩ : ∃ jb : BitVec 64, BitVec.ofNat 64 (mI - nv) = jb := ⟨_, rfl⟩
              have hjbn : jb.toNat = mI - nv := by rw [← hjb, BitVec.toNat_ofNat]; omega
              refine wpS_set_rsi (a := jb) ?_ ?_
              · show mb - s1.regs.rax.toBitVec = jb
                apply BitVec.eq_of_toNat_eq
                rw [hjbn, BitVec.toNat_sub, hmbn, hax1']; omega
              xstep 2
              ·
                rename_i hge2
                have hge2' : ws.length ≤ mI - nv := by
                  have : ¬ jb.toNat < l.w16.toNat := by simpa [BitVec.ult] using hge2
                  omega
                refine acc_exit W K L hk H y R ra t σ x φ m P cur ws v f s hC0 hbx hlcur h13 hlv hlws
                  (nl_acc hwf2 hvv hnl hlive' ?_) φ4 hφ4 l1 hl16 hl24 hl32 _ (by rfl) (by rfl) (by rfl) (by rfl)
                  (by rfl) (by rfl) (by rfl) (by rfl) (by exact hkept) _ ?_
                · intro H' cn' us' _ _ _ _ _ _ hA hc hf _ hnv' _ hj
                  rw [hHf] at hA; cases hA; rw [hvH] at hc; cases hc; rw [hfv] at hf; cases hf
                  rw [hnv] at hnv'; cases hnv'; rw [hs_size] at hj; omega
                · intro mm2 hmm2
                  rw [← hsp]
                  simp only [Fr, LocCells, KCells, StoreCells2, l1]
                  rw [← hbp, ← h15', ← h14', hEC]
                  xsep hmm2
              · rename_i hlt2
                have hj : mI - nv < ws.length := by
                  have : jb.toNat < l.w16.toNat := by simpa [BitVec.ult] using hlt2
                  omega
                have hv32 : v < 2 ^ 32 := hlv.lt32 hrep.1.wf
                have h13' : s.regs.r13.toBitVec = s.regs.rsp.toBitVec := h13.trans hsp.symm
                have hmod1 := nl_pre (fe := y.fe) (e := y.e) (k := K y.fe f y.e) (d := y.a.d) hwf2 hvv hnl hlive'
                  hHf hvH hfv hus' hnv hge' (by rw [hs_size]; exact hj)
                xrun hk
                wcallK2 H.mkn with (⟨y.S, y.B, y.fe, x, σ, φ4, y.e, y.lo, y.lim,
                  ⟨v, s.regs.rsp.toBitVec, ws, 0, mI - nv + 1⟩⟩ : KArgs (KView.withEnv W) MA) (frame := F3)
                case hmem =>
                  simp only [KAt, MA.xcells, Buf, KCells, StoreCells2]
                  rw [← h15', ← h14', hEC]
                  xent
                case h14 => exact h14'
                case h15 => exact h15'
                case hregs =>
                  refine ⟨Whnf.zext32 hl32 hv32, h13', rfl, ?_, Nat.zero_le _, ?_, ?_, hlv, hlws⟩
                  · show (jb + 1#64).toNat = mI - nv + 1
                    rw [BitVec.toNat_add, hjbn, BitVec.toNat_ofNat]; omega
                  · show mI - nv + 1 ≤ ws.length
                    omega
                  · show s.regs.rsp.toBitVec.toNat + 4 * ws.length < 2 ^ 64
                    have := (pk t P).isLt
                    have := bufSz_ge ws.length
                    omega
                case hrep => exact hrep
                case hn => show φ4 ≤ fuelTop; omega
                case htop => show φ4 ≤ fuelTop; omega
                case hlo => exact hslack
                case hneed =>
                  show y.lo.toNat + N.nm + 8 ≤ s.regs.rsp.toBitVec.toNat
                  have h1 := H.hnm
                  have h2 : y.lo.toNat + cStackSlack ≤ y.lim.toNat := hslack
                  have h3 : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat + 120 := hlim
                  omega
                case hacc => exact hacc
                case hxacc =>
                  show RdOK s.regs.rsp.toBitVec (4 * ws.length)
                  have := bufSz_ge ws.length
                  exact stack_rd harea (by omega) (by omega)
                case harea => exact harea8
                case hal => exact hal
                case hdf => first | rfl | exact hdf
                case hend =>
                  intro ra' a' s' hg' hm'
                  exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
                case hret =>
                  intro s5 fa σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
                  obtain ⟨hr5, hl5⟩ := hres5
                  have hr5' : s5.regs.rax.toBitVec.toNat = fa := hr5
                  simp only [KAt, MA.xcells]
                  have hx5e : x5.env = x.env := hgeo5.2.2.1
                  simp only [KCells, StoreCells2, KnotWords, LimitCell]
                  rw [hx5e, ← h15', ← h14', hEC]
                  xstep 3
                  refine wpS_set_rax (a := mb) ?_ ?_
                  · show BitVec.setWidth 64 (BitVec.setWidth 32 (ews.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64)) = _
                    rw [hix3, lo32_fld, hmI', hmb]
                  xstep 3
                  have hmb1 : (mb + 1#64).toNat = mI + 1 := by
                    rw [BitVec.toNat_add, hmbn, BitVec.toNat_ofNat]; omega
                  obtain ⟨zb, hzb⟩ : ∃ zb : BitVec 64, BitVec.ofNat 64 (bufSz (mI + 1)) = zb := ⟨_, rfl⟩
                  have hzbn : zb.toNat = bufSz (mI + 1) := by
                    rw [← hzb, BitVec.toNat_ofNat]; unfold bufSz; omega
                  refine wpS_set_rcx (a := zb) ?_ ?_
                  · show (mb + 1#64) * 4#64 + 15#64 &&& 18446744073709551600#64 = zb
                    have e : (18446744073709551600#64 : BitVec 64) = BitVec.ofInt 64 (-16) := by decide
                    rw [e, ← hzb]; exact bufSz_bv (by omega) hmb1
                  xrun hk
                  · xend
                    exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept
                      (end_any hm (by xent))
                  · xend
                    exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept
                      (end_any hm (by xent))
                  rename_i hr1 hr2
                  have hr1' : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
                    have : ¬ s.regs.rsp.toBitVec.toNat < y.lim.toNat := by simpa [BitVec.ult] using hr1
                    omega
                  have hr2' : bufSz (mI + 1) ≤ s.regs.rsp.toBitVec.toNat - y.lim.toNat := by
                    have : ¬ (s.regs.rsp.toBitVec - y.lim).toNat < zb.toNat := by simpa [BitVec.ult] using hr2
                    rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hr1')] at this
                    omega
                  have hzb4 := bufSz_ge (mI + 1)
                  have hBn : (s.regs.rsp.toBitVec - zb).toNat = s.regs.rsp.toBitVec.toNat - bufSz (mI + 1) := by
                    rw [BitVec.toNat_sub, hzbn]; have := s.regs.rsp.toBitVec.isLt; omega
                  have hfa32 : fa < 2 ^ 32 := hl5.lt32 hrep5.1.wf
                  have hwf5 : σ5.store.WF := hrep5.1.wf
                  have hmar := mar_spec (args := hs ws) (j := mI - nv + 1) _ 0 σ σ5 v fa rfl
                    (by rw [hs_size]; omega) hwf2 hlive' hlv hm5
                  have hna5 : Red.numArgsS σ5.store fa 0 = some (mI + 1) := by
                    rw [hmar.2.2.2.2.1 nv hnv]; congr 1; omega
                  refine wpS_open_words (B := s.regs.rsp.toBitVec - zb) (k := mI + 1) (F := ?Fo) ?heo (by omega) ?ho
                  case heo =>
                    rw [memRegion_split_below (lo := y.lo) (r := s.regs.rsp.toBitVec) (n := bufSz (mI + 1)) (by omega),
                      hzb]
                    have e := memRegion_split (s.regs.rsp.toBitVec - zb) (4 * (mI + 1))
                      (bufSz (mI + 1) - 4 * (mI + 1)) (by omega)
                    rw [show 4 * (mI + 1) + (bufSz (mI + 1) - 4 * (mI + 1)) = bufSz (mI + 1) by omega] at e
                    rw [e, show s.regs.rsp.toBitVec.toNat - bufSz (mI + 1) - y.lo.toNat =
                      (s.regs.rsp.toBitVec - zb).toNat - y.lo.toNat by omega]
                    xent
                  intro old hold
                  refine wpS_callSpineFill (KView.withEnv W) (F := ?F4) (by xtgt) H.sf y x5 σ5 φ5 emp fa
                    (s.regs.rsp.toBitVec - zb) (mI + 1) old ?hmem4 h14' h15' ?hrdi4 rfl ?hrdx4 hl5 hna5 hold
                    (by omega) ?hwr4 hrep5 (hacc.of_geom hgeo5) ?harea4 ?hlo84 ?hal4 ?hdf4 ?hret4
                  case hmem4 =>
                    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell]
                    rw [← h15', ← h14', hx5e, hEC]
                    xent
                  case hrdi4 =>
                    show (BitVec.setWidth 64 (BitVec.setWidth 32 s5.regs.rax.toBitVec)).toNat = fa
                    exact Whnf.zext32 hr5' hfa32
                  case hrdx4 =>
                    show (BitVec.setWidth 64 (BitVec.setWidth 32 (ews.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64)) +
                      1#64).toNat = mI + 1
                    rw [hix3, lo32_fld, hmI', hmb, hmb1]
                  case hwr4 => exact wr_in harea (by omega) (by omega)
                  case harea4 =>
                    show StackArea y.lo (s.regs.rsp.toBitVec - zb - 8#64)
                    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
                  case hlo84 => show y.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - zb).toNat; omega
                  case hal4 =>
                    show (s.regs.rsp.toBitVec - zb).toNat % 16 = 0
                    rw [hBn]; unfold bufSz; omega
                  case hdf4 => first | rfl | exact hdf
                  case hret4 =>
                    intro s6 args hargs
                    obtain ⟨jn, hjn, hlen, hlvA⟩ := spine_args hwf5 fa [] args hargs (by simp)
                    rw [hna5] at hjn
                    cases hjn
                    simp only [List.length_nil, Nat.add_zero] at hlen
                    have hA32 : ∀ a ∈ args, a < 2 ^ 32 := fun a ha => (hlvA a ha).lt32 hwf5
                    have hcs : (args.map (BitVec.ofNat 32)).map BitVec.toNat = args := by
                      rw [List.map_map]
                      refine (List.map_congr_left ?_).trans (List.map_id args)
                      intro a ha
                      simp only [Function.comp_apply, id_eq, BitVec.toNat_ofNat]
                      exact Nat.mod_eq_of_lt (hA32 a ha)
                    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell]
                    rw [← h15', ← h14', hx5e, hEC]
                    xrun hk
                    have henv5 : EnvOKW y.fe σ5.store x5.img x5.env := hrep5.2.2.1
                    have hfv5 : y.fe.findV σ5.store cn = some (.recInfo cv mI rP isK rules) := by
                      rw [ConLecheX86.F2.Prove.Env.findV_stable henv.rep henv5.rep cn]; exact hfv
                    have hcrec : CRecAt x.env (.recInfo cv mI rP isK rules) (base + ob * 8#64) base := by
                      rw [← hrax, ← hrdx]; exact hfa
                    have hna32 : mI + 1 < 2 ^ 32 := by
                      have h1 := numArgsS_le fa _ hna5
                      have h2 := hfa32
                      simp only [Handle] at h1 h2
                      omega
                    xcallKX2 (H.ir f hbelow) with (⟨y.S, y.B, y.fe, x5, σ5, φ5, y.e, y.lo, y.lim,
                      ⟨base + ob * 8#64, base, us, cv, mI, rP, isK, rules, s.regs.rsp.toBitVec - zb,
                        args.map (BitVec.ofNat 32), y.a.d⟩⟩ : KArgs (KView.withEnv W) IR) (frame := F6)
                    case hmem =>
                      simp only [KAt, IR.xcells, KCells, StoreCells2, KnotWords, LimitCell]
                      rw [← h15', ← h14', hx5e, hEC]
                      xent
                    case h14 => exact h14'
                    case h15 => exact h15'
                    case hregs =>
                      refine ⟨rfl, rfl, hubn, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (ews.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64)) +
                          1#64).toNat = (args.map (BitVec.ofNat 32)).length
                        rw [hix3, lo32_fld, hmI', hmb, hmb1, List.length_map, hlen]
                      · show (BitVec.ofNat 64 y.a.d).toNat = y.a.d
                        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd
                      · exact lsLen_ext hext5 hus'
                      · show mI + 1 ≤ (args.map (BitVec.ofNat 32)).length
                        rw [List.length_map, hlen]; exact Nat.le_refl _
                      · show (s.regs.rsp.toBitVec - zb).toNat + 4 * (args.map (BitVec.ofNat 32)).length < 2 ^ 64
                        rw [List.length_map, hlen]; have := (pk t P).isLt; have := bufSz_ge ws.length; omega
                      · intro w hw
                        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hA32 a ha)]
                        exact hlvA a ha
                      · show (s.regs.rsp.toBitVec - zb).toNat % 4 = 0
                        rw [hBn]; unfold bufSz; omega
                      · show (args.map (BitVec.ofNat 32)).length < 2 ^ 32
                        rw [List.length_map, hlen]; exact hna32
                      · exact henv5.types.find hfv5
                      · intro rl hrl
                        exact IsNameN.ext hext5 (henv.names cn _ hfv rl hrl)
                      · exact (henv5.lives.find hfv5).1
                      · exact (henv5.lives.find hfv5).2.2
                    case hxi =>
                      show CRecAt x5.env _ _ _
                      rw [hx5e]; exact hcrec
                    case hrep => exact hrep5
                    case hn => show φ5 ≤ f; have : φ5 ≤ φ4 := hφ5; omega
                    case htop => show φ5 ≤ fuelTop; have : φ5 ≤ φ4 := hφ5; omega
                    case hlo => exact hslack
                    case hneed =>
                      show y.lo.toNat + N.ni + 8 ≤ (s.regs.rsp.toBitVec - zb).toNat
                      have h1 := H.hni
                      have h2 : y.lo.toNat + cStackSlack ≤ y.lim.toNat := hslack
                      omega
                    case hacc => exact hacc.of_geom hgeo5
                    case hxacc =>
                      show RdOK (s.regs.rsp.toBitVec - zb) (4 * (args.map (BitVec.ofNat 32)).length)
                      rw [List.length_map, hlen]
                      exact stack_rd harea (by omega) (by omega)
                    case harea =>
                      show StackArea y.lo (s.regs.rsp.toBitVec - zb - 8#64)
                      refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
                    case hal =>
                      show (s.regs.rsp.toBitVec - zb).toNat % 16 = 0
                      rw [hBn]; unfold bufSz; omega
                    case hdf => first | rfl | exact hdf
                    case hend =>
                      intro ra' a' s' hg' hm'
                      exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
                    case hret =>
                      intro s7 r7 σ7 x7 φ7 hm7 hres7 hrep7 hgeo7 hext7 hφ7 hext7_pk
                      have hm7' : iotaRecHF2 y.fe y.e (K y.fe f y.e) y.a.d cv.name us cv mI rP isK rules
                          ((args.map (BitVec.ofNat 32)).map BitVec.toNat).toArray σ5 = .ok (r7, σ7) := hm7
                      rw [hcs, hname] at hm7'
                      have hext57 : σ5.store.Ext σ7.store := hext7
                      have hext57_pk := hext7_pk
                      have hext07 : σ.store.Ext σ7.store := (show σ.store.Ext σ5.store from hext5).trans hext57
                      have hext07_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans (show σ.store.Ext σ5.store from hext5) hext57 hext5_pk hext57_pk
                      have hgeo07 : KGeom (KView.withEnv W) x x7 := (show KGeom _ x x5 from hgeo5).trans hgeo7
                      have hφ7' : φ7 ≤ φ5 := hφ7
                      have hφ5' : φ5 ≤ φ4 := hφ5
                      have hwf7 : σ7.store.WF := hrep7.1.wf
                      have hwf72 : σ7.store.WF2 := hrep7.1.wf2
                      refine wpS_free_buf (lo := y.lo) (A := s.regs.rsp.toBitVec) (B := s.regs.rsp.toBitVec - zb)
                        (cs := args.map (BitVec.ofNat 32)) (n := bufSz (mI + 1)) (F := ?F7) ?he7 (by rw [hzb])
                        (by omega) (by omega) (by rw [List.length_map, hlen]; exact hzb4) ?h7
                      case he7 =>
                        simp only [KAt, IR.xcells, List.length_map, hlen]
                        xent
                      xstep 1
                      refine wpS_set_rsp (a := s.regs.rsp.toBitVec) ?_ ?_
                      · show _ = s.regs.rsp.toBitVec
                        first
                          | exact BitVec.sub_add_cancel _ _
                          | (rw [BitVec.add_comm]; exact BitVec.sub_add_cancel _ _)
                      cases r7 with
                      | none =>
                        have hr0 : s7.regs.rax.toBitVec.toNat = 0 := hres7
                        have hlws7 : ∀ w ∈ ws, LiveE σ7.store w.toNat := fun w hw => (hlws w hw).ext hext07
                        xrun hk
                        · rename_i hnz7
                          exfalso
                          have e0 : s7.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr0]; rfl)
                          rw [e0] at hnz7
                          simp at hnz7
                        ·
                          have hlive7 : ∀ a ∈ (hs ws).toList, LiveE' σ7.store a := fun a ha => LiveE.ext hext07 (hlive' a ha)
                          have hfa7 : LiveE' σ7.store fa := LiveE.ext hext57 hl5
                          have hH7 : Red.appFnS σ7.store fa = some hH := appFnS_ext hext57 _ _ (hmar.2.2.2.1 hH hHf)
                          have hHv7 := viewE_ext hext07 hvH
                          have hf7 : y.fe.findV σ7.store cn = some (.recInfo cv mI rP isK rules) := by
                            rw [ConLecheX86.F2.Prove.Env.findV_stable henv.rep hrep7.2.2.1.rep cn]; exact hfv
                          have hna7 := numArgsS_ext hext57 _ _ _ hna5
                          have hnl7 : ∀ ty b, σ7.store.viewE? fa ≠ some (.lam ty b) := by
                            obtain ⟨a1, b1, hab⟩ := hmar.2.2.2.2.2.2 (by omega)
                            have hab7 := viewE_ext hext57 hab
                            intro ty b h
                            rw [hab7] at h
                            cases h
                          have hpost := nl_post (fe := y.fe) (e := y.e) (k := K y.fe f y.e) (d := y.a.d)
                            (i := mI - nv + 1) (args := hs ws) hwf72 hlive7 hfa7 hH7 hHv7 hf7 hna7 hnl7
                          wcallK2 H.mkn with (⟨y.S, y.B, y.fe, x7, σ7, φ7, y.e, y.lo, y.lim,
                            ⟨fa, s.regs.rsp.toBitVec, ws, mI - nv + 1, ws.length⟩⟩ :
                              KArgs (KView.withEnv W) MA) (frame := F8n)
                          case hmem =>
                            simp only [KAt, MA.xcells]
                            xent
                          case h14 => exact h14'
                          case h15 => exact h15'
                          case hregs =>
                            refine ⟨Whnf.zext32 hr5' hfa32, h13', ?_, hl16, (show mI - nv + 1 ≤ ws.length by omega), Nat.le_refl _, ?_, (LiveE.ext hext57 hl5), hlws7⟩
                            · show (jb + 1#64).toNat = mI - nv + 1
                              rw [BitVec.toNat_add, hjbn, BitVec.toNat_ofNat]; omega
                            · show s.regs.rsp.toBitVec.toNat + 4 * ws.length < 2 ^ 64
                              have := (pk t P).isLt
                              have := bufSz_ge ws.length
                              omega
                          case hrep => exact hrep7
                          case hn => show φ7 ≤ fuelTop; omega
                          case htop => show φ7 ≤ fuelTop; omega
                          case hlo => exact hslack
                          case hneed =>
                            show y.lo.toNat + N.nm + 8 ≤ s.regs.rsp.toBitVec.toNat
                            have h1 := H.hnm
                            have h2 : y.lo.toNat + cStackSlack ≤ y.lim.toNat := hslack
                            have h3 : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat + 120 := hlim
                            omega
                          case hacc => exact hacc.of_geom hgeo07
                          case hxacc =>
                            show RdOK s.regs.rsp.toBitVec (4 * ws.length)
                            have := bufSz_ge ws.length
                            exact stack_rd harea (by omega) (by omega)
                          case harea => exact harea8
                          case hal => exact hal
                          case hdf => first | rfl | exact hdf
                          case hend =>
                            intro ra' a' s' hg' hm'
                            exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
                          case hret =>
                            intro s8 r σ8 x8 φ8 hm8 hres8 hrep8 hgeo8 hext8 hφ8 hext8_pk
                            obtain ⟨hr8, hl8⟩ := hres8
                            have hr8' : s8.regs.rax.toBitVec.toNat = r := hr8
                            have hφ8' : φ8 ≤ φ := by have : φ8 ≤ φ7 := hφ8; omega
                            have hext08 : σ.store.Ext σ8.store := hext07.trans hext8
                            have hext08_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext07 hext8 hext07_pk hext8_pk
                            have hgeo08 : KGeom (KView.withEnv W) x x8 := hgeo07.trans hgeo8
                            have hm8' : Red.mkAppRangeF2 fa (hs ws) (mI - nv + 1) (hs ws).size σ7 = .ok (r, σ8) := by
                              rw [hs_size]; exact hm8
                            have hmodel := nl_none_run (L := L) (c := y.a.f) (m := m) (P := P) (cur := cur) hmod1 hm5 hargs hm7'
                              hpost hm8'
                            have hrsp' : l.w24 + s.regs.rsp.toBitVec = pk t P := by
                              apply BitVec.eq_of_toNat_eq
                              rw [BitVec.toNat_add, hl24]; have := (pk t P).isLt; omega
                            have h4 := bufSz_ge ws.length
                            simp only [KAt, MA.xcells]
                            xrun hk
                            xcut (.donek σ8 x8 φ8 P cur r)
                            · refine ⟨f, com_next W K hC0 hrsp' rfl h12 rfl rfl rfl (by exact hkept) (by omega) (by omega)
                                (Nat.le_refl _) hP120 hφ8' hmodel hrep8 hgeo08 hext08 hext08_pk (fun p hp => (hPl p hp).ext hext08)
                                hcP, hbx, hr8', hlcur.ext hext08, hl8⟩
                            · refine ⟨⟨l.w16, l.w24, s5.regs.rax.toBitVec, base + ob * 8#64, base, jb, ub, zb⟩, ?_⟩
                              have hbuf : (ConLecheX86.Prove.Store.pointsToWords32 s.regs.rsp.toBitVec ws ∗
                                  memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * ws.length))
                                    (bufSz ws.length - 4 * ws.length)) ⊢ memRegion s.regs.rsp.toBitVec (bufSz ws.length) :=
                                buf_region h4 (by have := (pk t P).isLt; omega)
                              have hm2 := sat_swap hm (by xent) hbuf
                              rw [memRegion_split_below (n := bufSz ws.length) (by omega), ← hsp,
                                show (pk t P).toNat - bufSz ws.length - y.lo.toNat =
                                  s.regs.rsp.toBitVec.toNat - y.lo.toNat by omega]
                              simp only [Fr, LocCells]
                              rw [← hbp]
                              xsep hm2
                            · show φ8 * 2 ^ 66 + (2 ^ 64 + 2) < φ * 2 ^ 66 + (2 ^ 64 + 4)
                              omega
                      | some e2 =>
                        obtain ⟨hr7, hl7⟩ := hres7
                        have hr7' : s7.regs.rax.toBitVec.toNat = e2 := hr7
                        have he32 : e2 < 2 ^ 32 := hl7.lt32 hwf7
                        have hlws7 : ∀ w ∈ ws, LiveE σ7.store w.toNat := fun w hw => (hlws w hw).ext hext07
                        xrun hk
                        ·
                          wcallK2 H.mkn with (⟨y.S, y.B, y.fe, x7, σ7, φ7, y.e, y.lo, y.lim,
                            ⟨e2, s.regs.rsp.toBitVec, ws, mI - nv + 1, ws.length⟩⟩ :
                              KArgs (KView.withEnv W) MA) (frame := F8s)
                          case hmem =>
                            simp only [KAt, MA.xcells]
                            xent
                          case h14 => exact h14'
                          case h15 => exact h15'
                          case hregs =>
                            refine ⟨Whnf.zext32 hr7' he32, h13', ?_, hl16, (show mI - nv + 1 ≤ ws.length by omega), Nat.le_refl _, ?_, hl7, hlws7⟩
                            · show (jb + 1#64).toNat = mI - nv + 1
                              rw [BitVec.toNat_add, hjbn, BitVec.toNat_ofNat]; omega
                            · show s.regs.rsp.toBitVec.toNat + 4 * ws.length < 2 ^ 64
                              have := (pk t P).isLt
                              have := bufSz_ge ws.length
                              omega
                          case hrep => exact hrep7
                          case hn => show φ7 ≤ fuelTop; omega
                          case htop => show φ7 ≤ fuelTop; omega
                          case hlo => exact hslack
                          case hneed =>
                            show y.lo.toNat + N.nm + 8 ≤ s.regs.rsp.toBitVec.toNat
                            have h1 := H.hnm
                            have h2 : y.lo.toNat + cStackSlack ≤ y.lim.toNat := hslack
                            have h3 : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat + 120 := hlim
                            omega
                          case hacc => exact hacc.of_geom hgeo07
                          case hxacc =>
                            show RdOK s.regs.rsp.toBitVec (4 * ws.length)
                            have := bufSz_ge ws.length
                            exact stack_rd harea (by omega) (by omega)
                          case harea => exact harea8
                          case hal => exact hal
                          case hdf => first | rfl | exact hdf
                          case hend =>
                            intro ra' a' s' hg' hm'
                            exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
                          case hret =>
                            intro s8 r σ8 x8 φ8 hm8 hres8 hrep8 hgeo8 hext8 hφ8 hext8_pk
                            obtain ⟨hr8, hl8⟩ := hres8
                            have hr8' : s8.regs.rax.toBitVec.toNat = r := hr8
                            have hφ8' : φ8 ≤ φ := by have : φ8 ≤ φ7 := hφ8; omega
                            have hext08 : σ.store.Ext σ8.store := hext07.trans hext8
                            have hext08_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext07 hext8 hext07_pk hext8_pk
                            have hgeo08 : KGeom (KView.withEnv W) x x8 := hgeo07.trans hgeo8
                            have hm8' : Red.mkAppRangeF2 e2 (hs ws) (mI - nv + 1) (hs ws).size σ7 = .ok (r, σ8) := by
                              rw [hs_size]; exact hm8
                            have hmodel := nl_some_run (L := L) (c := y.a.f) (m := m) (P := P) (cur := cur) hmod1 hm5 hargs hm7'
                              hm8'
                            have hrsp' : l.w24 + s.regs.rsp.toBitVec = pk t P := by
                              apply BitVec.eq_of_toNat_eq
                              rw [BitVec.toNat_add, hl24]; have := (pk t P).isLt; omega
                            have h4 := bufSz_ge ws.length
                            simp only [KAt, MA.xcells]
                            xrun hk
                            xcut (.contk σ8 x8 φ8 m P cur r)
                            · refine ⟨f, com_next W K hC0 hrsp' rfl h12 rfl rfl rfl (by exact hkept) (by omega) (by omega)
                                (Nat.le_refl _) hP120 hφ8' hmodel hrep8 hgeo08 hext08 hext08_pk (fun p hp => (hPl p hp).ext hext08)
                                hcP, hbx, hr8', hlcur.ext hext08, hl8, by omega⟩
                            · refine ⟨⟨l.w16, l.w24, s5.regs.rax.toBitVec, base + ob * 8#64, base, jb, ub, zb⟩, ?_⟩
                              have hbuf : (ConLecheX86.Prove.Store.pointsToWords32 s.regs.rsp.toBitVec ws ∗
                                  memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * ws.length))
                                    (bufSz ws.length - 4 * ws.length)) ⊢ memRegion s.regs.rsp.toBitVec (bufSz ws.length) :=
                                buf_region h4 (by have := (pk t P).isLt; omega)
                              have hm2 := sat_swap hm (by xent) hbuf
                              rw [memRegion_split_below (n := bufSz ws.length) (by omega), ← hsp,
                                show (pk t P).toNat - bufSz ws.length - y.lo.toNat =
                                  s.regs.rsp.toBitVec.toNat - y.lo.toNat by omega]
                              simp only [Fr, LocCells]
                              rw [← hbp]
                              xsep hm2
                            · show φ8 * 2 ^ 66 + (2 ^ 64 + 3) < φ * 2 ^ 66 + (2 ^ 64 + 4)
                              omega
                        · rename_i hz7
                          exfalso
                          obtain ⟨vv2, hvv2⟩ := Option.isSome_iff_exists.1 hl7
                          have h1 := (handle_bounds hwf7 (ConLecheX86.Link.node?_of_viewE hvv2)).1
                          have : s7.regs.rax.toBitVec.toNat = 0 := by rw [hz7]; rfl
                          simp only [Handle] at h1
                          omega
      rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.env =
        EnvCells s.regs.r14.toBitVec x.env from rfl]
      simp only [EnvCells]
      have hid := fun (_ : Unit) => (⟨H, hd, hl16, hl24, hl32, hm, hbx, hlcur, hφm, h13, hws1, hlv, hlws, hvv, hnl,
        hal8, hslack, hlimt, hφtop, hsp, hbp, h14, h15, hkept, hal, hlim, hspk, hP120, hbelow, hC0, hφn, hφ1, hrep,
        hacc, hwf2, hlive', hpkN, h14', h15', hslk, hsA, hA, hlo8, harea8, hnv, hHf, hax1, hdx1, hH32, hax1', hft,
        heq, hvH, hup, hnmv, hcn32, hLl, hus32, henv, hefb⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear H hd hl16 hl24 hl32 hm hb hbx hlcur hφm hdi h13 hws1 hlv hlws hvv hnl hS hB hal8 harea hslack hlimt
        hφtop hsp hbp h12 h14 h15 hdf hkept hal hlim hspk hP120 hbelow hC0 hφn hφ1 hmod hrep hgeo hext hacc hPl hcP
        hwf hwf2 hlive' hpkN h14' h15' hslk hsA hA hlo8 harea8 hnv hHf hax1 hdx1 hlH hH32 hax1' hft heq hvH htagH
        hfH hup hc4 hpk hnmv hL hcn32 hLw hLl hus32 hpk0 hpk1 hu8 henv heacc hefb
      xrun hk stops ["whnf_core__ef_b_k"]
      all_goals (refine match hid () with
        | ⟨H, hd, hl16, hl24, hl32, hm, hbx, hlcur, hφm, h13, hws1, hlv, hlws, hvv, hnl, hal8, hslack, hlimt, hφtop,
          hsp, hbp, h14, h15, hkept, hal, hlim, hspk, hP120, hbelow, hC0, hφn, hφ1, hrep, hacc, hwf2, hlive', hpkN,
          h14', h15', hslk, hsA, hA, hlo8, harea8, hnv, hHf, hax1, hdx1, hH32, hax1', hft, heq, hvH, hup, hnmv,
          hcn32, hLl, hus32, henv, hefb⟩ => ?_; clear hid)
      rotate_left
      ·
        refine wpS_callEnvFind W
          (F := Fr L.r ra t y.a.d y.a.f l1 P ∗ Buf s.regs.rsp.toBitVec ws (bufSz ws.length) ∗ R) (by xtgt) H.ef y x σ φ emp cn ?hmem2 h14' h15' hrdi1 ⟨nmv, hnmv⟩ hrep
          (by omega) hacc harea8 hlo8 hal rfl ?hret2 ?hend2
        case hmem2 =>
          simp only [KAt, KCells, StoreCells2, Fr, LocCells, l1]
          rw [← hbp, ← h15', ← h14', show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.env =
            EnvCells s.regs.r14.toBitVec x.env from rfl]
          simp only [EnvCells]
          xent
        case hend2 =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
        case hret2 =>
          intro s4 φ4 hφ4 hfa hdi4 h94 h104 h114
          unfold FindAns at hfa
          cases hfv : y.fe.findV σ.store cn with
          | none =>
            simp only [KAt, KCells, StoreCells2, Fr, LocCells, l1]
            rw [← hbp, ← h15', ← h14']
            rw [hfv] at hfa
            obtain ⟨hax4, hdx4⟩ := hfa
            refine wpS_set_rax_rdx hax4 hdx4 ?_
            xrun hk stops ["whnf_core__acc"]
            refine acc_exit W K L hk H y R ra t σ x φ m P cur ws v f s hC0 hbx hlcur h13 hlv hlws
              (nl_acc hwf2 hvv hnl hlive' ?_) φ4 hφ4 l1 hl16 hl24 hl32 _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
              (by rfl) (by rfl) (by rfl) (by exact hkept) _ ?_
            · intro H' cn' us' _ _ _ _ _ _ hA hc hf _ _ _ _
              rw [hHf] at hA; cases hA; rw [hvH] at hc; cases hc; rw [hfv] at hf; cases hf
            · intro mm2 hmm2
              rw [← hsp]
              simp only [Fr, LocCells, KCells, StoreCells2, l1]
              rw [← hbp, ← h15', ← h14']
              xsep hmm2
          | some c =>
            rw [hfv] at hfa
            have hnz := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero henv.rep hfa
            xrun hk stops ["whnf_core__acc", "whnf_core__ef_b_k"]
            all_goals try (rename_i heq; exact absurd heq hnz)
            refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => ?imem2)
              (hefb _ φ4 c hφ4 hfv ?hcr ?b1 ?b2 ?b3 ?b4 ?b5 ?b6 ?b7 ?b8)
            case hcr => exact hfa
            case imem2 => exact hm
            all_goals rfl
      ·
        rename_i hnz0
        rw [hrdi1] at hnz0
        obtain ⟨c, hfv, hcr⟩ := ConLecheX86.Hand.Prove.Env.FindInline.crecAt henv.rep hnmv rfl hnz0
        refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => ?imem)
          (hefb _ φ c (Nat.le_refl _) hfv ?icr ?i1 ?i2 ?i3 ?i4 ?i5 ?i6 ?i7 ?i8)
        case icr =>
          simp only [hrdi1]
          exact hcr
        case imem =>
          simp only [KAt, KCells, StoreCells2, Fr, LocCells, l1]
          rw [← hbp, ← h15', ← h14', show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.env =
            EnvCells s.regs.r14.toBitVec x.env from rfl]
          simp only [EnvCells]
          xsep hm
        all_goals rfl

end ConLecheX86.F2.Prove.F7.WhnfCore
