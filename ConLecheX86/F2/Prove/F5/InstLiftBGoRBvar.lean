import ConLecheX86.Prove.F5.InstLiftGoRBvar
import ConLecheX86.F2.Prove.F5.InstLiftBGoRNotapp
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLiftB.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

/-! ## The walk's memo across `lift_loose` -/

/-- **The stamp was not passed by the generation** (`own ≤ gen'` after the call): the slots of kind 4 with the walk's stamp are
the slots they were. -/
theorem ig_loose_keep {P P' : BitVec 64 → BitVec 32 → Prop} {g : Gens} {ws ws' : List (BitVec 64)} {gen' : BitVec 32}
    (hm : MemoOK P ilKind g.own ws) (hs : ILStamps g ws) (hl : Walk.LiveKept ilKind g.walk ws gen' ws')
    (hs' : StampsLe gen' ws') (hge : gen'.ult g.own = false) (hPP : ∀ key res, P key res → P' key res) :
    MemoOK P' ilKind g.own ws' ∧ ILStamps ⟨gen', g.own⟩ ws' := by
  have h1 := hs.2.1
  refine ⟨Walk.MemoOK.keptBut hm hl.kept (fun h => ?_) hPP, hs', h1, ?_⟩
  · rw [h] at h1; simp at h1
  · simpa [BitVec.ult] using hge

/-- **The generation came round inside the call** (`gen' < own`): no slot of kind 4 carries the new generation, so the memo at
it is empty and the walk goes on with it as its stamp. -/
theorem ig_loose_lower {P : BitVec 64 → BitVec 32 → Prop} {g : Gens} {ws ws' : List (BitVec 64)} {gen' : BitVec 32}
    (hs : ILStamps g ws) (hl : Walk.LiveKept ilKind g.walk ws gen' ws') (hs' : StampsLe gen' ws')
    (hg : gen' = g.walk ∨ 1 ≤ gen'.toNat) (hlt : gen'.ult g.own = true) :
    MemoOK P ilKind gen' ws' ∧ ILStamps ⟨gen', gen'⟩ ws' := by
  have hlt' : gen'.toNat < g.own.toNat := by simpa [BitVec.ult] using hlt
  have h2 := hs.2.2
  have h1 : 1 ≤ gen'.toNat := by
    rcases hg with rfl | h
    · lia
    · exact h
  refine ⟨fun i hi hgi => ?_, hs', h1, Nat.le_refl _⟩
  exfalso
  have ha := (hl.live i hi hgi).1
  have hb := (hl.kept i hi (by rw [hgi]; intro h; rw [h] at h1; simp at h1)).1
  rw [ha, hgi] at hb
  rw [hb] at h2
  lia

/-! ## Helpers -/

/-- A stored variable's index has 16 bits. -/
theorem bvar_lt16 {st : Store} (hwf : st.WF) {h : Handle} {i : Nat} (hv : st.viewE? h = some (.bvar i)) : i < 2 ^ 16 := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hent⟩ := hn
  have hf := hwf.fits h ent he
  rw [hent] at hf
  simpa [Node.fits] using hf

/-- The kind-4 memo survives a run that keeps kind 4 live and grows the store. -/
theorem ig_memo_keep {vs : Array Handle} {st st' : Store} {gen gen' : BitVec 32} {ws ws' : List (BitVec 64)}
    (hm : MemoOK (ILiftP vs st) ilKind gen ws) (hl : LiveFrom ilKind gen ws gen' ws') (hwf : st.WF)
    (hvs : VsOK st vs) (hx : Ext st st') (hwf' : st'.WF) : MemoOK (ILiftP vs st') ilKind gen' ws' :=
  hm.liveFrom hl (fun _ _ h => h.mono hwf hvs hx hwf')

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_bvar {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftBCode.code_go k) (V : Tables2) (mk dd : Nat) (x : GoArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd) :
    (cuts V mk dd x R ra t).Region ((instLiftGoC V mk dd).Outcome dd x R ra t) .bvar := by
  xenter hk
  obtain ⟨⟨hF, hdi, hsi, hbx, hbp, h12⟩, j, hv⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩ := id hF
  obtain ⟨-, hvok, -, -, -, -, -, -, hwl, -, hmo, hsl, -, -⟩ := id hargs
  obtain ⟨-, hvacc, -, -⟩ := id hacc0
  obtain ⟨htop, hk32⟩ := htop
  have hj16 : j < 2 ^ 16 := bvar_lt16 hiok.wf hv
  obtain ⟨-, hfw, hnl, -⟩ := Walk.LiftGo.node_words hiok hv
  have hws : x.img.us.length ≤ 2 ^ 32 := hiok.arena.len ▸ hiok.wf2.cap_le
  have hnl' : t.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := hnl
  have hw2 : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by rw [hdi]; lia
  have hfw' : u64At x.img.us (t.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 j := hfw.1
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]; simp
  rw [← h14] at hacc
  rw [← h15] at hacc
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id hacc
  simp only [Mem0, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [ht, ← h14, ← h15]
  rw [← hdi] at hfw'
  have hrd := il_ret_rd (ht ▸ hstk : StackAt dd s.regs.rsp.toBitVec)
  simp only [cOf, satLbr] at hc
  have hc16 : t.regs.rsi.toBitVec.toNat < 2 ^ 16 := by lia
  have hlen64 : x.cs.length < 2 ^ 62 := by have := x.top.isLt; lia
  have hK : BitVec.setWidth 64 (BitVec.ofNat 32 x.cs.length) = BitVec.ofNat 64 x.cs.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  obtain ⟨K, hKd⟩ : ∃ K, K = BitVec.ofNat 32 x.cs.length := ⟨_, rfl⟩
  rw [← hKd] at hK ⊢
  as_aux_lemma =>
    xrun hk
    ·
      have hcj : t.regs.rsi.toBitVec.toNat ≤ j := by
        have h0 : BitVec.ult (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2)) s.regs.rsi.toBitVec = false := by assumption
        rw [hfw', hsi] at h0
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at h0
        rw [Nat.mod_eq_of_lt (by lia)] at h0
        exact h0
      have h1 : BitVec.ult (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rsi.toBitVec)
          (BitVec.setWidth 64 K) = true := by assumption
      rw [hK, hfw', hsi] at h1
      rw [hfw', hsi]
      have hjl : j - t.regs.rsi.toBitVec.toNat < x.cs.length := by
        simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_ofNat, decide_eq_true_eq] at h1
        rw [Nat.mod_eq_of_lt (a := j) (by lia), Nat.mod_eq_of_lt (a := x.cs.length) (by lia)] at h1
        lia
      have hr8 : x.top.toNat = (x.top - BitVec.ofNat 64 (4 * x.cs.length)).toNat + 4 * x.cs.length := by
        have := x.top.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      have hr9 : (-(BitVec.ofNat 64 j - t.regs.rsi.toBitVec)).toNat =
          (2 ^ 64 - (j - t.regs.rsi.toBitVec.toNat)) % 2 ^ 64 := by
        simp only [BitVec.toNat_neg, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      xrun hk
      have hjv : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; lia
      have hid := ig_neg_idx x.top (BitVec.ofNat 64 j) t.regs.rsi.toBitVec x.cs.length htop (by lia) (by lia)
      rw [hjv] at hid
      rw [hid]
      have hvs : j - cOf t < x.vs.size := by rw [GoArgs.vs, valsOf_size]; simp only [cOf]; lia
      have hval := il_bvar_val (vs := x.vs) (c := cOf t) hv (by simp only [cOf]; lia) hvs
      generalize hi : x.cs.length - 1 - (j - t.regs.rsi.toBitVec.toNat) = i
      have hiL : i < x.cs.length := by lia
      have hcell : x.cs.getD i 0#32 = x.cs[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
      rw [hcell]
      have hdec : (x.st.decodeE (x.cs[i]).toNat).isSome := hcs _ (List.getElem_mem _)
      have he32 : (BitVec.setWidth 64 x.cs[i]).toNat = (x.cs[i]).toNat := by
        have := (x.cs[i]).isLt
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]
      have hvj : x.vs[j - cOf t] = (x.cs[i]).toNat := by
        show (valsOf x.cs)[j - cOf t] = _
        rw [valsOf_get hvs]; subst hi; rfl
      rw [ig_pad_call _ (by lia) hd64]
      have hdd32 : dd - 32 + 16 = dd - 16 := by lia
      xcallHe (cal.loose (dd - 32)) with
        (⟨x.st, x.img, x.vi, x.ws, x.wbase, x.gen.walk, x.lim⟩ : Walk.LooseArgs V) (frame := F)
      case F => exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (((s.regs.r14.toBitVec + 484#64) ↦₃₂ x.gen.own) ∗ (((s.regs.r14.toBitVec + 472#64) ↦₆₄ x.top) ∗
          ((s.regs.r14.toBitVec + 480#64) ↦₃₂ K) ∗
          X86WP.Heap.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs) ∗ R))
      case hd => lia
      case hmem =>
        simp only [Walk.LiftLoose.liftLooseKC, Walk.LiftLoose.liftLooseC', Walk.liftLooseC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdd32]
        xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; rw [← ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hacc => exact ⟨hacc, by rw [h14]; exact hvacc, hwA⟩
      case hstk =>
        show StackAt (dd - 32 + 16) (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdd32]
        exact ig_call16 (by rw [show dd - 16 + 16 = dd by lia, ← ht]; exact hstk) (by lia)
      case hargs =>
        simp only [Walk.LiftLoose.liftLooseKC, Walk.LiftLoose.liftLooseC', Walk.liftLooseC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        have e1 : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by
          rw [← ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        refine ⟨⟨hiok, hvok, by rw [he32]; exact (BitVec.isLt _), by rw [he32]; exact hdec, hwl, hnw, hsl.1,
          hlim48, ?_⟩, ?_⟩
        · intro hl
          rw [e1] at hl ⊢
          lia
        ·
          rw [e1]
          lia
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans (t := t) hends h14 h15 hkept)
          (ig_any_absorb (ig_any_absorb (ig_any_absorb (ig_any_absorb hm')))) (SepProp.entails_refl _)))
      case hret =>
        intro s' _
        simp only [Walk.LiftLoose.liftLooseKC, Walk.LiftLoose.liftLooseC', Walk.liftLooseC]
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' => ig_wpS_openE fun gen' =>
          ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', hsl', hlv', hg'⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlv'
        rw [he32, liftLBW_eq_lwTop memoAlways hiok.wf hdec] at hrun
        obtain ⟨hwf', hX, -⟩ := lwTop_grows hiok.wf hdec hrun
        have hPP : ∀ key res, ILiftP x.vs x.st key res → ILiftP x.vs st' key res :=
          fun _ _ h => h.mono hiok.wf (il_vsOK hcs) hX hwf'
        have hl4 := hlv' ilKind (by decide) (by decide)
        simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
        xrun hk
        ·
          have hf := ig_loose_keep hmo hsl hl4 hsl' (by assumption) hPP
          xend
          refine il_go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [ht])
            rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
          rw [ht, ig_pad_call _ (by lia) hd64]
          refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
            (SepProp.sepConj_mono_left (il_post_of st' img' vi' ⟨gen', x.gen.own⟩ ws'
              ⟨by rw [hval, hvj]; simp only [cOf]; exact hrun, hok', hvok', by rw [← h14]; exact hvacc', hgr, hlen',
                hf.1, hf.2, fun k hk3 h3 _ => (hlv' k hk3 h3).live⟩)))) ?_
          rw [← h14, ← h15]
          rw [hdd32, hKd] at hm
          simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange] at hm ⊢
          xsep hm
        ·
          have hf := ig_loose_lower (P := ILiftP x.vs st') hsl hl4 hsl' hg' (by assumption)
          xend
          refine il_go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [ht])
            rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
          rw [ht, ig_pad_call _ (by lia) hd64]
          refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
            (SepProp.sepConj_mono_left (il_post_of st' img' vi' ⟨gen', gen'⟩ ws'
              ⟨by rw [hval, hvj]; simp only [cOf]; exact hrun, hok', hvok', by rw [← h14]; exact hvacc', hgr, hlen',
                hf.1, hf.2, fun k hk3 h3 _ => (hlv' k hk3 h3).live⟩)))) ?_
          rw [← h14, ← h15]
          rw [hdd32, hKd] at hm
          simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange] at hm ⊢
          xsep hm
    ·
      have h1 : (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2)).ult s.regs.rsi.toBitVec = true := by
        assumption
      rw [hfw', hsi] at h1
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h1
      rw [Nat.mod_eq_of_lt (by lia)] at h1
      have hself := il_bvar_self (vs := x.vs) (c := cOf t) hv h1
      xend
      refine il_go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [ht])
        hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
      rw [ht]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (il_post_of x.st x.img x.vi x.gen x.ws
          ⟨?_, hiok, hvok, hvacc, Grow2.refl _, hwl, hmo, hsl, fun k _ _ _ => LiveFrom.refl k x.gen.walk x.ws⟩)))) ?_
      · show ilw x.vs t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st =
          some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, x.st)
        rw [hdi]
        simp only [BitVec.toNat_setWidth]
        rw [Nat.mod_eq_of_lt hh32, Nat.mod_eq_of_lt (by lia)]
        exact hself
      · rw [← h14, ← h15]
        rw [hKd] at hm
        simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange]
        xsep hm
    ·
      have hcj : t.regs.rsi.toBitVec.toNat ≤ j := by
        have h0 : BitVec.ult (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2)) s.regs.rsi.toBitVec = false := by assumption
        rw [hfw', hsi] at h0
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at h0
        rw [Nat.mod_eq_of_lt (by lia)] at h0
        exact h0
      have h1 : BitVec.ult (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rsi.toBitVec)
          (BitVec.setWidth 64 K) = false := by assumption
      rw [hK, hfw', hsi] at h1
      rw [hK, hfw', hsi]
      have hge : x.cs.length ≤ j - cOf t := by
        simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at h1
        rw [Nat.mod_eq_of_lt (a := j) (by lia), Nat.mod_eq_of_lt (a := x.cs.length) (by lia)] at h1
        simp only [cOf]; lia
      have hrv : (BitVec.ofNat 64 j - BitVec.ofNat 64 x.cs.length).toNat = j - x.cs.length := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      have hlow := il_bvar_lower (vs := x.vs) (c := cOf t) hv (by simp only [cOf] at hge ⊢; lia)
        (by rw [GoArgs.vs, valsOf_size]; simp only [cOf] at hge ⊢; lia)
      rw [GoArgs.vs, valsOf_size] at hlow
      rw [ig_pad_call _ (by lia) hd64]
      xcallHe (cal.bvar.mono_room (d' := dd - 16) (by lia) (by lia)) with
        (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F2)
      case F2 => exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        ((ILCells s.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ (((s.regs.r14.toBitVec + 472#64) ↦₆₄ x.top) ∗
          ((s.regs.r14.toBitVec + 480#64) ↦₃₂ K) ∗
          X86WP.Heap.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs)) ∗ R))
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, ILCells,
          StoreCells2, HotCellsApp2, HotCells]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; rw [← ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hacc => exact ⟨hacc, by rw [h14]; exact hvacc, trivial⟩
      case hstk =>
        show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact ig_call16 (by rw [show dd - 16 + 16 = dd by lia, ← ht]; exact hstk) (by lia)
      case hargs => exact ⟨hiok, hvok, trivial⟩
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (il_go_end ⟨by rw [hends.1]; exact GiveUp.exhausted, hends.2.2.1.trans h14,
          hends.2.2.2.1.trans h15, hends.2.2.2.2.1, kept_trans hkept hends.2.2.2.2.2⟩
          (ig_any_absorb (ig_any_absorb (ig_any_absorb hm'))) (SepProp.entails_refl _)))
      case hret =>
        intro s' _
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hmk, hok', hvok', hvacc', hgr, -⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmk hvacc'
        rw [hrv] at hmk
        obtain ⟨hwf', hX, -⟩ := ConLecheX86.Link.mkBVar2_spec hiok.wf hmk
        xrun hk
        xend
        refine il_go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [ht])
          rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
        rw [ht, ig_pad_call _ (by lia) hd64]
        refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_left (il_post_of st' img' vi' x.gen x.ws
            ⟨by rw [hlow]; exact hmk, hok', hvok', by rw [← h14]; exact hvacc', hgr, hwl,
              ig_memo_keep hmo (LiveFrom.refl _ _ _) hiok.wf (il_vsOK hcs) hX hwf', hsl,
              fun k _ _ _ => LiveFrom.refl k x.gen.walk x.ws⟩)))) ?_
        rw [← h14, ← h15]
        rw [hKd] at hm
        simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.F5.InstLiftB.Go
