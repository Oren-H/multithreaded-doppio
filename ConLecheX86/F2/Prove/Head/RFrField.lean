import ConLecheX86.F2.Prove.Head.RFrFull
import ConLecheX86.F2.Prove.Head.RFrCopy

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- `NoteOK.step` at the slots of the area alone. -/
theorem NoteOK.slots {V : KView} {m : WMem V} {lo : Nat} {nt : BitVec 64} {A A' : Area} {st : Store} {k : V.Kept} (h : NoteOK m lo nt A st k)
    (hs : ∀ i, lo ≤ i → i < Area.nSlots → A'.h i = A.h i) : NoteOK m lo nt A' st k := fun e he hn => by
  obtain ⟨h0, n, As, h1, h2, h3, h4⟩ := h e he hn
  have hh : ∀ j, j < n → A'.h (e - 1 - j) = A.h (e - 1 - j) := fun j hj => hs _ (by omega) (by omega)
  have hb := hsBelow_congr (by omega) hh
  refine ⟨h0, n, As, h1, fun j hj => ?_, ?_, ?_⟩
  · rw [hh j hj]; exact h2 j hj
  · rw [hb]; exact h3
  · rw [hb]; exact h4

theorem Area.h_copy {A : Area} (hw : A.Wf) {i j k : Nat} (hi : i < Area.nSlots) (hk : k < Area.nSlots) (hne : i ≠ k) : (A.copy i j).h k = A.h k := by
  rw [← Area.copy_eq, Area.h_setP hk, Area.h_setH hw hi (Area.h_lt _ _), ite_eq_right hne]

/-- The slots from the copies' end on stay. -/
theorem Area.h_copyDown_wf {A : Area} (hw : A.Wf) {i j n : Nat} (hn : n ≤ i) (hi : i ≤ Area.nSlots) {k : Nat} (hk : i ≤ k) (hk2 : k < Area.nSlots) :
    (A.copyDown i j n).h k = A.h k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Area.copyDown_snoc, Area.h_copy (Area.wf_copyDown hw _ _ _) (by omega) hk2 (by omega), ih (by omega)]

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)} {lr : EnvV → Handle → Handle → Array Handle → RM Handle}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

def frS (s : MS) (p : Nat) : MS :=
  { s with
    A := s.A.copyDown s.sb (s.A.fSB s.mode) (s.A.fSB s.mode - s.A.fA s.mode), mode := s.A.fMode s.mode, t := s.A.rt p, L := s.A.rl p, e := Area.ix (s.A.rtop p)
    a := s.sb - (s.A.fSB s.mode - s.A.fA s.mode) }

/-- Its header. -/
def frGW (s : MS) (p : Nat) (w : HW) : HW :=
  { w with mode := BitVec.setWidth 64 (BitVec.ofNat 32 (s.A.r s.mode 0)), l := BitVec.setWidth 64 (BitVec.ofNat 32 (s.A.r p 3)) }

set_option maxHeartbeats 6400000 in
/-- **`wm_run__fr_go`.** -/
theorem fr_go_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y))
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (p : Nat) (q : MachineData)
    (hw : FWay L K C n y t b l g (pure (if g'.s.A.rl p = 0 then .disp else .ldisp, frS g'.s p)) g' q)
    (hlv : LiveE g'.σ.store (g'.s.A.rt p)) (hmd1 : 1 < g'.s.mode) (hfm : g'.s.A.fMode g'.s.mode ≠ 1)
    (hnt : NoteOK wm g'.s.sb g'.w.nt (frS g'.s p).A g'.σ.store g'.x.kept)
    (hbx : q.regs.rbx.toBitVec = BitVec.ofNat 64 (g'.s.A.rt p)) (h13 : q.regs.r13.toBitVec = slotAt b (frS g'.s p).a) (h12 : q.regs.r12.toBitVec = slotAt b (frS g'.s p).e)
    (hhw : HwOK (runP K C n y) b .pk g'.s g'.w) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__fr_go") q
      (SepProp.Satisfies (Mem y R ra t b { g' with s := frS g'.s p, w := frGW g'.s p g'.w })) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hA, hA2⟩ := hw.regs h
  obtain rfl := hw.rbp
  have hrl := Area.r_lt g'.s.A p 3
  have hhw' : ∀ l', l' ≠ .round → ¬ l'.looseC → HwOK (runP K C n y) q.regs.rbp.toBitVec l' (frS g'.s p) (frGW g'.s p g'.w) := fun l' hl' hlc => {
    d := hhw.d
    want := hhw.want
    sn := hhw.sn
    i := hhw.i
    mode := sw32 (Area.r_lt _ _ _)
    rk := ⟨fun e => absurd e hfm, fun _ => hhw.rk.2 (Nat.ne_of_gt hmd1)⟩
    sb := fun _ => hhw.sb (by simp)
    nx := fun _ => (hhw.nx (by simp)).trans (by simp only [frS, Area.copyDown_nx])
    c := fun _ => (hhw.c (by simp)).elim .inl (fun e => absurd e.1 (by simp [Lab.looseC]))
    u := fun _ => (hhw.u (by simp)).elim .inl (fun e => absurd e.1 (by simp))
    l := fun _ => by
      show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (g'.s.A.r p 3))) = BitVec.ofNat 32 (g'.s.A.r p 3)
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega }
  simp only [Mem, HwC, frGW] at hm0
  xgoto hk hm0
  xrun hk stops ["wm_run__disp", "wm_run__ldisp"]
  · rename_i hz
    have hz' : g'.s.A.rl p ≠ 0 := by
      intro e
      rw [show g'.s.A.r p 3 = 0 from e] at hz; exact absurd hz (by decide)
    refine exit_lab hkp hf h hm .ldisp rfl (fun m hm' => ⟨_, hw.did (s' := frS g'.s p) (w' := frGW g'.s p g'.w) ?_ hlv rfl rfl hw.df rfl rfl
      ⟨hbx, h13, h12, trivial⟩ (hhw' _ (by simp) (by simp [Lab.looseC])) hnt, ?_⟩)
    · rw [ite_eq_right hz']; rfl
    · simp only [Mem, HwC, frGW]; exact hm'
  · rename_i hz
    have hz' : g'.s.A.rl p = 0 := by
      have := congrArg BitVec.toNat hz
      rw [sw32 hrl, ofNat64_toNat hrl] at this; exact this
    refine exit_lab hkp hf h hm .disp rfl (fun m hm' => ⟨_, hw.did (s' := frS g'.s p) (w' := frGW g'.s p g'.w) ?_ hlv rfl rfl hw.df rfl rfl
      ⟨hbx, h13, h12, trivial⟩ (hhw' _ (by simp) (by simp [Lab.looseC])) hnt, ?_⟩)
    · rw [ite_eq_left hz']; rfl
    · simp only [Mem, HwC, frGW]; exact hm'

omit [XHost] in
/-- The field is built: it is no large term, or there is no room below. -/
theorem field_full {P : WmP} {s : MS} {σ : RState} {j : Nat} (h0 : s.A.h j = 0) (h1 : s.A.rh (s.A.p j) = 0)
    (h2 : bigField σ.store (s.A.rt (s.A.p j)) = false ∨ s.sb < s.A.fSB s.mode - s.A.fA s.mode) :
    rFrFieldF2 L P s j σ = (P.C.force s.A j >>= fun r => rFrBuiltF2 L P { s with A := r.2 } r.1) σ := by
  unfold rFrFieldF2
  rw [ite_eq_right (not_not_intro h0)]
  dsimp only
  rw [ite_eq_right (not_not_intro h1), getBind]
  rw [ite_eq_left]
  rcases h2 with h2 | h2
  · left; rw [h2]; rfl
  · right; exact h2

omit [XHost] in
/-- The field goes on unbuilt. -/
theorem field_go {P : WmP} {s : MS} {σ : RState} {j : Nat} (h0 : s.A.h j = 0) (h1 : s.A.rh (s.A.p j) = 0) (h2 : bigField σ.store (s.A.rt (s.A.p j)) = true)
    (h3 : ¬ s.sb < s.A.fSB s.mode - s.A.fA s.mode) :
    rFrFieldF2 L P s j σ = (pure (if s.A.rl (s.A.p j) = 0 then .disp else .ldisp, frS s (s.A.p j)) : RM Next) σ := by
  unfold rFrFieldF2
  rw [ite_eq_right (not_not_intro h0)]
  dsimp only
  rw [ite_eq_right (not_not_intro h1), getBind]
  rw [ite_eq_right]
  · rfl
  · rw [h2]; simp only [Bool.not_true, Bool.false_eq_true, false_or]; exact h3

omit [XHost] in
/-- A slot without a handle holds a record. -/
theorem slot_rec {fe : EnvV} {st : Store} {A : Area} {lo bt hi j : Nat} {X : ConLeche.Expr} (h : SlotR GdS (LvS fe) st A lo bt hi j X) (h0 : A.h j = 0) :
    A.Made (A.p j) ∧ (∃ T, st.decodeE (A.rt (A.p j)) = some T) ∧ (∃ e, A.rtop (A.p j) = Area.off e) ∧
      (A.rh (A.p j) ≠ 0 → ∃ T, st.decodeE (A.rh (A.p j)) = some T) := by
  cases h with
  | node h1 h2 => exact absurd h0 h2
  | rcd h1 h2 h3 h4 h5 =>
    cases h5 with
    | mk g1 g2 g3 g4 g5 g6 g7 g8 => exact ⟨g1, ⟨_, g2⟩, ⟨_, g5⟩, fun e => ⟨_, g8 e⟩⟩

omit [XHost] in
/-- Is there room for `sbf - af` slots below the slot `sb`? -/
theorem fr_room {b : BitVec 64} (hb : b.toNat + 24880 < 2 ^ 64) {sb af sbf : Nat} (h1 : sb ≤ 1024) (h2 : af ≤ sbf) (h3 : sbf ≤ 1024) :
    (slotAt b sb).ult (b + (BitVec.ofNat 64 (Area.off sbf) + 128#64 - BitVec.ofNat 64 (Area.off af))) = decide (sb < sbf - af) := by
  have h4 := slotAt_toNat hb h1
  simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, h4, decide_eq_decide, Area.off]
  omega

set_option maxHeartbeats 6400000 in
/-- **`wm_run__fr_big`.** -/
theorem fr_big_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) (H : CtorCallees L W K C lr wm n y) (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (j : Nat) (q : MachineData)
    (hw : FWay L K C n y t b l g (rFrFieldF2 L (runP K C n y) g'.s j) g' q)
    (hAw : g'.s.A.Wf) (hsb : g'.s.sb ≤ Area.nSlots) (hfr : FrR y.fe g'.σ.store g'.s.A g'.s.sb g'.s.mode) (hmd : 1 < g'.s.mode) {bt hi : Nat} {X : ConLeche.Expr}
    (hsl : SlotR GdS (LvS y.fe) g'.σ.store g'.s.A g'.s.sb bt hi j X) (hbt : placeLo g'.s.mode ≤ bt) (h0 : g'.s.A.h j = 0) (h1 : g'.s.A.rh (g'.s.A.p j) = 0)
    (hbig : bigField g'.σ.store (g'.s.A.rt (g'.s.A.p j)) = true)
    (hnt : NoteOK wm g'.s.sb g'.w.nt g'.s.A g'.σ.store g'.x.kept) (hdi : q.regs.rdi.toBitVec = slotAt b j)
    (hax : q.regs.rax.toBitVec = BitVec.ofNat 64 g'.s.mode) (hcx : q.regs.rcx.toBitVec = BitVec.ofNat 64 (g'.s.A.p j))
    (hhw : HwOK (runP K C n y) b .pk g'.s g'.w) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__fr_big") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hA, hA2⟩ := hw.regs h
  have hac := h.run.acc
  obtain ⟨S, i, x, af, sbf, hmade, hclo, hvK, hr2, hr3, hb1, hb2, hb3, hfm1, hfm2⟩ := fr_facts hfr hmd
  obtain ⟨hmp, ⟨T, hT⟩, ⟨e, he⟩, -⟩ := slot_rec hsl h0
  have hlv : LiveE g'.σ.store (g'.s.A.rt (g'.s.A.p j)) := slot_live hw.rep.1.wf hT
  have hrec : RecIn g'.s.mode := .of_made hAw hmade
  have hrecp : RecIn (g'.s.A.p j) := .of_made hAw hmp
  have hwsb : g'.w.sb = slotAt b g'.s.sb := hhw.sb (by simp)
  have hfA : g'.s.A.fA g'.s.mode = af := by show Area.ix (g'.s.A.r _ 2) = _; rw [hr2, Area.ix_off]
  have hfSB : g'.s.A.fSB g'.s.mode = sbf := by show Area.ix (g'.s.A.r _ 3) = _; rw [hr3, Area.ix_off]
  obtain rfl := hw.rbp
  have hptr : PtrRec q.regs.rbp.toBitVec (BitVec.ofNat 64 g'.s.mode) q.regs.rbp.toBitVec g'.s.mode := ⟨rfl⟩
  have hptr2 : PtrRec q.regs.rbp.toBitVec (BitVec.ofNat 64 (g'.s.A.p j)) q.regs.rbp.toBitVec (g'.s.A.p j) := ⟨rfl⟩
  have h12e : q.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (g'.s.A.r (g'.s.A.p j) 1)) =
      slotAt q.regs.rbp.toBitVec (frS g'.s (g'.s.A.p j)).e := by
    show _ = slotAt _ (Area.ix (g'.s.A.rtop (g'.s.A.p j)))
    rw [sw32 (Area.r_lt _ _ _), show g'.s.A.r (g'.s.A.p j) 1 = Area.off e from he, show g'.s.A.rtop (g'.s.A.p j) = Area.off e from he, Area.ix_off]; rfl
  have hrwr := rec_wr16 hA hA2 hrec
  have hrwr2 := rec_wr16 hA hA2 hrecp
  simp only [Area.nSlots] at hb3 hsb
  simp only [Mem, HwC] at hm0
  xgoto hk hm0
  refine wpS_raxV hax (wpS_rcx hcx ?_)
  xrun hk stops ["wm_run__fr_full", "wm_run__fr_go", "wm_run__fr_l"]
  · rename_i hr
    rw [hwsb, sw32 (Area.r_lt _ _ _), sw32 (Area.r_lt _ _ _), hr2, hr3, fr_room hA2 hsb hb2 hb3, decide_eq_true_eq] at hr
    refine ExitS_mono (fun m hm' => ?_) (fr_full_runs hk hkp hf H hpost h hm g' j _ (hw.next (s' := g'.s) (w' := g'.w)
      (field_full h0 h1 (.inr (by rw [hfA, hfSB]; exact hr))) ⟨rfl, rfl, hw.df, rfl, rfl⟩) hAw hfr hmd hsl hbt hnt hdi hhw)
    simp only [Mem, HwC]; exact hm'
  · rename_i hr heq
    rw [hwsb, sw32 (Area.r_lt _ _ _), sw32 (Area.r_lt _ _ _), hr2, hr3, fr_room hA2 hsb hb2 hb3, decide_eq_false_iff_not] at hr
    have h00 : sbf = af := by
      rw [sw32 (Area.r_lt _ _ _), sw32 (Area.r_lt _ _ _), hr2, hr3] at heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Area.off] at this
      omega
    have hA0 : (frS g'.s (g'.s.A.p j)).A = g'.s.A := by simp only [frS, hfA, hfSB, h00, Nat.sub_self, Area.copyDown]
    refine ExitS_mono (fun m hm' => ?_) (fr_go_runs hk hkp hf h hm g' (g'.s.A.p j) _ (hw.next (s' := g'.s) (w' := g'.w)
      (field_go h0 h1 hbig (by rw [hfA, hfSB]; exact hr)) ⟨rfl, rfl, hw.df, rfl, rfl⟩) hlv hmd hfm1 (by rw [hA0]; exact hnt) (sw32 (Area.r_lt _ _ _)) ?_ ?_ hhw)
    · simp only [Mem, HwC, frGW, hA0]; xsep hm'
    · show g'.w.sb = _
      rw [hwsb]; simp only [frS, hfA, hfSB, h00, Nat.sub_self, Nat.sub_zero]
    · exact h12e
  · rename_i hr hne
    rw [hwsb, sw32 (Area.r_lt _ _ _), sw32 (Area.r_lt _ _ _), hr2, hr3, fr_room hA2 hsb hb2 hb3, decide_eq_false_iff_not] at hr
    have h00 : sbf ≠ af := by
      rintro rfl
      rw [hr2, hr3] at hne; simp at hne
    refine ExitS_mono (fun m hm' => ?_) (fr_l_runs hk (F := KCells (KView.withEnv W) y.S y.B g'.x ∗ KnotWords y.S y.lim g'.φ y.e ∗
        memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ HwC q.regs.rbp.toBitVec (frGW g'.s (g'.s.A.p j) g'.w) ∗ (WFrame ra t ∗ R))
      hac hAw hsb hb3 (n := sbf - af) (by omega) (by omega) (q₀ := _) ?_ ?_ ?_ (sbf - af - 1) 0 _ (by omega) (SameC.refl _) ?_ ?_)
    · simp only [HwC, frGW, Area.copyDown]; xsep hm'
    · rfl
    · show BitVec.setWidth 64 (BitVec.ofNat 32 (g'.s.A.r g'.s.mode 2)) = _
      rw [sw32 (Area.r_lt _ _ _), hr2, show sbf - (sbf - af) = af by omega]
    · intro q' hs' h13'
      have hA1 : (frS g'.s (g'.s.A.p j)).A = g'.s.A.copyDown g'.s.sb sbf (sbf - af) := by simp only [frS, hfA, hfSB]
      refine ExitS_mono (fun m hm' => ?_) (fr_go_runs hk hkp hf h hm g' (g'.s.A.p j) _ (hw.next (s' := g'.s) (w' := g'.w)
        (field_go h0 h1 hbig (by rw [hfA, hfSB]; exact hr)) ⟨hs'.rbp, hs'.rsp, hs'.df.trans hw.df, hs'.r14, hs'.r15⟩) hlv hmd hfm1 ?_ ?_ ?_ ?_ hhw)
      · simp only [Mem, hA1]; xsep hm'
      · rw [hA1]
        exact hnt.slots (fun i h2 h3 => Area.h_copyDown_wf hAw (by omega) (by simp only [Area.nSlots]; omega) h2 h3)
      · rw [hs'.rbx]; exact sw32 (Area.r_lt _ _ _)
      · rw [h13']; simp only [frS, hfA, hfSB]
      · rw [hs'.r12]; exact h12e
    · show BitVec.setWidth 64 (BitVec.ofNat 32 (g'.s.A.r g'.s.mode 3)) = _
      rw [sw32 (Area.r_lt _ _ _), hr3, Nat.sub_zero]
    · show g'.w.sb = _
      rw [hwsb, Nat.sub_zero]

end

end ConLecheX86.F2.Prove.Head
