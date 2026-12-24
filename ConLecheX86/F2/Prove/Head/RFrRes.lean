import ConLecheX86.F2.Prove.Head.RPk
import ConLecheX86.F2.Prove.Head.Goes
import ConLecheX86.Prove.F7.WhnfCoreBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- **What a frame's words are**, at the place `o`: the projection, the arguments' slots, the frame before. -/
structure FrAt (st : Store) (A : Area) (o : Nat) (S : Handle) (i : Nat) (x : Handle) (af sbf : Nat) : Prop where
  gt : 1 < o
  made : A.Made o
  wf : A.Wf
  v : st.viewE? (A.fK o) = some (.proj S i x)
  a : A.r o 2 = Area.off af
  sb : A.r o 3 = Area.off sbf
  le : af ≤ sbf
  sle : sbf ≤ Area.nSlots
  lt : A.fMode o < o
  ne : A.fMode o ≠ 1

theorem frAt_of {fe : EnvV} {st : Store} {A : Area} {b o : Nat} (h : FrR fe st A b o) (ho : 1 < o) (hA : A.Wf) :
    ∃ S i x af sbf, FrAt st A o S i x af sbf := by
  cases h with
  | none h => omega
  | frame h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => exact ⟨_, _, _, _, _, h1, h2, hA, h4, h5, h6, h8, h9, h11, h12⟩

theorem FrAt.ext {st st' : Store} {A : Area} {o : Nat} {S x : Handle} {i af sbf : Nat} (h : FrAt st A o S i x af sbf) (hx : st.Ext st') :
    FrAt st' A o S i x af sbf := { h with v := hx.viewE? h.v }

theorem rec_word_fr (A : Area) (o k : Nat) : ((A.rc.drop ((o - Area.recLo) / 4)).getD k 0#32).toNat = A.r o k := by
  rw [getD_drop]; rfl

theorem frRes_none (L : Lim2) (P : WmP) (s : MS) :
    rFrResF2 L P s none = (do putUMF2 L P.fe P.eager .whnfCore (s.A.fK s.mode) (s.A.fK s.mode); pure (.stop, unframe s (s.A.fK s.mode))) := by
  unfold rFrResF2; dsimp only

theorem frRes_some (L : Lim2) (P : WmP) (s : MS) (v : Handle) : rFrResF2 L P s (some v) = rEnter (unframe s v) := by
  unfold rFrResF2; dsimp only

/-- The header behind a frame's end: the frame before, its end of the arguments, the records above free, no note. -/
def unHW (b : BitVec 64) (w : HW) (A : Area) (o : Nat) : HW :=
  { w with mode := BitVec.ofNat 64 (A.fMode o), sb := slotAt b (A.fSB o), nx := w.mode, nt := 0#64 }

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- `kr_wcore_put` in the knot form (`WhnfCoreBase`'s `wputC`, word for word: that module stands over the text of the version). -/
def pputC (L : Lim2) (W : KView) (np : Nat) : Contract (KArgs (KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.HV) :=
  rmC (KView.withEnv W) { regs := ConLecheX86.F2.Prove.F7.putRegsN, res := fun _ _ _ => True, need := np }
    (fun p fe e => putUMF2 L fe e .whnfCore p.h p.v) fuelTop

set_option maxHeartbeats 3200000 in
/-- **`wm_run__fr_none`**: the projection is its own answer: kept, and the end. -/
theorem fr_none_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} {np : Nat}
    (hput : (pputC L W np).Meets 0 (Kraken.Labels.label! "kr_wcore_put")) (hnp : np + 48 ≤ cStackSlack) (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat} {stp : Except Stop (Next × RState)}
    (hgo : Goes L K C n y M g n₀ stp) (g' : G W) (q : MachineData) (T : Handle) (s : MS)
    (hw : WayG y t b stp g (do putUMF2 L (runP K C n y).fe (runP K C n y).eager .whnfCore T T; pure (.stop, s)) g' q) (hT : T = g'.s.t) (hs' : s = g'.s)
    (hkv : ConLecheX86.F2.Prove.F7.KeyE g'.σ.store g'.s.t) (hhd : HdR b g'.s q) (hhw : HwOK (runP K C n y) b .stop g'.s g'.w) (hnt : g'.w.nt = 0#64) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__fr_none") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  subst hT hs'
  have hv : LiveE g'.σ.store g'.s.t := hkv.live
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hAc, hA2⟩ := hw.regs h
  obtain ⟨hbx, h13, h12⟩ := hhd
  obtain ⟨-, -, -, -, h32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hw.rep.1 hv
  have hacc := KAcc.of_geom h.acc hw.geom
  have hφt : g'.φ ≤ fuelTop := Nat.le_trans (Nat.le_trans hw.fuel h.fuel) h.run.top
  obtain ⟨hal, hlo', harea⟩ := h.stk hw.rsp hnp
  obtain rfl := hw.rbp
  simp only [Mem, HwC] at hm0
  xgoto hk hm0
  xrun hk stops ["wm_run__stop"]
  xcallK2 hput with { y with x := g'.x, σ := g'.σ, φ := g'.φ, a := (⟨g'.s.t, g'.s.t⟩ : ConLecheX86.Prove.F7.WhnfCore.HV) } (frame := F)
  case F => exact (HwC q.regs.rbp.toBitVec g'.w ∗ AreaC q.regs.rbp.toBitVec g'.s.A) ∗ (WFrame ra t ∗ R)
  case hmem => simp only [KAt, HwC]; rw [hw.rsp]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    have hr : (BitVec.setWidth 64 (BitVec.setWidth 32 q.regs.rbx.toBitVec)).toNat = g'.s.t := by
      rw [hbx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    exact ⟨⟨hr, hr, hv, hv⟩, hkv.nv⟩
  case hrep => exact hw.rep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact h.run.slack
  case hneed => exact hlo'
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => exact hw.df
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg hw.r14 hw.r15 Kept.intro) (any_absorb (any_absorb hm'))))
  case hret =>
    intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
    xrun hk stops ["wm_run__stop"]
    refine exit_go h hgo .stop rfl (fun m hm' => ⟨_, (WayG.after (q' := q) hw h1 h3 h4 h5 h6 h7 g'.s g'.w ⟨rfl, rfl, hw.df, rfl, rfl⟩).did (s' := g'.s) (w' := g'.w)
      rfl (hv.ext h5) rfl rfl rfl rfl rfl ⟨hbx, h13, h12, trivial⟩ hhw (noteAt_zero hnt), ?_⟩)
    simp only [KAt, HwC] at hm'
    simp only [Mem, HwC]; rw [← hw.rsp]
    xsep hm'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6400000 in
/-- **`wm_run__fr_res`.** -/
theorem fr_res_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} {np : Nat}
    (hput : (pputC L W np).Meets 0 (Kraken.Labels.label! "kr_wcore_put")) (hnp : np + 48 ≤ cStackSlack) (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat} {stp : Except Stop (Next × RState)}
    (hgo : Goes L K C n y M g n₀ stp) (g' : G W) (q : MachineData) (r : Option Handle) (hw : WayG y t b stp g (rFrResF2 L (runP K C n y) g'.s r) g' q)
    {S x : Handle} {i af sbf : Nat} (hfr : FrAt g'.σ.store g'.s.A g'.s.mode S i x af sbf) (hax : ConLecheX86.Prove.F7.resOH r g'.σ q)
    (h12 : q.regs.r12.toBitVec = slotAt b g'.s.e) (hhw : HwOK (runP K C n y) b .frStop g'.s g'.w) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__fr_res") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hAc, hA2⟩ := hw.regs h
  have hmo : g'.w.mode = BitVec.ofNat 64 g'.s.mode := hhw.mode
  have hlo := hfr.made.lo; have hhi := hfr.made.hi; have hal' := hfr.made.al; have hwh := hfr.wf.hi
  simp only [Area.recLo, Area.recHi] at hlo hwh
  have hdl : (g'.s.A.rc.drop ((g'.s.mode - Area.recLo) / 4)).length = 4140 - (g'.s.mode - 8320) / 4 := by rw [List.length_drop, hfr.wf.rc]; rfl
  have hvK : ConLecheX86.F2.Prove.F7.KeyE g'.σ.store (g'.s.A.fK g'.s.mode) := .of_view hfr.v (fun _ _ => nofun)
  have hw0 : BitVec.setWidth 64 ((g'.s.A.rc.drop ((g'.s.mode - Area.recLo) / 4)).getD 0 0#32) = BitVec.ofNat 64 (g'.s.A.fMode g'.s.mode) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, rec_word_fr]; rfl
  have hw1 : BitVec.setWidth 64 ((g'.s.A.rc.drop ((g'.s.mode - Area.recLo) / 4)).getD 1 0#32) = BitVec.ofNat 64 (g'.s.A.fK g'.s.mode) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, rec_word_fr]; rfl
  have hw2 : b + BitVec.setWidth 64 ((g'.s.A.rc.drop ((g'.s.mode - Area.recLo) / 4)).getD 2 0#32) = slotAt b (g'.s.A.fA g'.s.mode) := by
    rw [slotAt]; congr 1
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, rec_word_fr, Area.fA, hfr.a]; simp only [Area.off, Area.ix]; congr 1; omega
  have hw3 : b + BitVec.setWidth 64 ((g'.s.A.rc.drop ((g'.s.mode - Area.recLo) / 4)).getD 3 0#32) = slotAt b (g'.s.A.fSB g'.s.mode) := by
    rw [slotAt]; congr 1
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, rec_word_fr, Area.fSB, hfr.sb]; simp only [Area.off, Area.ix]; congr 1; omega
  have hhw' : ∀ (l' : Lab) (v : Handle), l' ≠ .ldisp → HwOK (runP K C n y) b l' (unframe g'.s v) (unHW b g'.w g'.s.A g'.s.mode) := fun l' v hl =>
    { d := hhw.d, want := hhw.want, sn := hhw.sn, i := hhw.i, mode := rfl, rk := ⟨fun e => absurd e hfr.ne, fun _ => hhw.rk.2 (by omega)⟩, sb := fun _ => rfl, nx := fun _ => hmo
      c := fun _ => (hhw.c (by simp)).elim .inl (fun e => absurd e.1 (by simp [Lab.looseC])), u := fun _ => (hhw.u (by simp)).elim .inl (fun e => absurd e.1 (by simp))
      l := fun e => absurd e hl }
  obtain rfl := hw.rbp
  have hWR : WrOK (q.regs.rbp.toBitVec + g'.w.mode) (4 * (g'.s.A.rc.drop ((g'.s.mode - Area.recLo) / 4)).length) := by
    rw [hmo]; exact hAc.sub g'.s.mode _ (by rw [hdl]; omega)
  have hd0 : 0 < (g'.s.A.rc.drop ((g'.s.mode - Area.recLo) / 4)).length := by rw [hdl]; omega
  have hd1 : 1 < (g'.s.A.rc.drop ((g'.s.mode - Area.recLo) / 4)).length := by rw [hdl]; omega
  have hd2 : 2 < (g'.s.A.rc.drop ((g'.s.mode - Area.recLo) / 4)).length := by rw [hdl]; omega
  have hd3 : 3 < (g'.s.A.rc.drop ((g'.s.mode - Area.recLo) / 4)).length := by rw [hdl]; omega
  simp only [Mem, HwC, AreaC] at hm0
  rw [rc_split _ hfr.wf hfr.made, ← hmo] at hm0
  generalize hD : g'.s.A.rc.drop ((g'.s.mode - Area.recLo) / 4) = D at hm0 hWR hd0 hd1 hd2 hd3 hw0 hw1 hw2 hw3
  xgoto hk hm0
  xrun hk stops ["wm_run__enter", "wm_run__fr_none"]
  case ht =>
    rename_i hz
    cases r with
    | some v =>
      exfalso
      obtain ⟨h1, h2⟩ := hax
      obtain ⟨h3, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hw.rep.1 h2
      have := congrArg BitVec.toNat hz
      rw [h1] at this; exact h3 this
    | none =>
      obtain ⟨T, hT⟩ : ∃ T, T = g'.s.A.fK g'.s.mode := ⟨_, rfl⟩
      rw [← hT] at hvK hw1
      refine ExitS_mono (fun m hm' => ?_) (fr_none_runs hk hput hnp hpost h hgo { g' with s := unframe g'.s T, w := (unHW q.regs.rbp.toBitVec g'.w g'.s.A g'.s.mode) } _
        T (unframe g'.s T) (hw.next (s' := unframe g'.s T) (w' := unHW q.regs.rbp.toBitVec g'.w g'.s.A g'.s.mode) (by rw [frRes_none, ← hT]) ⟨rfl, rfl, hw.df, rfl, rfl⟩) rfl rfl hvK ⟨hw1, hw2, h12⟩
        (hhw' .stop T (by simp)) rfl)
      simp only [Mem, HwC, unHW]
      rw [show AreaC q.regs.rbp.toBitVec (unframe g'.s T).A = AreaC q.regs.rbp.toBitVec g'.s.A from rfl]
      simp only [AreaC]
      rw [rc_split _ hfr.wf hfr.made, ← hmo, hD, ← hw0, ← hw3]
      xsep hm'
  case h.h.h.h.h.h.h.h.h.h.h.h.hf.h =>
    rename_i hz
    cases r with
    | none =>
      exfalso
      have h1 : q.regs.rax.toBitVec.toNat = 0 := hax
      rw [BitVec.eq_of_toNat_eq (y := 0#64) h1] at hz; exact absurd hz (by decide)
    | some v =>
      obtain ⟨hv, hlv⟩ := hax
      obtain ⟨-, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hw.rep.1 hlv
      refine ExitS_mono (fun m hm' => ?_) (enter_go hk h hgo { g' with s := unframe g'.s v, w := (unHW q.regs.rbp.toBitVec g'.w g'.s.A g'.s.mode) } _
        (hw.next (s' := unframe g'.s v) (w' := unHW q.regs.rbp.toBitVec g'.w g'.s.A g'.s.mode) (by rw [frRes_some]) ⟨rfl, rfl, hw.df, rfl, rfl⟩) hlv ⟨?_, hw2, h12⟩ (hhw' .pk v (by simp)) rfl)
      · simp only [Mem, HwC, unHW]
        rw [show AreaC q.regs.rbp.toBitVec (unframe g'.s v).A = AreaC q.regs.rbp.toBitVec g'.s.A from rfl]
        simp only [AreaC]
        rw [rc_split _ hfr.wf hfr.made, ← hmo, hD, ← hw0, ← hw3]
        xsep hm'
      · show BitVec.setWidth 64 (BitVec.setWidth 32 q.regs.rax.toBitVec) = BitVec.ofNat 64 v
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]

end

end ConLecheX86.F2.Prove.Head
