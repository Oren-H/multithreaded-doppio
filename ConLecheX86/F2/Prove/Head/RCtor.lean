import ConLecheX86.F2.Prove.Head.RCtorOk
import ConLecheX86.F2.Prove.Head.RCtorG
import ConLecheX86.Hand.Prove.F7.ProjLazyLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells CRecOK)
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Infer.Body.App (KCells_eq live_facts)

namespace ConLecheX86.F2.Prove.Head

section
variable {st : Store} {img : StoreImg2}

theorem node_of_decN {h : Handle} (hd : (st.decodeN h).isSome) : ∃ v, st.node? h = some (.n v) := by
  rw [Store.decodeN] at hd
  cases hvn : st.viewN? h with
  | none => rw [hvn] at hd; cases hd
  | some v =>
    refine ⟨v, ?_⟩
    simp only [Store.viewN?] at hvn
    split at hvn <;> cases hvn
    assumption

/-- A projection's structure and number, as the text reads them. -/
theorem nodeProj (hok : StoreImgOK2 st img) {h S x i : Nat} (hv : st.viewE? h = some (.proj S i x)) :
    (img.us.getD (h + 2) 0#32).toNat = S ∧ img.us.getD (h + 7) 0#32 ++ img.us.getD (h + 6) 0#32 = BitVec.ofNat 64 i ∧ h + 8 ≤ img.us.length ∧
      (st.decodeN S).isSome := by
  obtain ⟨-, ⟨h1, h2⟩, -, -, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv)
  obtain ⟨nn, X, hn, hX, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp (((ConLecheX86.Link.decodeE_of_view hok.wf hv).symm.trans hE))
  obtain ⟨wx, hwx⟩ := ConLecheX86.Link.Head.view_of_decode hX
  have hS : S < 2 ^ 32 := by
    have h3 := ConLecheX86.Link.decodeE_proj_inv hE
    obtain ⟨sn', e', hv', hlt, -⟩ := h3
    rw [hv] at hv'; cases hv'
    exact Nat.lt_trans hlt (nodeTag hok hv).2.2
  have g1 := ConLecheX86.Prove.Store.u64At_pack h1 hS (nodeTag hok hwx).2.2
  have e1 : img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 S := g1.1
  refine ⟨by rw [e1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hS, h2, ?_, by rw [hn]; rfl⟩
  have := (ConLecheX86.Prove.Store.live_facts2 hok hv).2.2.2.1
  simpa [Node.units, Node.small, Node.words] using this

theorem lsLen_of_view {us : Handle} {l : List Handle} (hl : st.viewLs? us = some l) : st.lsLen? us = some l.length := by
  simp only [Store.lsLen?, hl, Option.map_some]

end

/-- **The step at `ctor`**, from the structure's name `S` and the field's number `i`. -/
theorem step_ctor {L : Lim2} {P : WmP} {s : MS} {σ : RState} {c us S : Handle} {i nP nF : Nat} {cvC : CValH} {ind : Handle} {lst : List Handle}
    (hv : σ.store.viewE? s.t = some (.const c us)) (hc : P.fe.base.findH σ.store c = some (.ctorInfo cvC nP nF ind)) (hl : σ.store.viewLs? us = some lst)
    (h0 : s.mode = 0 → S = P.sn ∧ i = P.i) (h1 : s.mode ≠ 0 → ∃ x, σ.store.viewE? (s.A.fK s.mode) = some (.proj S i x)) :
    wmStepF2 L P .ctor s σ = (match ctorFieldV σ.store P.fe S i c lst.length cvC (s.sb - s.a) with
      | none => pure (.stop, s)
      | some j => if s.mode = 0 then P.C.force s.A (s.a + j) >>= fun r => pure (.ret true, { s with A := r.2, t := r.1 }) else rFrFieldF2 L P s (s.a + j) : RM Next) σ := by
  show rCtorF2 L P s σ = _
  unfold rCtorF2
  rw [runBind (view_run hv)]
  dsimp only
  have hp : (if s.mode = 0 then pure (P.sn, P.i) else frameK s >>= fun q => pure (q.1, q.2.1) : RM (Handle × Nat)) σ = .ok ((S, i), σ) := by
    by_cases hm : s.mode = 0
    · rw [ite_eq_left hm]; obtain ⟨rfl, rfl⟩ := h0 hm; rfl
    · rw [ite_eq_right hm]
      obtain ⟨x, hx⟩ := h1 hm
      have : frameK s σ = .ok ((S, i, x), σ) := by
        unfold frameK; rw [runBind (view_run hx)]; rfl
      rw [runBind this]; rfl
  rw [runBind hp]
  dsimp only
  rw [runBind (ctorField_run hc (lsLen_of_view hl))]
  cases ctorFieldV σ.store P.fe S i c lst.length cvC (s.sb - s.a) <;> rfl

/-- The field's place is one of the arguments. -/
theorem ctorFieldV_lt {st : Store} {fe : EnvV} {S : Handle} {i : Nat} {c : Handle} {l : Nat} {cvC : CValH} {n j : Nat}
    (h : ctorFieldV st fe S i c l cvC n = some j) : j < n := by
  unfold ctorFieldV at h
  split at h
  · split at h
    · rename_i hc; cases h; omega
    · cases h
  · cases h

theorem sw_lo {x : Nat} (h : x < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x))).toNat = x := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- A projection's number is a word. -/
theorem proj_num_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h S x i : Nat} (hv : st.viewE? h = some (.proj S i x)) : i < 2 ^ 64 := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F7.Arm.node_of_viewE hv
  have hf := hok.wf.fits h ent he
  rw [hn] at hf
  simpa [Node.fits] using hf

/-- The slot `j` further. -/
private theorem slotAt_add (b : BitVec 64) (i j : Nat) : slotAt b i + BitVec.ofNat 64 j * 4#64 = slotAt b (i + j) := by
  simp only [slotAt, Area.off]
  rw [show BitVec.ofNat 64 j * 4#64 = BitVec.ofNat 64 (4 * j) by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega]
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 128 + 4 * i + 4 * j = 128 + 4 * (i + j) by omega]

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)} {lr : EnvV → Handle → Handle → Array Handle → RM Handle}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- The state's cells without the arena and the environment's image. -/
def KRestE (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗ HotCellsLam2 S x.img.tlam ∗ HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗ V.keptCells S B x.kept

theorem KCells_env (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ (V.envCells S B x.env ∗ KRestE V S B x) := by
  rw [KCells_eq]
  unfold Infer.Body.App.KRest KRestE
  generalize V.envCells S B x.env = X
  simp only [sepConj_left_comm _ X]

/-- The value of `rsi`, named. -/
theorem wpS_rsiV {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rsi.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rsi := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rsi := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

set_option maxHeartbeats 12800000 in
/-- **R12, the label `ctor`.** -/
theorem lab_ctor {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) (H : CtorCallees L W K C lr wm n y) (hpost : EndsAt t R post)
    (hsn : y.a.want = true → (y.σ.store.decodeN y.a.sn).isSome) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .ctor g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .ctor g s := hpre
  obtain ⟨h14, h15, hB, hS, hA, hA2⟩ := (h.fway ⟨by simp, by simp⟩).regs h
  obtain ⟨hbx, h13, h12, c, us, cvC, nP, nF, ind, hv, hc, ⟨o, h9, h8, hro⟩, hdx, hcx, hmw⟩ := h.head
  have hok := h.rep.1
  obtain ⟨-, ⟨lst, hlst⟩, -, -, -⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hv
  obtain ⟨-, -, ht32⟩ := nodeTag hok hv
  have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, ofNat64_toNat ht32]
  have hsb := h.safe.sb
  have hsa := h.safe.a
  simp only [Area.nSlots] at hsb
  obtain ⟨hhead, hm1, -⟩ := h.safe.at'
  have hmo : g.w.mode = BitVec.ofNat 64 g.s.mode := h.hw.mode
  have hm64 := h.safe.mode_lt
  obtain rfl := h.rbp
  have hcut : ∀ m : DataMem, m ⊨ Mem y R ra t s.regs.rbp.toBitVec g ↔ m ⊨ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.x.img.us ∗ (EnvCells y.S g.x.env ∗
      (KRestE (KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim g.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
        (HwC s.regs.rbp.toBitVec g.w ∗ AreaC s.regs.rbp.toBitVec g.s.A) ∗ (WFrame ra t ∗ R))) := by
    intro m
    show _ ↔ m ⊨ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.x.img.us ∗ ((KView.withEnv W).envCells y.S y.B g.x.env ∗ _)
    simp only [Mem, KCells_env, h15, sepConj_assoc]
  have front : ∀ (S i : Nat) (q : MachineData), SameU s q → q.regs.r8 = s.regs.r8 → q.regs.r9 = s.regs.r9 → q.regs.rcx = s.regs.rcx → q.regs.rdx = s.regs.rdx →
      q.regs.rax.toBitVec.toNat = S → q.regs.rsi.toBitVec = BitVec.ofNat 64 i → i < 2 ^ 64 → (g.σ.store.decodeN S).isSome →
      (g.s.mode = 0 → S = y.a.sn ∧ i = y.a.i) → (g.s.mode ≠ 0 → ∃ x, g.σ.store.viewE? (g.s.A.fK g.s.mode) = some (.proj S i x)) →
      ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post (wmMeas g.σ.store g.φ .ctor g.s))) (Kraken.Labels.label! "wm_run__ctor_g") q
        (SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec g)) := by
    intro S i q hq e8 e9 ecx edx hax hsi hi hdS h00 h01
    obtain ⟨vS, hvS⟩ := node_of_decN hdS
    have hstep := step_ctor (L := L) (P := runP K C n y) hv hc hlst h00 h01
    rw [show (runP K C n y).fe = y.fe from rfl] at hstep
    have hw0 := h.fway (L := L) (wm := wm) ⟨by simp, by simp⟩
    have hlive : LiveE g.σ.store g.s.t := by rw [LiveE, hv]; rfl
    have hnt : NoteOK wm g.s.sb g.w.nt g.s.A g.σ.store g.x.kept := h.note
    refine ExitS_mono (fun m hm' => (hcut m).mp hm') ?_
    rw [← hq.r15]
    refine g_runs hk hok h.rep.2.2.1 h.acc.2.2.1 (RdOK.of_wr (by rw [hq.r15]; exact hB)) hvS hi hv (by rw [hq.rbx]; exact hbn) hlst hc
      (by rw [e9]; exact h9) hro (by rw [e8]; exact h8) hax hsi (by rw [edx]; exact hdx) (by rw [ecx]; exact hcx) (by omega) ?_ ?_
    · intro hnone q' hq'
      have hqq := hq.trans hq'
      rw [hnone] at hstep
      refine exit_lab hkp hf h (Nat.le_succ _) .stop rfl (fun m hm' => ⟨g, hw0.did (s' := g.s) (w' := g.w) hstep hlive (by rw [← hqq.rbp]) hqq.rsp (hqq.df.trans h.df)
        hqq.r14 hqq.r15 ⟨by rw [← hbx, ← hqq.rbx], by rw [← h13, ← hqq.r13], by rw [← h12, ← hqq.r12], trivial⟩
        (h.hw.to (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩) (NoteOK.mono hnt (Nat.zero_le _)), (hcut m).mpr ?_⟩)
      rw [← hq.r15]; exact hm'
    · intro j hj q' hq' hsi'
      have hqq := hq.trans hq'
      have hjn := ctorFieldV_lt hj
      rw [hj] at hstep
      obtain ⟨X, hsl⟩ := (hhead.hd hok.wf).2.sl (g.s.a + j) (by omega) (by omega)
      have hdi : q'.regs.r13.toBitVec + q'.regs.rsi.toBitVec * 4#64 = slotAt s.regs.rbp.toBitVec (g.s.a + j) := by
        rw [hqq.r13, h13, hsi', slotAt_add]
      have hhw := h.hw.to (l' := .pk) (s' := g.s) (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ExitS_mono (A' := SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec g)) (fun m hm' => (hcut m).mpr (by rw [← hq.r15]; exact hm')) ?_
      by_cases hmz : g.s.mode = 0
      · exact ans_ok_runs hk hkp hf H hpost h (Nat.le_succ _) g (g.s.a + j) q' (hw0.next (s' := g.s) (w' := g.w) (hstep.trans (by dsimp only; rw [ite_eq_left hmz]))
          ⟨hqq.rbp, hqq.rsp, hqq.df.trans h.df, hqq.r14, hqq.r15⟩) h.safe.wf hmz hsl hnt hdi hhw
      · exact fr_ok_runs hk hkp hf H hpost h (Nat.le_succ _) g (g.s.a + j) q' (hw0.next (s' := g.s) (w' := g.w) (hstep.trans (by dsimp only; rw [ite_eq_right hmz]))
          ⟨hqq.rbp, hqq.rsp, hqq.df.trans h.df, hqq.r14, hqq.r15⟩) h.safe.wf h.safe.sb h.safe.fr (by omega) hsl (Nat.le_refl _) hnt hdi hhw
  simp only [Mem, KCells_eq, HwC] at hmem ⊢
  rw [← h15, hmo] at hmem ⊢
  by_cases hmz : g.s.mode = 0
  · have hwant : y.a.want = true := hmw.resolve_left (by omega)
    have hw16 : g.w.sn = BitVec.ofNat 64 y.a.sn := (h.hw.sn hwant).1
    have hw24 : g.w.i = BitVec.ofNat 64 y.a.i := (h.hw.i hwant).1
    have hsn32 := (h.hw.sn hwant).2
    rw [hmz] at hmem ⊢
    xrun hk stops ["wm_run__ctor_g"]
    refine ExitS_mono (fun m' hm' => ?_) (front y.a.sn y.a.i _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl ?_ hw24 (h.hw.i hwant).2 ?_ (fun _ => ⟨rfl, rfl⟩) (fun e => absurd hmz e))
    · simp only [Mem, KCells_eq, HwC]; rw [← h15, hmo, hmz]; exact hm'
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 g.w.sn)).toNat = y.a.sn
      rw [hw16]; exact sw_lo hsn32
    · obtain ⟨nn, hnn⟩ := Option.isSome_iff_exists.mp (hsn hwant)
      rw [ConLecheX86.Link.decodeN_ext h.ext hnn]; rfl
  · have hmd : 1 < g.s.mode := by omega
    obtain ⟨S, i, x, af, sbf, hmade, hclo, hvK, -⟩ := fr_facts h.safe.fr hmd
    have hrec : RecIn g.s.mode := .of_made h.safe.wf hmade
    have hptr : PtrRec s.regs.rbp.toBitVec (BitVec.ofNat 64 g.s.mode) s.regs.rbp.toBitVec g.s.mode := ⟨rfl⟩
    have hrwr := rec_wr16 hA hA2 hrec
    have hAw := h.safe.wf
    obtain ⟨hS1, hi1, hKl, hSd⟩ := nodeProj hok hvK
    have hK32 := ofNat64_toNat (nodeTag hok hvK).2.2
    xrun hk stops ["wm_run__ctor_g"]
    case ht =>
      rename_i hz
      have := congrArg BitVec.toNat hz
      rw [ofNat64_toNat hm64] at this
      exact absurd (show g.s.mode = 0 from this) hmz
    refine wpS_rsiV (v := BitVec.ofNat 64 (g.s.A.fK g.s.mode)) (sw32 (Area.r_lt _ _ _)) ?_
    xrun hk stops ["wm_run__ctor_g"]
    refine ExitS_mono (fun m' hm' => ?_) (front S i _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl ?_ ?_ ?_ hSd (fun e => absurd e hmz) (fun _ => ⟨x, hvK⟩))
    · simp only [Mem, KCells_eq, HwC]; rw [← h15, hmo]; exact hm'
    · show (BitVec.setWidth 64 (g.x.img.us.getD ((BitVec.ofNat 64 (g.s.A.fK g.s.mode)).toNat + 2) 0#32)).toNat = S
      rw [hK32, zext hS1]
      have := (g.x.img.us.getD (g.s.A.fK g.s.mode + 2) 0#32).isLt
      rw [hS1] at this
      exact ofNat64_toNat this
    · show u64At g.x.img.us ((BitVec.ofNat 64 (g.s.A.fK g.s.mode)).toNat + 6) = _
      rw [hK32]; exact hi1
    · exact proj_num_lt hok hvK

end

end ConLecheX86.F2.Prove.Head
